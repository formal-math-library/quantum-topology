import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderModule
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FoxDerivative
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The first elementary ideal of an Alexander matrix

For a finitely presented group with a map onto the integers whose kernel is the commutator
subgroup, the Alexander module has one generator for every generator of the presentation, and for
relations the rows of the Alexander matrix and the derivatives of one word of degree one. The first
elementary ideal of the Alexander matrix is therefore the Fitting ideal of the Alexander module,
whichever presentation is taken.

## Main results

* `elementaryIdeal_one_foxMatrix`
-/

noncomputable section

open scoped LaurentPolynomial commutatorElement
open LaurentPolynomial

namespace Canon

variable {R : Type*} [CommRing R]

/-- To place all determinants with rows in a span in an ideal it is enough to treat the spanning
vectors. -/
lemma det_mem_of_rows_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Set (ι → R))
    (J : Ideal R) (hX : ∀ B : Matrix ι ι R, (∀ k, B k ∈ X) → B.det ∈ J) (B : Matrix ι ι R)
    (hB : ∀ k, B k ∈ Submodule.span R X) : B.det ∈ J := by
  suffices ∀ s : Finset ι, ∀ B : Matrix ι ι R, (∀ k ∉ s, B k ∈ X) →
      (∀ k, B k ∈ Submodule.span R X) → B.det ∈ J from
    this Finset.univ B (fun k hk => (hk (Finset.mem_univ k)).elim) hB
  intro s
  induction s using Finset.induction with
  | empty => exact fun B hB _ => hX B fun k => hB k (Finset.notMem_empty k)
  | insert i s hi ih =>
    intro B hBX hBS
    have key : ∀ v ∈ Submodule.span R X, (B.updateRow i v).det ∈ J := fun v hv => by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        refine ih _ (fun k hk => ?_) fun k => ?_
        · rcases eq_or_ne k i with rfl | hki
          · rwa [Matrix.updateRow_self]
          · rw [Matrix.updateRow_ne hki]; exact hBX k (by simp [hk, hki])
        · rcases eq_or_ne k i with rfl | hki
          · rw [Matrix.updateRow_self]; exact Submodule.subset_span hv
          · rw [Matrix.updateRow_ne hki]; exact hBS k
      | zero =>
        rw [Matrix.det_eq_zero_of_row_eq_zero i fun j => by rw [Matrix.updateRow_self]; rfl]
        exact J.zero_mem
      | add v w _ _ hv hw => rw [Matrix.det_updateRow_add]; exact J.add_mem hv hw
      | smul c v _ hv => rw [Matrix.det_updateRow_smul]; exact J.mul_mem_left _ hv
    simpa [Matrix.updateRow_eq_self] using key (B i) (hBS i)

/-- `T ^ n - 1` is a multiple of `T - 1`. -/
lemma T_sub_one_dvd (n : ℤ) : (T 1 - 1 : ℤ[T;T⁻¹]) ∣ T n - 1 := by
  have hnat : ∀ m : ℕ, (T 1 - 1 : ℤ[T;T⁻¹]) ∣ T m - 1 := fun m => by
    simpa [T_pow] using sub_one_dvd_pow_sub_one (T 1 : ℤ[T;T⁻¹]) m
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m
  · rw [show (T (-(m : ℤ)) - 1 : ℤ[T;T⁻¹]) = -T (-(m : ℤ)) * (T (m : ℤ) - 1) by
      rw [mul_sub, neg_mul, ← T_add, neg_add_cancel, T_zero]; ring]
    exact (hnat m).mul_left _

variable {α κ G : Type*} [DecidableEq α] [Group G] {φ : G →* Multiplicative ℤ}
  {π : FreeGroup α →* G} {t : G}

/-- The weight of a word: the power of the variable at its degree. -/
def wordWeight (φ : G →* Multiplicative ℤ) (π : FreeGroup α →* G) : FreeGroup α →* ℤ[T;T⁻¹] :=
  (AddMonoidAlgebra.of ℤ ℤ).comp (φ.comp π)

omit [DecidableEq α] in
lemma wordWeight_apply (w : FreeGroup α) : wordWeight φ π w = T (φ (π w)).toAdd := rfl

namespace AlexanderModule

/-- The class of `g t ^ (- φ g)`. -/
def degreeClass (ht : φ t = Multiplicative.ofAdd 1) (hφ : φ.ker ≤ commutator G) (g : G) :
    AlexanderModule t :=
  mk t ⟨g * (t ^ (φ g).toAdd)⁻¹, hφ <| MonoidHom.mem_ker.2 <| by
    rw [map_mul, map_inv, map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd,
      mul_inv_cancel]⟩

variable (ht : φ t = Multiplicative.ofAdd 1) (hφ : φ.ker ≤ commutator G)

lemma degreeClass_mul (g h : G) : degreeClass ht hφ (g * h) =
    degreeClass ht hφ g + (T (φ g).toAdd : ℤ[T;T⁻¹]) • degreeClass ht hφ h := by
  rw [degreeClass, degreeClass, degreeClass, T_smul_mk, ← mk_mul]
  refine congrArg (mk t) (Subtype.ext ?_)
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul, toAdd_mul, zpow_add]
  group

lemma degreeClass_self : degreeClass ht hφ t = 0 := by
  rw [degreeClass, ← mk_one t]
  exact congrArg (mk t) (Subtype.ext (by simp [ht]))

lemma degreeClass_of_mem (c : commutator G) : degreeClass ht hφ c = mk t c := by
  have : φ c = 1 := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker φ c.2)
  exact congrArg (mk t) (Subtype.ext (by simp [this]))

end AlexanderModule

/-- The row of the Fox derivatives of a word. -/
abbrev foxRow (φ : G →* Multiplicative ℤ) (π : FreeGroup α →* G) :
    FreeGroup α → α → ℤ[T;T⁻¹] :=
  foxMatrix (wordWeight φ π) id

lemma foxRow_one : foxRow φ π 1 = 0 := foxMatrix_id_one _

lemma foxRow_of (i : α) : foxRow φ π (FreeGroup.of i) = Pi.single i 1 := foxMatrix_id_of _ i

lemma foxRow_mul (u v : FreeGroup α) :
    foxRow φ π (u * v) = foxRow φ π u + wordWeight φ π u • foxRow φ π v :=
  foxMatrix_id_mul _ u v

lemma foxMatrix_eq_foxRow (r : κ → FreeGroup α) (k : κ) :
    foxMatrix (wordWeight φ π) r k = foxRow φ π (r k) := rfl

/-- The fundamental formula for rows. -/
lemma sum_foxRow_mul [Fintype α] (w : FreeGroup α) :
    ∑ j, foxRow φ π w j * (wordWeight φ π (FreeGroup.of j) - 1) = wordWeight φ π w - 1 :=
  sum_foxMatrix_id_mul _ w

/-- The relations: rows of the Alexander matrix and derivatives of a word of degree one. -/
def relationRows (φ : G →* Multiplicative ℤ) (π : FreeGroup α →* G) (r : κ → FreeGroup α)
    (u : FreeGroup α) : Set (α → ℤ[T;T⁻¹]) :=
  insert (foxRow φ π u) (Set.range (foxMatrix (wordWeight φ π) r))

/-- The combinations of the relations. -/
abbrev relationSpan (φ : G →* Multiplicative ℤ) (π : FreeGroup α →* G) (r : κ → FreeGroup α)
    (u : FreeGroup α) : Submodule ℤ[T;T⁻¹] (α → ℤ[T;T⁻¹]) :=
  Submodule.span ℤ[T;T⁻¹] (relationRows φ π r u)

variable {r : κ → FreeGroup α} {u : FreeGroup α}

/-- Words with the same image have the same derivatives modulo the relations. -/
lemma row_mem_of_eq_one (hker : π.ker = Subgroup.normalClosure (Set.range r)) {w : FreeGroup α}
    (hw : π w = 1) : foxRow φ π w ∈ relationSpan φ π r u := by
  have hwt : ∀ {v}, π v = 1 → wordWeight φ π v = 1 := fun {v} hv => by
    rw [wordWeight_apply, hv, map_one, toAdd_one, T_zero]
  let H : Subgroup (FreeGroup α) :=
    { carrier := {v | π v = 1 ∧ foxRow φ π v ∈ relationSpan φ π r u}
      one_mem' := ⟨map_one π, by rw [foxRow_one]; exact zero_mem _⟩
      mul_mem' := fun {v v'} hv hv' => ⟨by rw [map_mul, hv.1, hv'.1, one_mul], by
        rw [foxRow_mul, hwt hv.1, one_smul]; exact add_mem hv.2 hv'.2⟩
      inv_mem' := fun {v} hv => ⟨by rw [map_inv, hv.1, inv_one], by
        have h := foxRow_mul (φ := φ) (π := π) v v⁻¹
        rw [mul_inv_cancel, foxRow_one, hwt hv.1, one_smul] at h
        rw [eq_neg_of_add_eq_zero_right h.symm]; exact neg_mem hv.2⟩ }
  have hH : H.Normal := ⟨fun v hv g => ⟨by simp [hv.1], by
    have h : foxRow φ π (g * v * g⁻¹) = wordWeight φ π g • foxRow φ π v := by
      have h' := foxRow_mul (φ := φ) (π := π) g g⁻¹
      rw [mul_inv_cancel, foxRow_one] at h'
      rw [foxRow_mul, foxRow_mul, map_mul, hwt hv.1, mul_one,
        add_right_comm, ← h', zero_add]
    rw [h]; exact Submodule.smul_mem _ _ hv.2⟩⟩
  have hle : Subgroup.normalClosure (Set.range r) ≤ H := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure ⟨k, rfl⟩),
      Submodule.subset_span (Or.inr ⟨k, rfl⟩)⟩
  exact (hle (hker ▸ MonoidHom.mem_ker.2 hw)).2

lemma row_sub_mem_of_eq (hker : π.ker = Subgroup.normalClosure (Set.range r))
    {v w : FreeGroup α} (h : π v = π w) : foxRow φ π v - foxRow φ π w ∈ relationSpan φ π r u := by
  have h1 : π (v * w⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have hvw : foxRow φ π v = foxRow φ π (v * w⁻¹) + foxRow φ π w := by
    conv_lhs => rw [← inv_mul_cancel_right v w]
    rw [foxRow_mul, wordWeight_apply, h1, map_one, toAdd_one, T_zero, one_smul]
  rw [hvw, add_sub_cancel_right]
  exact row_mem_of_eq_one hker h1

/-- A word of degree zero for every vector of coefficients. -/
lemma exists_word [Fintype α] (hu : φ (π u) = Multiplicative.ofAdd 1) (c : α → ℤ[T;T⁻¹]) :
    ∃ w, φ (π w) = 1 ∧ foxRow φ π w - c ∈ relationSpan φ π r u := by
  have hpow : ∀ n : ℤ, foxRow φ π (u ^ n) ∈ relationSpan φ π r u ∧
      wordWeight φ π (u ^ n) = T n := fun n => by
    refine ⟨?_, by rw [wordWeight_apply, map_zpow, map_zpow, hu, ← ofAdd_zsmul, smul_eq_mul,
      mul_one, toAdd_ofAdd]⟩
    let H : Subgroup (FreeGroup α) :=
      { carrier := {v | foxRow φ π v ∈ relationSpan φ π r u}
        one_mem' := by show foxRow φ π 1 ∈ relationSpan φ π r u; rw [foxRow_one]; exact zero_mem _
        mul_mem' := fun {v v'} hv hv' => by
          show foxRow φ π (v * v') ∈ relationSpan φ π r u
          rw [foxRow_mul]; exact add_mem hv (Submodule.smul_mem _ _ hv')
        inv_mem' := fun {v} hv => by
          have h := foxRow_mul (φ := φ) (π := π) v⁻¹ v
          rw [inv_mul_cancel, foxRow_one] at h
          show foxRow φ π v⁻¹ ∈ relationSpan φ π r u
          rw [eq_neg_of_add_eq_zero_left h.symm]
          exact neg_mem (Submodule.smul_mem _ _ hv) }
    exact H.zpow_mem (Submodule.subset_span (Set.mem_insert _ _) : u ∈ H) n
  let W : Submodule ℤ[T;T⁻¹] (α → ℤ[T;T⁻¹]) :=
    { carrier := {c | ∃ w, φ (π w) = 1 ∧ foxRow φ π w - c ∈ relationSpan φ π r u}
      zero_mem' := ⟨1, by simp, by simp⟩
      add_mem' := by
        rintro c d ⟨w, hw, hw'⟩ ⟨v, hv, hv'⟩
        refine ⟨w * v, by simp [hw, hv], ?_⟩
        rw [foxRow_mul, wordWeight_apply, hw, toAdd_one, T_zero, one_smul,
          show foxRow φ π w + foxRow φ π v - (c + d) =
            foxRow φ π w - c + (foxRow φ π v - d) by abel]
        exact add_mem hw' hv'
      smul_mem' := by
        intro p c hc
        induction p using LaurentPolynomial.induction_on' with
        | add p q hp hq =>
          obtain ⟨w, hw, hw'⟩ := hp
          obtain ⟨v, hv, hv'⟩ := hq
          refine ⟨w * v, by simp [hw, hv], ?_⟩
          rw [foxRow_mul, wordWeight_apply, hw, toAdd_one, T_zero, one_smul, add_smul,
            show foxRow φ π w + foxRow φ π v - (p • c + q • c) =
              foxRow φ π w - p • c + (foxRow φ π v - q • c) by abel]
          exact add_mem hw' hv'
        | C_mul_T n a =>
          obtain ⟨w, hw, hw'⟩ := hc
          refine ⟨(u ^ n * w * (u ^ n)⁻¹) ^ a, by simp [hw], ?_⟩
          have hone : φ (π (u ^ n * w * (u ^ n)⁻¹)) = 1 := by simp [hw]
          have hz : ∀ (v : FreeGroup α) (a : ℤ), φ (π v) = 1 →
              foxRow φ π (v ^ a) = a • foxRow φ π v := by
            intro v a hv
            induction a with
            | zero => simp
            | succ i hi =>
              rw [zpow_add_one, foxRow_mul, hi, wordWeight_apply, map_zpow, map_zpow, hv,
                one_zpow, toAdd_one, T_zero, one_smul, add_zsmul, one_zsmul]
            | pred i hi =>
              have h := foxRow_mul (φ := φ) (π := π) (v ^ (-(i : ℤ) - 1)) v
              rw [← zpow_add_one, sub_add_cancel, hi, wordWeight_apply, map_zpow, map_zpow, hv,
                one_zpow, toAdd_one, T_zero, one_smul] at h
              rw [sub_zsmul, one_zsmul]
              exact (eq_sub_of_add_eq h.symm).trans (sub_eq_add_neg _ _)
          rw [hz _ _ hone, foxRow_mul, foxRow_mul, map_mul,
            (hpow n).2, wordWeight_apply (w := w), hw, toAdd_one, T_zero, mul_one,
            show (u ^ n : FreeGroup α)⁻¹ = u ^ (-n) from (zpow_neg u n).symm, mul_smul,
            eq_intCast LaurentPolynomial.C, Int.cast_smul_eq_zsmul, ← zsmul_sub]
          refine zsmul_mem ?_ a
          rw [show foxRow φ π (u ^ n) + (T n : ℤ[T;T⁻¹]) • foxRow φ π w +
              (T n : ℤ[T;T⁻¹]) • foxRow φ π (u ^ (-n))
            - (T n : ℤ[T;T⁻¹]) • c = foxRow φ π (u ^ n) + (T n : ℤ[T;T⁻¹]) • (foxRow φ π w - c)
            + (T n : ℤ[T;T⁻¹]) • foxRow φ π (u ^ (-n)) by rw [smul_sub]; abel]
          exact add_mem (add_mem (hpow n).1 (Submodule.smul_mem _ _ hw'))
            (Submodule.smul_mem _ _ (hpow (-n)).1) }
  have hW : ∀ i, Pi.single i 1 ∈ W := fun i => by
    refine ⟨FreeGroup.of i * u ^ (-(φ (π (FreeGroup.of i))).toAdd), ?_, ?_⟩
    · rw [map_mul, map_mul, map_zpow, map_zpow, hu, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg,
        ofAdd_toAdd, mul_inv_cancel]
    · rw [foxRow_mul, foxRow_of, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (hpow _).1
  show c ∈ W
  rw [pi_eq_sum_univ' c]
  exact sum_mem fun i _ => W.smul_mem _ (hW i)

variable [Fintype α]

/-- The relations among the classes of the generators are the combinations of the rows. -/
theorem sum_smul_degreeClass_eq_zero_iff (ht : φ t = Multiplicative.ofAdd 1)
    (hφ : φ.ker ≤ commutator G) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range r)) (hu : π u = t) (c : α → ℤ[T;T⁻¹]) :
    ∑ j, c j • AlexanderModule.degreeClass ht hφ (π (FreeGroup.of j)) = 0 ↔
      c ∈ relationSpan φ π r u := by
  set d := fun j => AlexanderModule.degreeClass ht hφ (π (FreeGroup.of j)) with hd
  have hrow : ∀ w, ∑ j, foxRow φ π w j • d j = AlexanderModule.degreeClass ht hφ (π w) := fun w =>
    (eq_sum_foxMatrix_smul (wordWeight φ π)
      (fun w => AlexanderModule.degreeClass ht hφ (π w))
      (fun a b => by
        simp only [map_mul, AlexanderModule.degreeClass_mul, wordWeight_apply]) w).symm
  have hle : ∀ c ∈ relationSpan φ π r u, ∑ j, c j • d j = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      rcases hc with rfl | ⟨k, rfl⟩
      · rw [hrow, hu, AlexanderModule.degreeClass_self]
      · rw [foxMatrix_eq_foxRow, hrow,
          MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure ⟨k, rfl⟩)]
        exact (AlexanderModule.degreeClass_of_mem ht hφ 1).trans (AlexanderModule.mk_one t)
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha, hb,
        add_zero]
    | smul p a _ ha => simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ha,
        smul_zero]
  refine ⟨fun h => ?_, hle c⟩
  obtain ⟨w, hw, hwc⟩ := exists_word (r := r) (φ := φ) (π := π) (by rw [hu, ht]) c
  have hzero : AlexanderModule.degreeClass ht hφ (π w) = 0 := by
    have := hle _ hwc
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hrow] at this
    exact (sub_eq_zero.1 this).trans h
  have hmem : π w ∈ commutator G := hφ (MonoidHom.mem_ker.2 hw)
  rw [AlexanderModule.degreeClass_of_mem ht hφ ⟨π w, hmem⟩] at hzero
  -- the words of degree zero without derivative
  let P : Subgroup (commutator G) :=
    { carrier := {g | ∃ v, π v = g ∧ foxRow φ π v ∈ relationSpan φ π r u}
      one_mem' := ⟨1, by simp, by rw [foxRow_one]; exact zero_mem _⟩
      mul_mem' := by
        rintro g g' ⟨v, hv, hv'⟩ ⟨v₁, hv₁, hv₁'⟩
        refine ⟨v * v₁, by rw [map_mul, hv, hv₁]; rfl, ?_⟩
        rw [foxRow_mul]
        exact add_mem hv' (Submodule.smul_mem _ _ hv₁')
      inv_mem' := by
        rintro g ⟨v, hv, hv'⟩
        refine ⟨v⁻¹, by rw [map_inv, hv]; rfl, ?_⟩
        have h := foxRow_mul (φ := φ) (π := π) v⁻¹ v
        rw [inv_mul_cancel, foxRow_one] at h
        rw [eq_neg_of_add_eq_zero_left h.symm]
        exact neg_mem (Submodule.smul_mem _ _ hv') }
  have hP : commutator (commutator G) ≤ P := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    obtain ⟨x, hx⟩ := hπ a
    obtain ⟨y, hy⟩ := hπ b
    refine ⟨⁅x, y⁆, by rw [map_commutatorElement, hx, hy]; rfl, ?_⟩
    have hz : ∀ (g : commutator G) (v : FreeGroup α), π v = g → wordWeight φ π v = 1 :=
      fun g v hv => by
        rw [wordWeight_apply, hv, MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker φ g.2),
          toAdd_one, T_zero]
    have hinv : ∀ (g : commutator G) (v : FreeGroup α), π v = g →
        foxRow φ π v⁻¹ = -foxRow φ π v := by
      intro g v hv
      have h := foxRow_mul (φ := φ) (π := π) v v⁻¹
      rw [mul_inv_cancel, foxRow_one, hz g v hv, one_smul] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    simp only [commutatorElement_def, foxRow_mul, map_mul, hz a x hx, hz b y hy,
      hz a⁻¹ x⁻¹ (by rw [map_inv, hx]; rfl), hinv a x hx, hinv b y hy, one_smul, mul_one]
    rw [show foxRow φ π x + foxRow φ π y + -foxRow φ π x + -foxRow φ π y = 0 by abel]
    exact zero_mem _
  obtain ⟨v, hv, hv'⟩ := hP ((QuotientGroup.eq_one_iff _).1 (congrArg Additive.toMul hzero))
  have hvw : foxRow φ π w ∈ relationSpan φ π r u := by
    rw [← sub_add_cancel (foxRow φ π w) (foxRow φ π v)]
    exact add_mem (row_sub_mem_of_eq hker hv.symm) hv'
  rw [← sub_sub_cancel (foxRow φ π w) c]
  exact sub_mem hvw hwc

/-- The classes of the generators generate. -/
theorem span_degreeClass_eq_top (ht : φ t = Multiplicative.ofAdd 1)
    (hφ : φ.ker ≤ commutator G) (hπ : Function.Surjective π) :
    Submodule.span ℤ[T;T⁻¹]
      (Set.range fun j => AlexanderModule.degreeClass ht hφ (π (FreeGroup.of j))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨c, rfl⟩ := AlexanderModule.mk_surjective t x
  obtain ⟨w, hw⟩ := hπ c
  rw [← AlexanderModule.degreeClass_of_mem ht hφ c, ← hw,
    eq_sum_foxMatrix_smul (wordWeight φ π)
      (fun w => AlexanderModule.degreeClass ht hφ (π w))
      (fun a b => by simp only [map_mul, AlexanderModule.degreeClass_mul, wordWeight_apply]) w]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The Fitting ideal of the Alexander module, by the relations of a presentation. -/
theorem fittingIdeal_eq_span_det_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ α)
    (ht : φ t = Multiplicative.ofAdd 1) (hφ : φ.ker ≤ commutator G) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range r)) (hu : π u = t) :
    fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {d | ∃ B : Matrix ι ι ℤ[T;T⁻¹],
      (∀ k, B k ∘ e.symm ∈ relationRows φ π r u) ∧ B.det = d} := by
  set x := fun j => AlexanderModule.degreeClass ht hφ (π (FreeGroup.of (e j))) with hx
  have hrel : ∀ c : ι → ℤ[T;T⁻¹], ∑ j, c j • x j = 0 ↔
      c ∘ e.symm ∈ relationSpan φ π r u := fun c => by
    rw [← sum_smul_degreeClass_eq_zero_iff ht hφ hπ hker hu, ← e.sum_comp]
    simp [hx]
  have hfit : fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = relationDetIdeal x := by
    let f := (Fintype.equivFin ι).symm
    rw [← relationDetIdeal_comp f x]
    refine fittingIdeal_eq_relationDetIdeal _ ?_
    rw [show Set.range (x ∘ f) = Set.range fun j => AlexanderModule.degreeClass ht hφ
      (π (FreeGroup.of j)) from ((f.trans e).surjective.range_comp
        fun j => AlexanderModule.degreeClass ht hφ (π (FreeGroup.of j)))]
    exact span_degreeClass_eq_top ht hφ hπ
  rw [hfit]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨B, hB, rfl⟩
    rw [SetLike.mem_coe]
    refine det_mem_of_rows_mem_span {v : ι → ℤ[T;T⁻¹] | v ∘ e.symm ∈ relationRows φ π r u}
      _ (fun B' hB' => ?_) B fun k => ?_
    · exact Ideal.subset_span ⟨B', hB', rfl⟩
    have h := (hrel (B k)).1 (hB k)
    have himg := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] e) h
    rw [Submodule.map_span] at himg
    rw [show LinearMap.funLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] e (B k ∘ e.symm) = B k by
      ext1 a; simp [LinearMap.funLeft]] at himg
    refine Submodule.span_mono ?_ himg
    rintro _ ⟨v, hv, rfl⟩
    show LinearMap.funLeft ℤ[T;T⁻¹] ℤ[T;T⁻¹] e v ∘ e.symm ∈ relationRows φ π r u
    convert hv using 1
    ext1 a
    simp [LinearMap.funLeft]
  · rintro _ ⟨B, hB, rfl⟩
    exact det_mem_relationDetIdeal B fun k => (hrel (B k)).2 (Submodule.subset_span (hB k))

/-- A vector killed by every row of the relators and taken to `1` by the row of `u`. -/
lemma exists_dual_vector (hker : π.ker = Subgroup.normalClosure (Set.range r))
    (hu : φ (π u) = Multiplicative.ofAdd 1) : ∃ q : α → ℤ[T;T⁻¹],
      (∀ k, ∑ j, foxMatrix (wordWeight φ π) r k j * q j = 0) ∧
        ∑ j, foxRow φ π u j * q j = 1 := by
  choose q hq using fun j => T_sub_one_dvd (φ (π (FreeGroup.of j))).toAdd
  have hne : (T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    simpa [← T_zero, T_apply] using congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h
  have key : ∀ w, (T 1 - 1 : ℤ[T;T⁻¹]) * ∑ j, foxRow φ π w j * q j =
      wordWeight φ π w - 1 := fun w => by
    rw [← sum_foxRow_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wordWeight_apply (w := FreeGroup.of j), hq]
    ring
  refine ⟨q, fun k => mul_left_cancel₀ hne ?_, mul_left_cancel₀ hne ?_⟩
  · rw [foxMatrix_eq_foxRow, key, wordWeight_apply,
      (show π (r k) = 1 from MonoidHom.mem_ker.1
        (hker.symm ▸ Subgroup.subset_normalClosure ⟨k, rfl⟩))]
    simp
  · rw [key, wordWeight_apply, hu]
    simp

/-- The first elementary ideal of the Alexander matrix of a finite presentation is the Fitting
ideal of the Alexander module. -/
theorem elementaryIdeal_one_foxMatrix (ht : φ t = Multiplicative.ofAdd 1)
    (hφ : φ.ker ≤ commutator G) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range r)) :
    elementaryIdeal 1 (foxMatrix ((AddMonoidAlgebra.of ℤ ℤ).comp (φ.comp π)) r) =
      fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) := by
  obtain ⟨u, hu⟩ := hπ t
  have hut : φ (π u) = Multiplicative.ofAdd 1 := by rw [hu, ht]
  obtain ⟨q, hq, hqu⟩ := exists_dual_vector (r := r) hker hut
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 h
    simp at hqu
  rw [fittingIdeal_eq_span_det_rows (Fintype.equivFinOfCardEq hm).symm ht hφ hπ hker hu]
  set e := (Fintype.equivFinOfCardEq hm).symm
  rw [elementaryIdeal, hm, Nat.add_sub_cancel]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨f, g⟩, rfl⟩
    dsimp only
    by_cases hg : Function.Injective g
    swap
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hg
      rw [SetLike.mem_coe, Matrix.det_zero_of_column_eq hne fun i => by
        simp only [Matrix.submatrix_apply, hab]]
      exact Ideal.zero_mem _
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ∉ Set.range g := by
      by_contra! h
      have := Fintype.card_le_of_surjective g h
      simp [hm] at this
    have hcons : Function.Bijective (Fin.cons j₀ g : Fin (m + 1) → α) :=
      (Fintype.bijective_iff_injective_and_card _).2
        ⟨Fin.cons_injective_iff.2 ⟨hj₀, hg⟩, by simp [hm]⟩
    let σ : Fin (m + 1) ≃ α := Equiv.ofBijective _ hcons
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[T;T⁻¹] :=
      Matrix.of (Fin.cons (foxRow φ π u ∘ σ) fun i => foxMatrix (wordWeight φ π) r (f i) ∘ σ)
    have hB : ∀ k, ∃ v ∈ relationRows φ π r u, B k = v ∘ σ :=
      Fin.cases ⟨_, Set.mem_insert _ _, rfl⟩ fun i => ⟨_, Or.inr ⟨f i, rfl⟩, rfl⟩
    have hmem : B.det ∈ Ideal.span {d | ∃ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[T;T⁻¹],
        (∀ k, B k ∘ e.symm ∈ relationRows φ π r u) ∧ B.det = d} := by
      have hp : (B.submatrix id (e.trans σ.symm)).det =
          (Equiv.Perm.sign (e.trans σ.symm) : ℤ[T;T⁻¹]) * B.det :=
        Matrix.det_permute' _ _
      have hunit : IsUnit ((Equiv.Perm.sign (e.trans σ.symm) : ℤ) : ℤ[T;T⁻¹]) :=
        (Units.isUnit _).map (Int.castRingHom _)
      rw [← Ideal.unit_mul_mem_iff_mem _ hunit, ← hp]
      refine Ideal.subset_span ⟨_, fun k => ?_, rfl⟩
      obtain ⟨v, hv, hk⟩ := hB k
      convert hv using 1
      ext a
      simp [Matrix.submatrix, hk]
    have hmul : B.mulVec (q ∘ σ) = Pi.single 0 1 := by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simpa [Matrix.mulVec, dotProduct, B, σ.sum_comp (fun j => foxRow φ π u j * q j)] using hqu
      · simpa [Matrix.mulVec, dotProduct, B,
          σ.sum_comp (fun j => foxMatrix (wordWeight φ π) r (f i) j * q j)] using hq (f i)
    have hadj := congrFun (congrArg (B.adjugate.mulVec) hmul) 0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_single_one, Matrix.col_apply,
      Matrix.adjugate_fin_succ_eq_det_submatrix] at hadj
    have hminor : ((foxMatrix (wordWeight φ π) r).submatrix f g).det =
        B.det * q (σ 0) := by
      simpa [B, Fin.succAbove_zero, Matrix.submatrix, σ] using hadj.symm
    rw [SetLike.mem_coe]
    convert Ideal.mul_mem_right (q (σ 0)) _ hmem using 1
    exact hminor
  · rintro _ ⟨B, hB, rfl⟩
    by_cases hall : ∀ k, B k ∘ e.symm ∈ Set.range (foxMatrix (wordWeight φ π) r)
    · rw [SetLike.mem_coe, show B.det = 0 from Matrix.exists_mulVec_eq_zero_iff.1
        ⟨q ∘ e, fun h => ?_, funext fun k => ?_⟩]
      · exact Ideal.zero_mem _
      · refine one_ne_zero (α := ℤ[T;T⁻¹]) (hqu.symm.trans (Finset.sum_eq_zero fun j _ => ?_))
        have := congrFun h (e.symm j)
        simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
        rw [this, mul_zero]
      · obtain ⟨i, hi⟩ := hall k
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← hq i, ← e.sum_comp (fun j => foxMatrix (wordWeight φ π) r i j * q j)]
        simp [hi]
    obtain ⟨k₀, hk₀⟩ := not_forall.1 hall
    have hu₀ : B k₀ ∘ e.symm = foxRow φ π u := (hB k₀).resolve_right hk₀
    by_cases hrest : ∀ i, B (k₀.succAbove i) ∘ e.symm ∈
        Set.range (foxMatrix (wordWeight φ π) r)
    · rw [SetLike.mem_coe, Matrix.det_succ_row B k₀]
      refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
      choose f hf using hrest
      refine Ideal.subset_span ⟨⟨f, e ∘ j.succAbove⟩, congrArg Matrix.det ?_⟩
      refine Matrix.ext fun a b => ?_
      exact (congrFun (hf a) (e (j.succAbove b))).trans (by simp)
    · obtain ⟨i, hi⟩ := not_forall.1 hrest
      rw [SetLike.mem_coe, Matrix.det_zero_of_row_eq (k₀.succAbove_ne i)]
      · exact Ideal.zero_mem _
      · exact e.symm.surjective.injective_comp_right
          (((hB _).resolve_right hi).trans hu₀.symm)

end Canon
