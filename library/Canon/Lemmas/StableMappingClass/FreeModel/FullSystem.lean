/-
Independent loop systems extend to full ones in the free model.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.Polygon
import Canon.Lemmas.StableMappingClass.ArcComplex.Surgery
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Full loop systems

The loops of the rose have the standard symplectic intersection matrix, so `2 g` loops with
independent classes have an invertible one. Fewer than `2 g` disjoint simple loops with
independent classes can be completed: some generator has its class outside their span, and
surgery along the loops at the nearest crossing makes it disjoint from them.

## Main results

* `det_gram_ne_zero`: independence gives an invertible intersection matrix.
* `IsLoopSystem.exists_extension`: extension to a full system.
-/

namespace StableMappingClass.FreeModel

open Surface Surface.Johnson Chord

noncomputable section

variable {g : ℕ}

attribute [local instance] ribbonLinearOrder

/-- The end of a rose loop as a letter. -/
theorem germ_of (d : (Fin g ⊕ Fin g) × Bool) :
    germ (FreeGroup.of : Fin g ⊕ Fin g → (FreeGroup (Fin g ⊕ Fin g))) d = FreeGroup.mk [d] := by
  rcases d with ⟨i, _ | _⟩
  · simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
  · simp [FreeGroup.of]

/-- The rose is a loop system. -/
theorem isLoopSystem_of : IsLoopSystem (FreeGroup.of : Fin g ⊕ Fin g → (FreeGroup (Fin g ⊕ Fin g)))
    where
  ne_one i := FreeGroup.of_ne_one i
  germ_injective d e h := by
    have := congrArg ribbonKey h
    rw [germ_of, germ_of, ribbonKey_mk_singleton, ribbonKey_mk_singleton] at this
    exact letterRank_injective (List.cons.inj this).1
  not_linked i j h := by
    have := not_linked_edges 1 h (i, true) (j, true)
    rwa [one_mul] at this

/-- The intersection matrix of the rose. -/
theorem intersection_of (i j : Fin g ⊕ Fin g) :
    intersection (FreeGroup.of i : FreeGroup (Fin g ⊕ Fin g)) (FreeGroup.of j) = -Matrix.J (Fin g) ℚ
        i j := by
  have hgram : gram (fun d => letterRank (g := g) d) i j = -Matrix.J (Fin g) ℤ i j := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [gram, letterRank, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.neg_apply,
        Matrix.zero_apply, Fin.ext_iff] <;>
      split_ifs <;> omega
  rw [intersection_eq_gram isLoopSystem_of,
    gram_congr (κ' := fun d => letterRank d) (fun d e => by
      rw [lt_iff_ribbonKey, germ_of, germ_of, ribbonKey_mk_singleton, ribbonKey_mk_singleton]
      simp [List.cons_lt_cons_iff]), hgram]
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]

/-- As many independent classes as the rank give an invertible intersection matrix. -/
theorem det_gram_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → (FreeGroup (Fin g ⊕ Fin g))}
    (e : ι ≃ Fin g ⊕ Fin g) (hx : IsLoopSystem x)
    (hli : LinearIndependent ℚ fun i => homClass (x i)) :
    (Matrix.of fun i j => (gram (germ x) i j : ℚ)).det ≠ 0 := by
  set Ω : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ :=
    Matrix.of fun a b => intersection (FreeGroup.of a : FreeGroup (Fin g ⊕ Fin g)) (FreeGroup.of b)
        with hΩ
  set X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ :=
    Matrix.of fun a b => homClass (x (e.symm a)) b with hX
  have hX0 : X.det ≠ 0 := by
    have hrow : LinearIndependent ℚ X.row := hli.comp e.symm e.symm.injective
    exact isUnit_iff_ne_zero.1
      ((Matrix.isUnit_iff_isUnit_det X).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrow))
  have hΩ0 : Ω.det ≠ 0 := by
    have : Ω = -Matrix.J (Fin g) ℚ := by ext a b; simp [hΩ, intersection_of]
    rw [this]
    intro h
    have hJ := congrArg Matrix.det (Matrix.J_squared (l := Fin g) (R := ℚ))
    rw [← neg_neg (Matrix.J (Fin g) ℚ), neg_mul_neg, Matrix.det_mul, h, zero_mul,
      Matrix.det_neg, Matrix.det_one, mul_one] at hJ
    exact absurd hJ.symm (pow_ne_zero _ (by norm_num))
  have key : (Matrix.of fun i j => (gram (germ x) i j : ℚ)).submatrix e.symm e.symm =
      X * Ω * X.transpose := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, ← intersection_eq_gram hx,
      intersection_eq_sum_homClass (x (e.symm a)) (x (e.symm b)), Matrix.mul_apply,
      Matrix.transpose_apply, hX, hΩ, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← Matrix.det_submatrix_equiv_self e.symm, key, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hX0 hΩ0) hX0

/-- A simple loop with class outside the span, disjoint from a system, joins the system. -/
theorem IsLoopSystem.snoc {k : ℕ} {x : Fin k → (FreeGroup (Fin g ⊕ Fin g))} (hx : IsLoopSystem x)
    {z : FreeGroup (Fin g ⊕ Fin g)}
    (hz : ∀ h, ¬Linked 1 z h (h * z)) (hxz : ∀ i h, ¬Linked 1 z h (h * x i))
    (hspan : homClass z ∉ Submodule.span ℚ (Set.range fun i => homClass (x i))) :
    IsLoopSystem (Fin.snoc x z) := by
  have hne : ∀ i, z ≠ x i ∧ z ≠ (x i)⁻¹ := fun i =>
    ⟨fun e => hspan (e ▸ Submodule.subset_span ⟨i, rfl⟩),
      fun e => hspan (by rw [e, homClass_inv]; exact neg_mem (Submodule.subset_span ⟨i, rfl⟩))⟩
  have hzz : z ≠ z⁻¹ := fun e => hspan <| by
    have := congrArg homClass e
    rw [homClass_inv, eq_neg_iff_add_eq_zero, ← two_smul ℚ] at this
    rw [(smul_eq_zero.1 this).resolve_left (by norm_num)]
    exact zero_mem _
  refine ⟨fun i => ?_, fun d d' h => ?_, fun i j h => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      rintro rfl
      exact hspan (by rw [homClass_one]; exact zero_mem _)
    | cast i => rw [Fin.snoc_castSucc]; exact hx.ne_one i
  · obtain ⟨i, b⟩ := d
    obtain ⟨j, c⟩ := d'
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        cases b <;> cases c <;>
          simp only [germ_true, germ_false, Fin.snoc_last] at h <;>
          first | rfl | exact absurd h hzz | exact absurd h.symm hzz
      | cast j =>
        obtain ⟨h₁, h₂⟩ := hne j
        cases b <;> cases c <;>
          simp only [germ_true, germ_false, Fin.snoc_last, Fin.snoc_castSucc,
            inv_eq_iff_eq_inv] at h <;>
          first | exact absurd h h₁ | exact absurd (h.trans (inv_inv _)) h₁ | exact absurd h h₂
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨h₁, h₂⟩ := hne i
        cases b <;> cases c <;>
          simp only [germ_true, germ_false, Fin.snoc_last, Fin.snoc_castSucc, inv_inj] at h <;>
          first
            | exact absurd h.symm h₁
            | exact absurd h.symm h₂
            | exact absurd h.symm (fun e => h₂ e)
            | exact absurd (inv_eq_iff_eq_inv.1 h.symm) h₁
            | exact absurd (inv_eq_iff_eq_inv.1 h).symm h₂
            | exact absurd (inv_eq_iff_eq_inv.2 h).symm h₂
      | cast j =>
        have := hx.germ_injective (a₁ := (i, b)) (a₂ := (j, c))
          (by cases b <;> cases c <;> simpa [Fin.snoc_castSucc] using h)
        simp only [Prod.mk.injEq] at this
        rw [this.1, this.2]
  · induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hz h
      | cast j => rw [Fin.snoc_castSucc]; exact hxz j h
    | cast i =>
      rw [Fin.snoc_castSucc]
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        intro hl
        refine hxz i h⁻¹ ?_
        rw [linked_comm, ← linked_mul_left h, mul_inv_cancel, mul_inv_cancel_left, mul_one]
        exact hl
      | cast j => rw [Fin.snoc_castSucc]; exact hx.not_linked i j h

/-- The lifts of a system separating the ends of a loop. -/
def crossPairs {k : ℕ} (x : Fin k → (FreeGroup (Fin g ⊕ Fin g))) (z : FreeGroup (Fin g ⊕ Fin g)) :
    Set (Fin k × (FreeGroup (Fin g ⊕ Fin g))) :=
  {jh | Linked 1 z jh.2 (jh.2 * x jh.1)}

/-- Only finitely many lifts separate the ends. -/
theorem finite_crossPairs {k : ℕ} (x : Fin k → (FreeGroup (Fin g ⊕ Fin g))) (z : FreeGroup
    (Fin g ⊕ Fin g)) : (crossPairs x z).Finite :=
  ((Set.finite_univ (α := Fin k)).prod
    (Set.finite_iUnion fun j => finite_linking z (x j))).subset
      fun jh hjh => ⟨trivial, Set.mem_iUnion.2 ⟨jh.1, linking_ne_zero hjh⟩⟩

/-- A chord that crosses the surgered loop crosses the old one. -/
private theorem linked_of_linked_surgery {o b p q r s : FreeGroup (Fin g ⊕ Fin g)} (h₁ : Linked o p
    r s)
    (h₂ : ¬Linked o b r s) (h₃ : Linked o b p q) : Linked p q r s := by
  grind (splits := 100) [Linked, Between]

/-- A crossing simple loop can be replaced by one with fewer crossings and class outside the
span. -/
theorem exists_fewer_crossings {k : ℕ} {x : Fin k → (FreeGroup (Fin g ⊕ Fin g))} (hx : IsLoopSystem
    x) {z : FreeGroup (Fin g ⊕ Fin g)}
    (hz : ∀ h, ¬Linked 1 z h (h * z))
    (hspan : homClass z ∉ Submodule.span ℚ (Set.range fun i => homClass (x i)))
    (hcross : (crossPairs x z).Nonempty) :
    ∃ z', (∀ h, ¬Linked 1 z' h (h * z')) ∧
      homClass z' ∉ Submodule.span ℚ (Set.range fun i => homClass (x i)) ∧
      (crossPairs x z').ncard < (crossPairs x z).ncard := by
  classical
  have hz1 : z ≠ 1 := fun e => hspan (by rw [e, homClass_one]; exact zero_mem _)
  set E : Set (Sym2 (FreeGroup (Fin g ⊕ Fin g))) := {c | ∃ w, s(w, w * z) = c} with hEdef
  have hE : IsSystem (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))) Set.univ E :=
    { mem := fun _ _ _ => trivial
      ne := fun p q hpq e => by
        subst e
        obtain ⟨w, hw⟩ := hpq
        rcases Sym2.eq_iff.1 hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          exact hz1 (mul_eq_left.1 (h₂.trans h₁.symm))
      not_crosses := by
        rintro c ⟨w, rfl⟩ d ⟨w', rfl⟩ hc
        refine hz (w⁻¹ * w') ?_
        rw [crosses_mk, ← linked_mul_left w⁻¹] at hc
        simpa [mul_assoc] using hc
      translate_mem := by
        rintro a _ c ⟨w, rfl⟩
        exact ⟨a * w, by simp [mul_assoc]⟩
      finite_orbits := ⟨{s(1, z)}, by
        rintro c ⟨w, rfl⟩
        exact ⟨w, trivial, _, Finset.mem_singleton_self _, by simp⟩⟩ }
  obtain ⟨⟨i, h₀⟩, hi : Linked 1 z h₀ (h₀ * x i)⟩ := hcross
  have hl₀ : Linked 1 (x i) h₀⁻¹ (h₀⁻¹ * z) := by
    rw [linked_comm, ← linked_mul_left h₀, mul_inv_cancel, mul_inv_cancel_left, mul_one]
    exact hi
  have hfin : {c ∈ E | Crosses c s(1, x i)}.Finite := by
    refine ((finite_linking (x i) z).image fun w => s(w, w * z)).subset ?_
    rintro c ⟨⟨w, rfl⟩, hc⟩
    exact ⟨w, linking_ne_zero (linked_comm.1 (crosses_mk.1 hc)), rfl⟩
  obtain ⟨p, q, hnear, -⟩ := exists_isNearest hE hfin ⟨h₀⁻¹, rfl⟩ hl₀
  have hsimple : ∀ w ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))), ¬Linked (1 : FreeGroup
      (Fin g ⊕ Fin g)) (x i) (w • 1) (w • x i) :=
    fun w _ => by simpa using hx.not_linked i i w
  -- both new loops are simple and cross less
  have good : ∀ p q, IsNearest E 1 (x i) p q → (∀ h, ¬Linked 1 p h (h * p)) ∧
      (crossPairs x p).ncard < (crossPairs x z).ncard := by
    intro p q hn
    refine ⟨fun h hl => hn.not_linked_translate isActing_freeGroup hE trivial trivial hsimple
      (g := h) trivial ?_, ?_⟩
    · simpa using linked_swap_left.2 (linked_swap_right.2 hl)
    obtain ⟨w, hw⟩ := hn.1
    have hmove : ∀ r s, Linked p q r s → Linked 1 z (w⁻¹ * r) (w⁻¹ * s) := by
      intro r s hl
      rw [← linked_mul_left w, mul_one, mul_inv_cancel_left, mul_inv_cancel_left]
      rcases Sym2.eq_iff.1 hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₂, h₁]; exact hl
      · rw [h₂, h₁]; exact linked_swap_left.1 hl
    have hsub : (fun jh : Fin k × (FreeGroup (Fin g ⊕ Fin g)) => (jh.1, w⁻¹ * jh.2)) '' crossPairs x
        p ⊂
        crossPairs x z := by
      refine ⟨?_, fun hsup => ?_⟩
      · rintro _ ⟨⟨j, r⟩, hr : Linked 1 p r (r * x j), rfl⟩
        have h1 := hn.2.1
        have h2 := hx.not_linked i j r
        have : Linked p q r (r * x j) := linked_of_linked_surgery hr h2 h1
        have := hmove _ _ this
        rwa [← mul_assoc] at this
      · have hmem : (i, w⁻¹) ∈ crossPairs x z := by
          have := hmove 1 (x i) (linked_comm.1 hn.2.1)
          rwa [mul_one] at this
        obtain ⟨⟨j, r⟩, hr : Linked 1 p r (r * x j), hjr⟩ := hsup hmem
        obtain ⟨rfl, hr1⟩ := Prod.mk.inj hjr
        rw [mul_eq_left] at hr1
        obtain rfl : r = 1 := hr1
        grind [Linked, Between]
    have := Set.ncard_lt_ncard hsub (finite_crossPairs x z)
    rwa [Set.ncard_image_of_injective _ fun a b h => by simpa [Prod.ext_iff] using h] at this
  by_cases hp : homClass p ∈ Submodule.span ℚ (Set.range fun i => homClass (x i))
  · refine ⟨q, (good q p hnear.symm).1, fun hq => hspan ?_, (good q p hnear.symm).2⟩
    obtain ⟨w, hw⟩ := hnear.1
    rcases Sym2.eq_iff.1 hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [homClass_mul] at hq
      simpa using sub_mem hq hp
    · rw [homClass_mul] at hp
      simpa using sub_mem hp hq
  · exact ⟨p, (good p q hnear).1, hp, (good p q hnear).2⟩

/-- Fewer loops than the rank miss the class of some generator. -/
theorem exists_homClass_notMem_span {k : ℕ} (x : Fin k → (FreeGroup (Fin g ⊕ Fin g))) (hk : k < 2 *
    g) :
    ∃ a, homClass (FreeGroup.of a : FreeGroup (Fin g ⊕ Fin g)) ∉ Submodule.span ℚ (Set.range fun i
        => homClass (x i)) := by
  by_contra hc
  push Not at hc
  have htop : (⊤ : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) ≤
      Submodule.span ℚ (Set.range fun i => homClass (x i)) := by
    rw [← (Pi.basisFun ℚ (Fin g ⊕ Fin g)).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simpa using hc a
  have := Submodule.finrank_mono htop
  have h2 := finrank_range_le_card (R := ℚ) (fun i => homClass (x i))
  rw [Set.finrank] at h2
  simp at this h2
  omega

/-- Independent classes are at most as many as the rank. -/
theorem card_le_of_linearIndependent {k : ℕ} {x : Fin k → (FreeGroup (Fin g ⊕ Fin g))}
    (hli : LinearIndependent ℚ fun i => homClass (x i)) : k ≤ 2 * g := by
  simpa [Module.finrank_pi, two_mul] using hli.fintype_card_le_finrank

/-- A disjoint simple loop outside the span exists below full rank. -/
theorem exists_disjoint_loop {k : ℕ} {x : Fin k → (FreeGroup (Fin g ⊕ Fin g))} (hx : IsLoopSystem x)
    (hk : k < 2 * g) :
    ∃ z, (∀ h, ¬Linked 1 z h (h * z)) ∧ (∀ i h, ¬Linked 1 z h (h * x i)) ∧
      homClass z ∉ Submodule.span ℚ (Set.range fun i => homClass (x i)) := by
  obtain ⟨a, ha⟩ := exists_homClass_notMem_span x hk
  suffices key : ∀ n, ∀ z, (∀ h, ¬Linked 1 z h (h * z)) →
      homClass z ∉ Submodule.span ℚ (Set.range fun i => homClass (x i)) →
      (crossPairs x z).ncard = n →
      ∃ z, (∀ h, ¬Linked 1 z h (h * z)) ∧ (∀ i h, ¬Linked 1 z h (h * x i)) ∧
        homClass z ∉ Submodule.span ℚ (Set.range fun i => homClass (x i)) from
    key _ _ (fun h => isLoopSystem_of.not_linked a a h) ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro z hz hspan hn
    rcases (crossPairs x z).eq_empty_or_nonempty with he | he
    · refine ⟨z, hz, fun i h hl => ?_, hspan⟩
      have : (i, h) ∈ crossPairs x z := hl
      rw [he] at this
      exact this
    · obtain ⟨z', h₁, h₂, h₃⟩ := exists_fewer_crossings hx hz hspan he
      exact ih _ (hn ▸ h₃) z' h₁ h₂ rfl

/-- A system with independent classes extends to a full one. -/
theorem IsLoopSystem.exists_extension {k : ℕ} {x : Fin k → (FreeGroup (Fin g ⊕ Fin g))}
    (hx : IsLoopSystem x)
    (hli : LinearIndependent ℚ fun i => homClass (x i)) :
    ∃ (hk : k ≤ 2 * g) (y : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g))), IsLoopSystem y ∧
      LinearIndependent ℚ (fun i => homClass (y i)) ∧ ∀ i, y (Fin.castLE hk i) = x i := by
  refine ⟨card_le_of_linearIndependent hli, ?_⟩
  suffices key : ∀ d k, (hk : k + d = 2 * g) → ∀ x : Fin k → (FreeGroup (Fin g ⊕ Fin g)),
      IsLoopSystem x →
      LinearIndependent ℚ (fun i => homClass (x i)) →
      ∃ y : Fin (2 * g) → (FreeGroup (Fin g ⊕ Fin g)), IsLoopSystem y ∧
        LinearIndependent ℚ (fun i => homClass (y i)) ∧
        ∀ i, y (Fin.castLE (by omega) i) = x i from
    key (2 * g - k) k (by have := card_le_of_linearIndependent hli; omega) x hx hli
  intro d
  induction d with
  | zero =>
    intro k hk x hx hli
    obtain rfl : k = 2 * g := hk
    exact ⟨x, hx, hli, fun i => rfl⟩
  | succ d ih =>
    intro k hk x hx hli
    obtain ⟨z, hz, hxz, hspan⟩ := exists_disjoint_loop hx (by omega)
    have hli' : LinearIndependent ℚ (fun i => homClass ((Fin.snoc x z : Fin (k + 1) →
        (FreeGroup (Fin g ⊕ Fin g))) i)) := by
      have : (fun i => homClass ((Fin.snoc x z : Fin (k + 1) → (FreeGroup (Fin g ⊕ Fin g))) i)) =
          Fin.snoc (fun i => homClass (x i)) (homClass z) := by
        funext i
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
      rw [this]
      exact linearIndependent_finSnoc.2 ⟨hli, hspan⟩
    obtain ⟨y, h₁, h₂, h₃⟩ := ih (k + 1) (by omega) _ (hx.snoc hz hxz hspan) hli'
    refine ⟨y, h₁, h₂, fun i => ?_⟩
    have := h₃ i.castSucc
    rw [Fin.snoc_castSucc] at this
    exact this

end

end StableMappingClass.FreeModel
