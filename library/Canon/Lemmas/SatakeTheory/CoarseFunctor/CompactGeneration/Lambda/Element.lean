/-
The endomorphism of a deep bundle that acts by the degrees of its reduced basis.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormBundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Splitting

/-!
# The element of a deep bundle

Let the degrees of the members of a reduced basis be integral multiples of a large number `s`, up to
an error that is small compared with `s`.  The multiples are weights of the basis, and every regular
form and every map of bundles respects the orders for these weights.  So there is a regular
endomorphism that kills given regular forms and multiplies the members of the basis by their
weights, up to an endomorphism of order one.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.IsScale`

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.IsScale.lift_mem_orderGE`
* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.IsScale.exists_mem_stabiliser`
-/

open AlgebraicSet Module CurveField SatakeTheory.CoarseFunctor.Point

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {ι : Type*}

/-- An endomorphism is regular at almost all places. -/
theorem finite_setOf_notMem_homLattice [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V]
    (hL : IsLatticeFamily L) (T : V →ₗ[K] V) : {x | T ∉ homLattice L L x}.Finite := by
  let b := finBasis K V
  refine ((hL.finite_setOf_ne b).union (Set.finite_iUnion fun i =>
    finite_setOf_notMem_basisLattice b (T (b i)))).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
  refine hx fun v hv => ?_
  rw [hn.1] at hv ⊢
  rw [← b.sum_repr v, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul]
  exact smul_mem_basisLattice b (hv i) (hn.2 i)

namespace ReducedBasis

variable (R : ReducedBasis L ι)

omit [IsScalarTower k K V] in
/-- **The degree of a product of coordinates.** -/
theorem degreeGE_coordForm {κ : Type*} [Fintype κ] (I : κ → ι) :
    DegreeGE (formLattice L κ) (-∑ j, (R.deg (I j) + degree R.defect)) (coordForm R.basis I) := by
  refine ⟨0 - ∑ j, (R.divisor (I j) + R.defect), ?_, fun x f hf v hv => ?_⟩
  · rw [degree_sub, degree_sum, Finset.sum_congr rfl fun j _ => degree_add _ _]
    exact (zero_sub _).ge
  · have h := mul_mem_ordGE hf (prod_mem_ordGE fun j => R.coord_mem (I j) x _ (hv j))
    rw [Finset.sum_neg_distrib, ← Finset.sum_apply', ← neg_add, ← Finsupp.add_apply,
      sub_add_cancel, Finsupp.zero_apply, neg_zero, ordGE_zero] at h
    exact h

/-- The degrees of the members are the multiples `p i` of `s`, up to an error of at most `s / Q`. -/
structure IsScale (p : ι → ℤ) (s : ℚ) (Q : ℕ) : Prop where
  pos : 0 < s
  abs_sub_le (i) : |(R.deg i - p i * s : ℚ)| ≤ s / Q
  defect_le : (degree R.defect : ℚ) ≤ s / Q

namespace IsScale

variable {R} {p : ι → ℤ} {s : ℚ} {Q : ℕ} (h : R.IsScale p s Q) {w : ℤ}
include h

omit [IsScalarTower k K V] in
/-- The degree of a map between members. -/
theorem le_deg_sub (i j : ι) :
    (p i - p j - 3 / Q : ℚ) * s ≤ R.deg i - R.deg j - degree R.defect := by
  have h1 := (abs_le.1 (h.abs_sub_le i)).1
  have h2 := (abs_le.1 (h.abs_sub_le j)).2
  have h3 := h.defect_le
  have h4 : (p i - p j - 3 / Q : ℚ) * s = p i * s - p j * s - 3 * (s / Q) := by ring
  linarith

omit [IsScalarTower k K V] in
/-- The degree of a map that raises the weights. -/
theorem lt_deg_sub (hs : 2 * (genus k K : ℚ) - 2 < (1 - 3 / Q) * s) (i j : ι) (hij : p j < p i) :
    2 * (genus k K : ℤ) - 2 < R.deg i - R.deg j - degree R.defect := by
  have h1 : (p j : ℚ) + 1 ≤ p i := by exact_mod_cast hij
  have h2 : (2 * genus k K - 2 : ℚ) < R.deg i - R.deg j - degree R.defect := hs.trans_le <|
    (mul_le_mul_of_nonneg_right (by linarith) h.pos.le).trans (h.le_deg_sub i j)
  exact_mod_cast h2

variable [IsAlgClosed k] [IsCurveField k K]

/-- An endomorphism of large degree has large order. -/
theorem mem_orderGE {T : V →ₗ[K] V} {m : ℤ} (hT : DegreeGE (homLattice L L) m T)
    (hm : (w - 1 + 3 / Q) * s < m) : T ∈ orderGE R.basis p w :=
  mem_orderGE_iff.2 fun i j hij => by
    have h1 : (m : ℚ) ≤ R.deg i - R.deg j + degree R.defect := by
      exact_mod_cast R.le_of_repr_apply_ne_zero hT hij
    have h2 := (abs_le.1 (h.abs_sub_le i)).2
    have h3 := (abs_le.1 (h.abs_sub_le j)).1
    have h4 := h.defect_le
    have h5 : (w - 1 + 3 / Q) * s = (w - 1) * s + 3 * (s / Q) := by ring
    have h6 : (w - 1 : ℚ) * s < (p i - p j) * s := by
      rw [sub_mul (p i : ℚ)]
      linarith
    have h7 : (w - 1 : ℚ) < p i - p j := lt_of_mul_lt_mul_right h6 h.pos.le
    have h8 : w - 1 < p i - p j := by exact_mod_cast h7
    omega

/-- A regular endomorphism has order at least zero. -/
theorem mem_orderGE_zero (hQ : 3 < Q) {T : V →ₗ[K] V} (hT : ∀ x, T ∈ homLattice L L x) :
    T ∈ orderGE R.basis p 0 :=
  mem_orderGE_iff.2 fun i j hij => by
    have h0 : DegreeGE L (R.deg j) (R.basis j) := ⟨R.divisor j, le_rfl, R.smul_mem j⟩
    have h1 : (R.deg j : ℚ) ≤ R.deg i + degree R.defect := by
      exact_mod_cast R.le_of_repr_ne_zero (h0.map hT) hij
    have h2 := (abs_le.1 (h.abs_sub_le i)).2
    have h3 := (abs_le.1 (h.abs_sub_le j)).1
    have h4 := h.defect_le
    have h5 : (3 / Q : ℚ) * s < 1 * s := mul_lt_mul_of_pos_right
      ((div_lt_one (by exact_mod_cast (by omega : 0 < Q))).2 (by exact_mod_cast hQ)) h.pos
    have h6 : (3 / Q : ℚ) * s = 3 * (s / Q) := by ring
    have h7 : (-1 : ℚ) * s < (p i - p j) * s := by
      rw [sub_mul (p i : ℚ)]
      linarith
    have h8 : (-1 : ℚ) < p i - p j := lt_of_mul_lt_mul_right h7 h.pos.le
    have h9 : -1 < p i - p j := by exact_mod_cast h8
    omega

variable [Fintype ι]

omit [IsScalarTower k K V] in
/-- **A regular form has order at least zero.** -/
theorem mem_formOrderGE_zero {κ : Type*} [Fintype κ] (hQ : Fintype.card κ < Q)
    {β : MultilinearMap K (fun _ : κ => V) K} (hβ : ∀ x, β ∈ formLattice L κ x) :
    β ∈ formOrderGE R.basis p κ 0 := by
  classical
  refine mem_formOrderGE fun I hI => ?_
  have h1 : (∑ j, R.deg (I j) : ℚ) ≤ 0 := by
    exact_mod_cast (DegreeGE.map_multilinear hβ (m := fun j => R.deg (I j)) fun j =>
      ⟨R.divisor (I j), le_rfl, R.smul_mem (I j)⟩).nonpos hI
  have h2 : ∑ j, (p (I j) * s : ℚ) ≤ ∑ j, (R.deg (I j) + s / Q) := Finset.sum_le_sum fun j _ => by
    have := (abs_le.1 (h.abs_sub_le (I j))).1
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at h2
  have h3 : ((Finset.univ : Finset κ).card / Q : ℚ) * s < 1 * s := mul_lt_mul_of_pos_right
    ((div_lt_one (by exact_mod_cast (by omega : 0 < Q))).2 (by exact_mod_cast hQ)) h.pos
  have h4 : (∑ j, p (I j) : ℚ) < 1 := lt_of_mul_lt_mul_right (by
    rw [div_mul_eq_mul_div, ← mul_div_assoc'] at h3
    linarith) h.pos.le
  have h5 : ∑ j, p (I j) < 1 := by exact_mod_cast h4
  omega

variable {α : Type*} [Fintype α] {a : α → ℕ} (S : StabiliserForms L a)

/-- **The map from forms to endomorphisms keeps orders.** -/
theorem lift_mem_orderGE (hQ : ∀ l, 2 * a l + 3 < Q)
    {γ : ∀ l, MultilinearMap K (fun _ : Fin (a l) => V) K}
    (hγ : ∀ l, γ l ∈ formOrderGE R.basis p (Fin (a l)) w) : S.lift γ ∈ orderGE R.basis p w := by
  classical
  rw [← Finset.univ_sum_single γ, map_sum]
  refine sum_mem fun l _ => ?_
  change (S.lift ∘ₗ LinearMap.single K _ l) (γ l) ∈ _
  rw [← sum_smul_coordForm (b := R.basis) (γ l), map_sum]
  refine sum_mem fun I _ => ?_
  rw [map_smul]
  by_cases hI : γ l (fun j => R.basis (I j)) = 0
  · rw [hI, zero_smul]
    exact zero_mem _
  refine Submodule.smul_mem _ _ (h.mem_orderGE ((R.degreeGE_coordForm I).map
    (L' := homLattice L L) fun x δ hδ => S.lift_mem x _ fun m => ?_) ?_)
  · by_cases hm : m = l
    · subst hm
      simpa using hδ
    · rw [LinearMap.single_apply, Pi.single_eq_of_ne hm]
      exact zero_mem _
  · have h1 : (w : ℚ) ≤ -∑ j, (p (I j) : ℚ) := by exact_mod_cast sum_le_of_mem_formOrderGE (hγ l) hI
    have h2 : ∑ j, (R.deg (I j) + degree R.defect : ℚ) ≤
        (∑ j, (p (I j) : ℚ)) * s + a l * (2 * (s / Q)) := by
      refine (Finset.sum_le_sum (g := fun j => p (I j) * s + 2 * (s / Q)) fun j _ => ?_).trans_eq ?_
      · have h3 := (abs_le.1 (h.abs_sub_le (I j))).2
        have h4 := h.defect_le
        linarith
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    have h5 : ((2 * a l + 3) / Q : ℚ) * s < 1 * s := mul_lt_mul_of_pos_right
      ((div_lt_one (by exact_mod_cast (hQ l).pos)).2 (by exact_mod_cast hQ l)) h.pos
    have h6 := mul_le_mul_of_nonneg_right h1 h.pos.le
    have h7 : (w - 1 + 3 / Q) * s =
      w * s - 1 * s + ((2 * a l + 3) / Q : ℚ) * s - a l * (2 * (s / Q)) := by ring
    push_cast
    linarith

variable [CharZero k] (hL : IsLatticeFamily L) (hs : 2 * (genus k K : ℚ) - 2 < (1 - 3 / Q) * s)
include hL hs

/-- **The element of a deep bundle**: a regular endomorphism that kills the forms and multiplies the
members of the basis by their weights, up to an endomorphism of order one. -/
theorem exists_mem_stabiliser (hQ : ∀ l, 2 * a l + 3 < Q) :
    ∃ T ∈ S.stabiliser, (∀ x, T ∈ homLattice L L x) ∧
      T - weightMap R.basis p ∈ orderGE R.basis p 1 := by
  obtain ⟨D, hD, hDp⟩ := R.exists_diagonal hL (h.lt_deg_sub hs)
  have h1 : D - weightMap R.basis p ∈ orderGE R.basis p 1 := mem_orderGE_iff.2 fun i j hij => by
    rw [LinearMap.sub_apply, weightMap, Basis.constr_basis, Int.cast_smul_eq_zsmul] at hij
    exact Int.le_sub_right_of_add_le (by
      rw [add_comm]
      exact (R.basis.mem_span_image.1 (hDp j)) (Finsupp.mem_support_iff.2 hij))
  refine ⟨S.correct D, S.correct_mem_stabiliser D, fun x => S.correct_mem_homLattice (hD x), ?_⟩
  rw [S.correct_apply, sub_right_comm]
  exact sub_mem h1 <| h.lift_mem_orderGE S hQ fun l => derive_mem_formOrderGE
    (h.mem_formOrderGE_zero (by have := hQ l; rw [Fintype.card_fin]; omega) (S.form_mem l)) h1

omit [Fintype α] in
/-- **Endomorphisms of order one that kill the forms** are sums of one regular on a given set of
places and one regular outside. -/
theorem exists_forall_sub_mem {Y : V →ₗ[K] V} (hY : Y ∈ S.stabiliser)
    (hY1 : Y ∈ orderGE R.basis p 1) (U : Set (Place k K)) :
    ∃ Z ∈ S.stabiliser, (∀ x ∈ U, Z ∈ homLattice L L x) ∧ ∀ x ∉ U, Y - Z ∈ homLattice L L x := by
  classical
  have := R.basis.finiteDimensional_of_finite
  obtain ⟨Z, -, hZ⟩ := R.exists_forall_sub_mem_homLattice hL (r := fun i j => p j < p i)
    (h.lt_deg_sub hs) (A := fun x => if x ∈ U then 0 else Y)
    ((finite_setOf_notMem_homLattice hL Y).subset fun x hx hY => hx (by
      split_ifs
      exacts [zero_mem _, hY]))
    fun x i j hij => by
      split_ifs
      · rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
      · exact not_not.1 fun h' => hij (by have := mem_orderGE_iff.1 hY1 i j h'; omega)
  refine ⟨S.correct Z, S.correct_mem_stabiliser Z, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hZ x
    rw [if_pos hx, zero_sub, Submodule.neg_mem_iff] at h1
    exact S.correct_mem_homLattice h1
  · have h1 := hZ x
    rw [if_neg hx] at h1
    rw [← S.correct_eq_self hY, ← map_sub]
    exact S.correct_mem_homLattice h1

omit hL hs [CharZero k] in
/-- **The roots on regular endomorphisms** are not negative. -/
theorem exists_applyRoots_eq_zero (hQ : 3 < Q) {T : V →ₗ[K] V}
    (hT : T - weightMap R.basis p ∈ orderGE R.basis p 1) :
    ∃ l : List ℤ, (∀ z ∈ l, 0 ≤ z) ∧ ∀ X : V →ₗ[K] V, (∀ x, X ∈ homLattice L L x) →
      applyRoots (commutatorHom T) l X = 0 := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun ij : ι × ι => p ij.1 - p ij.2).bddAbove
  obtain ⟨l, hl, h1⟩ := exists_applyRoots_mem (F := fun w => (orderGE R.basis p w).toAddSubgroup)
    (T := commutatorHom T) (fun w X hX => lie_sub_mem_orderGE hT hX)
    (le_max_left 0 (M + 1))
  exact ⟨l, fun z hz => (hl z hz).1, fun X hX => eq_zero_of_mem_orderGE
    (fun i j => (Int.lt_add_one_iff.2 (hM ⟨(i, j), rfl⟩)).trans_le (le_max_right _ _))
    (h1 X (h.mem_orderGE_zero hQ hX))⟩

omit [Fintype α] in
/-- **The roots on principal parts** of endomorphisms that kill the forms are not positive. -/
theorem exists_applyRoots_sub_mem {T : V →ₗ[K] V}
    (hTS : T ∈ S.stabiliser) (hT : T - weightMap R.basis p ∈ orderGE R.basis p 1) :
    ∃ l : List ℤ, (∀ z ∈ l, z ≤ 0) ∧ ∀ Y ∈ S.stabiliser, ∀ U : Set (Place k K), ∃ Z ∈ S.stabiliser,
      (∀ x ∈ U, Z ∈ homLattice L L x) ∧
        ∀ x ∉ U, applyRoots (commutatorHom T) l Y - Z ∈ homLattice L L x := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun ij : ι × ι => p ij.1 - p ij.2).bddBelow
  obtain ⟨l, hl, h1⟩ := exists_applyRoots_mem
    (F := fun w => (S.stabiliser ⊓ orderGE R.basis p w).toAddSubgroup)
    (T := commutatorHom T) (fun w X hX =>
      ⟨sub_mem (S.lie_mem_stabiliser hTS hX.1) (zsmul_mem hX.1 w), lie_sub_mem_orderGE hT hX.2⟩)
    (min_le_left 1 M)
  refine ⟨l, fun z hz => Int.lt_add_one_iff.1 (hl z hz).2, fun Y hY U => ?_⟩
  have h2 := h1 Y ⟨hY, mem_orderGE_of_forall_le fun i j =>
    (min_le_right 1 M).trans (hM ⟨(i, j), rfl⟩)⟩
  exact h.exists_forall_sub_mem S hL hs h2.1 h2.2 U

end IsScale

end ReducedBasis

end SatakeTheory.CoarseFunctor.Lambda
