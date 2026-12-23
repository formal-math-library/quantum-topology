/-
Flags with a cut, counted by the types at the cut.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Degree
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.CutModels

/-!
# Flags with a cut by the types at the cut

The flags with a cut over an invariant subspace depend only on its two types: their Euler
characteristic is that of the flags of any nilpotent operator of these types.  So the flags with a
cut are counted by the subspaces of given types, if they are invariant flags, or strict flags of
a nilpotent operator.

## Main definitions

* `SkeinStructure.PlaneCurve.fibreValue`: the Euler characteristic of the flags over given types.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_cutFlags_eq_sum_types`.
* `SkeinStructure.PlaneCurve.exists_cutFlags_eq_typeCuts`.
-/

open Set Module Matrix
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n p : ℕ} {x y : MvPolynomial ℕ ℤ} {N N' : End ℂ (Fin n → ℂ)}

/-- Models of the same types are conjugate by frames. -/
theorem IsTypeModel.exists_isCutFrame (hN : IsTypeModel p N x y) (hN' : IsTypeModel p N' x y) :
    ∃ g, IsCutFrame N' (coordPiece n p) N (coordPiece n p) g := by
  obtain ⟨hnil, -, h, hx, hy⟩ := hN
  obtain ⟨hnil', -, h', hx', hy'⟩ := hN'
  obtain ⟨eU, heU⟩ := exists_conj_of_blockProd_eq (Module.End.isNilpotent.restrict h hnil)
    (Module.End.isNilpotent.restrict h' hnil') (hx.trans hx'.symm)
  obtain ⟨eQ, heQ⟩ := exists_conj_of_blockProd_eq (Module.End.IsNilpotent.mapQ h hnil)
    (Module.End.IsNilpotent.mapQ h' hnil') (hy.trans hy'.symm)
  exact PlaneCurve.exists_isCutFrame h' h eU heU eQ heQ

open scoped Classical in
/-- The Euler characteristic of the flags with a cut over a model of the types `x` and `y`. -/
def fibreValue (strict : Bool) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1)) (n : ℕ)
    (x y : MvPolynomial ℕ ℤ) : ℤ :=
  if h : ∃ N : End ℂ (Fin n → ℂ), IsTypeModel (d r) N x y then
    subspaceChi (fibreFlags strict d r h.choose (coordPiece n (d r)))
  else 0

/-- Any model gives the value of the flags over the types. -/
theorem fibreValue_eq (strict : Bool) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (hN : IsTypeModel (d r) N x y) :
    fibreValue strict d r n x y = subspaceChi (fibreFlags strict d r N (coordPiece n (d r))) := by
  have h : ∃ N : End ℂ (Fin n → ℂ), IsTypeModel (d r) N x y := ⟨N, hN⟩
  rw [fibreValue, dif_pos h]
  obtain ⟨g, hg⟩ := hN.exists_isCutFrame h.choose_spec
  exact subspaceChi_fibreFlags_of_isCutFrame hg

/-- The product of complete functions over the blocks is not `0`. -/
theorem blockProd_complete_ne_zero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : End ℂ V) : blockProd (fun k => complete ℤ k) a ≠ 0 := by
  obtain ⟨m, L, c, b, hL, -, hb⟩ := exists_jordanBasis a
  rw [blockProd_jordanBasis _ hL b hb]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  simp [complete, (hL i).ne']

/-- The types at a subspace give its dimension. -/
theorem IsTypeModel.finrank_eq (hN : IsTypeModel p N x y) {a : End ℂ (Fin n → ℂ)}
    {η : Dual ℂ (Fin n → ℂ)} {U : Submodule ℂ (Fin n → ℂ)} (hU : U ∈ typeCutSet a η x y) :
    finrank ℂ U = p := by
  obtain ⟨-, h, hx, -⟩ := hU
  obtain ⟨-, hp, h', hx', -⟩ := hN
  have e := isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn (a.restrict h)
  have e' := isWeightedHomogeneous_blockProd isWeightedHomogeneous_completeFn (N.restrict h')
  rw [hx] at e
  rw [hx'] at e'
  exact (e.inj_right (hx' ▸ blockProd_complete_ne_zero _) e').trans hp

/-- **Flags with a cut by the types at the cut.** -/
theorem subspaceChi_cutFlags_eq_sum_types (strict : Bool) {m : ℕ} (d : Fin (m + 1) → ℕ)
    (r : Fin (m + 1)) {a : End ℂ (Fin n → ℂ)} (hs : strict = false ∨ IsNilpotent a)
    (η : Dual ℂ (Fin n → ℂ)) :
    subspaceChi (cutFlags strict d r a η) =
      ∑ q ∈ typeSet n ×ˢ typeSet n,
        fibreValue strict d r n q.1 q.2 * subspaceChi (typeCutSet a η q.1 q.2) := by
  classical
  set T := typeSet n ×ˢ typeSet n
  let X : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ → Set (Submodule ℂ (Fin n → ℂ)) := fun q =>
    {U | U ∈ typeCutSet a η q.1 q.2 ∧ finrank ℂ U = d r}
  have hX : ∀ q, IsConstructible (subspaceCoord '' X q) := fun q => by
    convert isConstructible_setOf_types a η fun k x' y' => (x' = q.1 ∧ y' = q.2) ∧ k = d r using 2
    ext U
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
  have hcover : cutFlags strict d r a η =
      ⋃ q ∈ T, {P ∈ cutFlags strict d r a η | flagMember r P ∈ X q} := by
    ext P
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun hP => ?_, fun ⟨_, _, hP, _⟩ => hP⟩
    obtain ⟨F, rfl, h1, h2, h3, h4, h5⟩ := id hP
    have hbound : cutBound strict F r ≤ F r := by
      simp only [cutBound]
      split_ifs
      exacts [iSup₂_le fun j hj => h1 hj.le, le_rfl]
    have hinv : F r ≤ (F r).comap a :=
      Submodule.map_le_iff_le_comap.1 ((h4 r).trans hbound)
    have hT := types_mem_typeSet hinv
    rw [Fintype.card_fin] at hT
    refine ⟨(_, _), Finset.mem_product.2 hT, hP, ?_⟩
    rw [flagMember_tupleSubspace]
    exact ⟨⟨h5, hinv, rfl, rfl⟩, h3 r⟩
  have hterm : ∀ q, subspaceChi {P ∈ cutFlags strict d r a η | flagMember r P ∈ X q} =
      fibreValue strict d r n q.1 q.2 * subspaceChi (typeCutSet a η q.1 q.2) := fun q => by
    by_cases hq : ∃ N : End ℂ (Fin n → ℂ), IsTypeModel (d r) N q.1 q.2
    · obtain ⟨N, hN⟩ := hq
      have hXq : typeCutSet a η q.1 q.2 = X q :=
        Set.ext fun U => ⟨fun h => ⟨h, hN.finrank_eq h⟩, fun h => h.1⟩
      set S := {M : End ℂ (Fin n → ℂ) |
        (∀ i j, LinearMap.toMatrix' M i j ∈ ({0, 1} ∪ eigenvalueSet a : Finset ℂ)) ∧
          subspaceChi (fibreFlags strict d r M (coordPiece n (d r))) =
            fibreValue strict d r n q.1 q.2}
      have hS : S.Finite := by
        refine Set.Finite.subset (Set.Finite.preimage LinearMap.toMatrix'.injective.injOn
          (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
            ({0, 1} ∪ eigenvalueSet a : Finset ℂ).finite_toSet)) fun M hM => ?_
        exact mem_pi.2 fun i _ => mem_pi.2 fun j _ => hM.1 i j
      rw [hXq]
      refine subspaceChi_cutFlags_member strict d r a η (coordPiece n (d r)) hS.toFinset
        (fun M hM => (hS.mem_toFinset.1 hM).2) (hX q) (fun U hU => hU.1.1) fun U hU => ?_
      obtain ⟨⟨-, h, hx, hy⟩, hd⟩ := hU
      obtain ⟨M, N', hM, hN', hg, hchi⟩ := exists_cutModel strict d r hs h
      rw [hd, hx, hy] at hN'
      rw [hd] at hg hchi
      exact ⟨M, hS.mem_toFinset.2 ⟨hM, hchi.trans (fibreValue_eq strict d r hN').symm⟩, hg⟩
    · have hempty : X q = ∅ := eq_empty_of_forall_notMem fun U hU => by
        obtain ⟨⟨-, h, hx, hy⟩, hd⟩ := hU
        obtain ⟨M, N', -, hN', -⟩ := exists_cutModel strict d r hs h
        rw [hd, hx, hy] at hN'
        exact hq ⟨N', hN'⟩
      rw [fibreValue, dif_neg hq, zero_mul, hempty]
      simp [subspaceChi, chi_empty]
  conv_lhs => rw [hcover, subspaceChi, image_iUnion₂]
  rw [chi_iUnion_finset T (fun q _ => isConstructible_cutFlags_member strict d r a η (hX q))]
  · exact Finset.sum_congr rfl fun q _ => hterm q
  · intro q _ q' _ hne
    refine (disjoint_image_iff subspaceCoord_injective).2 (disjoint_left.2 ?_)
    rintro P ⟨-, ⟨-, h, hx, hy⟩, -⟩ ⟨-, ⟨-, h', hx', hy'⟩, -⟩
    exact hne (Prod.ext (hx.symm.trans hx') (hy.symm.trans hy'))

/-- **Invariant flags with a cut count by the types at the cut.** -/
theorem exists_cutFlags_eq_typeCuts (n : ℕ) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1)) :
    ∃ c : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ →₀ ℤ,
      ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
        subspaceChi (cutFlags false d r a η) =
          c.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2) := by
  classical
  refine ⟨Finsupp.indicator (typeSet n ×ˢ typeSet n) fun q _ => fibreValue false d r n q.1 q.2,
    fun a η => ?_⟩
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ fun _ _ =>
      zero_mul _,
    subspaceChi_cutFlags_eq_sum_types false d r (.inl rfl) η]
  exact Finset.sum_congr rfl fun q hq => by rw [Finsupp.indicator_of_mem hq]

end SkeinStructure.PlaneCurve

end
