/-
The index as a sum over classes of edge weights.
-/
import Canon.ThreeDIndex.Index
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# The sum over classes of edge weights

The cusp lattice is the group of redundant weights.  With torus cusps the summand depends only on
the class of the weights, and without an obstruction to an index structure the classes are
summable at every row, so the index exists and is unique.
-/

noncomputable section

open Finset HahnSeries

namespace TuraevViro.GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A product of powers of `-q^(1/2)`. -/
theorem prod_negVarPow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, negVarPow (f i) = negVarPow (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negVarPow]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, negVarPow_add]

/-- Adding redundant weights does not change a summand. -/
theorem IsTorusCusped.indexSummand_add_of_mem_cuspLattice (hT : T.IsTorusCusped)
    (ω : T.Tet → Fin 3 → ℤ) :
    ∀ k, ∀ s ∈ T.cuspLattice, T.indexSummand ω (k + s) = T.indexSummand ω k := by
  intro k s hs
  rw [cuspLattice_eq_redundantWeights] at hs
  have hp (t : T.Tet) (j : Fin 3) : ∑ e, s e * (T.edgeCount e t j : ℤ) = T.pairWeight s t j :=
    GluedTetrahedra.sum_mul_edgeCount T s t j
  have hw (t : T.Tet) (j : Fin 3) :
      T.weightedRow (k + s) ω t j = T.weightedRow k ω t j + T.pairWeight s t 0 := by
    simp only [weightedRow, Pi.add_apply, add_mul, sum_add_distrib, hp, hs t j, hs t 0]
    ring
  have h2 := hT.hasFlatLinks.two_mul_sum_eq s fun t j => by
    simp only [edgeSum, incidence, hp, hs t j, hs t 0]
  simp only [edgeSum, incidence, hp] at h2
  simp only [indexSummand, hw, symmetricIndex_add, prod_mul_distrib, prod_negVarPow]
  rw [← mul_assoc, ← negVarPow_add]
  congr 2
  simp only [Pi.add_apply, sum_add_distrib, sum_neg_distrib, ← h2]
  ring

/-- 1-efficiency is used through the absence of an obstruction: then the sum over classes of
weights exists at every row. -/
theorem IsTorusCusped.exists_isIndexSum (hT : T.IsTorusCusped)
    (hobs : ¬HasObstruction T.incidence) (ω : T.Tet → Fin 3 → ℤ) :
    ∃ I, T.IsIndexSum ω I := by
  classical
  let F : (T.Edge → ℤ) ⧸ T.cuspLattice → LaurentSeries ℤ := Quotient.lift (T.indexSummand ω)
    fun k l hkl => by
      have h := QuotientAddGroup.leftRel_apply.1 hkl
      rw [← hT.indexSummand_add_of_mem_cuspLattice ω k _ h, add_neg_cancel_left]
  have hF : ∀ k, F (QuotientAddGroup.mk k) = T.indexSummand ω k := fun _ => rfl
  have hfin (n : ℤ) : {x | ∃ d ≤ n, (F x).coeff d ≠ 0}.Finite := by
    have := (T.forall_finite_classes_iff hT.hasFlatLinks).2 hobs ω n
    rw [← cuspLattice_eq_redundantWeights T] at this
    refine this.subset fun x hx => ?_
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨k, hx, rfl⟩
  let s : SummableFamily ℤ ℤ ((T.Edge → ℤ) ⧸ T.cuspLattice) :=
    { toFun := F
      isPWO_iUnion_support' := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ d ∈ ⋃ x, (F x).support, m ≤ d := by
          refine ⟨min 0 (((hfin 0).toFinset.image fun x => (F x).order).fold min 0 id),
            fun d hd => ?_⟩
          obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hd
          by_cases h0 : 0 ≤ d
          · exact (min_le_left _ _).trans h0
          refine (min_le_right _ _).trans ((Finset.fold_min_le _).2
            (Or.inr ⟨(F x).order, ?_, HahnSeries.order_le_of_coeff_ne_zero hx⟩))
          exact mem_image_of_mem _ ((hfin 0).mem_toFinset.2 ⟨d, by omega, hx⟩)
        exact (BddBelow.isWF ⟨m, hm⟩).isPWO
      finite_co_support' := fun d => (hfin d).subset fun x hx => ⟨d, le_rfl, hx⟩ }
  refine ⟨s.hsum, fun r hr => ⟨s, fun x => ?_, rfl⟩⟩
  show F x = _
  rw [← hF, hr]

/-- The sum over classes is unique. -/
theorem IsIndexSum.unique {ω : T.Tet → Fin 3 → ℤ} {I I' : LaurentSeries ℤ}
    (h : T.IsIndexSum ω I) (h' : T.IsIndexSum ω I') : I = I' := by
  obtain ⟨s, hs, rfl⟩ := h _ fun x => Quotient.out_eq x
  obtain ⟨s', hs', rfl⟩ := h' _ fun x => Quotient.out_eq x
  exact congrArg SummableFamily.hsum (SummableFamily.ext fun x => (hs x).trans (hs' x).symm)

end TuraevViro.GluedTetrahedra

end
