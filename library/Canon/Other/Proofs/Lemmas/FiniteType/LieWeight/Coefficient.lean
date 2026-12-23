import Canon.Other.Proofs.FiniteType.Jacobi.Closure
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.LieValue
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space

/-!
# Coefficients of a representation as functionals on closed diagrams

Any linear functional of a representation, read from the first point, respects the relations on
an interval. Closing the interval is an isomorphism, so it respects those on a circle.

## Main definitions

* `Canon.FiniteType.coefficientWeight`: the functional on closed diagrams on a circle.
-/

namespace Canon.FiniteType

open Module JacobiDiagram

variable {K L V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L}
  [AddCommGroup V] [Module K V] {G : SuperGrading K V}

omit [Invertible (2 : K)] in
/-- Values of diagrams on an interval, read on the circle got by closing, respect the relations. -/
theorem linearCombination_closedInterval_eq_zero (hB : g.IsMetric B) (ρ : g.Representation G)
    (φ : Module.End K V →ₗ[K] K)
    (r : {D : JacobiDiagram Skeleton.interval Empty // D.HasNoClosedComponent} →₀ K)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations K) :
    Finsupp.linearCombination K
      (fun D : {D : JacobiDiagram Skeleton.interval Empty // D.HasNoClosedComponent} =>
        (D.1.mapSkeleton intervalToCircle).lieValue g B
          (D.1.mapSkeleton intervalToCircle).pointsEquiv (ρ.coefficientForm φ _)) r = 0 := by
  let e := intervalToCircle
  let F : JacobiDiagram Skeleton.circle Empty → K := fun D =>
    D.lieValue g B D.pointsEquiv (ρ.coefficientForm φ _)
  refine (Finsupp.linearCombination_mapDomain (R := K)
    (v' := fun D : JacobiDiagram Skeleton.interval Empty => F (D.mapSkeleton e))
    Subtype.val r).symm.trans ?_
  rcases hr with ((⟨D, D', ⟨i⟩, h⟩ | ⟨D, w, h⟩) | ⟨D, u, a, w, b, huw, he, h⟩) | ⟨T, x, p, hp, h⟩
  · obtain ⟨j, hj⟩ := i.mapSkeleton e (fun _ => 1) (Skeleton.isRenumbering_one _) fun x q => by
      rcases x with x | x
      · exact x.elim0
      · rw [i.isRenumbering.2 x]; rfl
    rw [h, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul]
    exact sub_eq_zero.2 (lieValue_coefficientForm_congr hB ρ φ j hj).symm
  · rw [h, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, D.mapSkeleton_flipVertex e w]
    exact (congrArg _ (lieValue_pointsEquiv_rewire (D.mapSkeleton e) _ _)).trans
      (lieValue_add_flipVertex hB (D.mapSkeleton e) w _ _)
  · rw [h, map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul,
      D.mapSkeleton_ihxCycle e, D.mapSkeleton_ihxCycle_sq e]
    exact (congrArg₂ _ (congrArg _ (lieValue_pointsEquiv_rewire (D.mapSkeleton e) _ _))
      (lieValue_pointsEquiv_rewire (D.mapSkeleton e) _ _)).trans
        (lieValue_add_ihxCycle hB (D.mapSkeleton e) huw
          ((D.mate_mapSkeleton e (vertexEnd u a)).trans (congrArg _ he)) _ _)
  · obtain rfl : x = .inr 0 := by
      rcases x with x | x
      · exact x.elim0
      · exact congrArg _ (Subsingleton.elim _ _)
    obtain ⟨j, hj⟩ := T.exists_iso_mapSkeleton_mergePoints e (.inr 0) p hp
    have hj' := lieValue_coefficientForm_congr hB ρ φ j hj
    have hp' := hp.trans_eq (T.mapSkeleton_numPoints e (.inr 0)).symm
    have hm : F ((T.mapSkeleton e).mergePoints (e (.inr 0)) p hp') = F (T.mapSkeleton e) -
        F ((T.mapSkeleton e).swapPoints (e (.inr 0)) p hp') :=
      ((T.mapSkeleton e).lieValue_mergePoints hB ρ φ p hp).trans
        (congrArg _ (lieValue_pointsEquiv_rewire (T.mapSkeleton e) _ _).symm)
    rw [h, map_add, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul,
      T.mapSkeleton_swapPoints e]
    linear_combination hm - hj'

/-- The functional of a coefficient of a representation on closed diagrams on a circle: the circle
is cut before its first point and the product is taken along the interval. -/
noncomputable def coefficientWeight (hB : g.IsMetric B) (ρ : g.Representation G)
    (φ : Module.End K V →ₗ[K] K) : ClosedJacobiSpace K Skeleton.circle →ₗ[K] K :=
  (JacobiModule.lift (fun D : {D : JacobiDiagram Skeleton.interval Empty //
      D.HasNoClosedComponent} => (D.1.mapSkeleton intervalToCircle).lieValue g B
        (D.1.mapSkeleton intervalToCircle).pointsEquiv (ρ.coefficientForm φ _))
    (linearCombination_closedInterval_eq_zero hB ρ φ)) ∘ₗ (closingEquiv K).symm.toLinearMap

/-- The functional takes on every diagram its value read from the first point. -/
theorem coefficientWeight_mk (hB : g.IsMetric B) (ρ : g.Representation G)
    (φ : Module.End K V →ₗ[K] K) (D : JacobiDiagram Skeleton.circle Empty)
    (h : D.HasNoClosedComponent) :
    coefficientWeight hB ρ φ (JacobiModule.mk D h) =
      D.lieValue g B D.pointsEquiv (ρ.coefficientForm φ _) := by
  let E := D.mapSkeleton intervalToCircle.symm
  have hE : E.HasNoClosedComponent :=
    h.reboundary _ _ (mapSkeletonEnd_bijective D.numPoints intervalToCircle.symm)
  obtain ⟨j, hj⟩ := D.exists_iso_mapSkeleton_symm intervalToCircle.symm
  have hD : JacobiModule.mk D h = closingEquiv K (JacobiModule.mk E hE) := by
    rw [closingEquiv_mk, ← JacobiSpace.cls_of h]
    exact (JacobiSpace.cls_eq_of_iso j).symm
  rw [hD, coefficientWeight, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, JacobiModule.lift_mk]
  exact (lieValue_coefficientForm_congr hB ρ φ j hj).symm

end Canon.FiniteType
