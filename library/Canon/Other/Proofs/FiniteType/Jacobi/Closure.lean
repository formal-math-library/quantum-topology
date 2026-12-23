import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Closure

/-!
# Closing an interval into a circle

Closing an interval into a circle is an isomorphism of spaces of Jacobi diagrams when all other
components of the skeleton are circles, modulo link relations when there are free legs; the
inverse cuts the circle anywhere.

## Main definitions

* `Canon.FiniteType.mixedClosingEquiv`: closing modulo link relations.
* `Canon.FiniteType.closingEquiv`: the isomorphism between closed diagrams on an interval and on a
  circle.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

noncomputable section

variable (R : Type*) [CommRing R] {C : Type*} {k : ℕ}

namespace JacobiSpace

/-- Closing the interval next to `k` circles into the last of `k + 1` circles. -/
def closeStrand : StarredSpace R ⟨k, 1⟩ C →ₗ[R] StarredSpace R (Skeleton.circles (k + 1)) C :=
  JacobiModule.lift (fun D => closeClass R D.1) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := closeClass R) R Subtype.val r).symm.trans
      (linearCombination_closeClass _ hr)

theorem closeStrand_mk' (D : JacobiDiagram ⟨k, 1⟩ C) (h : D.HasNoClosedComponent) :
    closeStrand R (JacobiModule.mk D h) = cls R (D.mapSkeleton (closingComponents k)) :=
  JacobiModule.lift_mk _ _ D h

theorem closeStrand_mk (D : JacobiDiagram Skeleton.interval C) (h : D.HasNoClosedComponent) :
    closeStrand R (JacobiModule.mk D h) = cls R (D.mapSkeleton intervalToCircle) :=
  (closeStrand_mk' R (k := 0) D h).trans (by rw [closingComponents_zero])

variable [DecidableEq C]

theorem closeStrand_mem_linkRelations {v : StarredSpace R ⟨k, 1⟩ C}
    (hv : v ∈ linkRelations R) : closeStrand R v ∈ linkRelations R := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | mem u hu =>
    obtain ⟨D, a, y, h, hD, rfl⟩ := hu
    let E := D.mapSkeleton (closingComponents k)
    have hE : E.HasNoClosedComponent :=
      hD.reboundary _ _ (mapSkeletonEnd_bijective D.numPoints (closingComponents k))
    refine Submodule.subset_span
      ⟨E, a, y, fun b => (E.hasNoClosedComponent_graft _ _ _).2 hE, hE, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [closeStrand_mk', ← cls_of]
    exact cls_eq_of_iso (Classical.choice (D.mapSkeleton_graft (closingComponents k) a b.1 b.2.1))

variable [Invertible (2 : R)]

/-- Cutting the last circle before its first vertex. -/
def cutCircle : StarredSpace R (Skeleton.circles (k + 1)) C →ₗ[R] MixedJacobiSpace R ⟨k, 1⟩ C :=
  JacobiModule.lift (fun D => openClass R D.1) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := openClass R) R Subtype.val r).symm.trans
      (linearCombination_openClass _ hr)

theorem cutCircle_mk' (D : JacobiDiagram (Skeleton.circles (k + 1)) C)
    (h : D.HasNoClosedComponent) :
    cutCircle R (JacobiModule.mk D h) =
      (linkRelations R).mkQ (cls R (D.mapSkeleton (closingComponents k).symm)) :=
  JacobiModule.lift_mk _ _ D h

theorem cutCircle_mk (D : JacobiDiagram Skeleton.circle C) (h : D.HasNoClosedComponent) :
    cutCircle R (k := 0) (JacobiModule.mk D h) =
      (linkRelations R).mkQ (cls R (D.mapSkeleton intervalToCircle.symm)) :=
  (cutCircle_mk' R (k := 0) D h).trans (by rw [closingComponents_zero])

theorem cutCircle_linkRelations :
    linkRelations R (X := Skeleton.circles (k + 1)) (C := C) ≤ LinearMap.ker (cutCircle R) := by
  rw [linkRelations, Submodule.span_le]
  rintro u ⟨D, a, y, h, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
  simp only [cutCircle_mk', ← map_sum]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  let E := D.mapSkeleton (closingComponents k).symm
  have hE : E.HasNoClosedComponent :=
    hD.reboundary _ _ (mapSkeletonEnd_bijective D.numPoints (closingComponents k).symm)
  refine ⟨E, a, y, fun b => (E.hasNoClosedComponent_graft _ _ _).2 hE, hE, ?_⟩
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← cls_of]
  exact cls_eq_of_iso
    (Classical.choice (D.mapSkeleton_graft (closingComponents k).symm a b.1 b.2.1))

end JacobiSpace

variable [DecidableEq C] [Invertible (2 : R)]

/-- Closing the interval into a circle, for diagrams with legs modulo link relations: an
isomorphism, whose inverse cuts the circle at any place. It serves `closingEquiv` and the action
by connected sum. -/
def mixedClosingEquiv :
    MixedJacobiSpace R ⟨k, 1⟩ C ≃ₗ[R] MixedJacobiSpace R (Skeleton.circles (k + 1)) C :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ (linkRelations R) (linkRelations R) (closeStrand R)
      fun _ hv => closeStrand_mem_linkRelations R hv)
    ((linkRelations R).liftQ (cutCircle R) (cutCircle_linkRelations R))
    (Submodule.linearMap_qext _ <| JacobiModule.linearMap_ext fun D h => by
      have h' : (D.mapSkeleton (closingComponents k).symm).HasNoClosedComponent :=
        h.reboundary _ _ (mapSkeletonEnd_bijective D.numPoints (closingComponents k).symm)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, cutCircle_mk',
        cls_of h', Submodule.mapQ_apply, LinearMap.id_apply, closeStrand_mk']
      rw [← cls_of h]
      exact congrArg _ (cls_eq_of_iso
        (Classical.choice (D.isoMapSkeletonSymm (closingComponents k).symm))))
    (Submodule.linearMap_qext _ <| JacobiModule.linearMap_ext fun D h => by
      have h' : (D.mapSkeleton (closingComponents k)).HasNoClosedComponent :=
        h.reboundary _ _ (mapSkeletonEnd_bijective D.numPoints (closingComponents k))
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, closeStrand_mk',
        cls_of h', Submodule.liftQ_apply, cutCircle_mk', LinearMap.id_apply]
      rw [← cls_of h]
      exact congrArg _ (cls_eq_of_iso
        (Classical.choice (D.isoMapSkeletonSymm (closingComponents k)))))

omit [Invertible (2 : R)] in
theorem linkRelations_eq_bot (X : Skeleton) :
    linkRelations R (X := X) (C := Empty) = ⊥ := by
  rw [linkRelations, Submodule.span_eq_bot]
  rintro v ⟨D, a, -⟩
  exact (D.colour a).elim

/-- Closing the interval is bijective for diagrams without legs: there are then no link relations,
so it is `mixedClosingEquiv`. -/
theorem closeStrand_bijective :
    Function.Bijective (JacobiSpace.closeStrand R (C := Empty) (k := k)) :=
  ((Submodule.quotEquivOfEqBot _ (linkRelations_eq_bot R ⟨k, 1⟩)).symm ≪≫ₗ
    mixedClosingEquiv R ≪≫ₗ
      Submodule.quotEquivOfEqBot _ (linkRelations_eq_bot R (Skeleton.circles (k + 1)))).bijective

/-- The isomorphism `C(↑ ∪ X) ≅ C(○ ∪ X)` that closes the interval into a circle, `X` being any
number of circles: the class of a diagram goes to the class of the same diagram with the vertices
in the same order along the new circle, where that order is only cyclic. The inverse therefore
cuts the circle at any place. Without other circles it is `C(↑) ≅ C(○)`.


-/
def closingEquiv :
    ClosedJacobiSpace R ⟨k, 1⟩ ≃ₗ[R] ClosedJacobiSpace R (Skeleton.circles (k + 1)) :=
  LinearEquiv.ofBijective (JacobiSpace.closeStrand R) (closeStrand_bijective R)

theorem closingEquiv_mk' (D : JacobiDiagram ⟨k, 1⟩ Empty) (h : D.HasNoClosedComponent) :
    closingEquiv R (JacobiModule.mk D h) = cls R (D.mapSkeleton (closingComponents k)) :=
  closeStrand_mk' R D h

theorem closingEquiv_mk (D : JacobiDiagram Skeleton.interval Empty)
    (h : D.HasNoClosedComponent) :
    closingEquiv R (JacobiModule.mk D h) = cls R (D.mapSkeleton intervalToCircle) :=
  closeStrand_mk R D h

end

end Canon.FiniteType
