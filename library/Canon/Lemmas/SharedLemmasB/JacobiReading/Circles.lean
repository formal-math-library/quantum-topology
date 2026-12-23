/-
Jacobi diagrams with trivial dashed circles, and diagrams with a leg in each component.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.Components
import Canon.Lemmas.SharedLemmasB.JacobiReading.Equivalence
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.JacobiDiagram.CircledCompletion

/-!
# The space of diagrams with trivial circles

The space `CircledJacobiSpace` of diagrams with trivial dashed circles has one copy of the space of
Jacobi diagrams for each number of circles.  The diagrams of `Jacobi.TangleSpace`, which have a leg
in each component, are its diagrams without circles that are boundary-connected.

## Main definitions

* `SharedLemmasB.JacobiReading.circledEquiv`: the space of diagrams with trivial circles is a sum of
  copies of the space `Jacobi.BasedSpace`.
* `SharedLemmasB.JacobiReading.tangleEquiv`: the space `Jacobi.TangleSpace` is the part of the
  boundary-connected diagrams without circles.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi CircledJacobiSpace

variable (X : TangleSkeleton) (Y : Type) (R : Type*) [CommRing R]

/-- The diagrams with `c` trivial circles go to the term number `c`. -/
def sortCircles : CircledJacobiSpace R X Y →ₗ[R] ℕ →₀ JacobiSpace R X Y :=
  Submodule.liftQ _ (Finsupp.linearCombination R fun p => .single p.2 (cls R p.1)) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨r, c, hr, rfl⟩
      have h : Finsupp.linearCombination R (fun p : JacobiDiagram X Y × ℕ =>
          Finsupp.single p.2 (cls R p.1)) ∘ₗ Finsupp.lmapDomain R R (·, c) =
          Finsupp.lsingle c ∘ₗ Submodule.mkQ _ :=
        Finsupp.lhom_ext' fun D => LinearMap.ext_ring <| by simp [cls]
      refine (LinearMap.congr_fun h r).trans ?_
      simp [mk_eq_zero hr]

variable {X Y}

theorem sortCircles_diagram (D : JacobiDiagram X Y) (c : ℕ) :
    sortCircles X Y R (diagram R D c) = .single c (cls R D) := by
  rw [diagram, sortCircles, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

variable (X Y)

theorem sortCircles_comp :
    sortCircles X Y R ∘ₗ Finsupp.lsum R (withCircles R X Y) = .id := by
  refine Finsupp.lhom_ext' fun c => Submodule.linearMap_qext _ <|
    Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
  simp [withCircles_mk, sortCircles_diagram, cls]

theorem comp_sortCircles :
    Finsupp.lsum R (withCircles R X Y) ∘ₗ sortCircles X Y R = .id := by
  refine Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  change Finsupp.lsum R (withCircles R X Y) (sortCircles X Y R (diagram R p.1 p.2)) = _
  rw [sortCircles_diagram, Finsupp.lsum_single, cls, withCircles_mk]
  rfl

/-- The space of diagrams with trivial circles is a sum of copies of the space of Jacobi diagrams
on the skeleton, one for each number of circles. -/
def circledEquiv : (ℕ →₀ BasedSpace R (Sum.isLeft : Fin X.circles ⊕ Fin X.arcs → Bool) Y) ≃ₗ[R]
    CircledJacobiSpace R X Y :=
  let e : (ℕ →₀ JacobiSpace R X Y) ≃ₗ[R] CircledJacobiSpace R X Y :=
    .ofLinearMap (Finsupp.lsum R (withCircles R X Y)) (sortCircles X Y R)
      (comp_sortCircles X Y R) (sortCircles_comp X Y R)
  (Finsupp.mapRange.linearEquiv (basedEquiv X Y R)).trans e

variable {X Y}

theorem circledEquiv_single {D : JacobiDiagram X Y} {E : ListedDiagram (Site X Y)} (h : Reads D E)
    (c : ℕ) : circledEquiv X Y R (.single c (BasedSpace.of R _ Y E)) = diagram R D c := by
  simp [circledEquiv, basedEquiv_of h, withCircles_mk]

variable (X Y) in
/-- The diagrams with a leg in each component go to the diagrams without trivial circles. -/
def ofTangle : TangleSpace R (kind X Y) →ₗ[R] CircledJacobiSpace R X Y :=
  (circledEquiv X Y R).toLinearMap ∘ₗ Finsupp.lsingle 0 ∘ₗ BasedSpace.ofTangle R Sum.isLeft Y

theorem ofTangle_of {D : JacobiDiagram X Y} {T : TangleDiagram (Site X Y)}
    (h : Reads D T.toSupport) : ofTangle X Y R (TangleSpace.of R _ T) = diagram R D 0 := by
  simp [ofTangle, BasedSpace.ofTangle_of, circledEquiv_single R h]

theorem range_ofTangle : LinearMap.range (ofTangle X Y R) =
    .span R {x | ∃ D, D.IsBoundaryConnected ∧ x = diagram R D 0} := by
  rw [LinearMap.range_eq_map, ← TangleSpace.span_range_of, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨T, rfl⟩
    obtain ⟨D, h⟩ := exists_reads T.toSupport
    exact ⟨D, (isBoundaryConnected_iff h).2 T.linked_leg, ofTangle_of R h⟩
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨E, h⟩ := exists_reads' D
    exact ⟨Checks.BoundaryConnectedPart.toTangle E ((isBoundaryConnected_iff h).1 hD), ofTangle_of R h⟩

variable (X Y) in
/-- The space of the diagrams with a leg in each component is the part of the boundary-connected
diagrams without trivial circles. -/
def tangleEquiv : TangleSpace R (kind X Y) ≃ₗ[R]
    Submodule.span R {x | ∃ D : JacobiDiagram X Y, D.IsBoundaryConnected ∧ x = diagram R D 0} :=
  (LinearEquiv.ofInjective (ofTangle X Y R) <| (circledEquiv X Y R).injective.comp <|
    (Finsupp.single_injective 0).comp (ofTangle_injective R Sum.isLeft)).trans
      (.ofEq _ _ (range_ofTangle R))

/-- The class of a diagram with a leg in each component corresponds to the class of its readings
without trivial circles. -/
theorem tangleEquiv_of {D : JacobiDiagram X Y} {T : TangleDiagram (Site X Y)}
    (h : Reads D T.toSupport) :
    (tangleEquiv X Y R (TangleSpace.of R _ T)).1 = diagram R D 0 :=
  ofTangle_of R h

end SharedLemmasB.JacobiReading
