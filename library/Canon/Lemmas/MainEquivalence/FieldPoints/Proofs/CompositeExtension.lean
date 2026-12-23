import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.TorsionValues
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictionAdjoint

/-!
# Extension of scalars along composites

Along a map of points the values of sheaves change by extension of scalars.  Over an affine stack
the values at the identity point are an equivalence, so extension of scalars is functorial.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pointValueFunctor_iso`: values at points along a map.
* `SatakeTheory.MainEquivalence.nonempty_extendScalars_comp_iso`,
  `SatakeTheory.MainEquivalence.nonempty_extendScalars_id_iso`: functoriality.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] {A B C : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Maps of algebras lift to maps of points. -/
theorem exists_edge_algebraEdge {Y : Prestack k} {a : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (ha : (dgPoints.algebra Y).app _ a = algebraVertex A) (f : A.1 ⟶ B.1) :
    ∃ (b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge a b),
      (dgPoints.algebra Y).app _ b = algebraVertex B ∧
        (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge := by
  have hl : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨e, he₁, he⟩ := hl.exists_lift_edge a (algebraEdge f).edge
    ((algebraEdge f).src_eq.trans ha.symm)
  exact ⟨_, SSet.Edge.mk e he₁ rfl, (δ_naturality_apply (dgPoints.algebra Y) 0 e).trans
    ((congrArg ((DGAlgebra k).δ 0) he).trans (algebraEdge f).tgt_eq), he⟩

variable [CharZero k]

/-- The values of sheaves at a point, in the derived category. -/
abbrev pointValueFunctor {Y : Prestack k} {a : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (ha : (dgPoints.algebra Y).app _ a = algebraVertex A) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤
      StableHomotopy (isStableCategory_moduleCategory A) :=
  StableHomotopy.map _ _ (pointValue ha)

/-- Along a map of points the values of sheaves change by extension of scalars. -/
theorem nonempty_pointValueFunctor_iso {Y : Prestack k} {a b : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (ha : (dgPoints.algebra Y).app _ a = algebraVertex A)
    (hb : (dgPoints.algebra Y).app _ b = algebraVertex B) {f : A.1 ⟶ B.1} (e : SSet.Edge a b)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge) :
    Nonempty (pointValueFunctor ha ⋙ extendScalars f ≅ pointValueFunctor hb) := by
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory B) (areNaturallyEquivalent_pointValue f ha hb e he)
  rw [StableHomotopy.map_comp (hD := isStableCategory_moduleCategory A)] at j
  exact ⟨j.symm⟩

variable (A) in
/-- On affine stacks the values at the identity point are an equivalence. -/
theorem isEquivalence_pointValueFunctor :
    (pointValueFunctor (a := Spec.dgIdentityPoint (algebraVertex A)) (A := A) rfl).IsEquivalence :=
  StableHomotopy.isEquivalence_map (isEquivalence_pointValue
    (isCoCartesianFamily_moduleFamilyProj k).1 _
      (have := quasicategory_dgAlgebra k
       isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) _
        (have := animatedAlgebras.quasicategory k
         HomInitial.isStronglyInitial_identity _)))

/-- **Extension of scalars** along a composite. -/
theorem nonempty_extendScalars_comp_iso (f : A.1 ⟶ B.1) (g : B.1 ⟶ C.1) :
    Nonempty (extendScalars f ⋙ extendScalars g ≅ extendScalars (f ≫ g)) := by
  let Y := Spec ((toAnimated k).app _ (algebraVertex A))
  have hl : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  have ha : (dgPoints.algebra Y).app _ (Spec.dgIdentityPoint (algebraVertex A)) =
    algebraVertex A := rfl
  obtain ⟨b, e, hb, he⟩ := exists_edge_algebraEdge ha f
  obtain ⟨c, e', hc, he'⟩ := exists_edge_algebraEdge hb g
  obtain ⟨e'', he''⟩ := exists_edge_algebraEdge_comp hl e he e' he'
  obtain ⟨i⟩ := nonempty_pointValueFunctor_iso ha hb e he
  obtain ⟨i'⟩ := nonempty_pointValueFunctor_iso hb hc e' he'
  obtain ⟨i''⟩ := nonempty_pointValueFunctor_iso ha hc e'' he''
  have := isEquivalence_pointValueFunctor A
  let j : pointValueFunctor ha ⋙ extendScalars f ⋙ extendScalars g ≅
      pointValueFunctor ha ⋙ extendScalars (f ≫ g) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ i' ≪≫ i''.symm
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (pointValueFunctor ha)).preimageIso j⟩

variable (A) in
/-- **Extension of scalars** along the identity. -/
theorem nonempty_extendScalars_id_iso :
    Nonempty (extendScalars (𝟙 A.1) ≅ 𝟭 (StableHomotopy (isStableCategory_moduleCategory A))) := by
  have ha : (dgPoints.algebra _).app _ (Spec.dgIdentityPoint (algebraVertex A)) =
    algebraVertex A := rfl
  obtain ⟨i⟩ := nonempty_pointValueFunctor_iso ha ha (SSet.Edge.id _) (f := 𝟙 A.1)
    (algebraEdge_id_edge_eq A).symm
  have := isEquivalence_pointValueFunctor A
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (pointValueFunctor ha)).preimageIso
    (i ≪≫ (Functor.rightUnitor _).symm)⟩

end SatakeTheory.MainEquivalence

end
