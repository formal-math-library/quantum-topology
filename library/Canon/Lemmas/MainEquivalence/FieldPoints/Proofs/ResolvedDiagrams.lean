import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.BaseChange.ResolvedPushout
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictedHeart
import Canon.Lemmas.SatakeTheory.Unique.ResolvedLifts

/-!
# Values at a diagram of points over ordinary algebras

The points of a prestack over a diagram of ordinary algebras lift to dg points over their
resolutions.  The value of a sheaf at the target of an arrow of the diagram is the extension of
scalars of its value at the source.

## Main results

* `SatakeTheory.IsResolvedLift.nonempty_pointValue_iso`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.IsResolvedLift

open DerivedGeometry DerivedGeometry.Prestack MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Z : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Z.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Z : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s)

include h

/-- The algebra of a lifted point is the resolution of its algebra. -/
theorem algebra_app (j : J) : (dgPoints.algebra Z).app _ (s.app (op ⦋0⦌) (nerveEquiv.symm j)) =
    algebraVertex (resolvedObj k (D.obj j)) :=
  have e : algebraOf ((dgPoints.algebra Z).app _ (s.app (op ⦋0⦌) (nerveEquiv.symm j))) =
      resolvedObj k (D.obj j) :=
    congrArg algebraOf (ConcreteCategory.congr_hom (NatTrans.congr_app h.1 (op ⦋0⦌))
      (nerveEquiv.symm j))
  (CoherentNerve.eq_vertexOf_obj _).trans (congrArg algebraVertex e)

/-- The lifted points are equivalent to the points. -/
theorem exists_edge (j : J) : ∃ ε : Edge (x.app (op ⦋0⦌) (nerveEquiv.symm j))
    (s.app (op ⦋0⦌) (nerveEquiv.symm j)).1.1, Nonempty ε.InvStruct := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Z.points := quasicategory_of_leftFibrations Z.property
  obtain ⟨ε, hε⟩ := h.areNaturallyEquivalent.exists_edge (nerveEquiv.symm j)
  exact ⟨ε, hε.nonempty_invStruct⟩

/-- The map of algebras of an arrow is the resolution of its map of algebras. -/
theorem algebra_edgeMk {i j : J} (m : i ⟶ j) :
    (dgPoints.algebra Z).app _ ((nerve.edgeMk m).map s).edge =
      (algebraEdge (R := resolvedObj k (D.obj i)) (S := resolvedObj k (D.obj j))
        (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))).edge := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h.1 (op ⦋1⦌)) (nerve.edgeMk m).edge
  have h₂ : (nerveMap D).app (op ⦋1⦌) (nerve.edgeMk m).edge = ComposableArrows.mk₁ (D.map m) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₃ : (nerveMap (resolvedSemifree k)).app (op ⦋1⦌) (ComposableArrows.mk₁ (D.map m)) =
      ComposableArrows.mk₁ (algebraMapHom (R := resolvedObj k (D.obj i))
        (S := resolvedObj k (D.obj j)) (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))) := by
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact Subtype.ext rfl
  refine Eq.trans ?_ (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) h₃)
  refine Eq.trans ?_ (congrArg ((resolvedPoints k).app _) h₂)
  exact h₁

/-- **The value at the target of an arrow is the extension of scalars of the value at the source.**
-/
theorem nonempty_pointValue_iso {i j : J} (m : i ⟶ j) :
    Nonempty (StableHomotopy.map (isStableCategory_qcoh Z) (isStableCategory_moduleCategory _)
      (pointValue (h.algebra_app j)) ≅ StableHomotopy.map (isStableCategory_qcoh Z)
        (isStableCategory_moduleCategory _) (pointValue (h.algebra_app i)) ⋙
          extendScalars (resolutionMap ((degreeZeroAlgebras k).map (D.map m)))) := by
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_moduleCategory _) (areNaturallyEquivalent_pointValue
      (R := resolvedObj k (D.obj i)) (S := resolvedObj k (D.obj j))
        (resolutionMap ((degreeZeroAlgebras k).map (D.map m))) (h.algebra_app i) (h.algebra_app j)
          ((nerve.edgeMk m).map s) (h.algebra_edgeMk m))
  exact ⟨e ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

end SatakeTheory.IsResolvedLift
