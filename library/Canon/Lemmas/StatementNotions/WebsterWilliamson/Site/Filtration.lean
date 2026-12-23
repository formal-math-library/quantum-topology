import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedCube
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenSubsite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WordFiltration
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# The filtration of an iterated extension

Complexes of sheaves on a quotient stack are extended, one after the other, from the open substacks
where semi-invariant functions are invertible. The localisation triangles filter the result. The
graded pieces are built from the restrictions to the closed substacks, for the extensions by zero,
and from the sections with support in them, for the direct images.

## Main results

* `WebsterWilliamson.QuotientStack.isGradedComplex_iteratedCone`: the filtration.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge (Letter crossingLetter iteratedCone)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S) (c : SemiInvariant S)

instance : IsIso (restrictionAdjunction F R U).counit := isIso_counit

instance (E : Sheaf (etaleTopology S F) (ModuleCat.{0} R)) :
    Mono ((extensionByZeroAdjunction F R U).counit.app E) :=
  mono_counit_app (openSubstack_of_hom F U) E

/-- The edge of a cube that belongs to an extension from the open substack where `c` is invertible:
from the sections with support in the closed substack to all sections for `true`, and from all
sections to the restriction to the closed substack for `false`. -/
def extensionLetter (b : Bool) :
    Letter (DerivedCategory.Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} R))) :=
  crossingLetter (fun c : SemiInvariant S ↦ supportMap (restrictionAdjunction F R c.openPart))
    (fun c ↦ closedRestriction (extensionByZeroAdjunction F R c.openPart)) (c, b)

theorem exists_isFiltered (L : List (SemiInvariant S × Bool)) :
    ∃ H, IsFiltered H (iteratedCone (L.map fun x ↦ extensionLetter F R x.1 x.2)) ∧
      ∀ E, H.obj E = L.foldl (fun E x ↦ (extension F R x.1.openPart x.2).obj E) E := by
  let _ (G : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ Sheaf (etaleTopology S F)
    (ModuleCat.{0} R)) [G.Additive] := G.rightDerivedPlusCommShift
  have (G : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ Sheaf (etaleTopology S F)
    (ModuleCat.{0} R)) [G.Additive] := G.isTriangulated_rightDerivedFunctorPlus
  induction L with
  | nil => exact ⟨𝟭 _, isFiltered_single, fun _ ↦ rfl⟩
  | cons x L h =>
    obtain ⟨H, h, hH⟩ := h
    refine ⟨extension F R x.1.openPart x.2 ⋙ H, ?_, fun E ↦ hH _⟩
    obtain ⟨c, _ | _⟩ := x
    · exact h.left (A :=
        (restriction F R c.openPart ⋙ extensionByZero F R c.openPart).rightDerivedFunctorPlus)
        (C := (cokernel (extensionByZeroAdjunction F R c.openPart).counit).rightDerivedFunctorPlus)
        (Iso.refl _) _ ((congrArg (IsLocalisation _) (Category.id_comp _)).mpr
          (isLocalisation_extension (extensionByZeroAdjunction F R c.openPart)
            (restrictionAdjunction F R c.openPart)))
    · obtain ⟨V, hV, ⟨e⟩, hV'⟩ := h.right
        (A := (kernel (restrictionAdjunction F R c.openPart).unit).rightDerivedFunctorPlus)
        (C := (restriction F R c.openPart ⋙ directImage F R c.openPart).rightDerivedFunctorPlus)
          (Iso.refl _) _
        ((congrArg (IsLocalisation · _) (Category.comp_id _)).mpr
          (isLocalisation_directImage (extensionByZeroAdjunction F R c.openPart)
            (restrictionAdjunction F R c.openPart)))
      exact ⟨V, hV, ⟨Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ e⟩, hV'⟩

/-- The iterated cones of the letters consist of the graded pieces of a finite filtration of the
iterated extension. The first letter of the list is the innermost one. -/
theorem isGradedComplex_iteratedCone (L : List (SemiInvariant S × Bool))
    (E : DerivedCategory.Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} R))) :
    IsGradedComplex (L.foldl (fun E x ↦ (extension F R x.1.openPart x.2).obj E) E)
      ((iteratedCone (L.map fun x ↦ extensionLetter F R x.1 x.2)).obj E) := by
  obtain ⟨H, h, hH⟩ := exists_isFiltered F R L
  exact hH E ▸ h.isGradedComplex E

end WebsterWilliamson.QuotientStack
