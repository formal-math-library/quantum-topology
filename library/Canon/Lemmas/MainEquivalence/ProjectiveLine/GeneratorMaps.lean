import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.MainEquivalence.FieldPoints.NoMapsFromCompact
import Canon.Lemmas.MainEquivalence.ProjectiveLine.FreeGenerator

/-!
# Maps from generators

The endomorphisms of a free generator are the scalars. If there are no maps from the image of a
generator under a left adjoint to an object and its translates, there are none from the image of any
object. So it is with maps to the images, from a compact object.

## Main results

* `CategoryTheory.IsFreeGenerator.bijective_action`
* `CategoryTheory.Triangulated.eq_zero_of_generator`, for left adjoints, and
  `CategoryTheory.Triangulated.eq_zero_of_compact_generator`
-/

universe w

namespace CategoryTheory

open Limits Opposite
open Triangulated.CompactThick (factorsFiniteSums)

namespace IsFreeGenerator

variable {C D : Type*} [Category* C] [Ring D] [HasShift C ℤ] [Preadditive C]
  {H : C ⥤ ModuleCat D} {V : C} {e : H.obj V} (h : IsFreeGenerator H e)

include h

/-- There are no maps from a free generator to an object without sections. -/
theorem eq_zero {Z : C} (hZ : Subsingleton (H.obj Z)) (f : V ⟶ Z) : f = 0 :=
  h.hom_ext (Subsingleton.elim _ _)

/-- **The scalars are all endomorphisms** of a free generator. -/
theorem bijective_action {k : Type*} [Field k] [Algebra k D] [Linear k C] [H.Additive]
    [H.Linear k] : Function.Bijective (h.action (k := k)) := by
  refine ⟨fun P Q hPQ => h.bijective.1 ?_, fun f => ?_⟩
  · change P • e = Q • e
    rw [← h.map_action (k := k), hPQ, h.map_action]
  · obtain ⟨P, hP⟩ := h.bijective.2 ((H.map f.unop).hom e)
    exact ⟨P, MulOpposite.unop_injective (h.hom_ext ((h.map_action (k := k) P).trans hP))⟩

end IsFreeGenerator

namespace Triangulated

variable {C D : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [Category* D] [Preadditive D]
  [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] {U : C}
  (hU : ∀ Y : C, (∀ (n : ℤ) (f : U⟦n⟧ ⟶ Y), f = 0) → IsZero Y)

include hU

/-- **No maps from the images of all objects**, if there are none from the image of a generator. -/
theorem eq_zero_of_generator [F.IsLeftAdjoint] {X : D} (h : ∀ (n : ℤ) (f : F.obj U ⟶ X⟦n⟧), f = 0)
    {Y : C} (f : F.obj Y ⟶ X) : f = 0 := by
  let adj := Adjunction.ofIsLeftAdjoint F
  have h₀ : IsZero (F.rightAdjoint.obj X) := hU _ fun n f => by
    refine (adj.homEquiv _ _).symm.injective ((cancel_epi ((F.commShiftIso n).inv.app U)).1
      ((shiftFunctor D (-n)).map_injective ((cancel_epi ((shiftFunctorCompIsoId D n (-n)
        (add_neg_cancel n)).inv.app (F.obj U))).1 ?_)))
    exact (h (-n) _).trans (h (-n) _).symm
  exact (adj.homEquiv _ _).injective (h₀.eq_of_tgt _ _)

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated]

/-- **No maps to the images of all objects** from a compact object, if there are none to the image
of a compact generator. -/
theorem eq_zero_of_compact_generator [IsTriangulated C] [HasCoproducts.{w} C]
    [LocallySmall.{w} C] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] {X : D}
    (hX : factorsFiniteSums.{w} D X) (hU' : factorsFiniteSums.{w} C U)
    (h : ∀ (n : ℤ) (f : X ⟶ (F.obj U)⟦n⟧), f = 0) {Y : C} (f : X ⟶ F.obj Y) : f = 0 := by
  let K := (preadditiveCoyoneda.obj (op X)).homologicalKernel
  have : K.IsLocalizing.{w} := isLocalizing_homologicalKernel hX
  have : (K.inverseImage F).IsLocalizing.{w} :=
    { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => K.prop_of_isColimit
        (isColimitOfPreserves F p.isColimit) fun j => p.prop_diag_obj j⟩ }
  have hY : (K.inverseImage F) Y := CompactLocalizing.prop_of_compact_generators.{w} _
    (fun _ : PUnit => U) (fun _ n => CompactLocalizing.finitelySupported_of_factorsFiniteSums
      ((factorsFiniteSums.{w} _).le_shift n _ hU'))
    (fun _ n => @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_of_forall_eq 0 (h n)))
    (fun Y hY => hU Y (hY PUnit.unit)) Y
  have h₀ : ∀ g : X ⟶ (F.obj Y)⟦(0 : ℤ)⟧, g = 0 := fun g =>
    @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero (hY 0)) g 0
  exact (cancel_mono ((shiftFunctorZero D ℤ).inv.app (F.obj Y))).1 ((h₀ _).trans (h₀ _).symm)

end Triangulated

end CategoryTheory
