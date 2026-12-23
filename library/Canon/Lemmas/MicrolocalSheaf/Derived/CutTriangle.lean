import Canon.Lemmas.MicrolocalSheaf.Derived.StalkPlus

/-!
# Triangulated functors on complementary cuts

A triangulated functor inverting the map to a closed cut kills the complementary open cut; one
killing an object makes its two complementary cuts agree up to a shift, naturally.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Pretriangulated

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {U : Opens X} {C : Closeds X} (h : ∀ x, x ∈ U ↔ x ∉ C)
  {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (H : DPlus R X ⥤ D) [H.CommShift ℤ] [H.IsTriangulated]

include h in
/-- A triangulated functor inverting the map to a closed cut kills the open cut. -/
theorem isZero_map_cutOpenPlus {F : DPlus R X}
    (hiso : IsIso (H.map ((cutClosedPlusMap R C).app F))) :
    IsZero (H.obj ((cutOpenPlus R U).obj F)) := by
  have hT := H.map_distinguished _ (cutTriangle_distinguished h F)
  refine (Triangle.isZero₁_iff_isIso₂ _ hT).2 ?_
  have e : (cutClosedPlusMap R C).app F = (Functor.mapDerivedPlusId _).inv.app F ≫
      (cutTriangle h F).mor₂ := rfl
  have : IsIso (H.map ((Functor.mapDerivedPlusId _).inv.app F) ≫
      (H.mapTriangle.obj (cutTriangle h F)).mor₂) := by
    change IsIso (H.map _ ≫ H.map _)
    erw [← H.map_comp, ← e]
    exact hiso
  exact IsIso.of_isIso_comp_left (H.map ((Functor.mapDerivedPlusId _).inv.app F)) _

/-- After a functor killing the values of `F`, the closed cut is the shift of the open one. -/
def cutConnectingIso {A : Type*} [Category* A] (F : A ⥤ DPlus R X)
    (hF : ∀ a, IsZero (H.obj (F.obj a))) :
    (F ⋙ cutClosedPlus R C) ⋙ H ≅ ((F ⋙ cutOpenPlus R U) ⋙ H) ⋙ shiftFunctor D (1 : ℤ) :=
  NatIso.ofComponents
    (fun a ↦
      haveI : IsIso (H.map ((cutConnecting h).app (F.obj a))) :=
        isIso_map_cutConnecting h H (F.obj a)
          ((hF a).of_iso (H.mapIso ((Functor.mapDerivedPlusId _).app (F.obj a))))
      asIso (H.map ((cutConnecting h).app (F.obj a))) ≪≫ (H.commShiftIso (1 : ℤ)).app _)
    (fun {a b} g ↦ by
      have e := congrArg H.map ((cutConnecting h).naturality (F.map g))
      have e' := (H.commShiftIso (1 : ℤ)).hom.naturality ((cutOpenPlus R U).map (F.map g))
      dsimp at e e' ⊢
      simp only [Functor.map_comp] at e
      rw [Category.assoc, reassoc_of% e, e'])

end TopCat.Sheaf.Microlocal
