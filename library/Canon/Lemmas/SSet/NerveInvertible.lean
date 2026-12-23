import Canon.Lemmas.SSet.NerveAction

/-!
# Natural isomorphisms give invertible edges of mapping spaces

A natural transformation of functors gives an edge of the simplicial set of maps between the nerves.
The edge is invertible if the transformation is an isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open SSet

namespace AdditionalLemmas.NerveAction

variable {E F : Type u} [Category.{u} E] [Category.{u} F] {X : SSet.{u}} (j : X ⟶ nerve E)

/-- A simplex of the nerve of a functor category gives one of the simplicial set of maps. -/
noncomputable def functorNerve : nerve (E ⥤ F) ⟶ (ihom X).obj (nerve F) :=
  curry (lift (snd _ _) (fst _ _ ≫ j) ≫ nerveTwo (Functor.uncurry.obj (𝟭 (E ⥤ F))))

/-- The edge given by a natural transformation is that of its homotopy. -/
theorem functorNerve_mk₁ {S T : E ⥤ F} (α : S ⟶ T) {f g : X ⟶ nerve F} (hf : j ≫ nerveMap S = f)
    (hg : j ≫ nerveMap T = g) :
    (functorNerve j).app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
      SSet.yonedaEquiv (curry (homotopyOn j α hf hg).h) := by
  let s : Δ[1] ⟶ nerve (E ⥤ F) :=
    SSet.yonedaEquiv.symm (show (nerve (E ⥤ F)) _⦋1⦌ from ComposableArrows.mk₁ α)
  have hs : SSet.yonedaEquiv s = (show (nerve (E ⥤ F)) _⦋1⦌ from ComposableArrows.mk₁ α) :=
    Equiv.apply_symm_apply _ _
  have h : s ≫ functorNerve j = curry (homotopyOn j α hf hg).h := by
    rw [functorNerve, ← curry_natural_left]
    rfl
  exact (congrArg ((functorNerve j).app (op ⦋1⦌)) hs).symm.trans (congrArg SSet.yonedaEquiv h)

/-- An isomorphism is an invertible edge of the nerve. -/
theorem nonempty_invStruct_edgeMk {x y : E} (f : x ≅ y) : Nonempty (nerve.edgeMk f.hom).InvStruct :=
  ⟨{ inv := nerve.edgeMk f.inv
     homInvId := nerve.edgeMk_id x ▸ ((nerve.nonempty_compStruct_iff _ _ _).2 f.hom_inv_id).some
     invHomId := nerve.edgeMk_id y ▸ ((nerve.nonempty_compStruct_iff _ _ _).2 f.inv_hom_id).some }⟩

/-- The edge given by a natural isomorphism is invertible. -/
theorem nonempty_invStruct_of_iso {S T : E ⥤ F} (α : S ≅ T) {f g : X ⟶ nerve F}
    (hf : j ≫ nerveMap S = f) (hg : j ≫ nerveMap T = g) {x y : ((ihom X).obj (nerve F)) _⦋0⦌}
    {e : Edge x y} (he : e.edge = SSet.yonedaEquiv (curry (homotopyOn j α.hom hf hg).h)) :
    Nonempty e.InvStruct :=
  ⟨((nonempty_invStruct_edgeMk α).some.map (functorNerve j)).ofEq
    ((functorNerve_mk₁ j α.hom hf hg).trans he.symm)⟩

end AdditionalLemmas.NerveAction
