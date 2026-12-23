import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.Links3.Proofs.TensorCat.SeparableModule
import Canon.Lemmas.Ostrik.MultifusionRight

/-!
# Separable right module categories and separable bimodule categories

The proofs about dualizable tensor categories describe a separable right module category over `D` by
right modules over a separable algebra of the monoidal opposite `Dᴹᵒᵖ`.  These are the left modules
over a separable algebra of `D`, by which the official notion is defined.

## Main results

In the namespace `Published3.Links.SeparableBimodule`:

* `isSeparableRightModuleCategory_iff`: the separable right module categories are the same.
* `isSeparable_iff`: the separable bimodule categories are the same.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat TensorCat.Ostrik

namespace Published3.Links.SeparableBimodule

attribute [local instance] mopPreadditiveStructure mopLinearStructure
  MonoidalLeftAction.monoidalOppositeLeftAction

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
  [MonoidalPreadditive Dᴹᵒᵖ] (R : Mon Dᴹᵒᵖ)

/-- Morphisms of right modules in the monoidal opposite are added as morphisms of left modules. -/
theorem rightModMopToLeftMod_additive : (rightModMopToLeftMod R).Additive :=
  ⟨Mod.hom_ext _ _ (unmopFunctor_additive D).map_add⟩

/-- Morphisms of right modules in the monoidal opposite have the scalar multiples that they have as
morphisms of left modules. -/
theorem rightModMopToLeftMod_linear (k : Type w) [Field k] [Linear k D] [MonoidalLinear k D]
    [MonoidalLinear k Dᴹᵒᵖ] :
    have := rightModMopToLeftMod_additive R
    (rightModMopToLeftMod R).Linear k :=
  have := rightModMopToLeftMod_additive R
  have := unmopFunctor_additive D
  ⟨fun _ _ => Mod.hom_ext _ _ ((unmopFunctor_linear D k).map_smul _ _)⟩

end

/-- The separable right module categories of the proofs are the official ones, over a linear
monoidal category. -/
theorem isSeparableRightModuleCategory_iff (k : Type w) [Field k] (D : Type u) [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction D M] :
    Canon.IsSeparableRightModuleCategory k D M ↔ IsSeparableRightModuleCategory k D M := by
  let U := unmopFunctor D
  have := unmopFunctor_additive D
  have := unmopFunctor_linear D k
  have := monoidalPreadditive_mop (C := D)
  have := monoidalLinear_mop (C := D) k
  have h : Canon.IsSeparableRightModuleCategory k D M ↔
      Canon.IsSeparableLeftModuleCategory k Dᴹᵒᵖ M := by
    refine exists_congr fun A => exists_congr fun _ => and_congr_right fun _ =>
      exists_congr fun e => exists_congr fun _ => ?_
    let F := e.functor ⋙ Canon.RightModule.forget A
    constructor
    · rintro ⟨h1, h2⟩
      have : F.Additive := ⟨Quiver.Hom.unmop_inj (h1.map_add.trans U.map_add.symm)⟩
      exact ⟨this, ⟨fun f r =>
        Quiver.Hom.unmop_inj ((h2.map_smul f r).trans (U.map_smul _ _).symm)⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨inferInstanceAs (F ⋙ U).Additive, inferInstanceAs ((F ⋙ U).Linear k)⟩
  rw [h, SeparableModule.isSeparableLeftModuleCategory_iff]
  constructor
  · rintro ⟨R, hR, F, _, _, _, _⟩
    let _ := rightModMopToLeftModLeftLinear R
    let _ : (F ⋙ rightModMopToLeftMod R).LeftLinear Dᴹᵒᵖ := inferInstance
    have := rightModMopToLeftMod_isEquivalence R
    have := rightModMopToLeftMod_additive R
    have := rightModMopToLeftMod_linear R k
    exact ⟨unmopAlgebra R, isSeparableAlgebra_unmopAlgebra hR, F ⋙ rightModMopToLeftMod R,
      rightLinearOfMop _, inferInstance, inferInstance, inferInstance⟩
  · rintro ⟨B, ⟨s, hs, hl, hr⟩, F, _, _, _, _⟩
    let R : Mon Dᴹᵒᵖ := ⟨mop B.X⟩
    have := rightModMopToLeftMod_isEquivalence R
    let e : RightMod R.X ≌ Mod D B.X := (rightModMopToLeftMod R).asEquivalence
    have : e.functor.Additive := rightModMopToLeftMod_additive R
    have : e.functor.Linear k := rightModMopToLeftMod_linear R k
    let _ : e.functor.LeftLinear Dᴹᵒᵖ := rightModMopToLeftModLeftLinear R
    let _ : F.LeftLinear Dᴹᵒᵖ := leftLinearMop F
    let _ := inverseLeftLinear (C := Dᴹᵒᵖ) e
    have := e.inverse_additive
    have := e.inverseLinear k
    exact ⟨R, ⟨s.mop, Quiver.Hom.unmop_inj hs, Quiver.Hom.unmop_inj hr, Quiver.Hom.unmop_inj hl⟩,
      F ⋙ e.inverse, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The separable bimodule categories of the proofs are the official ones. -/
theorem isSeparable_iff {k : Type w} [Field k] {S T : Canon.FiniteTensorCat.{w, v, u} k}
    (M : Canon.FiniteBimoduleCat.{w, v, u} k S.carrier T.carrier) :
    M.IsSeparable ↔ IsSeparableBimoduleCategory
      (FinBimodCat.ofOther (C := .ofOther S) (D := .ofOther T) M) :=
  and_congr (SeparableModule.isSeparableLeftModuleCategory_iff k S.carrier M.carrier)
    (isSeparableRightModuleCategory_iff k T.carrier M.carrier)

end Published3.Links.SeparableBimodule
