import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAdjointBimoduleFunctor
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Bimodule functors that are equivalences of categories

A bimodule functor whose underlying functor is an equivalence of categories is an equivalence of
bimodule categories: the quasi-inverse is a bimodule functor, and the unit and counit are
bimodule transformations.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

noncomputable section

namespace Canon

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v₃} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v₄} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [MonoidalRightAction D N] [BimoduleCategory k C D N]

/-- A bimodule functor which is an equivalence of categories is an equivalence of bimodule
categories. -/
theorem BimoduleFunctor.isBimoduleEquivalence_of_isEquivalence (F : BimoduleFunctor k C D M N)
    [F.toFunctor.IsEquivalence] : F.IsBimoduleEquivalence := by
  let e := F.toFunctor.asEquivalence
  have hR : IsRightExactLinear k F.toFunctor.inv := by
    obtain ⟨_, _, -⟩ := F.rightExactLinear
    have : e.functor.Additive := ‹F.toFunctor.Additive›
    have : e.functor.Linear k := ‹F.toFunctor.Linear k›
    exact ⟨inferInstanceAs e.inverse.Additive, inferInstanceAs (e.inverse.Linear k),
      inferInstanceAs (PreservesFiniteColimits e.inverse)⟩
  let adj : F.toFunctor ⊣ F.toFunctor.inv := e.toAdjunction
  let u : ∀ m : M, F.toFunctor.inv.obj (F.toFunctor.obj m) ⟶ m := fun m ↦ e.unitInv.app m
  have hz : ∀ m : M, F.toFunctor.map (u m) = adj.counit.app (F.toFunctor.obj m) :=
    fun m ↦ (e.counit_app_functor m).symm
  refine ⟨F.quasiInverse hR, ⟨isoOfNatIso e.unitIso.symm (fun c m ↦ ?_) (fun m d ↦ ?_)⟩,
    ⟨isoOfNatIso e.counitIso (fun c n ↦ ?_) (fun n d ↦ ?_)⟩⟩
  · refine F.toFunctor.map_injective ?_
    change F.toFunctor.map ((rightAdjointμ adj c (F.toFunctor.obj m) ≫
        F.toFunctor.inv.map (μₗ F.toFunctor c m)) ≫ u (c ⊙ₗ m)) =
      F.toFunctor.map (c ⊴ₗ u m ≫ 𝟙 _)
    simp only [Category.comp_id, Functor.map_comp, Category.assoc, hz]
    rw [adj.counit_naturality, map_rightAdjointμ_assoc, ← hz]
    simp
  · refine F.toFunctor.map_injective ?_
    change F.toFunctor.map ((BimoduleFunctor.rightAdjointμᵣ F adj (F.toFunctor.obj m) d ≫
        F.toFunctor.inv.map (μᵣ F.toFunctor m d)) ≫ u (m ⊙ᵣ d)) =
      F.toFunctor.map (u m ⊵ᵣ d ≫ 𝟙 _)
    simp only [Category.comp_id, Functor.map_comp, Category.assoc, hz]
    rw [adj.counit_naturality, BimoduleFunctor.map_rightAdjointμᵣ_assoc, ← hz]
    simp
  · change (μₗ F.toFunctor c (F.toFunctor.inv.obj n) ≫
        F.toFunctor.map (rightAdjointμ adj c n)) ≫ adj.counit.app (c ⊙ₗ n) =
      c ⊴ₗ adj.counit.app n ≫ 𝟙 _
    rw [Category.comp_id, Category.assoc, map_rightAdjointμ,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  · change (μᵣ F.toFunctor (F.toFunctor.inv.obj n) d ≫
        F.toFunctor.map (BimoduleFunctor.rightAdjointμᵣ F adj n d)) ≫
          adj.counit.app (n ⊙ᵣ d) = adj.counit.app n ⊵ᵣ d ≫ 𝟙 _
    rw [Category.comp_id, Category.assoc, BimoduleFunctor.map_rightAdjointμᵣ,
      Functor.RightLinear.μᵣ_comp_δᵣ_assoc]

end Canon

end
