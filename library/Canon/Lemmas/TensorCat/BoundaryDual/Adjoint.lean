/-
An object of a C*-module category has a dual, a unitary module functor.
-/
import Canon.Lemmas.Ostrik.Representable
import Canon.Lemmas.FurtherNotions.GappedBoundary.RegularDimension
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAdjointLeft
import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.Unitarise.ModuleFunctor

/-!
# Duals of the objects of a C*-module category

Let `C` be a C*-fusion category and `M` a C*-module category.  An object `m` of `M` is the module
functor `c ↦ c ⊙ m` from `C` to `M`, and its dual is a right adjoint, a module functor from `M` to
`C` that is unitary.

* `TensorCat.exists_unitary_rightAdjoint`: the dual exists, with a counit that is a morphism of
  module functors.
-/

universe v u u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear

attribute [local instance] selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

variable (C) in
/-- **Duals.**  The functor `c ↦ c ⊙ m` of an object `m` of a C*-module category has a right adjoint
that is a unitary module functor and has a module transformation as counit. -/
theorem exists_unitary_rightAdjoint (m : M) :
    ∃ (G : M ⥤ C) (_ : G.LeftLinear C) (adj : actionRight C m ⊣ G), G.Additive ∧ G.Linear ℂ ∧
      IsDaggerFunctor G ∧ (∀ (c : C) (n : M), dagger (μₗ G c n) = δₗ G c n) ∧
      ∀ (c : C) (n : M), μₗ G c n ⊵ₗ m ≫ adj.counit.app (c ⊙ₗ n) =
        (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ adj.counit.app n := by
  have : IsModuleCategory ℂ C M := inferInstance
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have : ActionLinear ℂ C M := IsModuleCategory.toActionLinear
  obtain ⟨rig⟩ := (inferInstance : IsMultitensor ℂ C).rigid
  have : IsCStarModuleCategory C C := FurtherNotions.GappedBoundary.isCStarModuleCategory_self
  have ih : ∀ n : M, InternalHom C m n := fun n => (nonempty_internalHom ℂ m n).some
  let adj₀ : actionRight C m ⊣ Ostrik.ihom ih := Ostrik.ihomAdjunction ih
  let _ : (actionRight C m).LeftLinear C := actionRightLinear C m
  let _ : (Ostrik.ihom ih).LeftLinear C := rightAdjointLeftLinear adj₀
  have : (Ostrik.ihom ih).Additive := Ostrik.ihom_additive (k := ℂ) ih
  have : (Ostrik.ihom ih).Linear ℂ := Ostrik.ihom_linear ih
  obtain ⟨G, hGl, i, hGa, hGk, hG, hGμ, hi⟩ :=
    exists_iso_unitary_leftLinear_of_linear (C := C) (Ostrik.ihom ih)
  let e : ∀ n : M, (Ostrik.ihom ih).obj n ⊙ₗ m ⟶ n := fun n => adj₀.counit.app n
  have hcounit : ∀ n : M,
      (adj₀.ofNatIsoRight i).counit.app n = i.inv.app n ⊵ₗ m ≫ e n := fun n => by
    rw [Adjunction.ofNatIsoRight_counit]
    rfl
  refine ⟨G, hGl, adj₀.ofNatIsoRight i, hGa, hGk, hG, hGμ, fun c n => ?_⟩
  have h₁ : μₗ G c n ≫ i.inv.app (c ⊙ₗ n) = c ◁ i.inv.app n ≫ μₗ (Ostrik.ihom ih) c n := by
    have h : μₗ (Ostrik.ihom ih) c n ≫ i.hom.app (c ⊙ₗ n) = c ◁ i.hom.app n ≫ μₗ G c n := hi c n
    rw [← cancel_epi (c ◁ i.hom.app n), ← reassoc_of% h, ← whiskerLeft_comp_assoc,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    simp
  have h₂ : μₗ (Ostrik.ihom ih) c n ⊵ₗ m ≫ e (c ⊙ₗ n) =
      (αₗ c ((Ostrik.ihom ih).obj n) m).hom ≫ c ⊴ₗ e n :=
    map_rightAdjointμₗ_comp_counit adj₀ c n
  rw [hcounit, hcounit]
  change μₗ G c n ⊵ₗ m ≫ i.inv.app (c ⊙ₗ n) ⊵ₗ m ≫ e (c ⊙ₗ n) =
    (αₗ c (G.obj n) m).hom ≫ c ⊴ₗ (i.inv.app n ⊵ₗ m ≫ e n)
  rw [← comp_actionHomLeft_assoc, h₁, comp_actionHomLeft_assoc, h₂]
  simp

end TensorCat
