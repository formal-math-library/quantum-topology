/-
Morphisms between module endofunctors of a module category that is a retract of the acting
category are von Neumann regular.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.Dual.ModuleRetract
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Vect

/-!
# Regularity of the 3-morphisms between endomorphisms of a retract of the acting category

Let a monoidal category `E` act on a category `M` that is a retract of `E`
(`TensorCat.LeftModuleRetract`): every object `m` is a retract of `s m ⊙ₗ p`, for a functor
`s : M ⥤ E` that commutes with the actions and an object `p` of `M`. A morphism between
endofunctors of `M` that commute with the action, itself compatible with the action, is then
determined by its component at `p`, and every morphism between the values at `p` extends.

* `TensorCat.LeftModuleRetract.extend`: the natural transformation `G ⟶ F` with component
  `G m ⟶ G (s m ⊙ₗ p) ≅ s m ⊙ₗ G p ⟶ s m ⊙ₗ F p ≅ F (s m ⊙ₗ p) ⟶ F m` at `m`, for a morphism
  `χ : G p ⟶ F p`; it is compatible with the action
  (`TensorCat.LeftModuleRetract.extend_linear`).
* `TensorCat.LeftModuleRetract.comp_extend_comp`: if `θ : F ⟶ G` is compatible with the
  action and `θ p ≫ χ ≫ θ p = θ p`, then `θ ≫ extend χ ≫ θ = θ`.
* `TensorCat.FinBimodCat.exists_comp_comp_eq_of_leftModuleRetract`: for a finite semisimple
  bimodule category `M` from `E` to vector spaces that is a retract of `E`, every
  3-morphism `θ` between 2-morphisms `M ⟶ M` of the 3-category of finite tensor categories
  is von Neumann regular: `θ ≫ ψ ≫ θ = θ` for some 3-morphism `ψ`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace LeftModuleRetract

variable {E : Type*} [Category E] [MonoidalCategory E] {M : Type*} [Category M]
  [MonoidalLeftAction E M] (R : LeftModuleRetract E M) (F G : M ⥤ M) [F.LeftLinear E]
  [G.LeftLinear E]

/-- The morphism `G (a ⊙ₗ p) ≅ a ⊙ₗ G p ⟶ a ⊙ₗ F p ≅ F (a ⊙ₗ p)` given by a morphism
`χ : G p ⟶ F p` between the values of two module endofunctors at an object `p`. -/
def conjAct (p : M) (χ : G.obj p ⟶ F.obj p) (a : E) : G.obj (a ⊙ₗ p) ⟶ F.obj (a ⊙ₗ p) :=
  δₗ G a p ≫ a ⊴ₗ χ ≫ μₗ F a p

/-- The morphisms `conjAct` are natural in the acting object. -/
@[reassoc]
theorem conjAct_naturality (p : M) (χ : G.obj p ⟶ F.obj p) {a b : E} (u : a ⟶ b) :
    G.map (u ⊵ₗ p) ≫ conjAct F G p χ b = conjAct F G p χ a ≫ F.map (u ⊵ₗ p) := by
  rw [conjAct, conjAct, δₗ_naturality_left_assoc, ← MonoidalLeftAction.action_exchange_assoc,
    μₗ_naturality_left, Category.assoc, Category.assoc]

/-- The morphism `conjAct` at a tensor product `x ⊗ c`, in terms of the one at `c`. -/
theorem conjAct_tensor (p : M) (χ : G.obj p ⟶ F.obj p) (x c : E) :
    conjAct F G p χ (x ⊗ c) = G.map (αₗ x c p).hom ≫ δₗ G x (c ⊙ₗ p) ≫
      x ⊴ₗ conjAct F G p χ c ≫ μₗ F x (c ⊙ₗ p) ≫ F.map (αₗ x c p).inv := by
  have h₁ : δₗ G (x ⊗ c) p = G.map (αₗ x c p).hom ≫ δₗ G x (c ⊙ₗ p) ≫ x ⊴ₗ δₗ G c p ≫
      (αₗ x c (G.obj p)).inv := by
    rw [← δₗ_associativity_assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : (αₗ x c (G.obj p)).inv ≫ (x ⊗ c) ⊴ₗ χ = x ⊴ₗ c ⊴ₗ χ ≫ (αₗ x c (F.obj p)).inv := by
    simp
  rw [conjAct, conjAct, h₁]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% h₂, μₗ_associativity_inv]

/-- The extension of a morphism `χ : G p ⟶ F p` between the values of two module
endofunctors at the point `p` of a retract of the acting category to a natural
transformation `G ⟶ F`: its component at `m` is
`G m ⟶ G (s m ⊙ₗ p) ≅ s m ⊙ₗ G p ⟶ s m ⊙ₗ F p ≅ F (s m ⊙ₗ p) ⟶ F m`. -/
def extend (χ : G.obj R.point ⟶ F.obj R.point) : G ⟶ F where
  app m := G.map (R.incl m) ≫ conjAct F G R.point χ (R.functor.obj m) ≫ F.map (R.retr m)
  naturality m m' f := by
    rw [← G.map_comp_assoc, R.incl_naturality, G.map_comp_assoc,
      conjAct_naturality_assoc, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
      R.retr_naturality]

/-- The component of the extension of `χ` at `m`. -/
theorem extend_app (χ : G.obj R.point ⟶ F.obj R.point) (m : M) :
    (R.extend F G χ).app m =
      G.map (R.incl m) ≫ conjAct F G R.point χ (R.functor.obj m) ≫ F.map (R.retr m) :=
  rfl

/-- The extension of a morphism between the values at the point is compatible with the
action. -/
theorem extend_linear (χ : G.obj R.point ⟶ F.obj R.point) (x : E) (m : M) :
    δₗ G x m ≫ x ⊴ₗ (R.extend F G χ).app m = (R.extend F G χ).app (x ⊙ₗ m) ≫ δₗ F x m := by
  have hi : R.incl (x ⊙ₗ m) = x ⊴ₗ R.incl m ≫ (αₗ x (R.functor.obj m) R.point).inv ≫
      μₗ R.functor x m ⊵ₗ R.point := by
    rw [← R.incl_linear x m]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  have hu : μₗ R.functor x m ⊵ₗ R.point ≫ δₗ R.functor x m ⊵ₗ R.point = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ,
      MonoidalLeftAction.id_actionHomLeft]
  have key : (R.extend F G χ).app (x ⊙ₗ m) =
      δₗ G x m ≫ x ⊴ₗ (R.extend F G χ).app m ≫ μₗ F x m := by
    rw [extend_app, extend_app, hi, ← R.retr_linear x m]
    simp only [Functor.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [conjAct_naturality_assoc, ← F.map_comp_assoc, hu, F.map_id, Category.id_comp,
      show conjAct F G R.point χ (x ⊙ₗ R.functor.obj m) = _ from
        conjAct_tensor F G R.point χ x (R.functor.obj m)]
    simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
    rw [δₗ_naturality_right_assoc, μₗ_naturality_right]
  rw [key, Category.assoc, Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]

/-- A natural transformation `θ : F ⟶ G` between module endofunctors of a retract of the
acting category that is compatible with the action is von Neumann regular as soon as its
component at the point is: if `θ p ≫ χ ≫ θ p = θ p`, then the extension of `χ` is a regular
inverse of `θ`. -/
theorem comp_extend_comp (θ : F ⟶ G)
    (hθ : ∀ (c : E) (m : M), δₗ F c m ≫ c ⊴ₗ θ.app m = θ.app (c ⊙ₗ m) ≫ δₗ G c m)
    (χ : G.obj R.point ⟶ F.obj R.point)
    (hχ : θ.app R.point ≫ χ ≫ θ.app R.point = θ.app R.point) :
    θ ≫ R.extend F G χ ≫ θ = θ := by
  have h₁ : ∀ a : E, θ.app (a ⊙ₗ R.point) ≫ conjAct F G R.point χ a ≫
      θ.app (a ⊙ₗ R.point) = θ.app (a ⊙ₗ R.point) := by
    intro a
    have h₂ : μₗ F a R.point ≫ θ.app (a ⊙ₗ R.point) = a ⊴ₗ θ.app R.point ≫ μₗ G a R.point := by
      rw [← cancel_epi (δₗ F a R.point), Functor.LeftLinear.δₗ_comp_μₗ_assoc,
        reassoc_of% hθ a R.point, Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
    rw [conjAct, Category.assoc, Category.assoc, h₂, ← reassoc_of% hθ a R.point,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hχ, reassoc_of% hθ a R.point,
      Functor.LeftLinear.δₗ_comp_μₗ, Category.comp_id]
  ext m
  rw [NatTrans.comp_app, NatTrans.comp_app, extend_app]
  simp only [Category.assoc]
  rw [← θ.naturality_assoc, θ.naturality, reassoc_of% h₁ (R.functor.obj m),
    θ.naturality_assoc, ← G.map_comp, R.incl_retr, G.map_id, Category.comp_id]

end LeftModuleRetract

namespace FiniteModules

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (FGModuleCat.{w} k) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction (FGModuleCat.{w} k) N]

/-- Over finite-dimensional vector spaces acting on the right, every natural transformation
between functors that commute with the action is compatible with the action, provided the
source functor is right exact linear and the action on the source category is right exact
and linear in each variable. -/
theorem δᵣ_comp_actionHomLeft_of_natTrans
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    {F G : M ⥤ N} [F.RightLinear (FGModuleCat.{w} k)] [G.RightLinear (FGModuleCat.{w} k)]
    (hF : IsRightExactLinear k F) (η : F ⟶ G) (m : M) (d : FGModuleCat.{w} k) :
    δᵣ F m d ≫ (η.app m ⊵ᵣ d) = η.app (m ⊙ᵣ d) ≫ δᵣ G m d := by
  refine eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙ F)
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) N).flip.obj (G.obj m))
    ((hM.2 m).comp hF)
    (fun V => δᵣ F m V ≫ (η.app m ⊵ᵣ V)) (fun V => η.app (m ⊙ᵣ V) ≫ δᵣ G m V) ?_ ?_ ?_ d
  · intro V V' f
    change F.map (m ⊴ᵣ f) ≫ δᵣ F m V' ≫ (η.app m ⊵ᵣ V') =
      (δᵣ F m V ≫ (η.app m ⊵ᵣ V)) ≫ (G.obj m ⊴ᵣ f)
    rw [δᵣ_naturality_right_assoc, Category.assoc, MonoidalRightAction.action_exchange]
  · intro V V' f
    change F.map (m ⊴ᵣ f) ≫ η.app (m ⊙ᵣ V') ≫ δᵣ G m V' =
      (η.app (m ⊙ᵣ V) ≫ δᵣ G m V) ≫ (G.obj m ⊴ᵣ f)
    rw [η.naturality_assoc, δᵣ_naturality_right, Category.assoc]
  · change δᵣ F m (𝟙_ (FGModuleCat.{w} k)) ≫ (η.app m ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)) =
      η.app (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) ≫ δᵣ G m (𝟙_ (FGModuleCat.{w} k))
    rw [← cancel_mono (ρᵣ[FGModuleCat.{w} k] (G.obj m)).hom, Category.assoc, Category.assoc,
      δᵣ_unitality_hom, ← MonoidalRightAction.actionUnitIso_hom_naturality,
      δᵣ_unitality_hom_assoc, η.naturality]

end FiniteModules

namespace FinBimodCat

variable {k : Type w} [Field k]

/-- **Regularity of the 3-morphisms of a retract of the acting category.** Let `M` be a
finite semisimple bimodule category from a finite tensor category `E` to vector spaces
that, as a left module category, is a retract of `E`. Then every 3-morphism `θ` between
2-morphisms `M ⟶ M` of the 3-category of finite tensor categories is von Neumann regular:
`θ ≫ ψ ≫ θ = θ` for some 3-morphism `ψ`, the extension of a regular inverse of the component
of `θ` at the point of the retract. -/
theorem exists_comp_comp_eq_of_leftModuleRetract {E : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k E (FinTensorCat.vect k)} [IsSemisimple M.carrier]
    (R : LeftModuleRetract E.carrier M.carrier) {F G : M ⟶ M} (θ : F ⟶ G) :
    ∃ ψ : G ⟶ F, θ ≫ ψ ≫ θ = θ := by
  obtain ⟨ab, -⟩ := IsLocallyFinite.abelian (k := k) (C := M.carrier)
  obtain ⟨χ, hχ⟩ := exists_comp_comp_eq_of_isSemisimple k (θ.1.app R.point)
  refine ⟨⟨R.extend F.toFunctor G.toFunctor χ, R.extend_linear F.toFunctor G.toFunctor χ,
    fun m d => ?_⟩, ?_⟩
  · let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
    let _ : F.toFunctor.RightLinear (FGModuleCat.{w} k) := F.rightLinear
    let _ : G.toFunctor.RightLinear (FGModuleCat.{w} k) := G.rightLinear
    exact FiniteModules.δᵣ_comp_actionHomLeft_of_natTrans (M := M.carrier) (N := M.carrier)
      M.rightAction_bilinear G.isRightExactLinear (R.extend F.toFunctor G.toFunctor χ) m d
  · apply BimoduleFunctor.hom_ext
    exact R.comp_extend_comp F.toFunctor G.toFunctor θ.1 θ.2.1 χ hχ

end FinBimodCat

end TensorCat
