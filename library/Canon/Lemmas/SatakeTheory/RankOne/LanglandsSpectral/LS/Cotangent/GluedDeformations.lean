import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationGluing
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationZero
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.GluedLinear

/-!
# The groups of deformations of a glued point

Let the points of a prestack `Y` be glued from those of `X` and `U` over `V`, and let the
deformations of a point over `K` in each of the three have tensor products as components and as
loops on vector spaces, and only one component on suspended ones for `X` and `U`.  Then the
deformations in `Y` have the maps out of duals of finite-dimensional kernels and cokernels as
components and loops.

## Main results

* `LanglandsSpectral.hasLinearComponents_deformations_suspended`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open SSet (overFibreMap IsLocalAlong)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

variable (K) in
/-- The constant simplicial modules. -/
abbrev constModules : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K) :=
  Functor.const SimplexCategoryᵒᵖ

/-- A section of a left fibration over simplicial modules. -/
abbrev ModuleSection (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) :
    Type (u + 1) :=
  Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D

/-- Identifications of the loops at every section with a tensor product. -/
abbrev LoopComponents (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))
    (T : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)) (N : ModuleCat.{u} K) :
    Type (u + 1) :=
  ∀ (t : ModuleSection D) (V : ModuleCat.{u} K),
    TensorProduct K N V ≃ SSet.π₀ (objectFibre (pathFibreProduct t t) (T.obj V))

variable {Y X U W : Prestack k} {σ : Y.points _⦋0⦌} {σX : X.points _⦋0⦌}
  {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj}
  (h : a ≫ f = c ≫ g)
  (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
  (ha : a.left.app _ σ = σX) (hc : c.left.app _ σ = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσ : Y.proj.app _ σ = pointVertex K)

include h ha hc hf hg in
/-- Sections of the three parts induced by one section have one image. -/
theorem section_comp_deformationsMap (t : ModuleSection (deformationsOver K Y σ)) :
    (t ≫ deformationsMap (K := K) c hc) ≫ deformationsMap g hg =
      (t ≫ deformationsMap a ha) ≫ deformationsMap f hf := by
  rw [Category.assoc, Category.assoc, deformationsMap_square h ha hc hf hg]

variable {M₁ M₂ M : ModuleCat.{u} K} {σ₁ : M₁ ⟶ M} {σ₂ : M₂ ⟶ M}

include h hlift ha hc hf hg hσ in
/-- **The components on suspended vector spaces.** -/
theorem hasLinearComponents_deformations_suspended (hK : IsField K)
    (hX₀ : ∀ V, Subsingleton 
      (SSet.π₀ (objectFibre (deformationsOver K X σX) ((suspendedModules K).obj V))))
    (hU₀ : ∀ V, Subsingleton 
      (SSet.π₀ (objectFibre (deformationsOver K U σU) ((suspendedModules K).obj V))))
    {ψ₁ : LoopComponents (deformationsOver K X σX) (suspendedModules K) M₁}
    {ψ₂ : LoopComponents (deformationsOver K U σU) (suspendedModules K) M₂}
    {ψ : LoopComponents (deformationsOver K W σW) (suspendedModules K) M}
    (hψ : ∀ t, IsTensorComponents (suspendedModules K) M (ψ t))
    (hσ₁ : ∀ t t' (e : t ≫ deformationsMap f hf = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap f hf) e) σ₁ (ψ₁ t) (ψ t'))
    (hσ₂ : ∀ t t' (e : t ≫ deformationsMap g hg = t'),
      IsTensorComponentsMap (loopsMap (deformationsMap g hg) e) σ₂ (ψ₂ t) (ψ t'))
    [Module.Finite K (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom))] :
    HasLinearComponents (deformationsOver K Y σ) (suspendedModules K) (ModuleCat.of K
      (Module.Dual K (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom)))) := by
  have hσX := proj_app_map ha hσ
  obtain ⟨t⟩ := exists_deformationsSection hσ
  exact hasLinearComponents_of_connected (deformationsMap_square h ha hc hf hg)
    (fun V => isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ _)
    (leftFibrations_deformationsOver hσ) (leftFibrations_deformationsOver hσX)
    (leftFibrations_deformationsOver (proj_app_map hc hσ))
    (leftFibrations_deformationsOver (proj_app_map hf hσX))
    (s := t) rfl rfl rfl (section_comp_deformationsMap h ha hc hf hg t) hK hX₀ hU₀
    (hψ _) (hσ₁ _ _ rfl) (hσ₂ _ _ (section_comp_deformationsMap h ha hc hf hg t))

end SatakeTheory.RankOne.LanglandsSpectral

end
