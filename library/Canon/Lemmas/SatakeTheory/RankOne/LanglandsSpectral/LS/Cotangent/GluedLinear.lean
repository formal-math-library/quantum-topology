import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedBoundary
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations

/-!
# Gluings with linear components

A gluing of left fibrations over simplicial modules whose parts have tensor products as components
has the maps out of a module as components when the cokernel of the maps of loops and the kernel
of the maps of components are finite-dimensional.

## Main results

* `LanglandsSpectral.hasLinearComponents_of_connected`: when the first two parts are connected.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct
open HigherCat (IsHomotopyPullback)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {T : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)}
  {D X U W : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

variable {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W} (h : a ≫ f = c ≫ g)
  (hsq : ∀ V : ModuleCat.{u} K, IsHomotopyPullback (overFibreMap a (LanglandsSpectral.objectVertex
    (T.obj V))) (overFibreMap c (LanglandsSpectral.objectVertex (T.obj V))) (overFibreMap f
    (LanglandsSpectral.objectVertex (T.obj V))) (overFibreMap g (LanglandsSpectral.objectVertex
    (T.obj V)))) (hD : leftFibrations D.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
  (hW : leftFibrations W.hom)
  {s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D}
  {tX : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ X}
  {tU : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ U}
  {tW : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ W}
  (ha : s ≫ a = tX) (hc : s ≫ c = tU) (hf : tX ≫ f = tW) (hg : tU ≫ g = tW)
  {N₁ N₂ N : ModuleCat.{u} K}
  {ψ₁ : ∀ V : ModuleCat.{u} K, N₁ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tX tX) (T.obj V))}
  {ψ₂ : ∀ V : ModuleCat.{u} K, N₂ ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tU tU) (T.obj V))}
  {ψ : ∀ V : ModuleCat.{u} K, N ⊗[K] V ≃ SSet.π₀ (objectFibre (pathFibreProduct tW tW) (T.obj V))}
  {ρ₁ : N₁ ⟶ N} {ρ₂ : N₂ ⟶ N}

include h hsq hD hX hU hW ha hc hf hg in
/-- **Over connected parts the components are the boundary.** -/
theorem hasLinearComponents_of_connected (hK : IsField K)
    (hX₀ : ∀ V : ModuleCat.{u} K, Subsingleton (SSet.π₀ (objectFibre X (T.obj V))))
    (hU₀ : ∀ V : ModuleCat.{u} K, Subsingleton (SSet.π₀ (objectFibre U (T.obj V))))
    (hψ : IsTensorComponents T N ψ) (hρ₁ : IsTensorComponentsMap (loopsMap f hf) ρ₁ ψ₁ ψ)
    (hρ₂ : IsTensorComponentsMap (loopsMap g hg) ρ₂ ψ₂ ψ)
    [Module.Finite K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom))] :
    HasLinearComponents D T (ModuleCat.of K
      (Module.Dual K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)))) := by
  obtain ⟨ι, hι, hinj, hrange, -⟩ := exists_natural_boundary_of_gluing h hsq hD hX hU hW ha hc hf hg
    hψ hρ₁ hρ₂
  obtain ⟨e, he⟩ := exists_natural_tensor_equiv_hom_dual hK
    (ModuleCat.of K (N ⧸ LinearMap.range (ρ₁.hom.coprod ρ₂.hom)))
  have hbij : ∀ V, Function.Bijective (ι V) := fun V => ⟨hinj V, fun z =>
    (hrange V z).2 ⟨(hX₀ V).elim _ _, (hU₀ V).elim _ _⟩⟩
  refine ⟨fun V => (e V).toEquiv.symm.trans (Equiv.ofBijective _ (hbij V)),
    fun V V' r l x x' hx hxx' => ?_⟩
  refine (componentsFunctor_map_mk hD (T.map r) hxx').symm.trans
    ((congrArg ((componentsFunctor hD).map (T.map r)) hx).trans
      ((hι V V' r _).trans (congrArg (ι V') ?_)))
  refine ((e V').symm_apply_eq.2 ?_).symm
  exact ((he V V' r _).trans (congrArg (· ≫ r) ((e V).apply_symm_apply l))).symm

end SatakeTheory.RankOne.LanglandsSpectral

end
