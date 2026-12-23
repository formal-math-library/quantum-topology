/-
Invariants on graphs with multiplied colours of coupons.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Inverse.Rescale
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.General

/-!
# Coupons with multiplied colours

The colours of a ribbon graph change along identities when only the colours of its coupons are
multiplied by scalars, so an invariant is multiplied by their product.

## Main results

* `StandardForms.SkeinBaseChange.map_eq_prod_smul_of_scaled`: coupons with multiplied colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB LatticeConjectures.Skein
open scoped ContDiff Manifold

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {θ : 𝟭 C ≅ 𝟭 C} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- **Coupons with multiplied colours.** An invariant takes on a graph whose coupons have the
colours of a second one times scalars the product of the scalars times its value there. -/
theorem map_eq_prod_smul_of_scaled {W : Type*} [AddCommGroup W] [Module k W]
    {f : InManifold C o → W} (hθ : TensorCat.IsRibbon θ) (hf : IsRegionInvariant k θ univ f)
    (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose) (hN : shapePoints S ⊆ N)
    (g : ∀ c, S.graph.baseColour S.colouring.ribbon c false ⟶
      S.graph.baseColour S.colouring.ribbon c true)
    (a : Fin S.graph.coupons → k) (ha : ∀ c, S.colouring.coupon c = a c • g c)
    {T T' : InManifold C o} (hT : T.figure = Figure.image I ψ (shapeFigure S))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure
      (Shape.mk S.graph ⟨S.colouring.ribbon, g⟩ S.strand S.framing S.plaque))) :
    f T = (∏ c, a c) • f T' := by
  have h := prod_smul_eq_recolour hθ hf hψ hS hN ⟨S.colouring.ribbon, g⟩
    (fun r => 𝟙 (S.colouring.ribbon r)) (fun r => 𝟙 (S.colouring.ribbon r)) (fun _ => (1 : k))
    (fun r => by simp) (fun r => by simp) (fun r x y hxy => by simpa using hxy) a
    (fun c => by
      rw [baseMap_id, baseMap_id]
      exact ((Category.id_comp _).trans (Category.comp_id _)).trans (ha c)) hT hT'
  simpa using h

end StandardForms.SkeinBaseChange

end
