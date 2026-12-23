/-
Maps of plus complexes carry homogeneous generators to homogeneous generators.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.HatPart
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction

/-!
# The image of the homogeneous generator

A class of level zero generates the plus homology.  If a map of plus complexes is onto in homology
and its part at the level zero carries the class to the class of a homogeneous cycle, then the image
generates the plus homology of the other complex.

## Main result

* `RefinedNotions.OpenBookClass.isHomogeneousGenerator_apply`: the image.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
open HeegaardFloer.AnalyticDiagram
open scoped Polynomial

open private commute_hat_plus from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {R : Type*} [CommRing R] {G G' : Type*} [Finite G'] {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R}

/-- **The image of the homogeneous generator.** -/
theorem isHomogeneousGenerator_apply (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    {φ : (G × Flavour.plus.levels →₀ R) →ₗ[R] (G' × Flavour.plus.levels →₀ R)}
    {m : levelHomology c Flavour.plus.levels →ₗ[R[X]] levelHomology c' Flavour.plus.levels}
    (hm : InducesOnHomology φ m) (hs : Function.Surjective m)
    {m₀ : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c' Flavour.hat.levels}
    (hm₀ : InducesOnHomology (hatPart φ) m₀) {r : G → G → Prop} {r' : G' → G' → Prop}
    {g : levelHomology c Flavour.hat.levels} (hg : IsHomogeneousGenerator.model c r g)
    {v' : G' × Flavour.hat.levels →₀ R}
    (hv' : levelDifferential c' Flavour.hat.levels v' = 0)
    (he : cycleClass (commute_hat_plus hc').1 v' hv' = m₀ g)
    (hr : ∀ p ∈ v'.support, ∀ p' ∈ v'.support, r' p.1 p'.1) :
    IsHomogeneousGenerator.model c' r' (m₀ g) := by
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, -, hgen⟩ := hg
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  obtain rfl : w = hatPlus R G v := by
    simp [FurtherProofs.ContactClass.inclusion_eq_levelShift] at hvw
    exact hvw
  have hδ := hatPlus_comp_hatPart (φ := levelDifferential c' Flavour.plus.levels)
    (commute_hat_plus hc').2.eq.symm
  rw [show hatPart (levelDifferential c' Flavour.plus.levels) = levelDifferential c' _ from
    hatPart_levelMap hc'] at hδ
  have hw' : levelDifferential c' Flavour.plus.levels (hatPlus R G' v') = 0 := by
    rw [← LinearMap.comp_apply, ← hδ, LinearMap.comp_apply, hv', map_zero]
  refine ⟨⟨_, (mem_stableCycles (commute_hat_plus hc').1).2 hv'⟩,
    ⟨_, (mem_stableCycles (commute_hat_plus hc').2).2 hw'⟩, he, ?_, by simpa using hr,
    fun b => ?_⟩
  · simp [FurtherProofs.ContactClass.inclusion_eq_levelShift]
    rfl
  obtain ⟨a, rfl⟩ := hs b
  obtain ⟨k, rfl⟩ := hgen a
  refine ⟨k, (congrArg (Polynomial.C k • ·) ?_).trans (map_smul m _ _).symm⟩
  obtain ⟨h1, e1⟩ := hm.2.2 _ hw
  obtain ⟨h2, e2⟩ := hm₀.2.2 _ hv
  refine Eq.trans ?_ e1.symm
  obtain ⟨u, hu⟩ := PolynomialHomology.sub_mem_range (commute_hat_plus hc').1 (hv := hv')
    (hw := (mem_stableCycles (commute_hat_plus hc').1).1 h2) (he.trans e2)
  refine cycleClass_eq (commute_hat_plus hc').2 (hv := hw')
    (hw := (mem_stableCycles (commute_hat_plus hc').2).1 h1) ⟨hatPlus R G' u, ?_⟩
  rw [← LinearMap.comp_apply, ← hδ, LinearMap.comp_apply, hu, map_sub, ← LinearMap.comp_apply,
    hatPlus_comp_hatPart hm.2.1, LinearMap.comp_apply]

end RefinedNotions.OpenBookClass

end
