/-
Isomorphisms of hat groups over the integers are injective modulo two.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.InjectiveHat
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.LiftedMap

/-!
# Isomorphisms of hat groups over the integers

A map of hat complexes over the integers that is an isomorphism on homology is injective on the
homology modulo two: a cycle modulo two whose image is a boundary comes from a chain over the
integers, which becomes a cycle with trivial image after a doubled chain is taken away.

## Main result

* `RefinedNotions.ClosedTwist.injective_of_bijective`: the statement.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels RefinedNotions.OpenBookClass
open HeegaardFloer.AnalyticDiagram HeegaardFloer.PolynomialHomology
open ContactCurves.CobordismReduction FurtherProofs.ContactClass
open scoped Polynomial

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {G G' : Type*} {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}
  {c₂' : G' → G' → ℤ → ZMod 2} {f : G → G' → ℤ → ℤ} {f₂ : G → G' → ℤ → ZMod 2}

/-- Every chain modulo two is a reduction. -/
theorem mapTwo_surjective {α : Type*} : Function.Surjective (mapTwo α) :=
  Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective

/-- The differential of the hat complex squares to zero when that of the plus complex does. -/
theorem hatDifferential_comp_self {R : Type*} [CommRing R] {d : G → G → ℤ → R} [Finite G]
    (hd : ∀ x y n, n < 0 → d x y n = 0)
    (hsq : levelDifferential d Flavour.plus.levels ∘ₗ levelDifferential d Flavour.plus.levels = 0) :
    levelDifferential d Flavour.hat.levels ∘ₗ levelDifferential d Flavour.hat.levels = 0 :=
  LinearMap.ext fun v => injective_hatPlus (by
    rw [LinearMap.comp_apply, hatPlus_levelDifferential hd, hatPlus_levelDifferential hd,
      ← LinearMap.comp_apply, hsq, LinearMap.zero_apply, LinearMap.zero_apply, map_zero])

/-- **An isomorphism of hat homology over the integers** is injective modulo two. -/
theorem injective_of_bijective [Finite G] [Finite G'] (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (hc' : ∀ x y n, (c' x y n : ZMod 2) = c₂' x y n) (hf : ∀ x y, (f x y 0 : ZMod 2) = f₂ x y 0)
    (hsq : levelDifferential c Flavour.hat.levels ∘ₗ levelDifferential c Flavour.hat.levels = 0)
    (hsq' : levelDifferential c' Flavour.hat.levels ∘ₗ levelDifferential c' Flavour.hat.levels = 0)
    {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m) (hb : Function.Bijective m)
    {m₂ : levelHomology c₂ Flavour.hat.levels →ₗ[(ZMod 2)[X]] levelHomology c₂' Flavour.hat.levels}
    (hm₂ : InducesOnHomology (levelMap f₂ Flavour.hat.levels) m₂) : Function.Injective m₂ := by
  have h2 := smul_right_injective (G × Flavour.hat.levels →₀ ℤ) (two_ne_zero' ℤ)
  have h2' := smul_right_injective (G' × Flavour.hat.levels →₀ ℤ) (two_ne_zero' ℤ)
  have hfδ := LinearMap.congr_fun hm.1
  have hδδ := LinearMap.congr_fun hsq
  have hδδ' := LinearMap.congr_fun hsq'
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hfδ hδδ hδδ'
  have hC := commute_lowerLevel_hat c
  have hC' := commute_lowerLevel_hat c'
  -- the kernel and the image of the map in terms of cycles
  have hker : ∀ v, levelDifferential c _ v = 0 → ∀ t, levelMap f _ v = levelDifferential c' _ t →
      ∃ z, levelDifferential c _ z = v := fun v hv t ht => by
    obtain ⟨h1, e⟩ := hm.2.2 v ((mem_stableCycles hC).2 hv)
    refine (cycleClass_eq_zero hC (hv := hv)).1 (hb.1 (e.trans ?_))
    exact ((cycleClass_eq_zero hC' (hv := (mem_stableCycles hC').1 h1)).2 ⟨t, ht.symm⟩).trans
      (map_zero m).symm
  have hsurj : ∀ r, levelDifferential c' _ r = 0 → ∃ q s, levelDifferential c _ q = 0 ∧
      r = levelMap f _ q + levelDifferential c' _ s := fun r hr => by
    obtain ⟨x, hx⟩ := hb.2 (cycleClass hC' r hr)
    obtain ⟨q, hq, rfl⟩ := exists_cycleClass_eq hC x
    obtain ⟨h1, e⟩ := hm.2.2 q ((mem_stableCycles hC).2 hq)
    obtain ⟨s, hs⟩ := PolynomialHomology.sub_mem_range hC' (hv := hr)
      (hw := (mem_stableCycles hC').1 h1) (hx.symm.trans e)
    exact ⟨q, s, hq, by rw [hs, add_sub_cancel]⟩
  refine (injective_iff_map_eq_zero m₂).2 fun y hy => ?_
  obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq (commute_lowerLevel_hat c₂) y
  obtain ⟨v, rfl⟩ := mapTwo_surjective w
  -- a lift of the cycle, whose boundary and image are known up to doubled chains
  obtain ⟨u, hu⟩ := exists_eq_two_smul (v := levelDifferential c _ v)
    ((mapTwo_levelDifferential hc v).trans hw)
  obtain ⟨h1, e⟩ := hm₂.2.2 _ ((mem_stableCycles (commute_lowerLevel_hat c₂)).2 hw)
  obtain ⟨t, ht⟩ := (cycleClass_eq_zero (commute_lowerLevel_hat c₂')
    (hv := (mem_stableCycles (commute_lowerLevel_hat c₂')).1 h1)).1 (e.symm.trans hy)
  obtain ⟨t, rfl⟩ := mapTwo_surjective t
  obtain ⟨r, hr⟩ := exists_eq_two_smul (v := levelMap f _ v - levelDifferential c' _ t) (by
    rw [map_sub, mapTwo_levelMap_hat hf, mapTwo_levelDifferential hc', ht, sub_self])
  have hu0 : levelDifferential c _ u = 0 := h2 (by
    simp only [smul_zero]
    rw [← map_smul, ← hu, hδδ])
  have hfu : levelMap f _ u = levelDifferential c' _ r := h2' (by
    simp only
    rw [← map_smul, ← map_smul, ← hu, ← hr, hfδ, map_sub, hδδ', sub_zero])
  obtain ⟨p, hp⟩ := hker u hu0 r hfu
  obtain ⟨q, s, hq, hqs⟩ := hsurj (r - levelMap f _ p) (by
    rw [map_sub, ← hfδ, hp, hfu, sub_self])
  obtain ⟨z, hz⟩ := hker (v - (2 : ℤ) • p - (2 : ℤ) • q) (by
    rw [map_sub, map_sub, map_smul, map_smul, hp, hq, hu, smul_zero, sub_zero, sub_self])
    (t + (2 : ℤ) • s) (by
      rw [map_sub, map_sub, map_smul, map_smul, map_add, map_smul, sub_eq_iff_eq_add.1 hr,
        sub_eq_iff_eq_add.1 hqs]
      module)
  refine (cycleClass_eq_zero _ (hv := hw)).2 ⟨mapTwo _ z, ?_⟩
  have h3 : ∀ x : G × Flavour.hat.levels →₀ ℤ, mapTwo _ ((2 : ℤ) • x) = 0 := fun x => by
    rw [two_smul, map_add]
    exact Finsupp.ext fun b => CharTwo.add_self_eq_zero _
  rw [← mapTwo_levelDifferential hc, hz, map_sub, map_sub, h3, h3, sub_zero, sub_zero]

end RefinedNotions.ClosedTwist

end
