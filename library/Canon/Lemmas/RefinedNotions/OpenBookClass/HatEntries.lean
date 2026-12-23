/-
The entries of maps of hat complexes.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeadingCycle
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.HomogeneousGenerator

/-!
# The entries of maps of hat complexes

Only the coefficients at zero matter for maps of hat complexes, and the hat differential squares to
zero when that of the plus complex does.  A chain of some of the generators is mapped as before,
when these have no arrows to the others.

## Main results

* `RefinedNotions.levelMap_hat_single`: the entries.
* `RefinedNotions.levelDifferential_hat_eq_zero`: square zero.
* `RefinedNotions.mapDomain_apply_of_closed`: chains of some of the generators.
-/

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions

variable {R : Type*} [CommRing R] {G Y : Type*}

/-- **The entries** of a map of hat complexes. -/
theorem levelMap_hat_single [Finite Y] (f : G → Y → ℤ → R) (x : G × Flavour.hat.levels)
    (y : Y × Flavour.hat.levels) :
    levelMap f Flavour.hat.levels (single x 1) y = f x.1 y.1 0 := by
  obtain ⟨x, i, hi⟩ := x
  obtain ⟨y, k, hk⟩ := y
  obtain rfl : i = 0 := hi
  obtain rfl : k = 0 := hk
  exact (levelMap_single_apply (fun _ _ _ _ => (Set.finite_singleton (0 : ℤ)).subset fun k hk =>
    hk.1) x _ 1 y _).trans (by rw [one_mul]; rfl)

/-- **The entries** of a hat differential. -/
theorem levelDifferential_hat_single [Finite G] (κ : G → G → ℤ → R)
    (x x' : G × Flavour.hat.levels) :
    levelDifferential κ Flavour.hat.levels (single x 1) x' = κ x.1 x'.1 0 :=
  levelMap_hat_single κ x x'

/-- **The hat differential squares to zero** when that of the plus complex does. -/
theorem levelDifferential_hat_eq_zero [Finite G] {κ : G → G → ℤ → ℤ}
    (hneg : ∀ x y n, n < 0 → κ x y n = 0)
    (h : levelDifferential κ Flavour.plus.levels ∘ₗ levelDifferential κ Flavour.plus.levels = 0)
    (v : G × Flavour.hat.levels →₀ ℤ) :
    levelDifferential κ Flavour.hat.levels (levelDifferential κ Flavour.hat.levels v) = 0 := by
  have h0 : hatPlus G (levelDifferential κ Flavour.hat.levels
      (levelDifferential κ Flavour.hat.levels v)) = 0 := by
    rw [hatPlus_levelDifferential hneg, hatPlus_levelDifferential hneg]
    exact LinearMap.congr_fun h _
  refine Finsupp.ext fun ⟨x, k, hk⟩ => ?_
  obtain rfl : k = 0 := hk
  have := DFunLike.congr_fun h0 (x, ⟨0, le_refl (0 : ℤ)⟩)
  rwa [hatPlus_apply, dif_pos (show (0 : ℤ) ∈ Flavour.hat.levels from rfl)] at this

/-- **Chains of some of the generators**, with no arrows to the others. -/
theorem mapDomain_apply_of_closed {X Y Z W : Type*} {i : X → Z} {j : Y → W}
    (hj : Function.Injective j) {A : (X →₀ R) →ₗ[R] (Y →₀ R)} {A' : (Z →₀ R) →ₗ[R] (W →₀ R)}
    (hA : ∀ x y, A (single x 1) y = A' (single (i x) 1) (j y))
    (h : ∀ x, ∀ z ∉ Set.range j, A' (single (i x) 1) z = 0) (v : X →₀ R) :
    (A v).mapDomain j = A' (v.mapDomain i) := by
  refine LinearMap.congr_fun (show lmapDomain R R j ∘ₗ A = A' ∘ₗ lmapDomain R R i from
    lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)) v
  simp only [LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
  by_cases hz : z ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hz
    rw [mapDomain_apply hj, hA]
  · rw [mapDomain_of_notMem_range _ _ hz, h x z hz]

end RefinedNotions

end
