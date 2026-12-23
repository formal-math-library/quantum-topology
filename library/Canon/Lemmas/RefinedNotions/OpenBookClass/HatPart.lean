/-
The part at the level zero of a map of plus complexes.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.LevelMap.Restriction
import Canon.Lemmas.FloerTheory.VertexSequences

/-!
# The hat part of a map of plus complexes

The hat complex is the kernel of `U` on the plus complex.  So a map of plus complexes that commutes
with `U` restricts to the hat complexes, and so do homotopies of such maps.  A map that is given by
coefficients restricts to the map with the same coefficients.

## Main definition

* `RefinedNotions.OpenBookClass.hatPart φ`: the part of the map `φ` at the level zero.

## Main results

* `RefinedNotions.OpenBookClass.hatPlus_comp_hatPart`: it is the restriction.
* `RefinedNotions.OpenBookClass.hatPart_levelMap`: maps with coefficients.
* `RefinedNotions.OpenBookClass.areEquivariantlyHomotopic_hatPart`: homotopies.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FloerTheory.VertexSequences (levelShift levelShift_apply)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

open Classical in
/-- The coordinates of a chain shifted twice. -/
private theorem levelShift_levelShift_apply {L L' L'' : Set ℤ} (e e' : ℤ) (v : G × L →₀ R) (x : G)
    (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  rw [levelShift_apply]
  by_cases h : (k : ℤ) - e' ∈ L'
  · rw [dif_pos h, if_pos h]
    exact levelShift_apply e v x ⟨(k : ℤ) - e', h⟩
  · rw [dif_neg h, if_neg h]

/-- Multiplication by `U` is the shift of the levels by `-1`. -/
private theorem lowerLevel_eq {L : Set ℤ} : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- The levels of the hat and plus flavours are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨⟨0, fun i (hi : i = 0) => hi.ge⟩, ⟨0, fun i (hi : 0 ≤ i) => hi⟩⟩

variable (R G) in
/-- The inclusion of the level zero. -/
abbrev hatPlus : (G × Flavour.hat.levels →₀ R) →ₗ[R] (G × Flavour.plus.levels →₀ R) :=
  levelShift R G 0 Flavour.hat.levels Flavour.plus.levels

/-- **The part at the level zero** of a map of chains with levels from zero on. -/
def hatPart (φ : (G × Flavour.plus.levels →₀ R) →ₗ[R] (G' × Flavour.plus.levels →₀ R)) :
    (G × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R) :=
  levelShift R G' 0 Flavour.plus.levels Flavour.hat.levels ∘ₗ φ ∘ₗ hatPlus R G

/-- The level zero, included and read again. -/
theorem levelShift_hatPlus (v : G × Flavour.hat.levels →₀ R) :
    levelShift R G 0 Flavour.plus.levels Flavour.hat.levels (hatPlus R G v) = v := by
  classical
  refine Finsupp.ext fun ⟨x, k⟩ => (levelShift_levelShift_apply ..).trans ?_
  have hk : (k : ℤ) = 0 := k.2
  refine (if_pos (show (0 : ℤ) ≤ (k : ℤ) - 0 by omega)).trans
    ((dif_pos (show (k : ℤ) - 0 - 0 = 0 by omega)).trans (congrArg (fun i => v (x, i)) ?_))
  exact Subtype.ext (show (k : ℤ) - 0 - 0 = k by omega)

/-- The level zero is the kernel of the variable. -/
theorem range_hatPlus : LinearMap.range (hatPlus R G) =
    LinearMap.ker (lowerLevel R G Flavour.plus.levels) := by
  rw [lowerLevel_eq]
  exact FloerTheory.VertexSequences.range_levelShift_zero fun i hi => by
    have hi : 0 ≤ i := hi
    show 0 ≤ i + -1 ↔ ¬ i = 0
    omega

variable {φ ψ : (G × Flavour.plus.levels →₀ R) →ₗ[R] (G' × Flavour.plus.levels →₀ R)}

/-- **The restriction to the kernels of the variables.** -/
theorem hatPlus_comp_hatPart (hφ : φ ∘ₗ lowerLevel R G Flavour.plus.levels =
    lowerLevel R G' Flavour.plus.levels ∘ₗ φ) :
    hatPlus R G' ∘ₗ hatPart φ = φ ∘ₗ hatPlus R G := by
  refine LinearMap.ext fun v => ?_
  have h1 : lowerLevel R G _ (hatPlus R G v) = 0 :=
    LinearMap.mem_ker.1 (range_hatPlus.le ⟨v, rfl⟩)
  obtain ⟨w, hw⟩ := range_hatPlus.ge (LinearMap.mem_ker.2
    ((LinearMap.congr_fun hφ _).symm.trans ((congrArg φ h1).trans (map_zero φ))))
  exact (congrArg (hatPlus R G' ∘ levelShift R G' 0 _ _) hw.symm).trans
    ((congrArg (hatPlus R G') (levelShift_hatPlus w)).trans hw)

/-- Composites. -/
theorem hatPart_comp (hφ : φ ∘ₗ lowerLevel R G Flavour.plus.levels =
      lowerLevel R G' Flavour.plus.levels ∘ₗ φ)
    (χ : (G' × Flavour.plus.levels →₀ R) →ₗ[R] (G'' × Flavour.plus.levels →₀ R)) :
    hatPart (χ ∘ₗ φ) = hatPart χ ∘ₗ hatPart φ := by
  refine LinearMap.ext fun v => congrArg (levelShift R G'' 0 _ _ ∘ χ) ?_
  exact (LinearMap.congr_fun (hatPlus_comp_hatPart hφ) v).symm

/-- The identity. -/
theorem hatPart_id : hatPart (LinearMap.id : (G × Flavour.plus.levels →₀ R) →ₗ[R] _) =
    LinearMap.id :=
  LinearMap.ext levelShift_hatPlus

/-- **Maps with coefficients** restrict to those with the same coefficients. -/
theorem hatPart_levelMap [Finite G'] {c : G → G' → ℤ → R} (hc : ∀ x y n, n < 0 → c x y n = 0) :
    hatPart (levelMap c Flavour.plus.levels) = levelMap c Flavour.hat.levels := by
  have h := FloerTheory.LevelMap.levelShift_levelMap (L := Flavour.hat.levels)
    (L' := Flavour.plus.levels) (isSummable_of_bddBelow hc bddBelow_levels.1)
    (isSummable_of_bddBelow hc bddBelow_levels.2) hc 0 fun i hi k hk => by
      have hi : i = 0 := hi
      have hk : 0 ≤ k := hk
      show (k - 0 = 0 ↔ 0 ≤ i + 0) ∨ i + 0 < k
      omega
  refine LinearMap.ext fun v => Eq.trans ?_ (levelShift_hatPlus _)
  exact congrArg (levelShift R G' 0 _ _) (LinearMap.congr_fun h v).symm

/-- The variable is zero on the level zero. -/
theorem lowerLevel_hat : lowerLevel R G Flavour.hat.levels = 0 := by
  classical
  rw [lowerLevel_eq]
  refine LinearMap.ext fun v => Finsupp.ext fun ⟨x, k⟩ => ?_
  have hk : (k : ℤ) = 0 := k.2
  exact (levelShift_apply (-1) v x k).trans (dif_neg (show ¬ (k : ℤ) - -1 = 0 by omega))

/-- The differential of the plus complex commutes with the variable. -/
private theorem levelDifferential_comp_lowerLevel [Finite G] {c : G → G → ℤ → R}
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    levelDifferential c Flavour.plus.levels ∘ₗ lowerLevel R G Flavour.plus.levels =
      lowerLevel R G Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels := by
  have h := FloerTheory.LevelMap.levelShift_levelMap (L := Flavour.plus.levels)
    (L' := Flavour.plus.levels) (isSummable_of_bddBelow hc bddBelow_levels.2)
    (isSummable_of_bddBelow hc bddBelow_levels.2) hc (-1) fun i hi k hk => by
      have hi : 0 ≤ i := hi
      have hk : 0 ≤ k := hk
      show (0 ≤ k - -1 ↔ 0 ≤ i + -1) ∨ i + -1 < k
      omega
  rw [lowerLevel_eq]
  exact h.symm

section Complexes

variable [Finite G] [Finite G'] {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
  (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)

include hc hc'

/-- **Chain maps** restrict to chain maps. -/
theorem isEquivariantChainMap_hatPart (hφ : IsEquivariantChainMap (lowerLevel R G _)
      (levelDifferential c Flavour.plus.levels) (lowerLevel R G' _)
      (levelDifferential c' Flavour.plus.levels) φ) :
    IsEquivariantChainMap (lowerLevel R G _) (levelDifferential c Flavour.hat.levels)
      (lowerLevel R G' _) (levelDifferential c' Flavour.hat.levels) (hatPart φ) := by
  refine ⟨by rw [lowerLevel_hat, lowerLevel_hat, LinearMap.comp_zero, LinearMap.zero_comp], ?_⟩
  have h1 := hatPart_comp (φ := levelDifferential c Flavour.plus.levels)
    (levelDifferential_comp_lowerLevel hc) φ
  have h2 := hatPart_comp hφ.1 (levelDifferential c' Flavour.plus.levels)
  have e1 : hatPart (levelDifferential c Flavour.plus.levels) = levelDifferential c _ :=
    hatPart_levelMap hc
  have e2 : hatPart (levelDifferential c' Flavour.plus.levels) = levelDifferential c' _ :=
    hatPart_levelMap hc'
  rw [← e1, ← e2, ← h1, ← h2, hφ.2]

/-- **Homotopic maps** have homotopic restrictions. -/
theorem areEquivariantlyHomotopic_hatPart (h : AreEquivariantlyHomotopic (lowerLevel R G _)
      (levelDifferential c Flavour.plus.levels) (lowerLevel R G' _)
      (levelDifferential c' Flavour.plus.levels) φ ψ) :
    AreEquivariantlyHomotopic (lowerLevel R G _) (levelDifferential c Flavour.hat.levels)
      (lowerLevel R G' _) (levelDifferential c' Flavour.hat.levels) (hatPart φ) (hatPart ψ) := by
  obtain ⟨hφ, hψ, H, hH, e⟩ := h
  refine ⟨isEquivariantChainMap_hatPart hc hc' hφ, isEquivariantChainMap_hatPart hc hc' hψ,
    hatPart H, by rw [lowerLevel_hat, lowerLevel_hat, LinearMap.comp_zero, LinearMap.zero_comp], ?_⟩
  have h1 := hatPart_comp (φ := levelDifferential c Flavour.plus.levels)
    (levelDifferential_comp_lowerLevel hc) H
  have h2 := hatPart_comp hH (levelDifferential c' Flavour.plus.levels)
  have e1 : hatPart (levelDifferential c Flavour.plus.levels) = levelDifferential c _ :=
    hatPart_levelMap hc
  have e2 : hatPart (levelDifferential c' Flavour.plus.levels) = levelDifferential c' _ :=
    hatPart_levelMap hc'
  rw [← e1, ← e2, ← h1, ← h2]
  refine LinearMap.ext fun v => (map_sub (levelShift R G' 0 _ _) _ _).symm.trans
    (Eq.trans (congrArg _ (LinearMap.congr_fun e _)) (map_add (levelShift R G' 0 _ _) _ _))

end Complexes

end RefinedNotions.OpenBookClass

end
