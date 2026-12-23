/-
Clusters of generators over other rings.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusteredEquiv
import Canon.Lemmas.MonopoleFloer.Levels.Coefficients

/-!
# Clusters of generators over other rings

A complex with clusters that is equivalent to others keeps its clusters and equivalences over other
rings.  So it suffices to know the counts between the generators in the other ring, for example
modulo two, in order to find the plus complex of a Heegaard diagram there.

## Main result

* `MonopoleFloer.LevelComplex.IsClustered.exists_isPlusPart_map`
-/

open Finsupp MonopoleFloer.LevelComplex

noncomputable section

namespace MonopoleFloer

variable {R R' Λ G G' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {A : Λ → ℝ} {a : ℝ}
  {lab : G → Λ} {deg : G → ℤ} {lab' : G' → Λ} {deg' : G' → ℤ} {F : (G →₀ R) →ₗ[R] (G' →₀ R)}

variable {φ} in
private theorem apply_ne_zero {g : G} {g' : G'} (h : mapEntries φ F (single g 1) g' ≠ 0) :
    F (single g 1) g' ≠ 0 := fun h0 => h (by
  rw [mapEntries_single, mapRange_apply, h0, map_zero])

theorem IsClusterMap.map {e : ℤ} (hF : IsClusterMap A a lab deg lab' deg' e F) :
    IsClusterMap A a lab deg lab' deg' e (mapEntries φ F) :=
  fun g hg g' h => hF g hg g' (apply_ne_zero h)

theorem IsFilteredMap.map (hF : IsFilteredMap A a lab lab' F) :
    IsFilteredMap A a lab lab' (mapEntries φ F) :=
  fun g hg g' h => hF g hg g' (apply_ne_zero h)

theorem IsClusterEquiv.map {δ : Module.End R (G →₀ R)} {δ' : Module.End R (G' →₀ R)}
    {F' : (G' →₀ R) →ₗ[R] (G →₀ R)} (h : IsClusterEquiv A a lab deg lab' deg' δ δ' F F') :
    IsClusterEquiv A a lab deg lab' deg' (mapEntries φ δ) (mapEntries φ δ') (mapEntries φ F)
      (mapEntries φ F') where
  isClusterMap := h.isClusterMap.map φ
  isClusterMap_inverse := h.isClusterMap_inverse.map φ
  comp_differential g hg := by
    simpa [mapEntries_single, mapEntries_mapRange] using
      congrArg (mapRange φ φ.map_zero) (h.comp_differential g hg)
  inverse_comp_differential g hg := by
    simpa [mapEntries_single, mapEntries_mapRange] using
      congrArg (mapRange φ φ.map_zero) (h.inverse_comp_differential g hg)
  exists_homotopy := by
    obtain ⟨H, hH, h⟩ := h.exists_homotopy
    refine ⟨mapEntries φ H, hH.map φ, fun g hg => ?_⟩
    simpa [mapEntries_single, mapEntries_mapRange, mapRange_sub, mapRange_add] using
      congrArg (mapRange φ φ.map_zero) (h g hg)
  exists_homotopy_inverse := by
    obtain ⟨H, hH, h⟩ := h.exists_homotopy_inverse
    refine ⟨mapEntries φ H, hH.map φ, fun g hg => ?_⟩
    simpa [mapEntries_single, mapEntries_mapRange, mapRange_sub, mapRange_add] using
      congrArg (mapRange φ φ.map_zero) (h g hg)

namespace LevelComplex

/-- **A clustered complex over another ring**: the plus complex of a Heegaard diagram belongs to it
if the counts between single generators are those of the diagram in this ring. -/
theorem IsClustered.exists_isPlusPart_map [IsDomain R'] [Fact (∀ u : R'ˣ, u * u = 1)] {N : ℕ}
    {G : Type} [Finite G] {A : G → ℝ} {c : G → G → ℤ → R'} {d : G × ℕ → ZMod N} {S : Set ℤ}
    {a η : ℝ} {K : LevelComplex N R} {lab : K.Generator → G × ℕ} {deg : K.Generator → ℤ}
    (hK : IsClustered (fun m : G × ℕ => A m.1 + m.2) d S (a + 1) η K lab deg) (hη : 0 ≤ η)
    (hd : ∀ x n, d (x, n + 1) = d (x, n) + 2)
    (hKU : IsFilteredMap (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab lab K.action)
    {B : G → Type} {lab' : ∀ x, B x → G × ℕ} {deg' : ∀ x, B x → ℤ}
    {δ' U : ∀ x, Module.End R (B x →₀ R)} (hδ' : ∀ x, IsClusterMap
      (fun m : G × ℕ => A m.1 + m.2) (a + 1) (lab' x) (deg' x) (lab' x) (deg' x) (-1) (δ' x))
    {F P' : ∀ x, (B x →₀ R) →ₗ[R] (K.Generator →₀ R)}
    {P F' : ∀ x, (K.Generator →₀ R) →ₗ[R] (B x →₀ R)}
    (hF : ∀ x, IsClusterEquiv (fun m : G × ℕ => A m.1 + m.2) (a + 1) (lab' x) (deg' x) lab deg
      (δ' x) K.differential (F x) (F' x))
    (hP : ∀ x, IsClusterEquiv (fun m : G × ℕ => A m.1 + m.2) (a + 1) lab deg (lab' x) (deg' x)
      K.differential (δ' x) (P x) (P' x)) {s : ∀ x, ℕ → B x}
    (hs : ∀ (x : G) (k : ℕ), A x + k ≤ a + 1 → lab' x (s x k) = (x, k) ∧ deg' x (s x k) = 0 ∧
      ∀ g, lab' x g = (x, k) → g = s x k) {σ : ZMod N → R'ˣ} (hσ : Function.Periodic σ 2)
    {ε : G × ℕ → R'ˣ}
    (hc : ∀ l m : G × ℕ, A l.1 + l.2 ≤ a + 1 → A m.1 + m.2 ≤ a + 1 →
      φ (P m.1 (F m.1 (single (s m.1 m.2) 1)) (s m.1 m.2) *
        P m.1 (K.differential (F l.1 (single (s l.1 l.2) 1))) (s m.1 m.2)) =
          σ (d l) * ε l * ε m * c l.1 m.1 (l.2 - m.2))
    (hU : ∀ x, IsShiftMap A (a + 1) (lab' x) (deg' x) (U x) ∧
      (∀ n : ℕ, A x + n ≤ a → φ (U x (single (s x (n + 1)) 1) (s x n)) =
        ε (x, n + 1) * ε (x, n)) ∧
      ∃ Z, IsFilteredMap (fun m : G × ℕ => A m.1 + m.2) (a + 1) (lab' x) lab Z ∧
        ∀ g, A (lab' x g).1 + (lab' x g).2 ≤ a + 1 →
          K.action (F x (single g 1)) - F x (U x (single g 1)) =
            K.differential (Z (single g 1)) + Z (δ' x (single g 1)))
    (ha : ∃ x, A x ≤ a) :
    ∃ K' : LevelComplex N R', (∀ q, IsClose S q η (K.map φ) K') ∧
      ∃ w, IsPlusPart A c d S a η (K'.twist hσ) w ε := by
  refine IsClustered.exists_isPlusPart_of_isShiftMap (K := K.map φ) (lab := lab) (deg := deg)
    ⟨hK.degree_eq, hK.abs_level_sub_le, hK.lt_level, hK.isClusterMap.map φ⟩ hη hd (hKU.map φ)
    (δ' := fun x => mapEntries φ (δ' x)) (U := fun x => mapEntries φ (U x))
    (fun x => (hδ' x).map φ) (fun x => (hF x).map φ) (fun x => (hP x).map φ) hs hσ
    (fun l m hl hm => ?_) (fun x => ?_) ha
  · rw [← hc l m hl hm, map_mul]
    change mapEntries φ (P m.1) (mapEntries φ (F m.1) (single (s m.1 m.2) 1)) (s m.1 m.2) *
      mapEntries φ (P m.1) (mapEntries φ K.differential (mapEntries φ (F l.1)
        (single (s l.1 l.2) 1))) (s m.1 m.2) = _
    simp only [mapEntries_single, mapEntries_mapRange, mapRange_apply]
  · obtain ⟨h1, h2, Z, hZ, h3⟩ := hU x
    refine ⟨fun g hg g' h => h1 g hg g' (apply_ne_zero h), fun n hn => ?_, mapEntries φ Z,
      hZ.map φ, fun g hg => ?_⟩
    · rw [mapEntries_single, mapRange_apply, h2 n hn]
    · change mapEntries φ K.action (mapEntries φ (F x) (single g 1)) -
        mapEntries φ (F x) (mapEntries φ (U x) (single g 1)) =
          mapEntries φ K.differential (mapEntries φ Z (single g 1)) +
            mapEntries φ Z (mapEntries φ (δ' x) (single g 1))
      simpa [mapEntries_single, mapEntries_mapRange, mapRange_sub, mapRange_add] using
        congrArg (mapRange φ φ.map_zero) (h3 g hg)

end LevelComplex

end MonopoleFloer
