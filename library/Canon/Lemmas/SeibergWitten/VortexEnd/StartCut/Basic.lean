/-
First lemmas: variations where a current is simple.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexEnd.NearTubeField
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPartition

/-!
# Variations where a current is simple: first lemmas

## Main results

* `SeibergWitten.VortexEnd.exists_pathMean_le_of_isTubeStart`: the estimate in the tubes.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial Topology
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {κ S₀ : ℝ} {f : ℂ → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi)) ∧
    ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i))

section Tubes

include hu hu0 hκ hT hk hν ha ha'

/-- **The estimate in the tubes** for the fields of a start, for the linearised equations if the
rates of the sheets are no resonances, and for their adjoint. -/
theorem exists_pathMean_le_of_isTubeStart [Finite ι] {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hr : s = 1 → ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S₀ (a i)) ∧
      (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S₀ (a' i))) :
    ∃ K S₁ ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ {S l r δ M ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, S₁ ≤ S → 1 ≤ ρ → 0 ≤ δ →
      (∀ i, 4 * r < (T i).radius) → IsTubeStart he u T k m m' ν κ ρ S l r δ ε M a a' A φ →
        ∀ (i : ι) (j : Fin 3), 1 < ![m i, k i, m' i] j →
          ∀ V : ℝ → Y → SpinorPair, IsTestField (tubeParts (T i) S l r j) V →
            pathMean e V ≤ K * (pathMean e (pathHessian he u s A φ V) + δ * pathMean e V) := by
  have h (i : ι) (j : Fin 3) : ∃ K S₁ ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ (1 < ![m i, k i, m' i] j →
      ∀ {S l r δ ε' M ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, S₁ ≤ S → ε' ≤ ε → 1 ≤ ρ → 0 ≤ δ →
        4 * r < (T i).radius → IsTubeStart he u T k m m' ν κ ρ S l r δ ε' M a a' A φ →
          ∀ V : ℝ → Y → SpinorPair, IsTestField (tubeParts (T i) S l r j) V →
            pathMean e V ≤ K * (pathMean e (pathHessian he u s A φ V) + δ * pathMean e V)) := by
    have hr0 := (T i).radius_pos
    fin_cases j
    · by_cases hi : 1 < m i
      · obtain ⟨h1, h2⟩ := hν i (.inl hi)
        obtain ⟨K, S₁, ε, hK, hε, -, h3⟩ := IsSheets.exists_pathMean_le_of_isNearTubeField hu hu0 hs
          hκ (hT i) h2 h1 (S₀ := S₀) (ς := -1) (.inr rfl) (a := a i) (by
            rw [neg_one_mul]
            exact ha i hi) (by
            rw [neg_one_mul]
            exact fun h => (hr h i).1 hi)
        refine ⟨K, S₁, ε, hK, hε, fun _ S l r δ ε' M ρ A φ hS hε' hρ hδ hr4 hst V hV => ?_⟩
        obtain ⟨g, hg, hgv, hg'⟩ := hst.exists_left i hi
        refine h3 ρ S (2 / 3 * (T i).radius) δ M g A φ V hρ hS
            (mul_le_of_le_one_left hr0.le (by norm_num)) hδ hst.contMDiff_form
          hst.contMDiff_spinor ?_ hgv ?_ ?_
        · rw [neg_one_mul]
          exact hg.mono hε'
        · simpa only [ofReal_neg, ofReal_one, neg_one_mul, lt_neg] using hg'
        · simp only [neg_one_mul, lt_neg]
          exact hV
      · exact ⟨0, 0, 1, le_rfl, one_pos, fun h => (hi h).elim⟩
    · by_cases hi : 1 < k i
      · obtain ⟨h1, h2⟩ := hν i (.inl (hk i hi).1)
        obtain ⟨K, hK, h3⟩ := exists_pathMean_le_of_isNearTubeField hu hu0 hs hκ (hT i) h2 h1 (k i)
        exact ⟨K, 0, 1, hK, one_pos, fun _ S l r δ ε' M ρ A φ hS hε' hρ hδ hr4 hst V hV =>
          h3 ρ (S + l) (2 * r) δ M A φ V hρ (by linarith) hδ hst.contMDiff_form hst.contMDiff_spinor
            (hst.isNearTubeField_core i hi) hV⟩
      · exact ⟨0, 0, 1, le_rfl, one_pos, fun h => (hi h).elim⟩
    · by_cases hi : 1 < m' i
      · obtain ⟨h1, h2⟩ := hν i (.inr hi)
        obtain ⟨K, S₁, ε, hK, hε, -, h3⟩ := IsSheets.exists_pathMean_le_of_isNearTubeField hu hu0 hs
          hκ (hT i) h2 h1 (S₀ := S₀) (ς := 1) (.inl rfl) (a := a' i) (by
            rw [one_mul]
            exact ha' i hi) (by
            rw [one_mul]
            exact fun h => (hr h i).2 hi)
        refine ⟨K, S₁, ε, hK, hε, fun _ S l r δ ε' M ρ A φ hS hε' hρ hδ hr4 hst V hV => ?_⟩
        obtain ⟨g, hg, hgv, hg'⟩ := hst.exists_right i hi
        refine h3 ρ S (2 / 3 * (T i).radius) δ M g A φ V hρ hS
            (mul_le_of_le_one_left hr0.le (by norm_num)) hδ hst.contMDiff_form
          hst.contMDiff_spinor ?_ hgv ?_ ?_
        · rw [one_mul]
          exact hg.mono hε'
        · simpa only [ofReal_one, one_mul] using hg'
        · simp only [one_mul]
          exact hV
      · exact ⟨0, 0, 1, le_rfl, one_pos, fun h => (hi h).elim⟩
  choose K S₁ ε hK hε h using h
  obtain ⟨K', hK'0, hK'⟩ : ∃ x, 0 ≤ x ∧ ∀ i j, K i j ≤ x :=
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_ge_atTop (K i j))).exists
  obtain ⟨S', hS'⟩ : ∃ x, ∀ i j, S₁ i j ≤ x := (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_ge_atTop (S₁ i j)).exists
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, (∀ i j, x ≤ ε i j) ∧ 0 < x :=
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε i j))).and self_mem_nhdsWithin
  obtain ⟨ε', hε', hε'0⟩ := h1.exists
  refine ⟨K', S', ε', hK'0, hε'0, fun hS hρ hδ hr hst i j hij V hV => ?_⟩
  refine (h i j hij ((hS' i j).trans hS) (hε' i j) hρ hδ (hr i) hst V hV).trans
    (mul_le_mul_of_nonneg_right (hK' i j) ?_)
  exact add_nonneg (pathMean_nonneg _) (mul_nonneg hδ (pathMean_nonneg _))

end Tubes

end SeibergWitten.VortexEnd
