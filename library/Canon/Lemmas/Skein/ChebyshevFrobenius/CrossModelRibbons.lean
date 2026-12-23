/-
The model of a crossing of two bands: the thickened once-punctured torus, with the bands of the
crossing, of the changed crossing and of the two smoothings as graphs over flat ribbons.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModelExists
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossRibbons
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingIsotopy
import Canon.Lemmas.Skein.EmptyClass

/-!
# The model of a crossing of two bands

At a crossing of two different bands of a family in an oriented manifold of dimension three there
is an embedding of the thickened once-punctured torus in which the two bands, thinned, are graphs
over flat ribbons of slopes `(1, 0)` and `(0, 1)`, the first above the second; the bands with the
crossing changed are the graphs with the heights exchanged; and the merged bands of the two
smoothings are, up to isotopy, flat ribbons of slopes `(1, 1)` and `(1, -1)` at the height `0`.

The statement collects the cross model (`Skein.KCF.exists_isCrossModel`), its ribbons
(`Skein.KCF.IsCrossModel.exists_ribbons`) and its smoothings
(`Skein.KCF.IsCrossModel.exists_smoothing_zero`, `Skein.KCF.IsCrossModel.exists_smoothing_infty`).

## Main results

* `Skein.KCF.exists_crossModel`: the model of a crossing of two different bands.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The model of a crossing of two different bands.**  At a crossing of two different bands
`i₁` (upper), `i₂` (lower) of a family there are an embedding `j` of the thickened once-punctured
torus into the manifold, off the other bands, and a width `ρ`, such that the thinned bands of the
crossing, of the changed crossing and of the two smoothings are the images under `j` of graphs
over flat ribbons of the torus: of slopes `(1, 0)` and `(0, 1)` for the two bands, the first above
the second (below, for the changed crossing) where the ribbons meet; and, for a family of bands
whose link is isotopic to the `0`-smoothing, respectively the `∞`-smoothing, of slope `(1, 1)`,
respectively `(1, -1)`, at the height `0`. -/
theorem exists_crossModel [T2Space M] (o : Manifold.Orientation I M)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂) :
    ∃ (j : Surface.puncturedTorus × ℝ → M) (ρ : ℝ) (τa τb : ℝ × ℝ → Surface.puncturedTorus)
      (ga gb ga' gb' : ℝ × ℝ → ℝ),
      -- the embedding
      ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) I ∞ j ∧ Function.Injective j ∧
      (thickenedOrientation torusOr).Preserves o j ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → Disjoint (range j) (band b i)) ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      -- the two bands of the crossing
      IsFlatRibbon τa (1, 0) ∧ IsFlatRibbon τb (0, 1) ∧
      ContDiff ℝ ∞ ga ∧ ContDiff ℝ ∞ gb ∧ ContDiff ℝ ∞ ga' ∧ ContDiff ℝ ∞ gb' ∧
      (∀ s u, ga (s + 1, u) = ga (s, u)) ∧ (∀ s u, gb (s + 1, u) = gb (s, u)) ∧
      (∀ s u, ga' (s + 1, u) = ga' (s, u)) ∧ (∀ s u, gb' (s + 1, u) = gb' (s, u)) ∧
      (∀ s u, |u| ≤ 1 → j (τa (s, u), ga (s, u)) = b i₁ (s, ρ * u)) ∧
      (∀ s u, |u| ≤ 1 → j (τb (s, u), gb (s, u)) = b i₂ (s, ρ * u)) ∧
      (∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τa p = τb q → gb q < ga p) ∧
      -- the changed crossing: same ribbons, heights exchanged
      (∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τa p = τb q → ga' p < gb' q) ∧
      (∀ s u, |u| ≤ 1 → b i₁ (s, ρ * u) ∉ φ '' standardBall →
        j (τa (s, u), ga' (s, u)) = b i₁ (s, ρ * u)) ∧
      (∀ s u, |u| ≤ 1 → b i₂ (s, ρ * u) ∉ φ '' standardBall →
        j (τb (s, u), gb' (s, u)) = b i₂ (s, ρ * u)) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ (k : ℤ) (u : ℝ), |u| ≤ 1 → ρ * u = e₁ * v →
        j (τa (t₁ + c₁ * x + k, u), ga' (t₁ + c₁ * x + k, u)) = φ (overStripBar (x, v))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ (k : ℤ) (u : ℝ), |u| ≤ 1 → ρ * u = e₂ * v →
        j (τb (t₂ + c₂ * y + k, u), gb' (t₂ + c₂ * y + k, u)) = φ (underStripBar (y, v))) ∧
      -- the two smoothings: a band family of each whose merged band, thinned, is flat at height 0
      (∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M) (m₀ : Fin n₀) (τc : ℝ × ℝ → Surface.puncturedTorus),
        IsBandFamily I b₀ ∧ (∀ L L' : FramedLink I M, (L : Set M) = bandSet b₀ →
          (L' : Set M) = smoothingSet φ b zeroSmoothing → L.IsotopicB L') ∧ IsFlatRibbon τc (1, 1) ∧
        (∀ s u, |u| ≤ 1 → j (τc (s, u), 0) = b₀ m₀ (s, ρ * u)) ∧
        ⋃ i ∈ ({m₀}ᶜ : Set (Fin n₀)), band b₀ i = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i) ∧
      ∃ (n₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → M) (m₁ : Fin n₁) (τd : ℝ × ℝ → Surface.puncturedTorus),
        IsBandFamily I b₁ ∧ (∀ L L' : FramedLink I M, (L : Set M) = bandSet b₁ →
          (L' : Set M) = smoothingSet φ b inftySmoothing → L.IsotopicB L') ∧
        IsFlatRibbon τd (1, -1) ∧
        (∀ s u, |u| ≤ 1 → j (τd (s, u), 0) = b₁ m₁ (s, ρ * u)) ∧
        ⋃ i ∈ ({m₁}ᶜ : Set (Fin n₁)), band b₁ i = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i := by
  obtain ⟨S₁, S₂, r, π₁, π₂, j, hj, hS₁, hS₂, -, -⟩ :=
    exists_isCrossModel o h.ball.finrank_eq h.ball h.bands hne h.speed₁ h.sign₁ h.upper h.speed₂
      h.sign₂ h.lower h.inter
  have hρ0 : 0 < min r 1 := lt_min hj.tube₁.radius_pos one_pos
  have hρr : min r 1 ≤ r := min_le_left r 1
  have hρ1 : min r 1 ≤ 1 := min_le_right r 1
  have hzero := hj.exists_smoothing_zero h hne hS₁ hS₂ hρ0 hρ1
  have hinfty := hj.exists_smoothing_infty h hne hS₁ hS₂ hρ0 hρ1
  obtain ⟨τa, τb, ga, gb, ga', gb', hrib⟩ := hj.exists_ribbons h hρ0 hρr
  refine ⟨j, min r 1, τa, τb, ga, gb, ga', gb', hj.contMDiff, hj.injective, hj.preserves, ?_, hρ0,
    hρ1, ?_⟩
  · intro i hi₁ hi₂
    rw [Set.disjoint_right]
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact hj.notMem_range i hi₁ hi₂ p (abs_le.2 hp)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
      hrib
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      hzero, hinfty⟩

end Skein.KCF
