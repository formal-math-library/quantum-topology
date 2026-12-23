/-
The surface of a holomorphic disc has a wide strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscAtlas
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePlaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideWalls
import Canon.Lemmas.SeibergWitten.VortexSurface.AtlasBounds

/-!
# The wide strip of a disc

The surface of a holomorphic disc has a wide strip: pages and sheets, with walls that have barriers.
The numbers of the strip are the same for all discs of a field: they are places of points on the
axes of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_wideStrip`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold MeasureTheory Metric FurtherProofs.InstantonKnot Set
open SeibergWitten.VortexSurface SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ}

/-- **The surface of a disc has a wide strip**: pages and sheets, and walls with barriers. The
closed set `Z` is a neighbourhood of the places where the disc is not embedded. The point `r` of a
ray, for `r` between `a₁` and `b₁`, has the same place `x r` on the strips of all discs. -/
theorem IsDiscPlan.exists_wideStrip (hD : IsPlugDiagram a b c T) {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S}
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} (R : RegularDisc p a b s x y u n) {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X) {ℓ' : ℝ}
    (hℓ' : 0 < ℓ') (hℓ : ℓ' ≤ ℓ / 4) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : IsWideFrame R P ν X ℓ' G) {A : Fin g ⊕ Fin g → EdgeAxis w d}
    (hA : ∀ j, (A j).IsCommon o ι a b c T L H a₀ a₁ b₁ j) {τ : Fin g ⊕ Fin g → ℝ}
    (hτ : ∀ j, (A j).point (τ j) = a₁) :
    ∃ K₀ t₀ : ℝ, 0 < K₀ ∧ 0 < t₀ ∧ ∀ K₁ ≥ K₀, ∀ μ ∈ Ioc 0 t₀,
      -- the places where the disc is not embedded
      ∀ {Z : Set ℂ}, (∀ z ∈ Z, z.re ∈ Icc (ℓ' / 2) (1 - ℓ' / 2)) →
      (∀ z : ℂ, discPlace ε μ z ∈ verticalStrip 0 1 →
        ¬((points (stripForm u ((discPlace ε μ z).re, (discPlace ε μ z).im))).Nodup ∧
          c.symm 0 ∉ points (stripForm u ((discPlace ε μ z).re, (discPlace ε μ z).im))) →
        z ∈ interior Z) →
      ∃ (r : ℝ) (E : Set ℂ), 0 < r ∧
      (∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z → discPlace ε μ z ∈ E) ∧
      -- the surface
      ∀ {t : ℝ}
        (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t),
      t ≤ t₀ → D.μ = μ → D.HasRegion r →
      let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
      let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
      let x (r : ℝ) := D.field.axisPlace fun j => τ j + (r - a₁)
      ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
          (-D.μ / (1 - 2 * ε)) k₀ (q.1 + q.2 * I)) →
      -- the pages, the sheets and the walls
      ∃ (π : ℝ × M → ℂ) (N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]) (F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M)
        (E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ)
        (S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ) (B : Fin g ⊕ Fin g → Set ℝ)
        (m c' : Fin g ⊕ Fin g → ℂ → ℝ) (B' : Fin g → Set ℝ) (W₁ W₁' c₁ c₁' : Fin g → ℝ × ℝ →ᵇ ℝ),
      D.IsOverPages (8 * D.μ) r E ∧ D.IsMotionMap R.chart R.curve E π N N' ∧
      (∀ j, D.IsEdgeSheet (A j) j (K₁ / 2) (x b₁ j) (x a₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j)
        (S₀ j) (B j) (m j) (c' j)) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (x a₁ (.inr i) - 4 * D.μ) 0 →
        W₁ i (z.re, z.im) = m (.inr i) z ∧ c₁ i (z.re, z.im) = c' (.inr i) z) ∧
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x a₁ (.inl i) + 4 * D.μ) →
        W₁ i (z.re, z.im) = -m (.inl i) z ∧ c₁ i (z.re, z.im) = c' (.inl i) z) ∧
      (∀ i s t, let s' := max (x a₁ (.inr i) - 4 * D.μ) (min s (1 - x a₁ (.inl i) + 4 * D.μ))
        W₁ i (s, t) = W₁ i (s', t) ∧ c₁ i (s, t) = c₁ i (s', t)) ∧
      (D.edgeSheets F₁ E' k n₂ S₀).IsAtlas D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor
        D.radius D.foot K₁ (4 * D.μ) (ℓ' / 2) Z (edgePlaces (D.field.axisPlace 0))
        (edgePlaces (x a₁)) (fun p => (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p)
        (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
        (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e))) S₁ W₁ c₁ ∧
      ∀ α β : ℝ, (∀ j, α ≤ x a₁ j - 4 * D.μ ∧ 1 - x a₁ j + 4 * D.μ ≤ β) →
        (∀ i, IsSlowWall K₁ (3 * (K₁ / 2)) (4 * D.μ) α β (B' i) (W₁ i) (W₁' i) (c₁ i) (c₁' i)) ∧
        ∀ h : ℝ, (K₁ / 2) ^ 2 + |Real.log δ| + d + 2 ≤ h → 2 * h ≤ ∫ x in a₁..b₁, D.handle.rate x →
          HasBarriers (4 * D.μ) α β h W₁ c₁ (edgePlaces (D.field.axisPlace 0)) (edgePlaces (x b₁))
            (edgePlaces (x a₁)) ∧ ∀ i, IsHighWall (4 * D.μ) α β (B' i) (W₁ i) (edgePlaces (x b₁) i)
              (edgePlaces (x a₁) i) := by
  obtain ⟨C₀, t₀, hC₀, ht₀, hB⟩ := hP.exists_isEdgeSheets hA hτ
  obtain ⟨K', hK', hatlas⟩ := hP.exists_isAtlas hD R hℓ' hℓ hG
  have hε := hP.mem_Ioc
  refine ⟨max K' (2 * C₀), min t₀ (min (ε / 2) (ℓ' / 64)), lt_max_of_lt_left hK',
    lt_min ht₀ (lt_min (half_pos hε.1) (by positivity)), fun K₁ hK₁ μ hμ {Z} hZℓ hZb => ?_⟩
  obtain ⟨hμ0, hμ⟩ := hμ
  simp only [le_min_iff, max_le_iff, ge_iff_le] at hμ hK₁
  obtain ⟨r, E, hr, hZE, hE⟩ := hP.exists_isOverPages_compl ⟨hμ0, hμ.2.1⟩ hZb
  refine ⟨r, E, hr, hZE, fun {t} D ht hDμ hDr => ?_⟩
  subst hDμ
  intro k₀ e x' S₁ hS₁
  replace hE := hE D rfl hDr
  have hC : 1 ≤ K₁ / 2 := by linarith [hK₁.2]
  obtain ⟨π, N, N', hm⟩ := hE.exists_isMotionMap hD R.isWhitneyDisk R.isDiscChart
    R.isHolomorphicDisk R.isSectionOf hP hr
  obtain ⟨F₁, E', k, n₁, n₂, S₀, B, m, c', hS⟩ := hB (K₁ / 2) (by linarith [hK₁.2]) D
    (ht.trans (min_le_left _ _))
  obtain ⟨B', W₁, W₁', c₁, c₁', hW, hW', hend, hwall⟩ := D.exists_isSlowWall hP
    (by linarith [hμ.2.1, hε.2]) hC hS
  have hx : D.field.axisPlace 0 = fun j => -D.field.delay j / (1 - 2 * ε) := by
    ext j
    simp [AlignedField.axisPlace]
  have hK2 : 2 * (K₁ / 2) = K₁ := mul_div_cancel₀ _ two_ne_zero
  refine ⟨π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', B', W₁, W₁', c₁, c₁', hE, hm, hS, hW, hW',
    hend, ?_, fun α β hαβ => ?_⟩
  · rw [hx]
    exact (hatlas hr hE hm hμ.2.2 hZℓ hZE hC hS hS₁ hW hW').of_le subset_rfl
      (lt_max_of_lt_left hK') (max_le hK₁.1 (by linarith))
  · obtain ⟨h1, h2⟩ := hwall α β hαβ
    rw [hK2] at h1
    refine ⟨h1, fun h hh hint => ?_⟩
    have hd : 0 < d := two_pos.trans hP.two_lt
    obtain ⟨h3, h4⟩ := h2 h (le_trans (by positivity) hh) hint
    exact ⟨hx ▸ h3, h4⟩

end SeibergWitten.HeegaardPlug
