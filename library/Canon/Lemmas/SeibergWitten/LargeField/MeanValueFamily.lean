/-
The mean value inequality on the cylinder, uniformly for a compact family of metrics.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.LargeField.FrameFamily
import Canon.Lemmas.SeibergWitten.LargeField.MeanValue
import Canon.Lemmas.SeibergWitten.LargeField.SmoothCurve
import Canon.Lemmas.SeibergWitten.LargeField.SmoothNorm

/-!
# The mean value inequality for a family of metrics

The constants of the mean value inequality on the cylinder over a closed three-manifold may be
chosen uniformly for a compact family of frames. For a product with a cut-off function it is enough
that the function is bounded, and its Laplacian bounded below, on the support of this.

## Main definition

* `SeibergWitten.LargeField.HasMeanValue`: the inequality with given constants.

## Main results

* `SeibergWitten.LargeField.exists_hasMeanValue`: the constants for a compact family.
* `SeibergWitten.LargeField.HasMeanValue.mul_le`: the inequality with a cut-off function.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The matrices of a smooth family of frames in each smooth frame are smooth. -/
theorem IsFrameFamily.frameMatrix {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (hE : IsFrameFamily e)
    {e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) (i j : Fin 3) :
    IsSmoothFunctionFamily fun w y => Manifold.frameMatrix he' (e w) y i j := by
  obtain ⟨e₀, he₀, h⟩ := hE
  have h1 (w : W) (y : Y) : Manifold.frameMatrix he' (e w) y i j =
      ∑ k, Manifold.frameMatrix he₀ (e w) y i k * Manifold.frameMatrix he' e₀ y k j := by
    simp only [Manifold.frameMatrix, Matrix.of_apply]
    conv_lhs => rw [← sum_frameMatrix_smul he₀ (e w) i y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  refine ContMDiff.congr ?_ fun p => h1 p.1 p.2
  exact contMDiff_finsetSum fun k _ => (h i k).mul
    (contMDiff_family_of_point (contMDiff_frameMatrix he' he₀ k j))

section Frame

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The Laplacian of a product. -/
theorem metricLaplacian_mul {g h : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g)
    (hh : IsSmoothFunctionFamily h) (t : ℝ) (y : Y) :
    metricLaplacian he (fun t y => g t y * h t y) t y = g t y * metricLaplacian he h t y +
      h t y * metricLaplacian he g t y + 2 * ∑ i, pathDeriv e i g t y * pathDeriv e i h t y := by
  have h1 (j : Fin 3) : frameDeriv e j (fun y => g t y * h t y) y =
      g t y * frameDeriv e j (h t) y + frameDeriv e j (g t) y * h t y :=
    congrFun (congrFun (pathDeriv_smul hg hh (some j)) t) y
  simp only [metricLaplacian, pathLaplacian_mul he hg hh, h1, Fin.sum_univ_three]
  ring

/-- The derivatives of a function vanish off its support. -/
theorem pathDeriv_eq_zero_of_notMem_tsupport {f : ℝ → Y → ℝ} {p : ℝ × Y}
    (hp : p ∉ tsupport fun p : ℝ × Y => f p.1 p.2) :
    (∀ i, pathDeriv e i f p.1 p.2 = 0) ∧ metricLaplacian he f p.1 p.2 = 0 := by
  have h0 {g : ℝ → Y → ℝ} {p : ℝ × Y} (hg : ∀ᶠ p in 𝓝 p, g p.1 p.2 = 0) (i : Option (Fin 3)) :
      pathDeriv e i g p.1 p.2 = 0 := by
    rw [pathDeriv_congr (e := e) (f := g) (g := fun _ _ => 0) (t := p.1) (y := p.2) hg i,
      pathDeriv_const]
  have h1 : ∀ᶠ p in 𝓝 p, f p.1 p.2 = 0 := notMem_tsupport_iff_eventuallyEq.1 hp
  have h2 : pathLaplacian e f p.1 p.2 = 0 := Finset.sum_eq_zero fun i _ =>
    h0 (h1.eventually_nhds.mono fun q hq => h0 hq i) i
  have h3 (i : Fin 3) : frameDeriv e i (f p.1) p.2 = 0 := h0 h1 (some i)
  exact ⟨h0 h1, by simp [metricLaplacian, h2, h3]⟩

end Frame

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The mean value inequality** holds for the metric of a frame, near the times between `a` and
`b`, with the constants `C` and `ρ₀`. -/
def HasMeanValue {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (a b C ρ₀ : ℝ) : Prop :=
  ∀ (h : ℝ → Y → ℝ) (q : Option (Fin 3) → ℝ → Y → ℝ), IsSmoothFunctionFamily h →
    (∀ i, IsSmoothFunctionFamily (q i)) → (∀ t y, 0 ≤ h t y) → ∀ t₀ ∈ Icc a b, ∀ A B K ρ : ℝ,
    0 ≤ A → 0 ≤ B → 0 ≤ K → 0 < ρ → ρ ≤ ρ₀ → (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y,
      (∀ i, |q i t y| ≤ A) ∧ ∑ i, pathDeriv e i (q i) t y +
        ∑ j, frameDivergence he j y * q (some j) t y - B - K * h t y ≤ metricLaplacian he h t y) →
    ∀ y, h t₀ y ≤ C * (((ρ ^ 4)⁻¹ + K ^ 2) *
      (∫ t in (t₀ - ρ)..(t₀ + ρ), ∫ y, h t y ∂frameVolume e) + ρ * A + ρ ^ 2 * B)

/-- The constants of the mean value inequality may be worsened. -/
theorem HasMeanValue.mono {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {a b C C' ρ₀ ρ₁ : ℝ}
    (h : HasMeanValue he a b C ρ₀) (hC : C ≤ C') (hρ : ρ₁ ≤ ρ₀) : HasMeanValue he a b C' ρ₁ :=
  fun g q hg hq hg0 t₀ ht₀ A B K ρ hA hB hK hρ0 hρ1 hL y =>
    (h g q hg hq hg0 t₀ ht₀ A B K ρ hA hB hK hρ0 (hρ1.trans hρ) hL y).trans (by
      have : 0 ≤ ∫ t in (t₀ - ρ)..(t₀ + ρ), ∫ y, g t y ∂frameVolume e :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => integral_nonneg (hg0 t)
      gcongr)

/-- **The mean value inequality with a cut-off function.** -/
theorem HasMeanValue.mul_le {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {a b C ρ₀ : ℝ} (hC : 0 ≤ C)
    (H : HasMeanValue he a b C ρ₀) {ζ g : ℝ → Y → ℝ} (hζ : IsSmoothFunctionFamily ζ)
    (hg : IsSmoothFunctionFamily g) (hζ01 : ∀ t y, ζ t y ∈ Icc 0 1) (hg0 : ∀ t y, 0 ≤ g t y)
    {B K M L ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 0 ≤ L) (hρ : 0 < ρ) (hρρ : ρ ≤ ρ₀)
    (hζL : ∀ t y, (∀ i, |pathDeriv e i ζ t y| ≤ L) ∧ |metricLaplacian he ζ t y| ≤ L ^ 2)
    (h : ∀ p ∈ tsupport fun p : ℝ × Y => ζ p.1 p.2, g p.1 p.2 ≤ M ∧
      -B - K * g p.1 p.2 ≤ metricLaplacian he g p.1 p.2) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (y₀ : Y) :
    ζ t₀ y₀ * g t₀ y₀ ≤ 2 * C * (((ρ ^ 4)⁻¹ + K ^ 2) * (∫ t in (t₀ - ρ)..(t₀ + ρ),
      ∫ y, ζ t y * g t y ∂frameVolume e) + ρ ^ 2 * B + (ρ * L + (ρ * L) ^ 2) * M) := by
  have hp {f k : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f) (hk : IsSmoothFunctionFamily k) :
      IsSmoothFunctionFamily fun t y => f t y * k t y := ContMDiff.mul hf hk
  have hζ' (i : Option (Fin 3)) := hζ.pathDeriv he i
  have hζ2 (i : Option (Fin 3)) : IsSmoothFunctionFamily fun t y => 2 * pathDeriv e i ζ t y :=
    (hζ' i).const_smul 2
  refine (H (fun t y => ζ t y * g t y) (fun i t y => g t y * (2 * pathDeriv e i ζ t y)) (hp hζ hg)
    (fun i => hp hg (hζ2 i)) (fun t y => mul_nonneg (hζ01 t y).1 (hg0 t y)) t₀ ht₀ (2 * (L * M))
    (B + L ^ 2 * M) K ρ (by positivity) (by positivity) hK hρ hρρ (fun t _ y => ?_) y₀).trans ?_
  · set Z := metricLaplacian he ζ t y
    set G := metricLaplacian he g t y
    have h1 (i : Option (Fin 3)) : |g t y * (2 * pathDeriv e i ζ t y)| ≤ 2 * (L * M) ∧
        g t y * Z ≤ L ^ 2 * M ∧ -B - K * (ζ t y * g t y) ≤ ζ t y * G := by
      by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => ζ p.1 p.2
      · obtain ⟨h1, h2⟩ := h _ hp
        obtain ⟨h3, h4⟩ := hζL t y
        refine ⟨?_, ?_, ?_⟩
        · have := mul_le_mul (h3 i) h1 (hg0 t y) hL
          rw [abs_mul, abs_of_nonneg (hg0 t y), abs_mul, abs_two]
          linarith
        · have := mul_le_mul ((le_abs_self Z).trans h4) h1 (hg0 t y) (sq_nonneg L)
          linarith
        · have h5 := mul_le_mul_of_nonneg_left h2 (hζ01 t y).1
          have h6 := mul_le_mul_of_nonneg_right (hζ01 t y).2 hB
          linarith
      · obtain ⟨h1, h2⟩ := pathDeriv_eq_zero_of_notMem_tsupport he hp
        have h3 : ζ t y = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ζ p.1 p.2) hp
        refine ⟨?_, ?_, ?_⟩
        · simp only [h1, mul_zero, abs_zero]
          positivity
        · simp only [Z, h2, mul_zero]
          positivity
        · simp only [h3, zero_mul, mul_zero]
          linarith
    refine ⟨fun i => (h1 i).1, ?_⟩
    have hd (i : Option (Fin 3)) :
        pathDeriv e i (fun t y => g t y * (2 * pathDeriv e i ζ t y)) t y =
          g t y * (2 * pathDeriv e i (pathDeriv e i ζ) t y) +
            pathDeriv e i g t y * (2 * pathDeriv e i ζ t y) := by
      have h2 : pathDeriv e i (fun t y => g t y * (2 * pathDeriv e i ζ t y)) = fun t y =>
          g t y * pathDeriv e i (fun t y => 2 * pathDeriv e i ζ t y) t y +
            pathDeriv e i g t y * (2 * pathDeriv e i ζ t y) :=
        pathDeriv_smul hg (hζ2 i) i
      rw [h2, pathDeriv_const_mul 2 (hζ' i)]
    have h2 : ∑ i, pathDeriv e i (fun t y => g t y * (2 * pathDeriv e i ζ t y)) t y +
        ∑ j, frameDivergence he j y * (g t y * (2 * pathDeriv e (some j) ζ t y)) =
          2 * (g t y * Z) + 2 * ∑ i, pathDeriv e i ζ t y * pathDeriv e i g t y := by
      have h5 (i : Fin 3) : frameDeriv e i (ζ t) y = pathDeriv e (some i) ζ t y := rfl
      simp only [hd, h5, Z, metricLaplacian, pathLaplacian, Fintype.sum_option, Fin.sum_univ_three]
      ring
    rw [h2, metricLaplacian_mul he hζ hg]
    linarith [(h1 none).2.1, (h1 none).2.2]
  · set I := ∫ t in (t₀ - ρ)..(t₀ + ρ), ∫ y, ζ t y * g t y ∂frameVolume e
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun t _ =>
      integral_nonneg fun y => mul_nonneg (hζ01 t y).1 (hg0 t y)
    have h1 : 0 ≤ C * (((ρ ^ 4)⁻¹ + K ^ 2) * I) := by positivity
    have h2 : 0 ≤ C * (ρ ^ 2 * B) := by positivity
    have h3 : 0 ≤ C * ((ρ * L) ^ 2 * M) := by positivity
    linarith

variable [CompactSpace Y] [T2Space Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ)

/-- The mean value inequality holds with the same constants along a smooth curve of frames. -/
theorem exists_hasMeanValue_curve (hE : IsFrameFamily e) {c : ℝ → W} (hc : ContDiff ℝ ∞ c)
    (a b : ℝ) : ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
      HasMeanValue (he (c σ)) a b C ρ₀ := by
  obtain ⟨o, F, hF⟩ := FrameHodge.exists_orientedFrame (he (c 0))
  have hm (i j : Fin 3) : IsSmoothFunctionFamily fun (s : ℝ) (y : Y) =>
      Manifold.frameMatrix F.isFrame (e (c s)) y i j :=
    (hE.frameMatrix F.isFrame i j).comp (f := fun p : ℝ × Y => (c p.1, p.2))
      ((hc.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd)
  have hd (s : ℝ) (y : Y) : 0 < (Manifold.frameMatrix F.isFrame (e (c s)) y).det := by
    have h1 : Continuous fun s => (Manifold.frameMatrix F.isFrame (e (c s)) y).det :=
      (continuous_matrix fun i j =>
        (hm i j).continuous.comp (Continuous.prodMk_left y)).matrix_det
    have h2 : (Manifold.frameMatrix F.isFrame (e (c 0)) y).det = 1 := by
      have h3 : Manifold.frameMatrix F.isFrame F.toFun y = 1 := by
        ext i j
        exact (F.isFrame.coeff_self (mem_univ y) j i).trans Matrix.one_apply.symm
      rw [← hF, h3, Matrix.det_one]
    by_contra h3
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨s, not_lt.1 h3⟩
      ⟨0, (h2.symm ▸ zero_le_one : (0 : ℝ) ≤ _)⟩
    exact (isUnit_det_frameMatrix F.isFrame (he (c t)) y).ne_zero ht
  let g (s _t : ℝ) : InstantonFloer.Closed.OrientedFrame o := ⟨e (c s), he (c s), fun y =>
    (orientation_eq_of_det_frameMatrix_pos _ F.isFrame (he (c s)) (hd s y)).trans
      (F.positive y)⟩
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := FarTopology.InstantonClosed.exists_mean_value_parameterFamily
    (e := F) (g := g) (fun i j => (hm i j).comp
      (f := fun z : (ℝ × ℝ) × Y => (z.1.1, z.2))
        ((contDiff_fst.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd)) 0 1 a b
  refine ⟨C, ρ₀, hC, hρ₀, fun σ hσ h q hh hq h0 t₀ ht₀ A B K ρ hA hB hK hρ hρρ hL y => ?_⟩
  refine H σ hσ h (q none) (fun t i => q (some i) t) hh (hq none) (fun i => hq (some i)) h0 t₀ ht₀
    A B K ρ hA hB hK hρ hρρ (fun t ht y => ?_) y
  obtain ⟨h1, h2⟩ := hL t ht y
  refine ⟨h1 none, fun i => h1 (some i), ?_⟩
  have h3 : FarTopology.InstantonClosed.volumeRate F (g σ) t y = 0 := by
    simp [FarTopology.InstantonClosed.volumeRate, g]
  have h4 : metricLaplacian (he (c σ)) h t y = deriv (deriv fun s => h s y) t +
      FarTopology.InstantonClosed.frameLaplacian (g σ t) (h t) y := by
    rw [metricLaplacian, pathLaplacian, Fintype.sum_option, add_assoc, ← Finset.sum_add_distrib]
    rfl
  rw [FarTopology.InstantonClosed.cylinderLaplacian, h3, zero_mul, zero_mul, add_zero, add_zero,
    ← h4]
  rw [Fintype.sum_option, add_assoc, ← Finset.sum_add_distrib] at h2
  exact h2

/-- **The mean value inequality for a compact family of frames** holds with the same constants. -/
theorem exists_hasMeanValue (hE : IsFrameFamily e) {M : Set W} (hM : IsCompact M) (a b : ℝ) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ w ∈ M, HasMeanValue (he w) a b C ρ₀ := by
  obtain ⟨n, hn⟩ := exists_forall_mem_of_forall_contDiff hM
    (p := fun w (n : ℕ) => HasMeanValue (he w) a b (n + 1) (1 / (n + 1)))
    (fun w m n hmn h => h.mono (by gcongr) (by gcongr)) (fun c hc _ => by
      obtain ⟨C, ρ₀, hC, hρ₀, h⟩ := exists_hasMeanValue_curve he hE hc a b
      obtain ⟨n, hn⟩ := exists_nat_ge (C + 1 / ρ₀)
      have h1 : 0 < 1 / ρ₀ := by positivity
      refine ⟨n, fun t ht => (h t ht).mono (by linarith) ?_⟩
      rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hρ₀]
      linarith)
  exact ⟨n + 1, 1 / (n + 1), by positivity, by positivity, hn⟩

end SeibergWitten.LargeField
