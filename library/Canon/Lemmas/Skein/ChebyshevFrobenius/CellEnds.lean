import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.StripSurgery

/-!
# The two ends of a strip in an oriented ball

Let a family of bands meet an oriented ball `γ` exactly in the image of an embedded strip `S`,
whose flat ends are affine lengthwise pieces of bands of the family.  This file has the local
facts about the parameters of the bands used to show that the family passes once through the
ball:

* `Skein.KCF.isOpen_image_openCube`: the image of the open cube is open;
* `Skein.KCF.eventually_mem_image_standardBall`: a parameter whose point lies in the image of
  the open cube is interior to the set of the parameters whose points lie in the ball;
* `Skein.KCF.exists_forall_notMem_of_end`, `Skein.KCF.exists_forall_notMem_of_entry`: just
  beyond an end of the strip, in particular just before the entry parameter, the core of the
  band is outside the ball.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
  {γ : EuclideanSpace ℝ (Fin 3) → M}

/-- The image of the open cube under an oriented ball is open. -/
theorem isOpen_image_openCube (hγ : IsOrientedBall o γ) :
    IsOpen (γ '' {x : EuclideanSpace ℝ (Fin 3) | ∀ k, |x k| < 3}) := by
  refine (isLocalDiffeomorph_of_preserves hγ.1 hγ.2.1).isOpenMap _ ?_
  have h : {x : EuclideanSpace ℝ (Fin 3) | ∀ k, |x k| < 3} = ⋂ k, {x | |x k| < 3} := by
    ext x
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const

/-- If the point of a band at the parameter `q` lies in the image of the open cube under an
oriented ball, then the points at all nearby parameters lie in the ball. -/
theorem eventually_mem_image_standardBall (hb : IsBandFamily I b) (hγ : IsOrientedBall o γ)
    {j : Fin n} {q : ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ k, |x k| < 3)
    (hq : b j q = γ x) : ∀ᶠ q' in 𝓝 q, b j q' ∈ γ '' standardBall := by
  have hmem : b j q ∈ γ '' {x : EuclideanSpace ℝ (Fin 3) | ∀ k, |x k| < 3} := ⟨x, hx, hq.symm⟩
  filter_upwards [(hb.1 j).continuous.continuousAt.preimage_mem_nhds
    ((isOpen_image_openCube hγ).mem_nhds hmem)] with q' hq'
  obtain ⟨y, hy, hyq⟩ := hq'
  exact ⟨y, fun k => (hy k).le, hyq⟩

/-- Both ends at once: `d = -1` is the entry and `d = 1` the exit.  Let the family meet the ball
in the image of the strip `S`, and let the flat end `2 ≤ d * t ≤ 3` of the strip be an affine
lengthwise piece of the band `i₀`.  Then the core of the band `i₀` is outside the ball at the
parameters just beyond the end. -/
theorem exists_forall_notMem_of_end [T2Space M] (hb : IsBandFamily I b)
    (hγ : IsOrientedBall o γ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hset : bandSet b ∩ γ '' standardBall = γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {i₀ : Fin n} {a₀ w₀ e₀ d : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hd : |d| = 1)
    (hend : ∀ t : ℝ, 2 ≤ d * t → d * t ≤ 3 → ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = γ !₂[t, s / 4, 0]) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ : ℝ, |τ - (a₀ + 3 * d * w₀)| < ε₀ →
      0 < (τ - (a₀ + 3 * d * w₀)) * (d * w₀) → b i₀ (τ, 0) ∉ γ '' standardBall := by
  have hdd : d * d = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hd with h | h <;> rw [h] <;> norm_num
  have hw₀' : 0 < |w₀| := abs_pos.2 hw₀
  set η : ℝ := min 1 (1 / (2 * |w₀|)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηw : |w₀| * η ≤ 1 / 2 := by
    have h : η ≤ 1 / (2 * |w₀|) := min_le_right _ _
    calc |w₀| * η ≤ |w₀| * (1 / (2 * |w₀|)) := by gcongr
      _ = 1 / 2 := by field_simp
  -- the part of the rectangle away from the end
  set K' : Set (ℝ × ℝ) := (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∩ {q | d * q.1 ≤ 3 - η} with hK'
  have hK'c : IsCompact K' :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_const.mul continuous_fst) continuous_const)
  have hg : Continuous fun q : ℝ × ℝ => γ (S q) := hγ.1.continuous.comp hS.contDiff.continuous
  have hC : IsClosed ((fun q : ℝ × ℝ => γ (S q)) '' K') := (hK'c.image hg).isClosed
  set p : ℝ := a₀ + 3 * d * w₀ with hp
  have h3d : (3 * d : ℝ) ∈ Icc (-3 : ℝ) 3 := by
    have := abs_le.1 hd.le
    constructor <;> linarith [this.1, this.2]
  have hflat : S (3 * d, 0) = !₂[3 * d, (0 : ℝ) / 4, 0] :=
    hS.flat (3 * d) 0 (by rw [abs_mul, hd]; norm_num)
  have hp0 : b i₀ (p, 0) = γ (S (3 * d, 0)) := by
    have h := hend (3 * d) (by nlinarith) (by nlinarith) 0 (by constructor <;> norm_num)
    rw [hflat, ← h, hp]
    congr 2 <;> ring
  have hp0C : b i₀ (p, 0) ∉ (fun q : ℝ × ℝ => γ (S q)) '' K' := by
    rintro ⟨⟨t, σ⟩, ⟨⟨ht, hσ⟩, htη⟩, hq⟩
    rw [hp0] at hq
    have hS1 := hS.mem t ht σ (abs_le.2 hσ)
    have hS2 := hS.mem (3 * d) h3d 0 (by norm_num)
    have h := hS.inj t ht (3 * d) h3d σ 0 (abs_le.2 hσ) (by norm_num) (hγ.2.2 hS1 hS2 hq)
    have htη' : d * t ≤ 3 - η := htη
    rw [h.1, ← mul_assoc, mul_comm d 3, mul_assoc, hdd] at htη'
    linarith
  have hcore : Continuous fun τ : ℝ => b i₀ (τ, 0) :=
    (hb.1 i₀).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.1
    ((hC.isOpen_compl.preimage hcore).mem_nhds (show p ∈ _ from hp0C))
  refine ⟨min ε₁ (1 / 2), lt_min hε₁ (by norm_num), fun τ hτ hpos hmem => ?_⟩
  have hτ1 : |τ - p| < ε₁ := hτ.trans_le (min_le_left _ _)
  have hτ2 : |τ - p| < 1 / 2 := hτ.trans_le (min_le_right _ _)
  have hτC : b i₀ (τ, 0) ∉ (fun q : ℝ × ℝ => γ (S q)) '' K' :=
    hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have hmem' : b i₀ (τ, 0) ∈ bandSet b ∩ γ '' standardBall :=
    ⟨⟨i₀, τ, 0, by norm_num, rfl⟩, hmem⟩
  rw [hset] at hmem'
  obtain ⟨-, ⟨⟨t, σ⟩, ⟨ht, hσ⟩, rfl⟩, hq⟩ := hmem'
  have htη : 3 - η < d * t := by
    by_contra hcon
    exact hτC ⟨(t, σ), ⟨⟨ht, hσ⟩, not_lt.1 hcon⟩, hq⟩
  have hdt3 : d * t ≤ 3 := by
    calc d * t ≤ |d * t| := le_abs_self _
      _ = |t| := by rw [abs_mul, hd, one_mul]
      _ ≤ 3 := abs_le.2 ht
  have hdt2 : 2 ≤ d * t := by linarith
  have ht2 : 2 ≤ |t| := by
    calc (2 : ℝ) ≤ d * t := hdt2
      _ ≤ |d * t| := le_abs_self _
      _ = |t| := by rw [abs_mul, hd, one_mul]
  have hband := hend t hdt2 hdt3 σ hσ
  rw [← hS.flat t σ ht2, hq] at hband
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i₀ i₀ τ 0 (a₀ + w₀ * t) (e₀ * σ) (by norm_num)
    (by rw [abs_mul, he₀, one_mul]; exact abs_le.2 hσ) hband.symm
  -- the difference of the two parameters is small, so they are equal
  have ht3d : t - 3 * d = d * (d * t - 3) := by
    rw [mul_sub, ← mul_assoc, hdd]
    ring
  have hsmall : |w₀ * (t - 3 * d)| < 1 / 2 := by
    rw [ht3d, abs_mul, abs_mul, hd, one_mul]
    have h1 : |d * t - 3| < η := by
      rw [abs_lt]
      constructor <;> linarith
    calc |w₀| * |d * t - 3| < |w₀| * η := by gcongr
      _ ≤ 1 / 2 := hηw
  have hkeq : (k : ℝ) = w₀ * (t - 3 * d) - (τ - p) := by
    rw [hp]
    linarith
  have hk1 : |(k : ℝ)| < 1 := by
    rw [hkeq]
    calc |w₀ * (t - 3 * d) - (τ - p)| ≤ |w₀ * (t - 3 * d)| + |τ - p| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hsmall hτ2
      _ = 1 := by norm_num
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.1 this
  rw [hk0, Int.cast_zero] at hkeq
  have hτp : τ - p = w₀ * (d * (d * t - 3)) := by
    rw [← ht3d]
    linarith
  have hle : (τ - p) * (d * w₀) ≤ 0 := by
    have h : (τ - p) * (d * w₀) = w₀ * w₀ * (d * d) * (d * t - 3) := by
      rw [hτp]
      ring
    rw [h, hdd, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (by linarith)
  linarith

/-- Let the family meet the ball in the image of the strip `S`, and let the flat end
`-3 ≤ t ≤ -2` of the strip be an affine lengthwise piece of the band `i₀`, entered at the
parameter `a₀ - 3 * w₀`.  Then the core of the band `i₀` is outside the ball at the parameters
just before the entry. -/
theorem exists_forall_notMem_of_entry [T2Space M] (hb : IsBandFamily I b)
    (hγ : IsOrientedBall o γ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hset : bandSet b ∩ γ '' standardBall = γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {i₀ : Fin n} {a₀ w₀ e₀ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = γ !₂[t, s / 4, 0]) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ τ : ℝ, |τ - (a₀ - 3 * w₀)| < ε₀ → 0 < (a₀ - 3 * w₀ - τ) * w₀ →
      b i₀ (τ, 0) ∉ γ '' standardBall := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_forall_notMem_of_end hb hγ hS hset hw₀ he₀ (d := -1)
    (by norm_num) fun t h2 h3 s hs => hentry t ⟨by linarith, by linarith⟩ s hs
  refine ⟨ε₀, hε₀, fun τ hτ hpos => h τ ?_ ?_⟩
  · rwa [show a₀ + 3 * (-1) * w₀ = a₀ - 3 * w₀ by ring]
  · rw [show (τ - (a₀ + 3 * (-1) * w₀)) * (-1 * w₀) = (a₀ - 3 * w₀ - τ) * w₀ by ring]
    exact hpos

end Skein.KCF
