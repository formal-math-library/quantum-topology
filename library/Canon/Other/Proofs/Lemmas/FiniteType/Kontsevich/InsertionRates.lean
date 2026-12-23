import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionBand

/-!
# Rates of the squeezed zigzag

In the band the rates of the squeezed zigzag curves with slope `ε` are a fixed multiple of those
with slope one on the strand, and tend to zero off it. So, if Morse deformations keep the integral,
the integral of a zigzag put on the given curves is the connected sum of their integral and the
terms of the window.
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType LevelSplit
open UnframedCircleSeries (connectSumAt)

variable {n : ℕ}

namespace InsertionData

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} (D : InsertionData γ i)

/-- The levels of the band. -/
def band : Set ℝ := Ioo (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ)

/-- The rate of the tilt along a branch of the zigzag curves. -/
def tiltRate (a : Fin n × ℝ) : ℂ :=
  deriv (D.tilt a.1) a.2 / ((heightSpeed (D.zigzagCurves 1) a : ℝ) : ℂ)

/-- The speed of the height does not depend on the slope. -/
lemma heightSpeed_zigzagCurves (ε : ℝ) (a : Fin n × ℝ) :
    heightSpeed (D.zigzagCurves ε) a = heightSpeed (D.zigzagCurves 1) a := by
  simp only [heightSpeed, D.height_comp_zigzagCurves]

/-- Points whose new height is in the closed band are within four widths of the level. -/
lemma abs_offset_le {ε : ℝ} {a : Fin n × ℝ}
    (h : heightAt (D.zigzagCurves ε) a ∈
      Icc (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ)) :
    |D.offset a.1 a.2| ≤ 4 * D.δ := by
  by_contra hn
  exact (D.height_zigzagCurves ε a.1 a.2).1.2 (not_le.1 hn) h

/-- The signed rate of a chord in the band. -/
lemma signedRate_zigzagCurves (ε : ℝ) {c : (Fin n × ℝ) × (Fin n × ℝ)}
    (h₁ : |D.offset c.1.1 c.1.2| < D.η / 2) (h₂ : |D.offset c.2.1 c.2.2| < D.η / 2) :
    signedRate (D.zigzagCurves ε) c =
      downSign (D.zigzagCurves 1) c.1 * downSign (D.zigzagCurves 1) c.2 *
        ((ε : ℂ) * (D.tiltRate c.1 - D.tiltRate c.2) /
          ((D.T c.1.1 c.1.2 - D.T c.2.1 c.2.2) +
            (ε : ℂ) * (D.tilt c.1.1 c.1.2 - D.tilt c.2.1 c.2.2))) := by
  have key : ∀ a : Fin n × ℝ, |D.offset a.1 a.2| < D.η / 2 →
      downSign (D.zigzagCurves ε) a = downSign (D.zigzagCurves 1) a ∧
      positionAt (D.zigzagCurves ε) a = D.T a.1 a.2 + (ε : ℂ) * D.tilt a.1 a.2 ∧
      branchDeriv (D.zigzagCurves ε) a = (ε : ℂ) * D.tiltRate a := by
    intro a ha
    have he := D.pushPos_eq_band ε (c := a.1) (s := a.2) ha
    refine ⟨by simp only [downSign, D.heightSpeed_zigzagCurves ε],
      (congrFun (D.horizontal_comp_zigzagCurves ε a.1) a.2).trans he.eq_of_nhds, ?_⟩
    have hd : deriv (horizontal ∘ D.zigzagCurves ε a.1) a.2 = (ε : ℂ) * deriv (D.tilt a.1) a.2 := by
      rw [D.horizontal_comp_zigzagCurves, he.deriv_eq]
      exact (((D.contDiff_tilt a.1).differentiable (by simp) a.2).hasDerivAt.const_mul
        (ε : ℂ)).const_add _ |>.deriv
    rw [branchDeriv, hd, D.heightSpeed_zigzagCurves ε, tiltRate, mul_div_assoc]
  obtain ⟨s₁, p₁, b₁⟩ := key c.1 h₁
  obtain ⟨s₂, p₂, b₂⟩ := key c.2 h₂
  simp only [signedRate, chordRate, s₁, p₁, b₁, s₂, p₂, b₂]
  ring

/-- In the band the indicator is `0` or `1`, with the target of the strand exactly at `1`. -/
lemma band_cases {c : Fin n} {s : ℝ} (hx : |D.offset c s| ≤ 4 * D.δ) :
    (D.P c s = 1 ∧ D.T c s = horizontal (γ i D.s₀)) ∨
      (D.tilt c s = 0 ∧ deriv (D.tilt c) s = 0 ∧ D.P c s = 0 ∧
        3 * D.sep ≤ ‖D.T c s - horizontal (γ i D.s₀)‖) := by
  have hη : |D.offset c s| ≤ D.η := by linarith [D.small.2.1, D.delta_pos]
  rcases D.straight.ind c s hη with ⟨hP, hT, -⟩ | ⟨hP, hT⟩
  · exact .inl ⟨hP, hT⟩
  · have h0 := D.tilt_eq_zero hη hP
    exact .inr ⟨h0.eq_of_nhds, h0.deriv_eq.trans (deriv_const _ _), hP, hT⟩

/-- The targets are bounded. -/
lemma exists_bound_T : ∃ M : ℝ, ∀ c s, ‖D.T c s‖ ≤ M := by
  choose M hM using fun c : Fin n =>
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (D.straight.smooth c).1.continuous.continuousOn
  refine ⟨∑ c, |M c|, fun c s => ?_⟩
  have h := hM c (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hp := (D.straight.periodic c).1.sub_int_mul_eq (x := s) ⌊s⌋
  rw [mul_one] at hp
  rw [Int.fract, hp] at h
  exact h.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun c => |M c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)))

/-- The rates of all slopes are bounded by a multiple of those of slope one. -/
theorem exists_norm_signedRate_le : ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t,
    ∀ c ∈ chordsAt (D.zigzagCurves 1) t,
      ‖signedRate (D.zigzagCurves ε) c‖ ≤ C * ‖signedRate (D.zigzagCurves 1) c‖ := by
  obtain ⟨M, hM⟩ := D.exists_bound_T
  have hsep := D.straight.pos.2.2
  set C := 1 + (2 * |M| + D.sep) / (2 * D.sep)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, fun ε hε t c hc => ?_⟩
  obtain ⟨-, -, e1, e2, -⟩ := hc
  by_cases ht : t ∈ Icc (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ)
  swap
  · have : signedRate (D.zigzagCurves ε) c = signedRate (D.zigzagCurves 1) c := by
      have hx : ∀ a : Fin n × ℝ, heightAt (D.zigzagCurves 1) a = t →
          D.zigzagCurves ε a.1 =ᶠ[𝓝 a.2] D.zigzagCurves 1 a.1 := fun a ha => by
        have hx' := (D.height_zigzagCurves 1 a.1 a.2).1.1 (by
          rw [show height (D.zigzagCurves 1 a.1 a.2) = t from ha]; exact ht)
        exact ((D.height_zigzagCurves ε a.1 a.2).2 hx').trans
          ((D.height_zigzagCurves 1 a.1 a.2).2 hx').symm
      exact signedRate_congr (hx _ e1) (hx _ e2)
    rw [this]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  have x1 : |D.offset c.1.1 c.1.2| ≤ 4 * D.δ := D.abs_offset_le (e1 ▸ ht)
  have x2 : |D.offset c.2.1 c.2.2| ≤ 4 * D.δ := D.abs_offset_le (e2 ▸ ht)
  have hlt : 4 * D.δ < D.η / 2 := by linarith [D.small.2.1, D.delta_pos]
  have hrate := fun e => D.signedRate_zigzagCurves e (c := c) (x1.trans_lt hlt) (x2.trans_lt hlt)
  rw [hrate ε, hrate 1, Complex.ofReal_one, one_mul, one_mul, norm_mul, norm_mul _ (_ / _),
    mul_left_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.1.ne'
  -- one end on the strand, the other not: the denominators are comparable
  have hmixed : ∀ B τ W : ℂ, ‖τ‖ < D.sep → 3 * D.sep ≤ ‖W‖ → ‖W‖ ≤ 2 * |M| →
      ‖(ε : ℂ) * B / (W + (ε : ℂ) * τ)‖ ≤ C * ‖B / (W + τ)‖ := by
    intro B τ W hτ hW hW'
    have hετ : ‖(ε : ℂ) * τ‖ ≤ ‖τ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hε.2
    have hlo : 2 * D.sep ≤ ‖W + (ε : ℂ) * τ‖ := by
      have := norm_sub_le (W + (ε : ℂ) * τ) ((ε : ℂ) * τ)
      rw [add_sub_cancel_right] at this
      linarith
    have hhi : ‖W + τ‖ ≤ 2 * |M| + D.sep := (norm_add_le _ _).trans (by linarith)
    have hpos : 0 < ‖W + τ‖ := by
      have := norm_sub_le (W + τ) τ
      rw [add_sub_cancel_right] at this
      linarith
    rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε.1]
    calc ε * ‖B‖ / ‖W + (ε : ℂ) * τ‖ ≤ ‖B‖ / (2 * D.sep) :=
          div_le_div₀ (norm_nonneg _) (mul_le_of_le_one_left (norm_nonneg _) hε.2)
            (by linarith) hlo
      _ = (2 * |M| + D.sep) / (2 * D.sep) * (‖B‖ / (2 * |M| + D.sep)) := by
          have : (0 : ℝ) < 2 * |M| + D.sep := by positivity
          field_simp
      _ ≤ C * (‖B‖ / ‖W + τ‖) := by
          refine mul_le_mul (le_add_of_nonneg_left zero_le_one) ?_ (by positivity) (by linarith)
          exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hhi
  have hT2 : ‖D.T c.1.1 c.1.2 - D.T c.2.1 c.2.2‖ ≤ 2 * |M| := by
    have h1 := (hM c.1.1 c.1.2).trans (le_abs_self M)
    have h2 := (hM c.2.1 c.2.2).trans (le_abs_self M)
    exact (norm_sub_le _ _).trans (by linarith)
  have hτ1 := D.norm_tilt_lt (x1.trans (by linarith [D.eta_pos]))
  have hτ2 := D.norm_tilt_lt (x2.trans (by linarith [D.eta_pos]))
  rcases D.band_cases x1 with ⟨-, hA⟩ | ⟨a0, a1, -, hA⟩ <;>
    rcases D.band_cases x2 with ⟨-, hB⟩ | ⟨b0, b1, -, hB⟩
  · rw [hA, hB, sub_self, zero_add, zero_add, mul_div_mul_left _ _ hε0]
    exact le_mul_of_one_le_left (norm_nonneg _) hC
  · have h2 : D.tiltRate c.2 = 0 := by simp [tiltRate, b1]
    rw [h2, b0, sub_zero, sub_zero]
    exact hmixed _ _ _ hτ1 (by rw [hA, norm_sub_rev]; exact hB) hT2
  · have h1 : D.tiltRate c.1 = 0 := by simp [tiltRate, a1]
    rw [h1, a0, zero_sub, zero_sub]
    exact hmixed _ _ _ (by rwa [norm_neg]) (by rw [hB]; exact hA) hT2
  · simp [tiltRate, a1, b1]

/-- In the band a chord between two points of the strand has a rate that does not depend on the
slope, and every other rate tends to zero; outside the band nothing depends on the slope. -/
theorem tendsto_signedRate {a b : ℝ} (ha : D.s₀ - D.ρ < a) (hb : b < D.s₀ + D.ρ)
    (hch : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ 4 * D.δ ↔ s ∈ Icc a b))
    {t : ℝ} (ht₁ : t ≠ height (γ i D.s₀) - 4 * D.δ) (ht₂ : t ≠ height (γ i D.s₀) + 4 * D.δ)
    {c : (Fin n × ℝ) × (Fin n × ℝ)} (hc : c ∈ chordsAt (D.zigzagCurves 1) t) :
    Tendsto (fun k : ℕ => signedRate (D.zigzagCurves (1 / ((k : ℝ) + 1))) c) atTop
      (𝓝 (D.limitRate a b c)) := by
  classical
  obtain ⟨c1, c2, e1, e2, -⟩ := hc
  by_cases ht : t ∈ D.band
  swap
  · have ht' : t ∉ Icc (height (γ i D.s₀) - 4 * D.δ) (height (γ i D.s₀) + 4 * D.δ) := fun h =>
      ht ⟨lt_of_le_of_ne h.1 (Ne.symm ht₁), lt_of_le_of_ne h.2 ht₂⟩
    have hx : ∀ ε, ∀ a : Fin n × ℝ, heightAt (D.zigzagCurves 1) a = t →
        D.zigzagCurves ε a.1 =ᶠ[𝓝 a.2] D.zigzagCurves 1 a.1 := fun ε a ha => by
      have hx' := (D.height_zigzagCurves 1 a.1 a.2).1.1 (by
        rw [show height (D.zigzagCurves 1 a.1 a.2) = t from ha]; exact ht')
      exact ((D.height_zigzagCurves ε a.1 a.2).2 hx').trans
        ((D.height_zigzagCurves 1 a.1 a.2).2 hx').symm
    have hlim : D.limitRate a b c = signedRate (D.zigzagCurves 1) c := by
      rw [limitRate, if_neg fun h => ht ((show height (D.zigzagCurves 1 c.1.1 c.1.2) = t from e1) ▸
          h.1)]
    rw [hlim]
    refine tendsto_const_nhds.congr fun k => (signedRate_congr (hx _ _ e1) (hx _ _ e2)).symm
  have x1 : |D.offset c.1.1 c.1.2| ≤ 4 * D.δ := D.abs_offset_le (e1 ▸ Ioo_subset_Icc_self ht)
  have x2 : |D.offset c.2.1 c.2.2| ≤ 4 * D.δ := D.abs_offset_le (e2 ▸ Ioo_subset_Icc_self ht)
  have hlt : 4 * D.δ < D.η / 2 := by linarith [D.small.2.1, D.delta_pos]
  have hrate := fun e => D.signedRate_zigzagCurves e (c := c) (x1.trans_lt hlt) (x2.trans_lt hlt)
  have hη : ∀ {x : ℝ}, x ≤ 4 * D.δ → x ≤ D.η := fun h => by linarith [D.eta_pos]
  -- being on the strand means being in the window
  have hwin : ∀ p : Fin n × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → |D.offset p.1 p.2| ≤ 4 * D.δ →
      ((p.1 = i ∧ p.2 ∈ Icc a b) ↔ D.P p.1 p.2 = 1) := by
    intro p hp hx
    constructor
    · rintro ⟨hpi, hs⟩
      rw [hpi] at hx ⊢
      exact D.straight.strand _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hη hx)
    · intro hP
      obtain ⟨hpi, hn⟩ := D.strand_mem hp (hη hx) hP
      rw [hpi] at hx
      exact ⟨hpi, (hch _ hn.le).1 hx⟩
  have hmem : height (D.zigzagCurves 1 c.1.1 c.1.2) ∈ D.band :=
    (show height (D.zigzagCurves 1 c.1.1 c.1.2) = t from e1).symm ▸ ht
  by_cases hboth : D.P c.1.1 c.1.2 = 1 ∧ D.P c.2.1 c.2.2 = 1
  · rw [limitRate, if_neg fun h => h.2 ⟨(hwin _ c1 x1).2 hboth.1, (hwin _ c2 x2).2 hboth.2⟩]
    refine tendsto_const_nhds.congr fun k => ?_
    have hT : D.T c.1.1 c.1.2 = D.T c.2.1 c.2.2 := by
      rcases D.band_cases x1 with ⟨-, h⟩ | ⟨-, -, h, -⟩
      · rcases D.band_cases x2 with ⟨-, h'⟩ | ⟨-, -, h', -⟩
        · rw [h, h']
        · rw [hboth.2] at h'; exact absurd h' one_ne_zero
      · rw [hboth.1] at h; exact absurd h one_ne_zero
    rw [hrate, hrate, hT, sub_self, zero_add, zero_add,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (by positivity)),
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (by positivity))]
  · rw [limitRate, if_pos ⟨hmem, fun h => hboth ⟨(hwin _ c1 x1).1 h.1, (hwin _ c2 x2).1 h.2⟩⟩]
    simp only [hrate]
    have hε : Tendsto (fun k : ℕ => (((1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [Complex.ofReal_zero] at this
    rcases D.band_cases x1 with ⟨hp, hA⟩ | ⟨a0, a1, -, hA⟩
    · rcases D.band_cases x2 with ⟨hq, -⟩ | ⟨b0, b1, -, hB⟩
      · exact absurd ⟨hp, hq⟩ hboth
      · have hW : D.T c.1.1 c.1.2 - D.T c.2.1 c.2.2 ≠ 0 := by
          rw [hA, ← norm_pos_iff, norm_sub_rev]; linarith [D.straight.pos.2.2]
        have := ((hε.mul_const (D.tiltRate c.1 - D.tiltRate c.2)).div
          (tendsto_const_nhds.add (hε.mul_const (D.tilt c.1.1 c.1.2 - D.tilt c.2.1 c.2.2)))
          (show D.T c.1.1 c.1.2 - D.T c.2.1 c.2.2 + 0 * _ ≠ 0 by simpa using hW)).const_mul
          (downSign (D.zigzagCurves 1) c.1 * downSign (D.zigzagCurves 1) c.2)
        simpa using this
    · rcases D.band_cases x2 with ⟨-, hB⟩ | ⟨b0, b1, -, -⟩
      · have hW : D.T c.1.1 c.1.2 - D.T c.2.1 c.2.2 ≠ 0 := by
          rw [hB, ← norm_pos_iff]; linarith [D.straight.pos.2.2]
        have := ((hε.mul_const (D.tiltRate c.1 - D.tiltRate c.2)).div
          (tendsto_const_nhds.add (hε.mul_const (D.tilt c.1.1 c.1.2 - D.tilt c.2.1 c.2.2)))
          (show D.T c.1.1 c.1.2 - D.T c.2.1 c.2.2 + 0 * _ ≠ 0 by simpa using hW)).const_mul
          (downSign (D.zigzagCurves 1) c.1 * downSign (D.zigzagCurves 1) c.2)
        simpa using this
      · simp [tiltRate, a1, b1]

/-- The series `X` gives the integrals of the window `[a, b]` of the squeezed zigzag. -/
def IsWindowTerm (a b : ℝ) (X : ∀ l, ChordSpace ℂ Skeleton.circle l) : Prop :=
  ∀ l (ψ : ChordSpace ℂ Skeleton.circle l →ₗ[ℂ] ℂ),
    IntegrableOn (fun u => ψ (windowIntegrand (D.zigzagCurves 1) (D.limitRate a b) i a b l u))
        (tuples (levels (D.zigzagCurves 1) ∩ D.band) l) ∧
      ψ (X l) = prefactor l * ∫ u in tuples (levels (D.zigzagCurves 1) ∩ D.band) l,
        ψ (windowIntegrand (D.zigzagCurves 1) (D.limitRate a b) i a b l u)

variable
  (hD : ∀ γ₁ γ₂ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), MorseDeformation γ₁ γ₂ →
    ∀ Z, HasIntegral γ₁ Z → HasIntegral γ₂ Z)

include hD in
/-- The integral of the zigzag on the given curves is the integral of the limiting rates. -/
theorem hasTerm_limitRate {a b : ℝ} (ha : D.s₀ - D.ρ < a) (hb : b < D.s₀ + D.ρ)
    (hch : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ 4 * D.δ ↔ s ∈ Icc a b))
    {Z' : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hZ' : HasIntegral (replaceHeight γ i D.newHeight) Z') (m : ℕ)
    (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ) :
    IntegrableOn (fun t => φ (weightedIntegrand (D.zigzagCurves 1) (D.limitRate a b) m t))
        (simplex (D.zigzagCurves 1) m) ∧
      φ (Z' m) = prefactor m * ∫ t in simplex (D.zigzagCurves 1) m,
        φ (weightedIntegrand (D.zigzagCurves 1) (D.limitRate a b) m t) := by
  have hε : ∀ k : ℕ, (1 / ((k : ℝ) + 1)) ∈ Ioc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]⟩
  obtain ⟨C, hC⟩ := D.exists_norm_signedRate_le
  have hzig := (D.deformation_zigzagCurves (ε := 1) ⟨one_pos, le_rfl⟩).right
  refine hasTerm_weighted_of_tendsto (γ := fun k : ℕ => D.zigzagCurves (1 / ((k : ℝ) + 1)))
    hzig.smooth hzig.periodic (fun k c => by simp [D.height_comp_zigzagCurves])
    (fun k => hD _ _ (D.deformation_zigzagCurves (hε k)) Z' hZ' m) (hzig.integrableOn_absWeight m) C
    (fun k t _ c hc => hC _ (hε k) t c hc) ?_ φ
  filter_upwards [compl_mem_ae_iff.2 (measure_union_null
    (Real.volume_singleton (a := height (γ i D.s₀) - 4 * D.δ))
    (Real.volume_singleton (a := height (γ i D.s₀) + 4 * D.δ)))] with t ht _ c hc
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at ht
  exact D.tendsto_signedRate ha hb hch ht.1 ht.2 hc

include hD in
/-- The integral of the zigzag on the given curves is the connected sum of their integral and the
terms of the window. -/
theorem eq_connectSumAt {a b : ℝ} (ha : D.s₀ - D.ρ < a) (hab : a ≤ b) (hb : b < D.s₀ + D.ρ)
    (hch : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ 4 * D.δ ↔ s ∈ Icc a b) ∧
      (|D.offset i s| < 4 * D.δ ↔ s ∈ Ioo a b))
    {Z Z' : ∀ m, ChordSpace ℂ (Skeleton.circles n) m} {X : ∀ l, ChordSpace ℂ Skeleton.circle l}
    (hZ : HasIntegral γ Z) (hZ' : HasIntegral (replaceHeight γ i D.newHeight) Z')
    (hX : D.IsWindowTerm a b X) :
    Z' = connectSumAt (.inl i) (UnframedCircleSeries.mk X) Z := by
  funext m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero, (D.hasTerm_limitRate hD ha hb (fun s hs => (hch s hs).1) hZ' m φ).2]
  exact ((D.isBandInsertion ha hab hb hch).hasTerm_weighted
    (hD _ _ D.deformation_push Z hZ) hX φ).2.symm

end InsertionData

end Canon.Kontsevich
