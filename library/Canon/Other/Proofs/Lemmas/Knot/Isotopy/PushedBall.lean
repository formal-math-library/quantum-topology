import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Radial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A ball pushed into a neighbourhood of a sector

A ball and segments of rays from its centre in one half plane are carried into a given
neighbourhood of a sector of an annulus of that half plane by an isotopy of space that rests
outside the annulus.

## Main results

* `Canon.AmbientIsotopy.exists_pushedBall`
-/

noncomputable section

open Set Metric
open scoped ContDiff

namespace Canon.AmbientIsotopy

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point at a distance from the origin in the direction of a point. -/
private def atRadius (c : ℝ) (v : E3) : E3 := (c / ‖v‖) • v

private lemma norm_atRadius {c : ℝ} (hc : 0 ≤ c) {v : E3} (hv : v ≠ 0) : ‖atRadius c v‖ = c := by
  rw [atRadius, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact div_mul_cancel₀ c (norm_ne_zero_iff.2 hv)

/-- Directions of nearby points are nearby. -/
private lemma norm_atRadius_sub_le {c : ℝ} (hc : 0 ≤ c) {v z : E3} (hz : z ≠ 0) :
    ‖atRadius c v - atRadius c z‖ ≤ c * (2 * ‖v - z‖ / ‖z‖) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have key : ‖atRadius c v - atRadius c z‖ ≤
      |c / ‖v‖ - c / ‖z‖| * ‖v‖ + c / ‖z‖ * ‖v - z‖ := by
    have : atRadius c v - atRadius c z =
        (c / ‖v‖ - c / ‖z‖) • v + (c / ‖z‖) • (v - z) := by
      rw [atRadius, atRadius, sub_smul, smul_sub]
      abel
    rw [this]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg hc hz'.le)]
  refine key.trans ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [norm_zero, mul_zero, zero_add, zero_sub, norm_neg]
    rw [mul_div_assoc, div_self hz'.ne', div_mul_cancel₀ _ hz'.ne']
    linarith
  · have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : |c / ‖v‖ - c / ‖z‖| * ‖v‖ = c / ‖z‖ * |‖z‖ - ‖v‖| := by
      rw [show c / ‖v‖ - c / ‖z‖ = c / (‖v‖ * ‖z‖) * (‖z‖ - ‖v‖) by field_simp, abs_mul,
        abs_of_nonneg (by positivity)]
      field_simp
    have h2 : |‖z‖ - ‖v‖| ≤ ‖v - z‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le z v
    rw [h1]
    calc c / ‖z‖ * |‖z‖ - ‖v‖| + c / ‖z‖ * ‖v - z‖
        ≤ c / ‖z‖ * ‖v - z‖ + c / ‖z‖ * ‖v - z‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity)) _
      _ = c * (2 * ‖v - z‖ / ‖z‖) := by ring

variable {n : ℕ} (x : Fin n → ℝ) (σ : ℝ)

/-- A sum of positive multiples of two of the directions is a multiple of one between them. -/
private lemma exists_between {i j : Fin n} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ∃ s, (∃ i j, x i ≤ s ∧ s ≤ x j) ∧
      a • (!₂[x i, σ, 0] : E3) + b • !₂[x j, σ, 0] = (a + b) • !₂[s, σ, 0] := by
  refine ⟨(a * x i + b * x j) / (a + b), ?_, ?_⟩
  · rcases le_total (x i) (x j) with h | h
    · refine ⟨i, j, ?_, ?_⟩
      · rw [le_div_iff₀ hab]; nlinarith
      · rw [div_le_iff₀ hab]; nlinarith
    · refine ⟨j, i, ?_, ?_⟩
      · rw [le_div_iff₀ hab]; nlinarith
      · rw [div_le_iff₀ hab]; nlinarith
  · ext k
    fin_cases k <;> simp <;> field_simp

/-- A translation of a small distance along a unit vector, near the origin, that rests outside the
unit ball. -/
private lemma exists_translation {u : E3} (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (τ : ℝ) (T : AmbientIsotopy), 0 < τ ∧ τ ≤ δ ∧
      (∀ v, ‖v‖ ≤ 1 / 2 → T.toFun 1 v = v + τ • u) ∧
      (∀ s v, 1 ≤ ‖v‖ → T.toFun s v = v) ∧
      ∀ v, ∃ c ∈ Icc 0 τ, T.toFun 1 v = v + c • u := by
  let χ : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.contDiff.continuous_fderiv (n := ∞)
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set τ := min δ (1 / (2 * (C + 1))) with hτd
  have hτ : 0 < τ := by positivity
  have hτC : C * τ ≤ 1 / 2 := by
    have h := min_le_right δ (1 / (2 * (C + 1)))
    rw [← hτd, le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨T, U, hTs, hUs, hUT, hTU, hT0, hT, hT'⟩ := exists_isotopy_of_small
    (X := fun v => (τ * χ v) • u) ((contDiff_const.mul χ.contDiff).smul contDiff_const) fun v => by
      have hd : HasFDerivAt (fun v => (τ * χ v) • u) ((τ • fderiv ℝ χ v).smulRight u) v :=
        (((χ.contDiff.differentiable (n := ∞) (by simp) v).hasFDerivAt.const_mul τ).smul_const u)
      rw [hd.fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
      push_cast
      rw [ContinuousLinearMap.norm_smulRight_apply, hu, mul_one, norm_smul,
        Real.norm_of_nonneg hτ.le]
      linarith [mul_le_mul_of_nonneg_left (hC v) hτ.le]
  refine ⟨τ, ⟨T, U, hTs, hUs, hUT, hTU, hT0⟩, hτ, min_le_left _ _, fun v hv => ?_,
    fun s v hv => hT' s v ?_, fun v => ?_⟩
  · show T 1 v = _
    rw [hT, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hv), mul_one]
  · rw [χ.zero_of_le_dist (show χ.rOut ≤ dist v 0 by rwa [dist_zero_right]), mul_zero, zero_smul]
  · exact ⟨τ * χ v, ⟨mul_nonneg hτ.le χ.nonneg, mul_le_of_le_one_right hτ.le χ.le_one⟩, hT v⟩

/-- The radii from `a` to `pb` are squeezed to those from `pa` to `pb` along the rays, with the
radii from `pb` on at rest. -/
private lemma exists_squeezedRadii {a b pa pb : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < pb)
    (hapa : a / 2 < pa) (hp : pa < pb) :
    ∃ (R : AmbientIsotopy) (h : ℝ → ℝ), (∀ s v, pb ≤ ‖v‖ → R.toFun s v = v) ∧
      (∀ ρ, a ≤ ρ → ρ ≤ pb → h ρ ∈ Icc pa pb) ∧
      ∀ v, R.toFun 1 v = (h ‖v‖ / ‖v‖) • v := by
  set m := ((pa + pb) / 2 - pa) / (b - a)
  have hm : 0 < m := div_pos (by linarith) (by linarith)
  obtain ⟨R, h, hh, hh', hmono, hfix, -, hs⟩ := exists_radial (a := a) (b := b)
    (l := a / 2) (r := pb) (by linarith) (by linarith) hab.le hb
    (g := fun t => pa + m * (t - a))
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    (fun t => by
      have hd : HasDerivAt (fun t => pa + m * (t - a)) m t := by
        simpa using (((hasDerivAt_id t).sub_const a).const_mul m).const_add pa
      rwa [hd.deriv])
    (by simpa using hapa) (by
      simp only [m]
      rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
      linarith)
  refine ⟨R, h, fun s v hv => hfix s v fun h' => h'.2.not_ge hv, fun ρ h1 h2 => ?_, hs⟩
  have e1 : h a = pa := by simpa using hh a ⟨le_rfl, hab.le⟩
  have e2 : h pb = pb := hh' pb fun h' => lt_irrefl _ h'.2
  exact ⟨e1 ▸ hmono.monotone h1, e2 ▸ hmono.monotone h2⟩

/-- The unit vector in the direction of a point. -/
private lemma norm_inv_smul {v : E3} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- A bound below on a sum of positive multiples of two of the directions. -/
private lemma le_norm_between {M ρ c K s : ℝ} {i j : Fin n} (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hM : ∀ i, ‖(!₂[x i, σ, 0] : E3)‖ ≤ M) (hσ : σ ≠ 0)
    (hK : K = ρ * ‖(!₂[x i, σ, 0] : E3)‖⁻¹ + c * ‖(!₂[x j, σ, 0] : E3)‖⁻¹) :
    |σ| / M * max ρ c ≤ ‖K • (!₂[s, σ, 0] : E3)‖ := by
  have hσw : ∀ s, |σ| ≤ ‖(!₂[s, σ, 0] : E3)‖ := fun s => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (!₂[s, σ, 0] : E3) 1
  have hpos : ∀ s, 0 < ‖(!₂[s, σ, 0] : E3)‖ := fun s => (abs_pos.2 hσ).trans_le (hσw s)
  have hM0 : 0 < M := (hpos _).trans_le (hM i)
  have hb : ∀ i, M⁻¹ ≤ ‖(!₂[x i, σ, 0] : E3)‖⁻¹ := fun i => inv_anti₀ (hpos _) (hM i)
  have h1 : (ρ + c) * M⁻¹ ≤ K := by
    rw [hK, add_mul]
    linarith [mul_le_mul_of_nonneg_left (hb i) hρ, mul_le_mul_of_nonneg_left (hb j) hc]
  have hK0 : 0 ≤ K := le_trans (by positivity) h1
  rw [norm_smul, Real.norm_of_nonneg hK0]
  calc |σ| / M * max ρ c ≤ |σ| / M * (ρ + c) :=
        mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (by positivity)
    _ = (ρ + c) * M⁻¹ * |σ| := by ring
    _ ≤ K * ‖(!₂[s, σ, 0] : E3)‖ := mul_le_mul h1 (hσw s) (abs_nonneg σ) hK0

/-- The sector has a margin in the given open set. -/
private lemma exists_margin [NeZero n] (hσ : σ ≠ 0) {pa pb : ℝ} (hpa : 0 < pa)
    {O : Set E3} (hO : IsOpen O)
    (hS : ∀ s, (∃ i j, x i ≤ s ∧ s ≤ x j) → ∀ k : ℝ, 0 < k →
      ‖k • (!₂[s, σ, 0] : E3)‖ ∈ Icc pa pb → k • !₂[s, σ, 0] ∈ O) :
    ∃ η > 0, ∀ {v : E3} {s ρ : ℝ}, (∃ i j, x i ≤ s ∧ s ≤ x j) → ρ ∈ Icc pa pb →
      ‖v - atRadius ρ !₂[s, σ, 0]‖ < η → v ∈ O := by
  set w : ℝ → E3 := fun s => !₂[s, σ, 0]
  have hw0 : ∀ s, w s ≠ 0 := fun s h => hσ (by simpa [w] using congrArg (fun q : E3 => q 1) h)
  obtain ⟨imin, himin⟩ := Finite.exists_min x
  obtain ⟨imax, himax⟩ := Finite.exists_max x
  set S : Set E3 := (fun p : ℝ × ℝ => atRadius p.2 (w p.1)) ''
    (Icc (x imin) (x imax) ×ˢ Icc pa pb)
  have hSc : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    have hw : Continuous fun p : ℝ × ℝ => w p.1 := by fun_prop
    exact ((continuous_snd.div hw.norm fun p => norm_ne_zero_iff.2 (hw0 _)).smul hw)
  have hSO : S ⊆ O := by
    rintro _ ⟨⟨s, ρ⟩, ⟨hs, hρ⟩, rfl⟩
    have hρ0 : 0 < ρ := hpa.trans_le hρ.1
    refine hS s ⟨imin, imax, hs.1, hs.2⟩ _ (div_pos hρ0 (norm_pos_iff.2 (hw0 s))) ?_
    exact (norm_atRadius hρ0.le (hw0 s)).symm ▸ hρ
  obtain ⟨η, hη, hηO⟩ := hSc.exists_thickening_subset_open hO hSO
  refine ⟨η, hη, fun {v s ρ} ⟨i, j, hi, hj⟩ hρ hv => hηO (mem_thickening_iff.2
    ⟨_, ⟨(s, ρ), ⟨⟨(himin i).trans hi, hj.trans (himax j)⟩, hρ⟩, rfl⟩, ?_⟩)⟩
  rwa [dist_eq_norm]

/-- **The ball pushed into a sector.** An isotopy of space that rests outside the ball of radius
`pb` carries the unit ball, and the segments of the rays through the points `(x j, σ, 0)` between
the radii `1` and `pb`, into a neighbourhood of the sector between these rays and the radii `pa`
and `pb`. -/
theorem exists_pushedBall [NeZero n] (hσ : σ ≠ 0) {pa pb : ℝ} (h1 : 1 < pa) (hab : pa < pb)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hS : ∀ s, (∃ i j, x i ≤ s ∧ s ≤ x j) → ∀ k : ℝ, 0 < k →
      ‖k • (!₂[s, σ, 0] : EuclideanSpace ℝ (Fin 3))‖ ∈ Icc pa pb → k • !₂[s, σ, 0] ∈ O) :
    ∃ A : AmbientIsotopy, (∀ s v, pb ≤ ‖v‖ → A.toFun s v = v) ∧
      (∀ v, ‖v‖ ≤ 1 → A.toFun 1 v ∈ O) ∧
      ∀ j, ∀ k : ℝ, 0 < k → ‖k • (!₂[x j, σ, 0] : EuclideanSpace ℝ (Fin 3))‖ ∈ Icc 1 pb →
        A.toFun 1 (k • !₂[x j, σ, 0]) ∈ O := by
  set w : ℝ → E3 := fun s => !₂[s, σ, 0]
  have hw0 : ∀ s, w s ≠ 0 := fun s h => hσ (by simpa [w] using congrArg (fun q : E3 => q 1) h)
  obtain ⟨η, hη, hin⟩ := exists_margin x σ hσ (by linarith : 0 < pa) hO hS
  obtain ⟨τ, T, hτ, hτδ, hT, hT1, hTc⟩ := exists_translation (norm_inv_smul (hw0 (x 0)))
    (δ := min (1 / 2) ((pb - 1) / 2)) (lt_min (by norm_num) (by linarith))
  set u := ‖w (x 0)‖⁻¹ • w (x 0) with hu
  have hτ2 : τ ≤ 1 / 2 := hτδ.trans (min_le_left _ _)
  have hτb : τ ≤ (pb - 1) / 2 := hτδ.trans (min_le_right _ _)
  have hσw : ∀ s, |σ| ≤ ‖w s‖ := fun s => by
    simpa [w, Real.norm_eq_abs] using PiLp.norm_apply_le (w s) 1
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 < M ∧ ∀ j, ‖w (x j)‖ ≤ M :=
    ⟨∑ j, ‖w (x j)‖, Finset.sum_pos (fun j _ => norm_pos_iff.2 (hw0 _)) ⟨0, Finset.mem_univ _⟩,
      fun j => Finset.single_le_sum (f := fun j => ‖w (x j)‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ j)⟩
  set q := |σ| / M
  have hq : 0 < q := div_pos (abs_pos.2 hσ) hM0
  have hq1 : q ≤ 1 := (div_le_one hM0).2 ((hσw _).trans (hM 0))
  set a := q * τ / 2 with had
  have ha : 0 < a := by positivity
  have haτ : a ≤ τ / 2 := by
    have := mul_le_of_le_one_left hτ.le hq1
    linarith
  obtain ⟨R₂, h₂, hfix₂, hr₂, hs₂⟩ := exists_squeezedRadii (a := a) (b := 1 + τ) (pa := pa)
    (pb := pb) ha (by linarith) (by linarith) (by linarith) hab
  obtain ⟨ε, hε, hε1, hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ τ / 4 ∧ pb * (2 * ε / τ) < η := by
    have hpb : 0 < pb := by linarith
    refine ⟨min (τ / 4) (η * τ / (4 * pb)), by positivity, min_le_left _ _, ?_⟩
    have h := min_le_right (τ / 4) (η * τ / (4 * pb))
    rw [le_div_iff₀ (by linarith)] at h
    rw [← mul_div_assoc, div_lt_iff₀ hτ]
    linarith [mul_pos hη hτ]
  obtain ⟨R₁, f, hf, hf', hmf, hfix₁, hn₁, hs₁⟩ := exists_radial (a := 1) (b := 1)
    (l := ε / 2) (r := pb) (by linarith) (by linarith) le_rfl (by linarith)
    (g := fun t => t - (1 - ε)) (contDiff_id.sub contDiff_const) (fun t => by simp)
    (by linarith) (by linarith)
  have hf1 : f 1 = ε := by rw [hf 1 ⟨le_rfl, le_rfl⟩]; ring
  have hA : ∀ s v, ((R₁.trans T).trans R₂).toFun s v =
      R₂.toFun s (T.toFun s (R₁.toFun s v)) := fun _ _ => rfl
  refine ⟨(R₁.trans T).trans R₂, fun s v hv => ?_, fun v hv => ?_, fun j k hk hkn => ?_⟩
  · rw [hA, hfix₁ s v fun hm => hm.2.not_ge hv, hT1 s v (by linarith), hfix₂ s v hv]
  · set z := R₁.toFun 1 v
    have hz : ‖z‖ ≤ ε := by rw [hn₁]; exact hf1 ▸ hmf.monotone hv
    have hτu : ‖τ • u‖ = τ := by
      rw [norm_smul, hu, norm_inv_smul (hw0 _), Real.norm_of_nonneg hτ.le, mul_one]
    have h0 : τ • u ≠ 0 := norm_ne_zero_iff.1 (hτu.trans_ne hτ.ne')
    have hn : ‖z + τ • u‖ ≤ τ + ε := by linarith [norm_add_le z (τ • u)]
    have hn' : τ - ε ≤ ‖z + τ • u‖ := by
      have := norm_sub_norm_le (τ • u) (-z)
      rw [sub_neg_eq_add, add_comm, norm_neg] at this
      linarith
    have hρ := hr₂ ‖z + τ • u‖ (by linarith) (by linarith)
    refine hin (s := x 0) ⟨0, 0, le_rfl, le_rfl⟩ hρ ?_
    rw [hA, hT z (by linarith), hs₂,
      show atRadius (h₂ ‖z + τ • u‖) (w (x 0)) = atRadius (h₂ ‖z + τ • u‖) (τ • u) by
        rw [atRadius, atRadius, hτu, hu, smul_smul, smul_smul]
        congr 1
        have := norm_ne_zero_iff.2 (hw0 (x 0))
        field_simp]
    refine (norm_atRadius_sub_le (by linarith [hρ.1]) h0).trans_lt (lt_of_le_of_lt ?_ hε3)
    rw [hτu, add_sub_cancel_right]
    refine mul_le_mul hρ.2 ?_ (by positivity) (by linarith)
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  · set z := R₁.toFun 1 (k • w (x j))
    set ρ := f ‖k • w (x j)‖ with hρd
    have hρm : ρ ∈ Icc ε pb := ⟨hf1 ▸ hmf.monotone hkn.1,
      (hf' pb fun hm => lt_irrefl _ hm.2) ▸ hmf.monotone hkn.2⟩
    have hρ0 : 0 < ρ := hε.trans_le hρm.1
    have hz : z = (ρ * ‖w (x j)‖⁻¹) • w (x j) := by
      show R₁.toFun 1 _ = _
      rw [hs₁, ← hρd, norm_smul, Real.norm_of_nonneg hk.le, smul_smul]
      congr 1
      have := norm_ne_zero_iff.2 (hw0 (x j))
      field_simp
    have hzn : ‖z‖ = ρ := by
      rw [hz, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 _)), mul_one]
    obtain ⟨c, hc, hTz⟩ := hTc z
    have hpos : ∀ i, 0 < ‖w (x i)‖⁻¹ := fun i => inv_pos.2 (norm_pos_iff.2 (hw0 _))
    obtain ⟨s, hs, he⟩ := exists_between x σ (i := j) (j := 0)
      (a := ρ * ‖w (x j)‖⁻¹) (b := c * ‖w (x 0)‖⁻¹) (mul_nonneg hρ0.le (hpos j).le)
      (mul_nonneg hc.1 (hpos 0).le)
      (add_pos_of_pos_of_nonneg (mul_pos hρ0 (hpos j)) (mul_nonneg hc.1 (hpos 0).le))
    set K := ρ * ‖w (x j)‖⁻¹ + c * ‖w (x 0)‖⁻¹ with hK
    have hK0 : 0 < K :=
      add_pos_of_pos_of_nonneg (mul_pos hρ0 (hpos j)) (mul_nonneg hc.1 (hpos 0).le)
    have hTs : T.toFun 1 z = K • w s := by
      rw [hTz, ← he, hz, hu, smul_smul]
    have hup : ‖T.toFun 1 z‖ ≤ pb := by
      rcases le_or_gt 1 ‖z‖ with h | h
      · rw [hT1 1 z h, hzn]
        exact hρm.2
      · rw [hTz]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, hu, norm_inv_smul (hw0 _), mul_one, Real.norm_of_nonneg hc.1]
        linarith [hc.2]
    have hlo : a ≤ ‖T.toFun 1 z‖ := by
      have hmax : τ / 2 ≤ max ρ c := by
        rcases le_or_gt ρ (1 / 2) with h | h
        · refine le_max_of_le_right ?_
          have e := hTz.symm.trans (hT z (hzn.trans_le h))
          have := congrArg (fun q : E3 => ‖q - z‖) e
          simp only [add_sub_cancel_left, norm_smul, hu, norm_inv_smul (hw0 _), mul_one,
            Real.norm_of_nonneg hc.1, Real.norm_of_nonneg hτ.le] at this
          linarith
        · exact le_max_of_le_left (by linarith)
      rw [hTs]
      refine le_trans ?_ (le_norm_between x σ (i := j) (j := 0) hρ0.le hc.1 hM hσ hK)
      rw [had]
      linarith [mul_le_mul_of_nonneg_left hmax hq.le]
    refine hin hs (hr₂ _ hlo hup) ?_
    rw [hA, show R₁.toFun 1 (k • !₂[x j, σ, 0]) = z from rfl, hs₂, hTs, atRadius, smul_smul,
      norm_smul, Real.norm_of_nonneg hK0.le,
      show h₂ (K * ‖w s‖) / (K * ‖w s‖) * K = h₂ (K * ‖w s‖) / ‖w s‖ by
        field_simp, sub_self, norm_zero]
    exact hη

end Canon.AmbientIsotopy

end
