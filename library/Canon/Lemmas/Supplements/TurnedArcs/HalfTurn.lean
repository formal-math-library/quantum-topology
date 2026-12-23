/-
A half turn of a rectangle of a relative framed link near its first end.
-/
import Canon.Lemmas.Supplements.TurnedArcs.BallPush
import Canon.Lemmas.Skein.Relative.Narrow
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.TwistCount

/-!
# A half turn near an end

A rectangle of a relative framed link can be turned by a half turn near its first end, inside a
given neighbourhood of this end, so that it stays embedded and does not meet the rest of the link.
The turn takes place in a small flat ball around a piece of the centre line, where the rectangle is
made narrow.

## Main results

* `Supplements.TurnedArcs.exists_halfTurn`: the half turn near the first end of a rectangle.
-/

open scoped Manifold ContDiff Topology
open Set Skein StripSurgery KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **A half turn near the first end of a rectangle.**  Let the part of the rectangle `a j` of a
relative framed link up to the depth `η₀` lie in the open set `U`.  Then this part can be made
narrower and turned by a half turn, from the angle `-π` at the end to the angle `0`, between the
depths `η₁` and `η₂`, so that it is an embedded rectangle in `U` which meets the rest of the link
nowhere. -/
theorem exists_halfTurn (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3)
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) {η₀ : ℝ} (hη₀ : 0 < η₀) (hη₀' : η₀ < 1) {U : Set W}
    (hU : IsOpen U) (haU : ∀ q ∈ Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1, a j q ∈ U) :
    ∃ (D : ℝ × ℝ × W → W) (θ w : ℝ → ℝ) (η₁ η₂ : ℝ), IsPush I D ∧ ContDiff ℝ ∞ θ ∧
      ContDiff ℝ ∞ w ∧ 0 < η₁ ∧ η₁ < η₂ ∧ η₂ < η₀ ∧ (∀ s ≤ η₁, θ s = -Real.pi ∧ w s = 1) ∧
      (∀ s, η₂ ≤ s → θ s = 0 ∧ w s = 1) ∧ (∀ s, 0 < w s ∧ w s ≤ 1) ∧
      (∀ s ∈ Icc η₁ η₂, IsPositiveAt o D (a j) s) ∧
      ∀ g : ℝ × ℝ → W, (∀ q, g q = turnRect D θ (a j) (q.1, w q.1 * q.2)) →
        (∀ q ∈ Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1, Function.Injective
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g (Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1) q)) ∧
        InjOn g (Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1) ∧
        ∀ q ∈ Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1, g q ∈ N ∧ g q ∈ U ∧
          (g q ∈ regionBoundary I N ↔ q.1 = 0) ∧
          (g q ∈ bandSet b ∪ arcSet a → g q ∈ a j '' (Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1)) := by
  -- a flat ball around a piece of the centre line, and its translations
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = η₀ / 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = η₀ / 7 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨ε, φ, hε, hε12, hφ, hinj, hφN, hflat, hplane⟩ :=
    h.exists_flatBall o hE j (t₀ := t₀) hc0 (by linarith) (by linarith)
  obtain ⟨D, hD, hDφ⟩ := exists_isPush_of_ball hφ.1 hinj hφ.2.1 5
  -- a box about the axis of the ball which lies in the open set
  obtain ⟨r, hr, hr1, hbox⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 3 →
      |q 1| ≤ r → |q 2| ≤ r → φ q ∈ U := by
    obtain ⟨ρ, hρ, hbox⟩ := exists_pos_axisBox_subset (hU.preimage hφ.1.continuous)
      (u := -3) (v := 3) (by norm_num) fun s hs => by
        rw [mem_preimage, hflat s hs 0 (by norm_num)]
        exact haU _ ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, by norm_num⟩
    exact ⟨min 1 ρ, lt_min one_pos hρ, min_le_left _ _, fun q h0 h1 h2 => hbox q
      (by linarith [(abs_le.1 h0).1]) (by linarith [(abs_le.1 h0).2])
      (h1.trans (min_le_right _ _)) (h2.trans (min_le_right _ _))⟩
  -- the coordinate of the ball along the centre line, the angles and the widths
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, ∀ s, τ s = (s - t₀) / c := ⟨_, fun _ => rfl⟩
  have hτc : ContDiff ℝ ∞ τ := by
    rw [show τ = fun s => (s - t₀) / c from funext hτ]
    fun_prop
  have hτs : ∀ s, t₀ + c * τ s = s := fun s => by
    rw [hτ]
    field_simp
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ,
      ∀ s, θ s = -(Real.pi * Real.smoothTransition ((1 - τ s) / 2)) := ⟨_, fun _ => rfl⟩
  have hθc : ContDiff ℝ ∞ θ := by
    rw [show θ = _ from funext hθ]
    exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub hτc).div_const 2))).neg
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, ∀ s, w s = 1 - (1 - 4 * ε * r) *
      (Real.smoothTransition (2 * τ s + 5) * Real.smoothTransition (5 - 2 * τ s)) :=
    ⟨_, fun _ => rfl⟩
  have hwc : ContDiff ℝ ∞ w := by
    rw [show w = _ from funext hw]
    exact contDiff_const.sub (contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hτc).add contDiff_const)).mul (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul hτc)))))
  have hθl : ∀ s, τ s ≤ -1 → θ s = -Real.pi := fun s hs => by
    rw [hθ, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hθr : ∀ s, 1 ≤ τ s → θ s = 0 := fun s hs => by
    rw [hθ, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, neg_zero]
  have hεr : 0 < 4 * ε * r ∧ 4 * ε * r ≤ 1 := ⟨by positivity, by nlinarith⟩
  have hw01 : ∀ s, 0 < w s ∧ w s ≤ 1 := fun s => by
    have h1 := Real.smoothTransition.nonneg (2 * τ s + 5)
    have h2 := Real.smoothTransition.nonneg (5 - 2 * τ s)
    have h3 := mul_le_one₀ (Real.smoothTransition.le_one (2 * τ s + 5)) h2
      (Real.smoothTransition.le_one (5 - 2 * τ s))
    have h4 := mul_nonneg h1 h2
    rw [hw]
    constructor <;> nlinarith [hεr.1, hεr.2]
  have hwin : ∀ s, |τ s| ≤ 2 → w s = 4 * ε * r := fun s hs => by
    rw [hw, Real.smoothTransition.one_of_one_le (by linarith [(abs_le.1 hs).1]),
      Real.smoothTransition.one_of_one_le (by linarith [(abs_le.1 hs).2])]
    ring
  have hcs : ∀ s, 1 ≤ |τ s| → Real.sin (θ s) = 0 ∧ |Real.cos (θ s)| = 1 := fun s hs => by
    rcases le_abs.1 hs with h1 | h1
    · simp [hθr s h1]
    · simp [hθl s (by linarith)]
  refine ⟨fun p => D (p.1, p.2.1 * (4 * ε)⁻¹, p.2.2), θ, w, t₀ - 5 / 2 * c, t₀ + 5 / 2 * c,
    hD.scale (l := fun _ => (4 * ε)⁻¹) contDiff_const, hθc, hwc, by linarith, by linarith,
    by linarith, fun s hs => ?_, fun s hs => ?_, hw01, fun s hs =>
      isPositiveAt_of_flat hφ.1 hφ.2.1 hDφ hc0 hε hflat
      ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun g hg => ?_⟩
  · have h1 : τ s ≤ -5 / 2 := by
      rw [hτ, div_le_iff₀ hc0]
      linarith
    exact ⟨hθl s (by linarith), by
      rw [hw, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero, sub_zero]⟩
  · have h1 : 5 / 2 ≤ τ s := by
      rw [hτ, le_div_iff₀ hc0]
      linarith
    exact ⟨hθr s (by linarith), by
      rw [hw, Real.smoothTransition.zero_of_nonpos (x := 5 - 2 * τ s) (by linarith), mul_zero,
        mul_zero, sub_zero]⟩
  -- the rectangle off the ball is the old one, run through in one of the two directions
  have hout : ∀ s t, 1 ≤ |τ s| → g (s, t) = a j (s, w s * t * Real.cos (θ s)) := fun s t hs => by
    rw [hg, turnRect]
    simp only [(hcs s hs).1, mul_zero, zero_mul, hD.zero]
  -- in the ball it is a turning strip
  have hin : ∀ s t, |τ s| ≤ 2 → |t| ≤ 1 →
      g (s, t) = φ (angleStrip (fun x => θ (t₀ + c * x)) ((s - t₀) / c, 4 * r * t)) := by
    intro s t hs ht
    have hy : |r * t * Real.cos (θ s)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hr]
      exact mul_le_one₀ (mul_le_one₀ hr1 (abs_nonneg t) ht) (abs_nonneg _) (Real.abs_cos_le_one _)
    have e1 := hflat (τ s) (abs_le.1 (hs.trans (by norm_num))) (r * t * Real.cos (θ s))
      (abs_le.1 (hy.trans (by norm_num)))
    have hn : ‖(!₂[τ s, r * t * Real.cos (θ s), 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 5 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      nlinarith [sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2, (sq_le_one_iff_abs_le_one _).2 hy]
    rw [hτs] at e1
    rw [hg, turnRect]
    simp only [hwin s hs]
    rw [show 4 * ε * r * t * Real.cos (θ s) = 4 * ε * (r * t * Real.cos (θ s)) by ring, ← e1,
      hDφ _ _ hn, angleStrip, ← hτ]
    simp only [hτs, show 4 * r * t / 4 = r * t by ring,
      show 4 * ε * r * t * Real.sin (θ s) * (4 * ε)⁻¹ = r * t * Real.sin (θ s) by field_simp]
    congr 1
    ext i
    fin_cases i <;> simp
  obtain ⟨-, -, hsm, himm, haemb, -, hbd, -, -⟩ := id h
  have hmem : ∀ {s t : ℝ}, s ∈ Icc 0 η₀ → |t| ≤ 1 →
      ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hs ht =>
    ⟨⟨hs.1, hs.2.trans hη₀'.le⟩, abs_le.1 ht⟩
  have hwt : ∀ s t, |t| ≤ 1 → |w s * t * Real.cos (θ s)| ≤ 1 := fun s t ht => by
    rw [abs_mul, abs_mul, abs_of_pos (hw01 s).1]
    exact mul_le_one₀ (mul_le_one₀ (hw01 s).2 (abs_nonneg t) ht) (abs_nonneg _)
      (Real.abs_cos_le_one _)
  -- the points of the turning strip
  have hstrip : ∀ s t, |τ s| ≤ 2 → |t| ≤ 1 → ∃ x ∈ standardBall, g (s, t) = φ x ∧ φ x ∈ U ∧
      x 0 = τ s ∧ x 1 = r * t * Real.cos (θ s) ∧ x 2 = r * t * Real.sin (θ s) := by
    intro s t hs ht
    have hrt : |r * t| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le ht
    have h1 : |r * t * Real.cos (θ s)| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hrt
    have h2 : |r * t * Real.sin (θ s)| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hrt
    refine ⟨!₂[τ s, r * t * Real.cos (θ s), r * t * Real.sin (θ s)], fun i => ?_, ?_,
      hbox _ (by simpa using hs.trans (by norm_num)) (by simpa using h1) (by simpa using h2),
      rfl, rfl, rfl⟩
    · fin_cases i
      · simpa using hs.trans (by norm_num)
      · simpa using h1.trans (by linarith)
      · simpa using h2.trans (by linarith)
    · rw [hin s t hs ht, angleStrip, ← hτ]
      simp only [hτs, show 4 * r * t / 4 = r * t by ring]
  -- they lie on the link only if they lie on the old rectangle
  have hlink : ∀ s t, |τ s| ≤ 2 → |t| ≤ 1 → g (s, t) ∈ bandSet b ∪ arcSet a →
      ∃ y, |y| ≤ 1 ∧ g (s, t) = a j (s, y) := by
    intro s t hs ht hg
    obtain ⟨x, hx, hgx, -, hx0, hx1, -⟩ := hstrip s t hs ht
    have hx2 := hplane x hx (hgx ▸ hg)
    have e : x = !₂[τ s, x 1, 0] := by
      ext i
      fin_cases i
      · exact hx0
      · rfl
      · exact hx2
    refine ⟨4 * ε * x 1, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by positivity)]
      nlinarith [hx 1]
    · rw [hgx, e, hflat _ (abs_le.1 (hs.trans (by norm_num))) _ (abs_le.1 (hx 1)), hτs]
      rfl
  have hmix : ∀ {s t s' t' : ℝ}, s ∈ Icc 0 η₀ → |t| ≤ 1 → s' ∈ Icc 0 η₀ → |t'| ≤ 1 → |τ s| ≤ 2 →
      ¬ |τ s'| ≤ 2 → g (s, t) ≠ g (s', t') := by
    intro s t s' t' hs ht hs' ht' h1 h2 heq
    have e := hout s' t' (by linarith [not_le.1 h2])
    obtain ⟨y, hy, hgy⟩ := hlink s t h1 ht <| by
      rw [heq, e]
      exact Or.inr ⟨j, s', _, hs'.1, hs'.2.trans hη₀'.le, hwt s' t' ht', rfl⟩
    have h3 := (haemb j j _ (hmem hs hy) _ (hmem hs' (hwt s' t' ht')) (by rw [← hgy, heq, e])).2
    have h4 : s = s' := congrArg Prod.fst h3
    exact h2 (h4 ▸ h1)
  have hR : UniqueDiffOn ℝ (Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc hη₀).prod (uniqueDiffOn_Icc (by norm_num))
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · by_cases hq2 : |τ q.1| < 2
    · have hopen : IsOpen {q : ℝ × ℝ | |τ q.1| < 2} :=
        isOpen_lt (hτc.continuous.comp continuous_fst).abs continuous_const
      have hev : g =ᶠ[𝓝[Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1] q]
          fun q => φ (angleStrip (fun x => θ (t₀ + c * x)) ((q.1 - t₀) / c, 4 * r * q.2)) := by
        filter_upwards [inter_mem_nhdsWithin _ (hopen.mem_nhds hq2)] with p hp
        exact hin p.1 p.2 (le_of_lt hp.2) (abs_le.2 hp.1.2)
      have hθ' : ContDiff ℝ ∞ fun x => θ (t₀ + c * x) := hθc.comp (by fun_prop)
      have h1 := injective_fderiv_comp_affine (S := angleStrip fun x => θ (t₀ + c * x)) (a := t₀)
        hc0.ne' (e := 4 * r) (by positivity) (p := q)
        ((contDiff_angleStrip hθ').differentiable (by simp)).differentiableAt
        (injective_fderiv_angleStrip hθ' _)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ =>
          φ (angleStrip (fun x => θ (t₀ + c * x)) ((q.1 - t₀) / c, 4 * r * q.2))) q :=
        (hφ.1.mdifferentiableAt (by simp)).comp q h1.1.mdifferentiableAt
      rw [hev.mfderivWithin_eq_of_mem hq, mfderivWithin_eq_mfderiv (hR q hq).uniqueMDiffWithinAt h2]
      exact injective_mfderiv_comp_of_isOrientedBall hφ h1.1 h1.2
    · have hθq : ∀ᶠ p : ℝ × ℝ in 𝓝 q, 1 ≤ |τ p.1| ∧ θ p.1 = θ q.1 := by
        have hcont : Continuous fun p : ℝ × ℝ => τ p.1 := hτc.continuous.comp continuous_fst
        rcases le_abs.1 (not_lt.1 hq2) with h1 | h1
        · filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
            (show 1 < τ q.1 by linarith)] with p hp
          have hp : 1 < τ p.1 := hp
          exact ⟨hp.le.trans (le_abs_self _), by rw [hθr _ hp.le, hθr _ (by linarith)]⟩
        · filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
            (show τ q.1 < -1 by linarith)] with p hp
          have hp : τ p.1 < -1 := hp
          exact ⟨le_abs.2 (Or.inr (by linarith)), by rw [hθl _ hp.le, hθl _ (by linarith)]⟩
      have hcos : Real.cos (θ q.1) ≠ 0 := fun h0 => by
        have := (hcs q.1 (by linarith [not_lt.1 hq2])).2
        rw [h0, abs_zero] at this
        exact zero_ne_one this
      have hev : g =ᶠ[𝓝[Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1] q]
          a j ∘ fun p : ℝ × ℝ => (p.1, Real.cos (θ q.1) * w p.1 * p.2) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hθq] with p hp
        rw [hout p.1 p.2 hp.1, hp.2]
        simp only [Function.comp_apply]
        congr 2
        ring
      have hwd : ∀ s, DifferentiableAt ℝ (fun s => Real.cos (θ q.1) * w s) s := fun s =>
        ((hwc.differentiable (by simp)).differentiableAt).const_mul _
      rw [hev.mfderivWithin_eq_of_mem hq]
      have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, Real.cos (θ q.1) * w p.1 * p.2))
          (Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun p hp =>
        hmem hp.1 <| by
          rw [abs_mul, abs_mul, abs_of_pos (hw01 p.1).1]
          exact mul_le_one₀ (mul_le_one₀ (Real.abs_cos_le_one _) (hw01 p.1).1.le (hw01 p.1).2)
            (abs_nonneg _) (abs_le.2 hp.2)
      exact injective_mfderivWithin_comp (hsm j) hR hmaps hq
        (hasFDerivAt_narrow q (hwd q.1)).differentiableAt
        (injective_fderiv_narrow q (hwd q.1) (mul_ne_zero hcos (hw01 q.1).1.ne'))
        (himm j _ (hmaps hq))
  · rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ heq
    have ht := abs_le.2 ht
    have ht' := abs_le.2 ht'
    by_cases h1 : |τ s| ≤ 2
    · by_cases h2 : |τ s'| ≤ 2
      · obtain ⟨x, -, hgx, -, hx0, hx1, hx2⟩ := hstrip s t h1 ht
        obtain ⟨x', -, hgx', -, hx0', hx1', hx2'⟩ := hstrip s' t' h2 ht'
        obtain rfl : x = x' := hinj (by rw [← hgx, ← hgx', heq])
        obtain rfl : s = s' := by rw [← hτs s, ← hτs s', ← hx0, ← hx0']
        have e : r * (t - t') = 0 := by
          linear_combination (Real.cos (θ s)) * (hx1'.symm.trans hx1).symm +
            (Real.sin (θ s)) * (hx2'.symm.trans hx2).symm -
              (r * (t - t')) * Real.cos_sq_add_sin_sq (θ s)
        rw [sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hr.ne')]
      · exact absurd heq (hmix hs ht hs' ht' h1 h2)
    · by_cases h2 : |τ s'| ≤ 2
      · exact absurd heq.symm (hmix hs' ht' hs ht h2 h1)
      · have h1' : 1 ≤ |τ s| := by linarith [not_le.1 h1]
        rw [hout s t h1', hout s' t' (by linarith [not_le.1 h2])] at heq
        have h3 := (haemb j j _ (hmem hs (hwt s t ht)) _ (hmem hs' (hwt s' t' ht')) heq).2
        obtain rfl : s = s' := congrArg Prod.fst h3
        have h4 : w s * Real.cos (θ s) * (t - t') = 0 := by
          linear_combination congrArg Prod.snd h3
        have hcos : Real.cos (θ s) ≠ 0 := fun h0 => by
          have := (hcs s h1').2
          rw [h0, abs_zero] at this
          exact zero_ne_one this
        rw [sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero (hw01 s).1.ne' hcos))]
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht := abs_le.2 ht
    by_cases h1 : |τ s| ≤ 2
    · obtain ⟨x, hx, hgx, hxU, -⟩ := hstrip s t h1 ht
      have h2 := mem_diff_regionBoundary_iff.2 ⟨hφN (mem_image_of_mem φ hx),
        isInteriorPoint_of_isOrientedBall hφ x⟩
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0, hτ, ht₀, hc, abs_le, le_div_iff₀ (by positivity)] at h1
        linarith [h1.1]
      refine ⟨hgx ▸ h2.1, hgx ▸ hxU, iff_of_false (hgx ▸ h2.2) hs0, fun hl => ?_⟩
      obtain ⟨y, hy, hgy⟩ := hlink s t h1 ht hl
      exact ⟨(s, y), ⟨hs, abs_le.1 hy⟩, hgy.symm⟩
    · have e := hout s t (by linarith [not_le.1 h1])
      have h2 : ((s, w s * t * Real.cos (θ s)) : ℝ × ℝ) ∈ Icc (0 : ℝ) η₀ ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hs, abs_le.1 (hwt s t ht)⟩
      have h3 := hbd j _ (hmem hs (hwt s t ht))
      rw [e]
      exact ⟨h3.1, haU _ h2, h3.2.trans (or_iff_left (hs.2.trans_lt hη₀').ne),
        fun _ => ⟨_, h2, rfl⟩⟩

end Supplements.TurnedArcs
