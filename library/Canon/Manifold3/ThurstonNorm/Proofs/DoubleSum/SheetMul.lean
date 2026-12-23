/-
A sheet in the class of a product with the sum of two Euler bounds.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ReducedWeight
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Resolve

/-!
# A sheet in the class of a product with the sum of two Euler bounds

Two crossing sheets are first replaced by reduced ones and then resolved. A part of the resolution
consists of a piece of each sheet glued along the crossings, so twice its Euler characteristic is
the sum of the two weights.

## Main results

* `Manifold3.DoubleSum.IsReduced.exists_eulerBound_resolved`
* `Manifold3.DoubleSum.exists_sheet_mul`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type}

/-- At a quarter width the real part of the collapsed map has the sign of the gap. -/
theorem sign_re_collapsed {w c : ℝ} (hw : IsWindow w) (hc : c ∈ Ioo 0 w)
    (hcv : windowStep w c = 3 / 4) {ψ : N → ℂ} {x : N} (hn : ‖ψ x‖ = 1) :
    (0 ≤ (collapsed w ψ x).re ↔ 0 ≤ gap ψ c x) ∧
      ((collapsed w ψ x).re = 0 ↔ gap ψ c x = 0) := by
  have hsign : ∀ {r g : ℝ}, r < 0 ∧ g < 0 ∨ r = 0 ∧ g = 0 ∨ 0 < r ∧ 0 < g →
      (0 ≤ r ↔ 0 ≤ g) ∧ (r = 0 ↔ g = 0) := fun h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> constructor <;> intro h3 <;> linarith
  apply hsign
  simp only [gap]
  rcases lt_or_ge (ψ x).re (1 / 4) with hre | hre
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rw [collapsed_eq_one hw hn fun h => by linarith [h.1], Complex.one_re]
      exact one_pos
    · have hb : |2 * π * c| ≤ 1 / 5 := by
        rw [abs_of_pos (mul_pos two_pi_pos hc.1)]
        nlinarith [mul_le_mul pi_lt_four.le (hc.2.le.trans hw.2) hc.1.le
          (by norm_num : (0 : ℝ) ≤ 4)]
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * c),
        sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
  have hw40 := hw.2
  set t := nearTurn (ψ x) with ht_def
  have ht4 : |t| < 1 / 4 := by
    rw [ht_def, nearTurn_eq hre]
    exact abs_lt.2 (signedTurn_mem_Ioo _)
  have hψ : (ψ x).re = cos (2 * π * |t|) := by
    rw [← abs_of_pos two_pi_pos, ← abs_mul, cos_abs, ht_def, nearTurn_eq hre]
    conv_lhs => rw [← exp_signedTurn hn (by linarith)]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hcoll : (collapsed w ψ x).re = cos (2 * π * (1 - windowStep w |t|)) := by
    rw [re_collapsed hw hn hre, ← ht_def]
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h, mul_sub, mul_one, cos_two_pi_sub]
    · rw [abs_of_neg h, windowStep_neg w hw.1.ne', sub_sub_cancel]
  have hm := strictMonoOn_windowStep hw.1
  have hcm : c ∈ Icc (-w) w := ⟨by linarith [hc.1, hw.1], hc.2.le⟩
  have h0m : (0 : ℝ) ∈ Icc (-w) w := ⟨by linarith [hw.1], hw.1.le⟩
  obtain ⟨hs0, hs1⟩ := windowStep_mem (w := w) (t := |t|)
  have hhalf : 1 / 2 ≤ windowStep w |t| := by
    have e : windowStep w 0 = 1 - windowStep w 0 := by
      conv_lhs => rw [← neg_zero, windowStep_neg w hw.1.ne']
    rcases le_or_gt w |t| with h | h
    · rw [windowStep_of_ge hw.1 h]; norm_num
    · linarith [hm.monotoneOn h0m ⟨by linarith [abs_nonneg t, hw.1], h.le⟩ (abs_nonneg t)]
  have hcos : ∀ {p q : ℝ}, p ∈ Icc (0 : ℝ) (1 / 2) → q ∈ Icc (0 : ℝ) (1 / 2) → p < q →
      cos (2 * π * q) < cos (2 * π * p) := fun hp hq hpq =>
    cos_lt_cos_of_nonneg_of_le_pi (by nlinarith [pi_pos, hp.1]) (by nlinarith [pi_pos, hq.2])
      (by nlinarith [pi_pos])
  have hquart : cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
  have hsI : 1 - windowStep w |t| ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hqI : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have htI : |t| ∈ Icc (0 : ℝ) (1 / 2) := ⟨abs_nonneg t, by linarith⟩
  have hcI : c ∈ Icc (0 : ℝ) (1 / 2) := ⟨hc.1.le, by linarith [hc.2]⟩
  rw [hcoll, hψ]
  rcases lt_trichotomy |t| c with h | h | h
  · have hs : windowStep w |t| < 3 / 4 :=
      hcv ▸ hm ⟨by linarith [abs_nonneg t, hw.1], by linarith [hc.2]⟩ hcm h
    exact Or.inl ⟨hquart ▸ hcos hqI hsI (by linarith), sub_neg.2 (hcos htI hcI h)⟩
  · exact Or.inr (Or.inl ⟨by rw [h, hcv, ← hquart]; norm_num, by rw [h, sub_self]⟩)
  · have hs : 3 / 4 < windowStep w |t| := by
      rcases le_or_gt w |t| with h' | h'
      · rw [windowStep_of_ge hw.1 h']; norm_num
      · exact hcv ▸ hm hcm ⟨by linarith [abs_nonneg t, hw.1], h'.le⟩ h
    exact Or.inr (Or.inr ⟨hquart ▸ hcos hsI hqI (by linarith), sub_pos.2 (hcos hcI htI h)⟩)

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- For small windows the resolution of two reduced sheets with Euler bounds `a` and `b` is a
sheet with Euler bound `a + b`. -/
theorem IsReduced.exists_eulerBound_resolved (hr : IsReduced h φ ψ) (hr' : IsReduced h ψ φ)
    (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ) {a b : ℕ}
    (ha : EulerBound (sheet h φ) a) (hb : EulerBound (sheet h ψ) b) :
    ∃ ε > (0 : ℝ), ∀ w ∈ Ioo 0 ε, IsSideSheet h (resolved w φ ψ) ∧
      EulerBound (sheet h (resolved w φ ψ)) (a + b) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hr.exists_weight_ge hN hc ha
  obtain ⟨ε₂, hε₂, h₂⟩ := hr'.exists_weight_ge hN hc.symm hb
  obtain ⟨ε₃, hε₃, h₃⟩ := hc.exists_windowBand
  obtain ⟨ε₄, hε₄, h₄⟩ := hc.symm.exists_windowBand
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun w hw => ?_⟩
  obtain ⟨hw0, hw'⟩ := hw
  simp only [lt_min_iff] at hw'
  obtain ⟨B⟩ := h₃ w ⟨hw0, hw'.2.1⟩
  obtain ⟨B'⟩ := h₄ w ⟨hw0, hw'.2.2⟩
  obtain ⟨c, hcw, hcv, -, -⟩ := exists_quarterWidth hw0
  obtain ⟨-, hP⟩ := h₁ c ⟨hcw.1, hcw.2.trans hw'.1.1⟩
  obtain ⟨-, hQ⟩ := h₂ c ⟨hcw.1, hcw.2.trans hw'.1.2⟩
  have hnn : ∀ {f : N → ℂ}, (∀ x, ‖f x‖ = 1) →
      {x | 0 ≤ (collapsed w f x).re} = {x | 0 ≤ gap f c x} ∧
      {x | (collapsed w f x).re = 0} = {x | gap f c x = 0} := fun hf =>
    ⟨Set.ext fun x => (sign_re_collapsed B.isWindow hcw hcv (hf x)).1,
      Set.ext fun x => (sign_re_collapsed B.isWindow hcw hcv (hf x)).2⟩
  refine ⟨isSideSheet_resolved hc B B', ?_⟩
  rintro Z hZ ⟨W, hW, hZe⟩
  obtain ⟨P, WP, hPc, hWP, hPe, ⟨eP⟩, ⟨eP₀⟩⟩ := B.exists_homeomorph_half hc hZ hW hZe
  obtain ⟨Q, WQ, hQc, hWQ, hQe, ⟨eQ⟩, ⟨eQ₀⟩⟩ :=
    B'.exists_homeomorph_half hc.symm hZ hW (resolved_comm w φ ψ ▸ hZe)
  rw [(hnn hc.right.norm_eq_one).1] at hPe
  rw [(hnn hc.left.norm_eq_one).1] at hQe
  obtain ⟨m, ⟨aP, cP, haP, hcP, rfl⟩, hm⟩ := hP P WP hPc hWP hPe
  obtain ⟨m', ⟨aQ, cQ, haQ, hcQ, rfl⟩, hm'⟩ := hQ Q WQ hQc hWQ hQe
  rw [← (hnn hc.right.norm_eq_one).2] at hcP
  rw [← (hnn hc.left.norm_eq_one).2] at hcQ
  -- on the resolution the two real parts are opposite
  have hopp : ∀ x ∈ Z, (collapsed w ψ x).re = -(collapsed w φ x).re := fun x hx =>
    re_collapsed_of_resolved hc.left.norm_eq_one (hZe.subset hx).1.2
  have hle : Z ∩ {x | (collapsed w ψ x).re ≤ 0} = Z ∩ {x | 0 ≤ (collapsed w φ x).re} := by
    ext x
    refine and_congr_right fun hx => ?_
    show (collapsed w ψ x).re ≤ 0 ↔ 0 ≤ (collapsed w φ x).re
    rw [hopp x hx, neg_nonpos]
  have hzero : Z ∩ {x | (collapsed w ψ x).re = 0} = Z ∩ {x | (collapsed w φ x).re = 0} := by
    ext x
    refine and_congr_right fun hx => ?_
    show (collapsed w ψ x).re = 0 ↔ (collapsed w φ x).re = 0
    rw [hopp x hx, neg_eq_zero]
  have hcut := isCut_resolved hc B B' hZ hW hZe
  have hc₀ := hcP.of_homeomorph eP₀.symm
  obtain rfl := hc₀.unique
    ((hcQ.of_homeomorph eQ₀.symm).of_homeomorph (Homeomorph.setCongr hzero))
  refine ⟨_, hasEulerChar_of_cut hcut.isLevelPart hcut.contMDiff hcut.pair hcut.triple
    (haP.of_homeomorph eP.symm)
    ((haQ.of_homeomorph eQ.symm).of_homeomorph (Homeomorph.setCongr hle)) hc₀, ?_⟩
  push_cast
  linarith

/-- Crossing sheets with Euler bounds `a` and `b` give a sheet in the class of the product with
Euler bound `a + b`. -/
theorem exists_sheet_mul (hN : IsOrientableManifold 3 N) (hc : IsCrossing h φ ψ) {a b : ℕ}
    (ha : EulerBound (sheet h φ) a) (hb : EulerBound (sheet h ψ) b) :
    ∃ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      IsSideSheet h (turn (fun x => φ x * ψ x) u) ∧
      EulerBound (sheet h (turn (fun x => φ x * ψ x) u)) (a + b) := by
  obtain ⟨u₀, v₀, hu₀, hv₀, hc₁, ha₁, hb₁, hr, hr'⟩ := hc.exists_reduced hN ha hb
  obtain ⟨ε, hε, hres⟩ := hr.exists_eulerBound_resolved hr' hN hc₁ ha₁ hb₁
  obtain ⟨w, hw⟩ := exists_between hε
  refine ⟨fun x => u₀ x + v₀ x + resolvedTurn w (turn φ u₀) (turn ψ v₀) x,
    (hu₀.add hv₀).add (contMDiff_resolvedTurn hc₁.left.contMDiff hc₁.right.contMDiff), ?_⟩
  have heq : turn (fun x => φ x * ψ x)
      (fun x => u₀ x + v₀ x + resolvedTurn w (turn φ u₀) (turn ψ v₀) x) =
      resolved w (turn φ u₀) (turn ψ v₀) := by
    rw [resolved, turn_mul_turn, turn_turn]
  rw [heq]
  exact hres w hw

end Manifold3.DoubleSum

end
