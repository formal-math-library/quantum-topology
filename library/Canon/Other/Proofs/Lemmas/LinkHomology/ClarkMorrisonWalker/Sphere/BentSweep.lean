import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentCusp
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepTimes

/-!
# The sweep of an arc with two turns

The line of a high level sinks: it makes a curl at the turn on the positive side of the axis,
slides over the rest through all levels with events, and loses the curl at the other turn.

## Main results

* `Link.FarArc.IsTurnPair.exists_isSweep`.
-/

noncomputable section

open Set Function Filter Relation
open scoped ContDiff Topology Real

namespace Canon.Link.FarArc

open Sweep

variable {L : Link} {F : L.FarArc} {a b : ℝ}

/-- The turns are on both sides of the ball. -/
theorem IsTurnPair.exists_sides (hT : F.IsTurnPair a b) :
    ∃ t₀ t₁, (t₀ = a ∧ t₁ = b ∨ t₀ = b ∧ t₁ = a) ∧
      F.radius < L.curve F.component t₀ 0 ∧ L.curve F.component t₁ 0 < -F.radius := by
  obtain ⟨ha, ha'⟩ := hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩
  obtain ⟨hb, hb'⟩ := hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩
  rw [F.apply_zero_last] at hb'
  rcases lt_or_gt_of_ne (show L.curve F.component F.first 0 ≠ 0 from fun h0 => by
    rw [h0, mul_zero] at ha'
    exact lt_irrefl _ ha') with hf | hf
  · have ha0 : L.curve F.component a 0 < 0 := by nlinarith
    have hb0 : 0 < L.curve F.component b 0 := by nlinarith
    rw [abs_of_neg ha0] at ha
    rw [abs_of_pos hb0] at hb
    exact ⟨b, a, .inr ⟨rfl, rfl⟩, hb, by linarith⟩
  · have ha0 : 0 < L.curve F.component a 0 := by nlinarith
    have hb0 : L.curve F.component b 0 < 0 := by nlinarith
    rw [abs_of_pos ha0] at ha
    rw [abs_of_neg hb0] at hb
    exact ⟨a, b, .inl ⟨rfl, rfl⟩, ha, by linarith⟩

/-- Profiles through given slides. -/
theorem exists_isSweepProfile {e T l₀ l₁ : ℝ} {B₀ B₁ : ℝ → ℝ} {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hB₀ : ContDiff ℝ ∞ B₀) (hB₁ : ContDiff ℝ ∞ B₁) (hf : ∀ j ≤ n, ContDiff ℝ ∞ (f j)) :
    ∃ P, IsSweepProfile n P e T l₀ l₁ B₀ B₁ ∧ ∀ j ≤ n, P (j + 6) = f j := by
  set P : ℕ → ℝ → ℝ := fun k => if k ≤ 1 then fun _ => 0 else
    if k ≤ 3 then fun x => T - e * x else if k = 4 then fun x => l₀ - e * x else
    if k = 5 then B₀ else if k ≤ n + 6 then f (k - 6) else if k = n + 7 then B₁ else
    if k = n + 8 then fun x => l₁ - e * x else
    if k ≤ n + 10 then fun x => -T - e * x else fun _ => 0 with hP
  have hlin : ∀ l : ℝ, ContDiff ℝ ∞ fun x => l - e * x := fun l =>
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  refine ⟨P, ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_, ?_, ?_, ?_⟩,
    fun j hj => ?_⟩
  all_goals simp only [hP]
  all_goals split_ifs
  all_goals first
    | omega
    | rfl
    | exact contDiff_const
    | exact hlin _
    | exact hB₀
    | exact hB₁
    | exact hf _ (by omega)

/-- An arc with two turns has a sweep. -/
theorem IsTurnPair.exists_isSweep (hT : F.IsTurnPair a b) (hH : 2 * F.radius < F.height)
    (hL : L.IsGeneric) :
    ∃ θ d, F.IsSweep a b θ d := by
  obtain ⟨t₀, t₁, htt, hX₀, hX₁⟩ := hT.exists_sides
  set X₀ := L.curve F.component t₀ 0 with hX₀def
  set X₁ := L.curve F.component t₁ 0 with hX₁def
  have hRpos := F.radius_pos
  have hHpos : 0 < F.height := hRpos.trans F.radius_lt_height
  -- the slope
  set m := min (X₀ - F.radius) (-X₁ - F.radius)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  obtain ⟨e, ⟨he₀, -⟩, hS⟩ :=
    F.exists_isSweepSlope hL (e₀ := F.radius / F.height / m) (by positivity)
  have he := hS.pos
  set R₀ := F.radius / F.height + e * F.radius with hR₀
  have hRH : 0 ≤ F.radius / F.height := (div_pos hRpos hHpos).le
  have hR₀pos : 0 < R₀ := by positivity
  rw [div_lt_iff₀ hm] at he₀
  have hc₀ : R₀ < e * X₀ := by
    nlinarith [min_le_left (X₀ - F.radius) (-X₁ - F.radius)]
  have hc₁ : e * X₁ < -R₀ := by
    nlinarith [min_le_right (X₀ - F.radius) (-X₁ - F.radius)]
  have hlevels : ∀ {c q}, F.IsLevelEvent e c q → |c| ≤ R₀ := fun h => h.abs_le he.le
  have hturns : ∀ {p : ℝ → Prop}, p t₀ → p t₁ → p a ∧ p b := fun {p} h₀ h₁ => by
    rcases htt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h₀, h₁⟩, ⟨h₁, h₀⟩]
  have hline : ∀ {l : ℝ}, R₀ < |l| → l ≠ e * X₀ → l ≠ e * X₁ → F.IsClear fun x => l - e * x :=
    fun {l} hl h₀ h₁ => by
      obtain ⟨ha, hb⟩ := hturns (p := fun t => l ≠ e * L.curve F.component t 0) h₀ h₁
      exact hT.isClear_line he ha hb fun q hq => hl.not_ge (hlevels hq)
  -- the windows at the turns
  have hback₀ : decide (X₀ < 0) = false := decide_eq_false (by linarith)
  have hback₁ : decide (X₁ < 0) = true := decide_eq_true (by linarith)
  have ht₀ : t₀ = a ∨ t₀ = b := by rcases htt with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have ht₁ : t₁ = a ∨ t₁ = b := by rcases htt with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
  obtain ⟨η₀, hη₀, hη₀δ, B₀, hB₀, hB₀c, hcurl₀⟩ :=
    hT.exists_curl_window he ht₀ (hT.hasCurls hL ht₀ he)
      (hc₀.trans_le (le_abs_self _)) (δ := min (e * X₀ - R₀) 1) (lt_min (by linarith) one_pos)
  obtain ⟨η₁, hη₁, hη₁δ, B₁, hB₁, hB₁c, hcurl₁⟩ :=
    hT.exists_curl_window he ht₁ (hT.hasCurls hL ht₁ he)
      ((show R₀ < -(e * X₁) by linarith).trans_le (neg_le_abs _))
      (δ := min (-(e * X₁) - R₀) 1) (lt_min (by linarith) one_pos)
  simp only [← hX₀def] at hB₀c hcurl₀
  simp only [← hX₁def] at hB₁c hcurl₁
  obtain ⟨hη₀', hη₀''⟩ := lt_min_iff.1 hη₀δ
  obtain ⟨hη₁', hη₁''⟩ := lt_min_iff.1 hη₁δ
  -- between the turns the line slides
  have hslides := hT.reflTransGen_canSlide_line hS hL (lo := e * X₁ + η₁) (hi := e * X₀ - η₀)
    (by linarith) (fun q hq => by linarith [(abs_le.1 (hlevels hq)).1])
    (fun q hq => by linarith [(abs_le.1 (hlevels hq)).2])
    fun l hl => hturns (p := fun t => l ≠ e * L.curve F.component t 0)
      (fun h => by linarith [hl.2]) (fun h => by linarith [hl.1])
  obtain ⟨n, f, hf₀, hfn, hf⟩ := exists_seq_of_reflTransGen hslides
  have hfsmooth : ∀ k ≤ n, ContDiff ℝ ∞ (f k)
    | 0, _ => hf₀ ▸ contDiff_const.sub (contDiff_const.mul contDiff_id)
    | k + 1, hk => (hf k hk).1
  -- the schedule
  set M := max X₀ (-X₁)
  have hM₀ : e * X₀ ≤ e * M := mul_le_mul_of_nonneg_left (le_max_left _ _) he.le
  have hM₁ : e * (-X₁) ≤ e * M := mul_le_mul_of_nonneg_left (le_max_right _ _) he.le
  obtain ⟨ha, hb⟩ := hturns (p := fun t => |L.curve F.component t 0| ≤ M)
    (by rw [← hX₀def, abs_of_pos (hRpos.trans hX₀)]; exact le_max_left _ _)
    (by rw [← hX₁def, abs_of_neg (by linarith)]; exact le_max_right _ _)
  have hRM : F.radius ≤ M := hX₀.le.trans (le_max_left _ _)
  obtain ⟨P, hP, hPf⟩ := exists_isSweepProfile (e := e) (T := e * M + 1) (l₀ := e * X₀ + η₀)
    (l₁ := e * X₁ - η₁) hB₀ hB₁ hfsmooth
  have hbend := hP.isBend (F := F) hH
  have hN' : (0 : ℝ) < (n + 12 : ℕ) := Nat.cast_pos.2 (by omega)
  -- the curls
  obtain ⟨h5a, h5b, h5c, h5θ, h5d⟩ :=
    IsSweepProfile.interp (P := P) (n := n) (k := 5) le_rfl (by omega)
  obtain ⟨u₀, v₀, hu₀, huv₀, hv₀, hreg₀, hreg₀', hcurl₀⟩ :=
    hcurl₀ _ _ hbend _ _ h5a h5b h5c h5θ fun s hs x => by
      rw [h5d s hs x, hP.five, hPf 0 n.zero_le, hf₀]
  obtain ⟨h7a, h7b, h7c, h7θ, h7d⟩ :=
    IsSweepProfile.interp (P := P) (n := n) (k := n + 7) (by omega) le_rfl
  obtain ⟨u₁, v₁, hu₁, huv₁, hv₁, hreg₁, hreg₁', hcurl₁⟩ :=
    hcurl₁ _ _ hbend _ _ h7a h7b h7c h7θ fun s hs x => by
      rw [h7d s hs x, hP.seven, hP.eight]
  rw [hback₀] at hcurl₀
  rw [hback₁] at hcurl₁
  -- between the curls
  have hmid : ∀ j ≤ n, ReflTransGen (F.IsStretch a b hbend)
      (((5 : ℕ) + 1 : ℝ) / (n + 12 : ℕ)) ((((j + 6 : ℕ) : ℝ)) / (n + 12 : ℕ)) := by
    intro j hj
    induction j with
    | zero =>
      rw [show ((5 : ℕ) + 1 : ℝ) = ((0 + 6 : ℕ) : ℝ) by norm_num]
    | succ j ih =>
      obtain ⟨ha', hb', hc', hθ', hd'⟩ :=
        IsSweepProfile.interp (P := P) (n := n) (k := j + 6) (by omega) (by omega)
      refine (ih (by omega)).trans ?_
      have := (hf j (by omega)).2 _ _ hbend _ _ ha' hb' hc' hθ' fun s hs x => by
        rw [hd' s hs x, hPf j (by omega), show j + 6 + 1 = j + 1 + 6 by omega,
          hPf (j + 1) (by omega)]
      convert this using 2
      push_cast
      ring
  have hfirst : ReflTransGen (F.IsStretch a b hbend) v₀ (((5 : ℕ) + 1 : ℝ) / (n + 12 : ℕ)) := by
    rcases hv₀.lt_or_eq with hlt | heq
    · exact .single ⟨hlt, hreg₀' _ ⟨hlt.le, le_rfl⟩, .inl hreg₀'⟩
    · rw [heq]
  have hlast : ReflTransGen (F.IsStretch a b hbend) (((n + 6 : ℕ) : ℝ) / (n + 12 : ℕ)) u₁ := by
    have hlt : ((n + 6 : ℕ) : ℝ) / (n + 12 : ℕ) < u₁ := lt_of_lt_of_le
      (div_lt_div_of_pos_right (Nat.cast_lt.2 (by omega)) hN') hu₁
    refine .single ⟨hlt, hreg₁ u₁ ⟨hu₁, le_rfl⟩, .inl fun s hs => ?_⟩
    rcases le_total s (((n + 7 : ℕ) : ℝ) / (n + 12 : ℕ)) with h | h
    · have hs' : s ∈ Icc (((n + 6 : ℕ) : ℝ) / (n + 12 : ℕ))
          ((((n + 6 : ℕ) : ℝ) + 1) / (n + 12 : ℕ)) :=
        ⟨hs.1, by convert h using 2; push_cast; ring⟩
      rw [IsSweepProfile.angle_right (k := n + 6) (by omega) (by omega) hs',
        Real.cos_pi_div_two, show (fun x => 0 + sweepBend n P s x) = fun x =>
          (e * X₁ + η₁ - e * x) + Real.smoothTransition ((n + 12 : ℕ) * s - (n + 6 : ℕ)) *
            (B₁ x - (e * X₁ + η₁ - e * x)) from funext fun x => by
          rw [IsSweepProfile.bend_eq (by omega) hs', hP.seven, hPf n le_rfl, hfn]
          ring]
      exact hB₁c _ (transition_mem_Icc _)
    · exact hreg₁ s ⟨h, hs.2⟩
  have hfront : F.IsRegularStretch (Sweep.schedule (n + 12) (sweepAngle n)) (sweepBend n P)
      0 u₀ := fun s hs => by
    rcases le_total s (((5 : ℕ) : ℝ) / (n + 12 : ℕ)) with h | h
    · obtain ⟨k, -, hk, hks⟩ := exists_part (N := n + 12) (k₀ := 0) (k₁ := 5) (s := s) (by omega)
        (by omega) ⟨by simpa using hs.1, h⟩
      refine hP.isClear_before hT he hH hRM ha hb le_rfl (by linarith) (fun l hl => ?_) hB₀c hk hks
      exact hline ((show R₀ < l by linarith).trans_le (le_abs_self _)) (fun hh => by linarith)
        fun hh => by linarith
    · exact hreg₀ s ⟨h, hs.2⟩
  have hrear : F.IsRegularStretch (Sweep.schedule (n + 12) (sweepAngle n)) (sweepBend n P)
      v₁ 1 := fun s hs => by
    rcases le_total s ((((n + 7 : ℕ) : ℝ) + 1) / (n + 12 : ℕ)) with h | h
    · exact hreg₁' s ⟨hs.1, h⟩
    · obtain ⟨k, hk₀, hk, hks⟩ := exists_part (N := n + 12) (k₀ := n + 8) (k₁ := n + 12) (s := s)
        (by omega) (by omega) ⟨le_trans (le_of_eq (by push_cast; ring)) h,
          by rw [div_self hN'.ne']; exact hs.2⟩
      refine hP.isClear_after hT he hH hRM ha hb le_rfl (by linarith) (fun l hl => ?_) hk₀ hk hks
      exact hline ((show R₀ < -l by linarith).trans_le (neg_le_abs _)) (fun hh => by linarith)
        fun hh => by linarith
  have hangle : ∀ s ∈ Icc u₀ v₁,
      Sweep.schedule (n + 12) (sweepAngle n) s = π / 2 := fun s hs => by
    obtain ⟨k, hk₀, hk, hks⟩ := exists_part (N := n + 12) (k₀ := 5) (k₁ := n + 8) (s := s)
      (by omega) (by omega) ⟨hu₀.trans hs.1,
        (hs.2.trans hv₁).trans (le_of_eq (by push_cast; ring))⟩
    exact IsSweepProfile.angle_right (by omega) (by omega) hks
  refine ⟨_, _, isSweep_of_stretches hbend htt (lt_of_lt_of_le (by positivity) hu₀) huv₀ huv₁
    (lt_of_le_of_lt hv₁ ?_) hfront hcurl₀ (hreg₀' v₀ ⟨le_rfl, hv₀⟩)
    ((hfirst.trans (hmid n le_rfl)).trans hlast) hcurl₁ hangle hrear⟩
  rw [div_lt_one hN']
  exact_mod_cast (show n + 7 + 1 < n + 12 by omega)

end Canon.Link.FarArc

end
