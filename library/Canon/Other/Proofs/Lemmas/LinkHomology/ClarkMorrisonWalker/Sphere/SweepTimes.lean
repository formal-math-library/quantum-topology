import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentSlideChain

/-!
# The times of a sweep

The schedule of a sweep turns the angle to a quarter, brings the bend to a line of high level,
turns on to a right angle, changes only the bend down to a line of low level, and then mirrors the
first changes. It is a bend, clear before the first curl and after the second. A curl, slides, a
curl undone and these regular ends make a sweep.

## Main definitions

* `Link.FarArc.sweepAngle`, `Link.FarArc.sweepBend`, `Link.FarArc.IsSweepProfile`.

## Main results

* `Link.FarArc.IsSweepProfile.isBend`, `Link.FarArc.IsSweepProfile.isClear_before`,
  `Link.FarArc.IsSweepProfile.isClear_after`, `Link.FarArc.IsSweepProfile.interp`;
* `Link.FarArc.isSweep_of_stretches`.
-/

noncomputable section

open Set Function Filter Relation
open scoped ContDiff Topology Real
open Real (sin cos smoothTransition)

namespace Canon.Link.FarArc

open Sweep

variable {L : Link} {F : L.FarArc} {a b : ℝ}

theorem half_le_sin {θ : ℝ} (h₁ : π / 4 ≤ θ) (h₂ : θ ≤ 3 * π / 4) : 1 / 2 ≤ sin θ := by
  have key : ∀ φ, π / 4 ≤ φ → φ ≤ π / 2 → 1 / 2 ≤ sin φ := fun φ hφ hφ' => by
    refine le_trans ?_ (Real.mul_le_sin (by linarith [Real.pi_pos]) hφ')
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    linarith
  rcases le_total θ (π / 2) with h | h
  · exact key θ h₁ h
  · rw [← Real.sin_pi_sub]
    exact key _ (by linarith) (by linarith)

theorem half_le_cos {θ : ℝ} (h₁ : 0 ≤ θ) (h₂ : θ ≤ π / 4) : 1 / 2 ≤ cos θ := by
  rw [← Real.sin_pi_div_two_sub]
  exact half_le_sin (by linarith) (by linarith [Real.pi_pos])

theorem combination_mem_Icc {x y v l u : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) : x + v * (y - x) ∈ Icc l u :=
  ⟨by nlinarith [mul_le_mul_of_nonneg_left hy.1 hv.1,
      mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.2 hv.2)],
    by nlinarith [mul_le_mul_of_nonneg_left hy.2 hv.1,
      mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hv.2)]⟩

theorem transition_mem_Icc (x : ℝ) : smoothTransition x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩

/-- A chain of stretches has its times in a sequence. -/
theorem exists_seq_of_reflTransGen {α : Type*} {R : α → α → Prop} {x y : α}
    (h : ReflTransGen R x y) :
    ∃ (n : ℕ) (f : ℕ → α), f 0 = x ∧ f n = y ∧ ∀ k < n, R (f k) (f (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
  | @tail z w _ hzw ih =>
    obtain ⟨n, f, h₀, hn, hf⟩ := ih
    refine ⟨n + 1, fun k => if k ≤ n then f k else w, by simpa using h₀, by simp, fun k hk => ?_⟩
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hlt | rfl
    · simpa [hlt.le, Nat.succ_le_of_lt hlt] using hf k hlt
    · simpa [hn] using hzw

/-- A time between two dividing times lies in one of the parts between them. -/
theorem exists_part {N k₀ k₁ : ℕ} {s : ℝ} (hN : 0 < N) (hlt : k₀ < k₁)
    (hs : s ∈ Icc ((k₀ : ℝ) / N) (k₁ / N)) :
    ∃ k, k₀ ≤ k ∧ k < k₁ ∧ s ∈ Icc ((k : ℝ) / N) ((k + 1) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h₁ := (div_le_iff₀ hN').1 hs.1
  have h₂ := (le_div_iff₀ hN').1 hs.2
  have hnn : (0 : ℝ) ≤ s * N := le_trans (Nat.cast_nonneg _) h₁
  rcases lt_or_ge ⌊s * N⌋₊ k₁ with hk | hk
  · refine ⟨⌊s * N⌋₊, Nat.le_floor h₁, hk, (div_le_iff₀ hN').2 (Nat.floor_le hnn),
      (le_div_iff₀ hN').2 (Nat.lt_floor_add_one _).le⟩
  · have hk' : ((k₁ : ℕ) : ℝ) ≤ s * N := (Nat.cast_le.2 hk).trans (Nat.floor_le hnn)
    have hcast : ((k₁ - 1 : ℕ) : ℝ) + 1 = k₁ := by
      rw [Nat.cast_sub (by omega)]
      simp
    refine ⟨k₁ - 1, by omega, by omega, (div_le_iff₀ hN').2 (by linarith), ?_⟩
    rw [hcast]
    exact hs.2

/-- The angles of a sweep with `n` slides at the dividing times. -/
def sweepAngle (n k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ 2 then π / 4 else if k ≤ n + 9 then π / 2 else
    if k ≤ n + 11 then 3 * π / 4 else π

theorem sweepAngle_mid {n k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ n + 9) : sweepAngle n k = π / 2 := by
  rw [sweepAngle, if_neg (by omega), if_neg (by omega), if_pos h₂]

theorem sweepAngle_late {n k : ℕ} (h₁ : n + 10 ≤ k) (h₂ : k ≤ n + 11) :
    sweepAngle n k = 3 * π / 4 := by
  rw [sweepAngle, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h₂]

theorem sweepAngle_last {n k : ℕ} (h : n + 12 ≤ k) : sweepAngle n k = π := by
  rw [sweepAngle, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem sweepAngle_quarter {n k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ n + 11) :
    sweepAngle n k ∈ Icc (π / 4) (3 * π / 4) := by
  have hπ := Real.pi_pos
  rw [sweepAngle]
  split_ifs <;> first | omega | constructor <;> linarith

/-- The bend through the profiles `P 0, …, P (n + 12)`. -/
def sweepBend (n : ℕ) (P : ℕ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  schedule (n + 12) (fun k => P k x) s

/-- The profiles of a sweep with `n` slides outside the slides: nothing at both ends, lines of
the levels `T` and `-T` next, lines of the levels `l₀` and `l₁` before the first curl and after
the second, whose bumped lines are `B₀` and `B₁`. -/
structure IsSweepProfile (n : ℕ) (P : ℕ → ℝ → ℝ) (e T l₀ l₁ : ℝ) (B₀ B₁ : ℝ → ℝ) : Prop where
  smooth : ∀ k ≤ n + 12, ContDiff ℝ ∞ (P k)
  ends : ∀ k, k ≤ 1 ∨ n + 11 ≤ k → P k = fun _ => 0
  top : ∀ k, k = 2 ∨ k = 3 → P k = fun x => T - e * x
  bottom : ∀ k, k = n + 9 ∨ k = n + 10 → P k = fun x => -T - e * x
  four : P 4 = fun x => l₀ - e * x
  five : P 5 = B₀
  seven : P (n + 7) = B₁
  eight : P (n + 8) = fun x => l₁ - e * x

namespace IsSweepProfile

variable {n : ℕ} {P : ℕ → ℝ → ℝ} {e T l₀ l₁ : ℝ} {B₀ B₁ : ℝ → ℝ}
  (h : IsSweepProfile n P e T l₀ l₁ B₀ B₁)

omit h in
theorem schedule_angle {k : ℕ} (hk : k < n + 12) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ))) :
    schedule (n + 12) (sweepAngle n) s = sweepAngle n k +
      smoothTransition ((n + 12 : ℕ) * s - k) * (sweepAngle n (k + 1) - sweepAngle n k) :=
  schedule_eq_step _ hk hs.1 hs.2

omit h in
theorem bend_eq {k : ℕ} (hk : k < n + 12) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ))) (x : ℝ) :
    sweepBend n P s x =
      P k x + smoothTransition ((n + 12 : ℕ) * s - k) * (P (k + 1) x - P k x) :=
  schedule_eq_step (fun j => P j x) hk hs.1 hs.2

omit h in
theorem angle_right {k : ℕ} (h₁ : 3 ≤ k) (h₂ : k ≤ n + 8) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ))) :
    schedule (n + 12) (sweepAngle n) s = π / 2 := by
  rw [schedule_angle (by omega) hs, sweepAngle_mid h₁ (by omega),
    sweepAngle_mid (by omega) (by omega)]
  ring

omit h in
/-- Within the slides only the bend changes, as the slides ask. -/
theorem interp {k : ℕ} (h₁ : 5 ≤ k) (h₂ : k ≤ n + 7) :
    0 ≤ (k : ℝ) / (n + 12 : ℕ) ∧
    (k : ℝ) / (n + 12 : ℕ) < ((k : ℝ) + 1) / (n + 12 : ℕ) ∧
    ((k : ℝ) + 1) / (n + 12 : ℕ) ≤ 1 ∧
    (∀ s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ)),
      schedule (n + 12) (sweepAngle n) s = π / 2) ∧
    ∀ s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ)), ∀ x,
      sweepBend n P s x = P k x + smoothTransition ((s - (k : ℝ) / (n + 12 : ℕ)) /
        (((k : ℝ) + 1) / (n + 12 : ℕ) - k / (n + 12 : ℕ))) * (P (k + 1) x - P k x) := by
  have hN' : (0 : ℝ) < (n + 12 : ℕ) := Nat.cast_pos.2 (by omega)
  refine ⟨by positivity, div_lt_div_of_pos_right (lt_add_one _) hN',
    (div_le_one hN').2 (by exact_mod_cast (show k + 1 ≤ n + 12 by omega)),
    fun s hs => angle_right (by omega) (by omega) hs, fun s hs x => ?_⟩
  rw [bend_eq (by omega) hs x]
  congr 3
  field_simp
  ring

include h

theorem isBend (hH : 2 * F.radius < F.height) :
    F.IsBend π (schedule (n + 12) (sweepAngle n)) (sweepBend n P) where
  contDiff_angle := contDiff_schedule _
  contDiff_bend := contDiff_uncurry_schedule h.smooth
  angle_of_nonpos s hs := by rw [schedule_of_nonpos _ hs]; simp [sweepAngle]
  bend_of_nonpos s hs := funext fun x => by
    rw [sweepBend, schedule_of_nonpos _ hs, h.ends 0 (.inl zero_le_one)]
    rfl
  angle_of_one_le s hs := by rw [schedule_of_one_le _ hs, sweepAngle_last le_rfl]
  bend_of_one_le s hs := funext fun x => by
    rw [sweepBend, schedule_of_one_le _ hs, h.ends _ (.inr (by omega))]
    rfl
  fits s x := by
    rcases le_or_gt s 0 with h0 | h0
    · exact .inl (by rw [sweepBend, schedule_of_nonpos _ h0, h.ends 0 (.inl zero_le_one)])
    rcases le_or_gt 1 s with h1 | h1
    · exact .inl (by rw [sweepBend, schedule_of_one_le _ h1, h.ends _ (.inr (by omega))])
    have hN' : (0 : ℝ) < (n + 12 : ℕ) := Nat.cast_pos.2 (by omega)
    obtain ⟨k, -, hk, hks⟩ := exists_part (N := n + 12) (k₀ := 0) (k₁ := n + 12) (s := s)
      (by omega) (by omega) ⟨by simpa using h0.le, by rw [div_self hN'.ne']; exact h1.le⟩
    by_cases hk' : k = 0 ∨ n + 11 ≤ k
    · refine .inl ?_
      rw [bend_eq hk hks x, h.ends k (hk'.imp (by omega) id),
        h.ends (k + 1) (hk'.imp (by omega) (by omega))]
      simp
    · push Not at hk'
      refine .inr ?_
      rw [schedule_angle hk hks]
      have h' := combination_mem_Icc (transition_mem_Icc (((n + 12 : ℕ) : ℝ) * s - k))
        (sweepAngle_quarter (n := n) (k := k) (by omega) (by omega))
        (sweepAngle_quarter (n := n) (k := k + 1) (by omega) (by omega))
      rw [abs_of_pos (by linarith [half_le_sin h'.1 h'.2])]
      nlinarith [half_le_sin h'.1 h'.2, F.radius_pos]

/-- Before the first curl all is clear. -/
theorem isClear_before (hT : F.IsTurnPair a b) (he : 0 < e) (hH : 2 * F.radius < F.height)
    {M : ℝ} (hR : F.radius ≤ M) (ha : |L.curve F.component a 0| ≤ M)
    (hb : |L.curve F.component b 0| ≤ M) (hTM : e * M + 1 ≤ T) (hl₀ : l₀ ≤ T)
    (hline : ∀ l, l₀ ≤ l → F.IsClear fun x => l - e * x)
    (hB₀ : ∀ v ∈ Icc (0 : ℝ) 1,
      F.IsClear fun x => (l₀ - e * x) + v * (B₀ x - (l₀ - e * x)))
    {k : ℕ} (hk : k < 5) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ))) :
    F.IsClear fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x := by
  have hθ := schedule_angle (by omega) hs
  have hd := bend_eq (P := P) (by omega) hs
  generalize hv' : smoothTransition (((n + 12 : ℕ) : ℝ) * s - k) = v at hθ hd
  have hv : v ∈ Icc (0 : ℝ) 1 := hv' ▸ transition_mem_Icc _
  have hπ := Real.pi_pos
  have hRH : F.radius / F.height < 1 / 2 := by
    rw [div_lt_iff₀ (F.radius_pos.trans F.radius_lt_height)]; linarith
  have hRH₀ : 0 ≤ F.radius / F.height :=
    div_nonneg F.radius_pos.le (F.radius_pos.trans F.radius_lt_height).le
  interval_cases k
  · rw [show (fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x) =
      fun x => cos (schedule (n + 12) (sweepAngle n) s) - 0 * x from funext fun x => by
        rw [hd, h.ends 0 (.inl zero_le_one), h.ends 1 (.inl le_rfl)]; ring]
    refine isClear_affine_of_lt hT le_rfl hR ha hb ?_
    have hΘ : schedule (n + 12) (sweepAngle n) s ∈ Icc 0 (π / 4) := by
      rw [hθ, show sweepAngle n 0 = 0 from if_pos rfl, show sweepAngle n (0 + 1) = π / 4 by
        simp [sweepAngle]]
      exact combination_mem_Icc hv ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have := half_le_cos hΘ.1 hΘ.2
    rw [abs_of_pos (by linarith)]
    linarith
  · rw [show (fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x) =
      fun x => (cos (π / 4) + v * T) - v * e * x from funext fun x => by
        rw [hd, hθ, show sweepAngle n 1 = π / 4 by simp [sweepAngle],
          show sweepAngle n (1 + 1) = π / 4 by simp [sweepAngle], h.ends 1 (.inl le_rfl),
          h.top _ (.inl rfl), sub_self, mul_zero, add_zero]
        ring]
    refine isClear_affine_of_lt hT (mul_nonneg hv.1 he.le) hR ha hb ?_
    have := half_le_cos (θ := π / 4) (by linarith) le_rfl
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left hTM hv.1, hv.1]
  · rw [show (fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x) =
      fun x => (cos (schedule (n + 12) (sweepAngle n) s) + T) - e * x from funext fun x => by
        rw [hd, h.top 2 (.inl rfl), h.top _ (.inr rfl)]; ring]
    refine isClear_affine_of_lt hT he.le hR ha hb ?_
    have hΘ : schedule (n + 12) (sweepAngle n) s ∈ Icc 0 (π / 2) := by
      rw [hθ, sweepAngle_mid (show 3 ≤ 2 + 1 by omega) (by omega),
        show sweepAngle n 2 = π / 4 by simp [sweepAngle]]
      exact combination_mem_Icc hv ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hΘ.1], hΘ.2⟩
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith
  · rw [angle_right le_rfl (by omega) hs, Real.cos_pi_div_two,
      show (fun x => 0 + sweepBend n P s x) = fun x => (T + v * (l₀ - T)) - e * x from
        funext fun x => by rw [hd, h.top 3 (.inr rfl), h.four]; ring]
    exact hline _ (by nlinarith [hv.2])
  · rw [angle_right (by omega) (by omega) hs, Real.cos_pi_div_two,
      show (fun x => 0 + sweepBend n P s x) =
        fun x => (l₀ - e * x) + v * (B₀ x - (l₀ - e * x)) from
        funext fun x => by rw [hd, h.four, h.five]; ring]
    exact hB₀ v hv

/-- After the second curl all is clear. -/
theorem isClear_after (hT : F.IsTurnPair a b) (he : 0 < e) (hH : 2 * F.radius < F.height)
    {M : ℝ} (hR : F.radius ≤ M) (ha : |L.curve F.component a 0| ≤ M)
    (hb : |L.curve F.component b 0| ≤ M) (hTM : e * M + 1 ≤ T) (hl₁ : -T ≤ l₁)
    (hline : ∀ l, l ≤ l₁ → F.IsClear fun x => l - e * x)
    {k : ℕ} (hk₀ : n + 8 ≤ k) (hk : k < n + 12) {s : ℝ}
    (hs : s ∈ Icc ((k : ℝ) / (n + 12 : ℕ)) ((k + 1) / (n + 12 : ℕ))) :
    F.IsClear fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x := by
  have hθ := schedule_angle hk hs
  have hd := bend_eq (P := P) hk hs
  generalize hv' : smoothTransition (((n + 12 : ℕ) : ℝ) * s - k) = v at hθ hd
  have hv : v ∈ Icc (0 : ℝ) 1 := hv' ▸ transition_mem_Icc _
  have hπ := Real.pi_pos
  have hRH : F.radius / F.height < 1 / 2 := by
    rw [div_lt_iff₀ (F.radius_pos.trans F.radius_lt_height)]; linarith
  obtain rfl | rfl | rfl | rfl : k = n + 8 ∨ k = n + 9 ∨ k = n + 10 ∨ k = n + 11 := by omega
  · rw [angle_right (by omega) le_rfl hs, Real.cos_pi_div_two,
      show (fun x => 0 + sweepBend n P s x) = fun x => (l₁ + v * (-T - l₁)) - e * x from
        funext fun x => by rw [hd, h.eight, h.bottom _ (.inl rfl)]; ring]
    exact hline _ (by nlinarith [hv.1])
  · rw [show (fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x) =
      fun x => (cos (schedule (n + 12) (sweepAngle n) s) - T) - e * x from funext fun x => by
        rw [hd, h.bottom _ (.inl rfl), h.bottom (n + 9 + 1) (.inr rfl)]; ring]
    refine isClear_affine_of_lt hT he.le hR ha hb ?_
    have hΘ : schedule (n + 12) (sweepAngle n) s ∈ Icc (π / 2) (3 * π / 4) := by
      rw [hθ, sweepAngle_mid (by omega) le_rfl, sweepAngle_late le_rfl (by omega)]
      exact combination_mem_Icc hv ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hΘ.1 (by linarith [hΘ.2])
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith
  · rw [show (fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x) =
      fun x => (cos (3 * π / 4) - (1 - v) * T) - (1 - v) * e * x from funext fun x => by
        rw [hd, hθ, sweepAngle_late le_rfl (by omega), sweepAngle_late (by omega) (by omega),
          h.bottom _ (.inr rfl), h.ends _ (.inr (by omega)), sub_self, mul_zero, add_zero]
        ring]
    refine isClear_affine_of_lt hT (mul_nonneg (sub_nonneg.2 hv.2) he.le) hR ha hb ?_
    have h3 : cos (3 * π / 4) ≤ -(1 / 2) := by
      rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub]
      linarith [half_le_cos (θ := π / 4) (by linarith) le_rfl]
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_left hTM (sub_nonneg.2 hv.2), hv.2]
  · rw [show (fun x => cos (schedule (n + 12) (sweepAngle n) s) + sweepBend n P s x) =
      fun x => cos (schedule (n + 12) (sweepAngle n) s) - 0 * x from funext fun x => by
        rw [hd, h.ends _ (.inr le_rfl), h.ends _ (.inr (by omega))]; ring]
    refine isClear_affine_of_lt hT le_rfl hR ha hb ?_
    have hΘ : schedule (n + 12) (sweepAngle n) s ∈ Icc (3 * π / 4) π := by
      rw [hθ, sweepAngle_late (by omega) le_rfl, sweepAngle_last (k := n + 11 + 1) le_rfl]
      exact combination_mem_Icc hv ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have := half_le_cos (θ := π - schedule (n + 12) (sweepAngle n) s) (by linarith [hΘ.2])
      (by linarith [hΘ.1])
    rw [Real.cos_pi_sub] at this
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith

end IsSweepProfile

/-- A curl, stretches, the curl undone and regular ends make a sweep. -/
theorem isSweep_of_stretches {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} (h : F.IsBend π θ d)
    {t₀ t₁ u₀ v₀ u₁ v₁ : ℝ} (htt : t₀ = a ∧ t₁ = b ∨ t₀ = b ∧ t₁ = a)
    (hu₀ : 0 < u₀) (h₀ : u₀ < v₀) (h₁ : u₁ < v₁) (hv₁ : v₁ < 1)
    (hfirst : F.IsRegularStretch θ d 0 u₀)
    (hcurl₀ : F.IsCurlStretch a b h u₀ v₀ t₀ false)
    (hclear : F.IsClear fun x => cos (θ v₀) + d v₀ x)
    (hmid : ReflTransGen (F.IsStretch a b h) v₀ u₁)
    (hcurl₁ : F.IsCurlStretch a b h u₁ v₁ t₁ true)
    (hangle : ∀ s ∈ Icc u₀ v₁, θ s = π / 2)
    (hlast : F.IsRegularStretch θ d v₁ 1) : F.IsSweep a b θ d := by
  obtain ⟨p, g, hg₀, hgp, hg⟩ := exists_seq_of_reflTransGen hmid
  set c : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then u₀ else
    if k ≤ p + 2 then g (k - 2) else if k = p + 3 then v₁ else 1 with hc
  have c0 : c 0 = 0 := if_pos rfl
  have c1 : c 1 = u₀ := by simp [hc]
  have cmid : ∀ j ≤ p, c (j + 2) = g j := fun j hj => by
    rw [hc]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show j + 2 - 2 = j by omega]
  have c3 : c (p + 3) = v₁ := by
    rw [hc]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have c4 : c (p + 4) = 1 := by
    rw [hc]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨h, p + 4, 1, p + 2, c, t₀, t₁, c0, c4, by omega, by omega, htt, fun k hk => ?_,
    fun k hk => ?_, ?_, ?_, ?_, fun k hk hk₀ hk₁ => ?_⟩
  · obtain rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ :
        k = 0 ∨ k = 1 ∨ k = p + 3 ∨ k = p + 4 ∨ ∃ j ≤ p, k = j + 2 := by
      by_cases k = 0 ∨ k = 1 ∨ k = p + 3 ∨ k = p + 4
      · tauto
      · exact .inr (.inr (.inr (.inr ⟨k - 2, by omega, by omega⟩)))
    · rw [c0]; exact hfirst 0 ⟨le_rfl, hu₀.le⟩
    · rw [c1]; exact hfirst u₀ ⟨hu₀.le, le_rfl⟩
    · rw [c3]; exact hlast v₁ ⟨le_rfl, hv₁.le⟩
    · rw [c4]; exact hlast 1 ⟨hv₁.le, le_rfl⟩
    · rw [cmid j hj]
      cases j with
      | zero => rw [hg₀]; exact hclear
      | succ i => exact (hg i (by omega)).2.1
  · obtain rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ :
        k = 0 ∨ k = 1 ∨ k = p + 2 ∨ k = p + 3 ∨ ∃ j < p, k = j + 2 := by
      by_cases k = 0 ∨ k = 1 ∨ k = p + 2 ∨ k = p + 3
      · tauto
      · exact .inr (.inr (.inr (.inr ⟨k - 2, by omega, by omega⟩)))
    · rw [c0, c1]; exact hu₀
    · rw [c1, cmid 0 p.zero_le, hg₀]; exact h₀
    · rw [cmid p le_rfl, hgp, c3]; exact h₁
    · rw [c3, c4]; exact hv₁
    · rw [cmid j hj.le, show j + 2 + 1 = j + 1 + 2 by omega, cmid (j + 1) (by omega)]
      exact (hg j hj).1
  · rw [c1, cmid 0 p.zero_le, hg₀]; exact hcurl₀
  · rw [cmid p le_rfl, hgp, c3]; exact hcurl₁
  · rw [c1, c3]; exact hangle
  · obtain rfl | rfl | ⟨j, hj, rfl⟩ : k = 0 ∨ k = p + 3 ∨ ∃ j < p, k = j + 2 := by
      by_cases k = 0 ∨ k = p + 3
      · tauto
      · exact .inr (.inr ⟨k - 2, by omega, by omega⟩)
    · rw [c0, c1]; exact .inl hfirst
    · rw [c3, c4]; exact .inl hlast
    · rw [cmid j hj.le, show j + 2 + 1 = j + 1 + 2 by omega, cmid (j + 1) (by omega)]
      exact (hg j hj).2.2.imp_right fun hs => ⟨by omega, by omega, hs⟩

end Canon.Link.FarArc

end
