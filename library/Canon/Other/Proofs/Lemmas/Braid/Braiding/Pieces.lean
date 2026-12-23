import Canon.Other.Proofs.Lemmas.Braid.Braiding.Periodize
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Push
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Ramp
import Canon.Other.Proofs.Knot.Diagram.Plane

/-!
# Cutting the clockwise part of a link into pieces

A cutting of a link covers the parameters at which the shadow does not turn anticlockwise about
the origin by short pieces, each with a direction to push it across the origin and with a side,
over or under, on which nothing else lies above or below it. Each piece gets a smooth profile
that is one on its middle and fades out at its ends.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Link

/-- The angular momentum of the shadow about the origin. -/
def turn (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  planeCross (L.shadow i t) (deriv (L.shadow i) t)

end Canon.Link

namespace Canon.Braiding

open Link (planeCross)

/-- Pieces that cover the clockwise part of a link. The windows `[lo - w, hi + w]` carry the
profiles, consecutive pieces share an end, and `rank` puts a piece above the pieces on the same
side whose pushes cannot meet it. -/
structure Cutting (L : Link) (ι : Type) where
  comp : ι → Fin L.numComponents
  lo : ι → ℝ
  hi : ι → ℝ
  dir : ι → ℝ × ℝ
  over : ι → Bool
  rank : ι → ℕ
  w : ℝ
  w_pos : 0 < w
  long : ∀ k, 4 * w ≤ hi k - lo k
  short : ∀ k, hi k - lo k + 2 * w < 1 / 2
  rank_injective : Injective rank
  dot_pos : ∀ k, ∀ t ∈ Icc (lo k - w) (hi k + w), 0 < planeDot (L.shadow (comp k) t) (dir k)
  free : ∀ k, ∀ t ∈ Icc (lo k - w) (hi k + w), ∀ p : Fin L.numComponents × ℝ,
    L.shadow p.1 p.2 = L.shadow (comp k) t → ¬ SameParam p (comp k, t) →
      if over k then L.curve p.1 p.2 2 < L.curve (comp k) t 2
      else L.curve (comp k) t 2 < L.curve p.1 p.2 2
  ahead_lo : ∀ k, ∀ t ∈ Icc (lo k - w) (lo k + w / 2),
    0 < planeCross (dir k) (L.shadow (comp k) t)
  ahead_hi : ∀ k, ∀ t ∈ Icc (hi k - w / 2) (hi k + w),
    planeCross (dir k) (L.shadow (comp k) t) < 0
  cross_ne : ∀ k, ∀ t ∈ Icc (lo k - w) (hi k + w),
    (L.turn (comp k) (lo k) = 0 → w / 5 ≤ |t - lo k|) →
    (L.turn (comp k) (hi k) = 0 → w / 5 ≤ |t - hi k|) →
      planeCross (dir k) (deriv (L.shadow (comp k)) t) ≠ 0
  turn_neg : ∀ k, ∀ t ∈ Ioo (lo k) (hi k), L.turn (comp k) t < 0
  lo_cases : ∀ k,
    (L.turn (comp k) (lo k) = 0 ∧ ∀ t ∈ Ico (lo k - w) (lo k), 0 < L.turn (comp k) t) ∨
      (L.turn (comp k) (lo k) < 0 ∧ ∃ j, comp j = comp k ∧ hi j = lo k)
  hi_cases : ∀ k,
    (L.turn (comp k) (hi k) = 0 ∧ ∀ t ∈ Ioc (hi k) (hi k + w), 0 < L.turn (comp k) t) ∨
      (L.turn (comp k) (hi k) < 0 ∧ ∃ j, comp j = comp k ∧ lo j = hi k)
  cover : ∀ i t, L.turn i t ≤ 0 → ∃ k, comp k = i ∧ ∃ m : ℤ, t - m ∈ Icc (lo k) (hi k)
  overlap : ∀ j k, j ≠ k → comp j = comp k → ∀ (t : ℝ) (m : ℤ),
    t ∈ Icc (lo j - w) (hi j + w) → t + m ∈ Icc (lo k - w) (hi k + w) →
      m = 0 ∧ (hi j = lo k ∧ |t - hi j| ≤ w ∨ hi k = lo j ∧ |t - lo j| ≤ w)
  order : ∀ j k, over j = over k → rank j < rank k →
    ∀ t ∈ Icc (lo j - w) (hi j + w), ∀ s ∈ Icc (lo k - w) (hi k + w),
    (comp j = comp k → ∀ m : ℤ, w / 4 ≤ |t - s - m|) → ∀ τ ∈ Icc (0 : ℝ) 1,
      L.shadow (comp k) s ≠
        L.shadow (comp j) t + τ • push (dir j) (L.shadow (comp j) t)

namespace Cutting

variable {L : Link} {ι : Type} (C : Cutting L ι) {e ℓ : ℝ}

/-- The length of the fade at the left end. -/
def lenLo (ℓ : ℝ) (k : ι) : ℝ := if L.turn (C.comp k) (C.lo k) = 0 then C.w else ℓ

/-- The length of the fade at the right end. -/
def lenHi (ℓ : ℝ) (k : ι) : ℝ := if L.turn (C.comp k) (C.hi k) = 0 then C.w else ℓ

/-- Where the fade at the left end stands at the end itself. -/
def shiftLo (k : ι) : ℝ := if L.turn (C.comp k) (C.lo k) = 0 then 2 / 3 else 0

/-- Where the fade at the right end stands at the end itself. -/
def shiftHi (k : ι) : ℝ := if L.turn (C.comp k) (C.hi k) = 0 then 2 / 3 else 0

/-- The rise at the left end of a piece. -/
def rise (e ℓ : ℝ) (k : ι) (t : ℝ) : ℝ := step e ((t - C.lo k) / C.lenLo ℓ k + C.shiftLo k)

/-- The fall at the right end of a piece. -/
def fall (e ℓ : ℝ) (k : ι) (t : ℝ) : ℝ := step e ((C.hi k - t) / C.lenHi ℓ k + C.shiftHi k)

/-- The profile of a piece before periodic extension. -/
def bump (e ℓ : ℝ) (k : ι) (t : ℝ) : ℝ := C.rise e ℓ k t * C.fall e ℓ k t

/-- The periodic profile of a piece. -/
def profile (e ℓ : ℝ) (k : ι) : ℝ → ℝ := periodize (C.lo k - C.w) (C.bump e ℓ k)

/-- The conditions on the sharpness `e` and the length `ℓ` of the fades. -/
structure Admissible (e ℓ : ℝ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ 1 / 24
  ℓ_pos : 0 < ℓ
  ℓ_le : ℓ ≤ C.w / 4

theorem contDiff_bump (k : ι) : ContDiff ℝ ∞ (C.bump e ℓ k) :=
  (contDiff_step.comp (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)).mul
    (contDiff_step.comp (((contDiff_const.sub contDiff_id).div_const _).add contDiff_const))

theorem profile_eq {k : ι} {t : ℝ} {m : ℤ}
    (ht : t - m ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) :
    C.profile e ℓ k t = C.bump e ℓ k (t - m) :=
  periodize_eq ⟨ht.1, by linarith [ht.2, C.short k, C.w_pos]⟩

variable {C} (h : C.Admissible e ℓ)
include h

theorem Admissible.lenLo_pos (k : ι) : 0 < C.lenLo ℓ k := by
  unfold lenLo; split
  exacts [C.w_pos, h.ℓ_pos]

theorem Admissible.lenHi_pos (k : ι) : 0 < C.lenHi ℓ k := by
  unfold lenHi; split
  exacts [C.w_pos, h.ℓ_pos]

theorem Admissible.rise_eq_zero {k : ι} {t : ℝ} (ht : t ≤ C.lo k - 3 * C.w / 4) :
    C.rise e ℓ k t = 0 := by
  have := C.w_pos; have := h.e_le; have := h.e_pos; have := h.ℓ_le; have := h.ℓ_pos
  refine step_eq_zero h.e_pos ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ (h.lenLo_pos k)]
  simp only [lenLo, shiftLo]
  split <;> nlinarith

theorem Admissible.fall_eq_zero {k : ι} {t : ℝ} (ht : C.hi k + 3 * C.w / 4 ≤ t) :
    C.fall e ℓ k t = 0 := by
  have := C.w_pos; have := h.e_le; have := h.e_pos; have := h.ℓ_le; have := h.ℓ_pos
  refine step_eq_zero h.e_pos ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ (h.lenHi_pos k)]
  simp only [lenHi, shiftHi]
  split <;> nlinarith

theorem Admissible.rise_eq_one {k : ι} {t : ℝ} (ht : C.lo k + C.w / 2 ≤ t) :
    C.rise e ℓ k t = 1 := by
  have := C.w_pos; have := h.e_le; have := h.e_pos; have := h.ℓ_le; have := h.ℓ_pos
  refine step_eq_one h.e_pos ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ (h.lenLo_pos k)]
  simp only [lenLo, shiftLo]
  split <;> nlinarith

theorem Admissible.fall_eq_one {k : ι} {t : ℝ} (ht : t ≤ C.hi k - C.w / 2) :
    C.fall e ℓ k t = 1 := by
  have := C.w_pos; have := h.e_le; have := h.e_pos; have := h.ℓ_le; have := h.ℓ_pos
  refine step_eq_one h.e_pos ?_
  rw [← sub_le_iff_le_add, le_div_iff₀ (h.lenHi_pos k)]
  simp only [lenHi, shiftHi]
  split <;> nlinarith

theorem Admissible.bump_eq_rise {k : ι} {t : ℝ} (ht : t ≤ C.hi k - C.w / 2) :
    C.bump e ℓ k t = C.rise e ℓ k t := by
  rw [bump, h.fall_eq_one ht, mul_one]

theorem Admissible.bump_eq_fall {k : ι} {t : ℝ} (ht : C.lo k + C.w / 2 ≤ t) :
    C.bump e ℓ k t = C.fall e ℓ k t := by
  rw [bump, h.rise_eq_one ht, one_mul]

theorem Admissible.bump_mem (k : ι) (t : ℝ) : C.bump e ℓ k t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (step_nonneg h.e_pos _) (step_nonneg h.e_pos _),
    mul_le_one₀ (step_le_one h.e_pos _) (step_nonneg h.e_pos _) (step_le_one h.e_pos _)⟩

theorem Admissible.contDiff_profile (k : ι) : ContDiff ℝ ∞ (C.profile e ℓ k) := by
  refine contDiff_periodize (d := C.w / 4) (by linarith [C.w_pos]) (fun x hx => ?_)
    (fun x hx => ?_) (C.contDiff_bump k)
  · rw [bump, h.rise_eq_zero (by linarith), zero_mul]
  · rw [bump, h.fall_eq_zero (by linarith [C.short k, C.long k, C.w_pos]), mul_zero]

theorem Admissible.profile_mem (k : ι) (t : ℝ) : C.profile e ℓ k t ∈ Icc (0 : ℝ) 1 :=
  h.bump_mem k _

theorem Admissible.exists_of_profile_ne_zero {k : ι} {t : ℝ} (ht : C.profile e ℓ k t ≠ 0) :
    ∃ m : ℤ, t - m ∈ Ioo (C.lo k - 3 * C.w / 4) (C.hi k + 3 * C.w / 4) := by
  obtain ⟨m, hm⟩ := exists_mem_period (C.lo k - C.w) t
  rw [profile, periodize_eq hm, bump, mul_ne_zero_iff] at ht
  exact ⟨m, not_le.1 fun h' => ht.1 (h.rise_eq_zero h'),
    not_le.1 fun h' => ht.2 (h.fall_eq_zero h')⟩

end Cutting

end Canon.Braiding
