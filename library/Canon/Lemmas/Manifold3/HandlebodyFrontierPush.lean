/-
A neighbourhood of the boundary surface of the standard handlebody, pushed onto the surface.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Norm

/-!
# Pushing a neighbourhood of the boundary surface onto it

A point of the standard handlebody within distance `1 / 20` of a boundary circle in the first
coordinate, or of an end of the interval in the second, moves towards the nearer of the two: in
the plane along the radius of that circle, in the interval towards the end, both by the smaller
of the two distances.  This is a continuous homotopy of a neighbourhood of the boundary surface,
inside the handlebody, from the identity to a map onto the surface, which fixes the surface.

## Main results

* `Manifold3.exists_push_frontier_handlebody`: the neighbourhood and the homotopy.
-/

noncomputable section

open Set Finset

namespace Manifold3

namespace FrontierPush

/-- The number, forced into the unit interval. -/
def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

/-- One within `1 / 20` of a circle, zero beyond `1 / 10`, as a function of the distance. -/
def cut (a : ℝ) : ℝ := clamp ((1 / 10 - a) * 20)

/-- By how much a distance falls short of `1 / 20`. -/
def deficit (a : ℝ) : ℝ := max 0 (1 / 20 - a)

/-- The distance of a point of the disc with holes from the boundary, capped at `1 / 20`. -/
def depth (g : ℕ) (z : ℂ) : ℝ :=
  1 / 20 - (deficit (g + 1 - ‖z‖) + ∑ k ∈ Finset.range g, deficit (‖z - k‖ - 1 / 4))

/-- The direction towards the nearby boundary circle. -/
def field (g : ℕ) (z : ℂ) : ℂ :=
  ((cut (g + 1 - ‖z‖) / max ‖z‖ (1 / 2) : ℝ) : ℂ) * z +
    ∑ k ∈ Finset.range g,
      ((cut (‖z - k‖ - 1 / 4) / max ‖z - k‖ (1 / 8) : ℝ) : ℂ) * ((k : ℂ) - z)

/-- The distance to the nearer end of the interval, capped at `1 / 20`. -/
def height (t : ℝ) : ℝ := min (1 / 20) (min t (1 - t))

/-- The direction towards the nearer end of the interval. -/
def drift (t : ℝ) : ℝ := max (-1) (min 1 ((t - 1 / 2) * (20 / 9)))

/-- The length of the push at a point. -/
def shift (g : ℕ) (p : ℂ × ℝ) : ℝ := min (depth g p.1) (height p.2)

/-- The push. -/
def push (g : ℕ) (x : ℝ × (ℂ × ℝ)) : ℂ × ℝ :=
  (x.2.1 + ((x.1 * shift g x.2 : ℝ) : ℂ) * field g x.2.1,
    x.2.2 + x.1 * shift g x.2 * drift x.2.2)

/-- The capped distance is continuous. -/
theorem continuous_depth (g : ℕ) : Continuous (depth g) := by
  unfold depth deficit
  fun_prop

/-- The push is continuous. -/
theorem continuous_push (g : ℕ) : Continuous (push g) := by
  have h1 : Continuous fun z : ℂ => cut (g + 1 - ‖z‖) / max ‖z‖ (1 / 2) :=
    Continuous.div (by unfold cut clamp; fun_prop) (by fun_prop)
      fun z => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  have h2 : ∀ k : ℕ, Continuous fun z : ℂ => cut (‖z - k‖ - 1 / 4) / max ‖z - k‖ (1 / 8) :=
    fun k => Continuous.div (by unfold cut clamp; fun_prop) (by fun_prop)
      fun z => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  have h3 : Continuous (field g) := by
    unfold field
    fun_prop
  have h4 := continuous_depth g
  unfold push shift height drift
  fun_prop

/-- A point is at most near to one boundary circle. -/
theorem le_norm_sub_natCast {j k : ℕ} (hjk : j ≠ k) {z : ℂ} (hz : ‖z - k‖ ≤ 2 / 5) :
    3 / 5 ≤ ‖z - j‖ := by
  have h1 : (1 : ℝ) ≤ ‖(j : ℂ) - k‖ := by
    rw [show (j : ℂ) - k = ((((j : ℤ) - k : ℤ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (show (j : ℤ) ≠ k by exact_mod_cast hjk))
  have h2 : ‖(j : ℂ) - k‖ ≤ ‖z - k‖ + ‖z - j‖ := by
    rw [show (j : ℂ) - k = (z - k) - (z - j) by ring]
    exact norm_sub_le _ _
  linarith

/-- The norm of a centre is less than the genus. -/
theorem norm_natCast_le {g k : ℕ} (hk : k < g) : ‖(k : ℂ)‖ ≤ (g : ℝ) - 1 := by
  rw [Complex.norm_natCast]
  have h : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  linarith

/-- Moving a point towards or away from a centre along its ray. -/
theorem norm_add_smul_sub {z w : ℂ} {t : ℝ} (hz : 0 < ‖z - w‖) (ht : 0 ≤ ‖z - w‖ + t) :
    ‖z + ((t / ‖z - w‖ : ℝ) : ℂ) * (z - w) - w‖ = ‖z - w‖ + t := by
  have e : z + ((t / ‖z - w‖ : ℝ) : ℂ) * (z - w) - w =
      (((‖z - w‖ + t) / ‖z - w‖ : ℝ) : ℂ) * (z - w) := by
    have hne : ((‖z - w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz.ne'
    push_cast
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht hz.le),
    div_mul_cancel₀ _ hz.ne']

/-- In the disc with holes: the capped distance lies between `0` and `1 / 20`, is `0` on the
frontier, and moving by at most this distance stays in the disc and reaches the frontier when the
point is near. -/
theorem depth_spec {g : ℕ} {z : ℂ} (hz : z ∈ discWithHoles g) :
    0 ≤ depth g z ∧ depth g z ≤ 1 / 20 ∧ (z ∈ frontier (discWithHoles g) → depth g z = 0) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ depth g z → z + (s : ℂ) * field g z ∈ discWithHoles g) ∧
      (depth g z < 1 / 20 → z + (depth g z : ℂ) * field g z ∈ frontier (discWithHoles g)) := by
  obtain ⟨hz0, hzk⟩ := hz
  have hz : z ∈ discWithHoles g := ⟨hz0, hzk⟩
  rw [frontier_discWithHoles]
  have hfar : ∀ {a : ℝ}, 1 / 10 ≤ a → cut a = 0 ∧ deficit a = 0 := fun {a} ha =>
    ⟨max_eq_left ((min_le_right _ _).trans (by linarith)), max_eq_left (by linarith)⟩
  have hcut : ∀ {a : ℝ}, a ≤ 1 / 20 → cut a = 1 := fun {a} ha => by
    rw [cut, clamp, min_eq_left (by linarith), max_eq_right zero_le_one]
  have hcut01 : ∀ a : ℝ, 0 ≤ cut a ∧ cut a ≤ 1 := fun a =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmin : ∀ a : ℝ, 1 / 20 - deficit a = min (1 / 20) a := fun a => by
    rcases le_total a (1 / 20) with h | h
    · rw [deficit, max_eq_right (by linarith), min_eq_right h]; ring
    · rw [deficit, max_eq_left (by linarith), min_eq_left h]; ring
  by_cases hout : (g : ℝ) + 1 - ‖z‖ < 1 / 10
  · -- near the outer circle
    have hk : ∀ k < g, 1 / 10 ≤ ‖z - k‖ - 1 / 4 := fun k hk => by
      have h1 := norm_natCast_le hk
      have h2 : ‖z‖ ≤ ‖z - k‖ + ‖(k : ℂ)‖ := by simpa using norm_add_le (z - k) (k : ℂ)
      linarith
    have hsum : depth g z = min (1 / 20) (g + 1 - ‖z‖) := by
      rw [depth, Finset.sum_eq_zero fun k hk' => (hfar (hk k (Finset.mem_range.1 hk'))).2,
        add_zero, hmin]
    have hpos : 0 < ‖z‖ := by
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      linarith
    have hfield : field g z = ((cut (g + 1 - ‖z‖) / ‖z - 0‖ : ℝ) : ℂ) * (z - 0) := by
      rw [field, Finset.sum_eq_zero fun k hk' => by
          rw [(hfar (hk k (Finset.mem_range.1 hk'))).1, zero_div, Complex.ofReal_zero, zero_mul],
        add_zero, sub_zero, max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) g])]
    have hmove : ∀ s : ℝ, 0 ≤ s → ‖z + (s : ℂ) * field g z‖ = ‖z‖ + s * cut (g + 1 - ‖z‖) := by
      intro s hs
      have := norm_add_smul_sub (w := (0 : ℂ)) (t := s * cut (g + 1 - ‖z‖))
        (by simpa using hpos) (by have := (hcut01 (g + 1 - ‖z‖)).1; positivity)
      rw [hfield, ← mul_assoc, ← Complex.ofReal_mul, ← mul_div_assoc]
      simpa using this
    have hin : ∀ s : ℝ, 0 ≤ s → s ≤ depth g z → z + (s : ℂ) * field g z ∈ discWithHoles g := by
      intro s hs hsd
      rw [hsum] at hsd
      have h1 := hcut01 (g + 1 - ‖z‖)
      have h2 : s * cut (g + 1 - ‖z‖) ≤ s := mul_le_of_le_one_right hs h1.2
      refine ⟨by rw [hmove s hs]; linarith [hsd.trans (min_le_right _ _)], fun k hk' => ?_⟩
      have h3 := hk k hk'
      have h4 : ‖z - k‖ ≤ ‖z + (s : ℂ) * field g z - k‖ + ‖(s : ℂ) * field g z‖ := by
        refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
        congr 1; ring
      have h5 : ‖(s : ℂ) * field g z‖ ≤ s := by
        rw [hfield, sub_zero, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_real,

            Real.norm_of_nonneg
              (mul_nonneg hs (div_nonneg (hcut01 _).1 (norm_nonneg _))), mul_assoc,
            div_mul_cancel₀ _ hpos.ne']
        exact h2
      linarith [hsd.trans (min_le_left _ _)]
    refine ⟨?_, ?_, ?_, hin, ?_⟩
    · rw [hsum]; exact le_min (by norm_num) (by linarith)
    · rw [hsum]; exact min_le_left _ _
    · rintro ⟨-, h | ⟨k, hk', h⟩⟩
      · rw [hsum, h, sub_self, min_eq_right (by norm_num)]
      · linarith [hk k hk']
    · intro hlt
      rw [hsum] at hlt ⊢
      have ha : (g : ℝ) + 1 - ‖z‖ < 1 / 20 := by
        rcases min_lt_iff.1 hlt with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      rw [min_eq_right ha.le]
      refine ⟨hin _ (by linarith) (by rw [hsum, min_eq_right ha.le]), Or.inl ?_⟩
      rw [hmove _ (by linarith), hcut ha.le]
      ring
  · by_cases hex : ∃ k, k < g ∧ ‖z - k‖ - 1 / 4 < 1 / 10
    · -- near one hole
      obtain ⟨k, hk, hka⟩ := hex
      have hpos : 0 < ‖z - k‖ := by linarith [hzk k hk]
      have hj : ∀ j < g, j ≠ k → 1 / 10 ≤ ‖z - j‖ - 1 / 4 := fun j _ hjk => by
        linarith [le_norm_sub_natCast hjk (z := z) (by linarith)]
      have hsum : depth g z = min (1 / 20) (‖z - k‖ - 1 / 4) := by
        rw [depth, (hfar (not_lt.1 hout)).2, zero_add, Finset.sum_eq_single k
          (fun j hj' hjk => (hfar (hj j (Finset.mem_range.1 hj') hjk)).2)
          (fun h => absurd (Finset.mem_range.2 hk) h), hmin]
      have hfield : field g z =
          -(((cut (‖z - k‖ - 1 / 4) / ‖z - k‖ : ℝ) : ℂ) * (z - k)) := by
        rw [field, (hfar (not_lt.1 hout)).1, zero_div, Complex.ofReal_zero, zero_mul, zero_add,
          Finset.sum_eq_single k (fun j hj' hjk => by
            rw [(hfar (hj j (Finset.mem_range.1 hj') hjk)).1, zero_div, Complex.ofReal_zero,
              zero_mul]) (fun h => absurd (Finset.mem_range.2 hk) h),
          max_eq_left (by linarith [hzk k hk]), ← mul_neg, neg_sub]
      have hmove : ∀ s : ℝ, 0 ≤ s → s ≤ depth g z →
          ‖z + (s : ℂ) * field g z - k‖ = ‖z - k‖ - s * cut (‖z - k‖ - 1 / 4) := by
        intro s hs hsd
        rw [hsum] at hsd
        have h2 : s * cut (‖z - k‖ - 1 / 4) ≤ s := mul_le_of_le_one_right hs (hcut01 _).2
        have := norm_add_smul_sub (w := (k : ℂ)) (t := -(s * cut (‖z - k‖ - 1 / 4))) hpos
          (by linarith [hsd.trans (min_le_right _ _)])
        rw [← sub_eq_add_neg (‖z - k‖)] at this
        rw [← this, hfield]
        congr 2
        push_cast
        ring
      have hin : ∀ s : ℝ, 0 ≤ s → s ≤ depth g z → z + (s : ℂ) * field g z ∈ discWithHoles g := by
        intro s hs hsd
        have hm := hmove s hs hsd
        rw [hsum] at hsd
        have h1 := hcut01 (‖z - k‖ - 1 / 4)
        have h2 : s * cut (‖z - k‖ - 1 / 4) ≤ s := mul_le_of_le_one_right hs h1.2
        have h5 : ‖(s : ℂ) * field g z‖ ≤ s := by
          rw [hfield, mul_neg, norm_neg, ← mul_assoc, ← Complex.ofReal_mul, norm_mul,
            Complex.norm_real,
              Real.norm_of_nonneg
                (mul_nonneg hs (div_nonneg (hcut01 _).1 (norm_nonneg _))), mul_assoc,
            div_mul_cancel₀ _ hpos.ne']
          exact h2
        have h6 := hsd.trans (min_le_left _ _)
        refine ⟨?_, fun j hj' => ?_⟩
        · have := norm_add_le z ((s : ℂ) * field g z)
          linarith
        · by_cases hjk : j = k
          · subst hjk
            linarith [hsd.trans (min_le_right _ _)]
          · have h4 : ‖z - j‖ ≤ ‖z + (s : ℂ) * field g z - j‖ + ‖(s : ℂ) * field g z‖ := by
              refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
              congr 1; ring
            linarith [hj j hj' hjk]
      refine ⟨?_, ?_, ?_, hin, ?_⟩
      · rw [hsum]; exact le_min (by norm_num) (by linarith [hzk k hk])
      · rw [hsum]; exact min_le_left _ _
      · rintro ⟨-, h | ⟨j, hj', h⟩⟩
        · linarith
        · by_cases hjk : j = k
          · subst hjk
            rw [hsum, h, sub_self, min_eq_right (by norm_num)]
          · linarith [hj j hj' hjk]
      · intro hlt
        rw [hsum] at hlt
        have ha : ‖z - k‖ - 1 / 4 < 1 / 20 := by
          rcases min_lt_iff.1 hlt with h | h
          · exact absurd h (lt_irrefl _)
          · exact h
        have hd : depth g z = ‖z - k‖ - 1 / 4 := by rw [hsum, min_eq_right ha.le]
        have h0 : 0 ≤ depth g z := by linarith [hzk k hk]
        refine ⟨hin _ h0 le_rfl, Or.inr ⟨k, hk, ?_⟩⟩
        rw [hmove _ h0 le_rfl, hcut ha.le, hd]
        ring
    · -- away from the boundary
      rw [not_exists] at hex
      have hk : ∀ k < g, 1 / 10 ≤ ‖z - k‖ - 1 / 4 := fun k hk =>
        not_lt.1 fun h => hex k ⟨hk, h⟩
      have hd : depth g z = 1 / 20 := by
        rw [depth, (hfar (not_lt.1 hout)).2,
          Finset.sum_eq_zero fun k hk' => (hfar (hk k (Finset.mem_range.1 hk'))).2]
        ring
      have hfield : field g z = 0 := by
        rw [field, (hfar (not_lt.1 hout)).1, Finset.sum_eq_zero fun k hk' => by
          rw [(hfar (hk k (Finset.mem_range.1 hk'))).1, zero_div, Complex.ofReal_zero, zero_mul]]
        simp
      refine ⟨by rw [hd]; norm_num, hd.le, ?_, fun s _ _ => by simpa [hfield] using hz, ?_⟩
      · rintro ⟨-, h | ⟨k, hk', h⟩⟩
        · linarith [not_lt.1 hout]
        · linarith [hk k hk']
      · intro h
        linarith

/-- In the interval: the same for the height and the drift. -/
theorem height_spec {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ height t ∧ height t ≤ 1 / 20 ∧ (t = 0 ∨ t = 1 → height t = 0) ∧
      (∀ s, 0 ≤ s → s ≤ height t → t + s * drift t ∈ Icc (0 : ℝ) 1) ∧
      (height t < 1 / 20 → t + height t * drift t = 0 ∨ t + height t * drift t = 1) := by
  obtain ⟨h0, h1⟩ := ht
  refine ⟨le_min (by norm_num) (le_min h0 (by linarith)), min_le_left _ _, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) <;> norm_num [height]
  · intro s hs hsh
    have hd1 : -1 ≤ drift t := le_max_left _ _
    have hd2 : drift t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have a := hsh.trans ((min_le_right _ _).trans (min_le_left _ _))
    have b := hsh.trans ((min_le_right _ _).trans (min_le_right _ _))
    constructor <;> nlinarith
  · intro hlt
    have hc : min t (1 - t) < 1 / 20 := by
      rcases min_lt_iff.1 hlt with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    rw [height, min_eq_right hc.le]
    rcases min_lt_iff.1 hc with h | h
    · left
      rw [min_eq_left (by linarith), drift, min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · right
      rw [min_eq_right (by linarith), drift, min_eq_left (by linarith),
        max_eq_right (by norm_num)]
      ring

end FrontierPush

open FrontierPush in
/-- A neighbourhood of the boundary surface of the standard handlebody is pushed, inside the
handlebody and fixing the surface, onto the surface. -/
theorem exists_push_frontier_handlebody (g : ℕ) :
    ∃ (N : Set (ℂ × ℝ)) (G : ℝ × (ℂ × ℝ) → ℂ × ℝ),
      IsOpen N ∧ frontier (handlebody g) ⊆ N ∧ Continuous G ∧ (∀ p, G (0, p) = p) ∧
      (∀ u p, p ∈ frontier (handlebody g) → G (u, p) = p) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ handlebody g ∩ N, G (u, p) ∈ handlebody g) ∧
      ∀ p ∈ handlebody g ∩ N, G (1, p) ∈ frontier (handlebody g) := by
  have hzero : ∀ p ∈ frontier (handlebody g), shift g p = 0 ∧
      (depth g p.1 < 1 / 20 ∨ height p.2 < 1 / 20) := by
    intro p hp
    rw [frontier_handlebody] at hp
    rcases hp with ⟨hz, ht⟩ | ⟨hz, ht⟩
    · have htI : p.2 ∈ Icc (0 : ℝ) 1 := by
        rcases ht with h | h <;> simp_all
      have hh := (height_spec htI).2.2.1 (by simpa using ht)
      exact ⟨by rw [shift, hh, min_eq_right (depth_spec hz).1],
        Or.inr (by rw [hh]; norm_num)⟩
    · have hz' : p.1 ∈ discWithHoles g := (isClosed_discWithHoles g).frontier_subset hz
      have hd := (depth_spec hz').2.2.1 hz
      exact ⟨by rw [shift, hd, min_eq_left (height_spec ht).1], Or.inl (by rw [hd]; norm_num)⟩
  refine ⟨{p | depth g p.1 < 1 / 20 ∨ height p.2 < 1 / 20}, push g, ?_, fun p hp => (hzero p hp).2,
    continuous_push g, fun p => by simp [push], fun u p hp => by simp [push, (hzero p hp).1],
    ?_, ?_⟩
  · exact (isOpen_lt ((continuous_depth g).comp continuous_fst) continuous_const).union
      (isOpen_lt ((show Continuous height by unfold height; fun_prop).comp continuous_snd)
        continuous_const)
  · rintro u ⟨hu0, hu1⟩ p ⟨⟨hz, ht⟩, -⟩
    have hd := depth_spec hz
    have hh := height_spec ht
    have hs0 : 0 ≤ shift g p := le_min hd.1 hh.1
    have hus : u * shift g p ≤ shift g p := mul_le_of_le_one_left hs0 hu1
    exact ⟨hd.2.2.2.1 _ (mul_nonneg hu0 hs0) (hus.trans (min_le_left _ _)),
      hh.2.2.2.1 _ (mul_nonneg hu0 hs0) (hus.trans (min_le_right _ _))⟩
  · rintro p ⟨⟨hz, ht⟩, hN⟩
    have hd := depth_spec hz
    have hh := height_spec ht
    rw [frontier_handlebody]
    simp only [push, one_mul]
    rcases le_total (depth g p.1) (height p.2) with h | h
    · refine Or.inr ?_
      have hlt : depth g p.1 < 1 / 20 := hN.elim id fun h' => lt_of_le_of_lt h h'
      rw [shift, min_eq_left h]
      exact ⟨hd.2.2.2.2 hlt, hh.2.2.2.1 _ hd.1 h⟩
    · refine Or.inl ?_
      have hlt : height p.2 < 1 / 20 := hN.elim (lt_of_le_of_lt h) id
      rw [shift, min_eq_right h]
      exact ⟨hd.2.2.2.1 _ hh.1 h, by simpa using hh.2.2.2.2 hlt⟩

end Manifold3
