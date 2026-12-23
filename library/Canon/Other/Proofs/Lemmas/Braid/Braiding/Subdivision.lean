import Canon.Other.Proofs.Lemmas.Braid.Braiding.Arcs
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Sides
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Cutting clockwise arcs into short parts

Each clockwise arc is cut into equal parts, short compared with everything that a link in general
position about a well placed origin offers: the margins round the arcs, the distances between
crossings and the bounds on the derivatives. Each part gets the position of its middle as
direction and a side on which no crossing is near it.
-/

noncomputable section

open Set Filter Topology

namespace Canon.Braiding

open Link (planeCross)

/-- The number of equal parts of length at least `4 * w` into which an arc is cut. -/
def numParts (w : ℝ) (x : ℝ × ℝ) : ℕ := ⌊(x.2 - x.1) / (4 * w)⌋₊

/-- The ends of the parts of an arc. -/
def cut (w : ℝ) (x : ℝ × ℝ) (p : ℕ) : ℝ := x.1 + p * ((x.2 - x.1) / numParts w x)

section Parts

variable {w : ℝ} {x : ℝ × ℝ} (hw : 0 < w) (hx : 4 * w ≤ x.2 - x.1)
include hw hx

theorem numParts_pos : 0 < numParts w x :=
  Nat.floor_pos.2 ((one_le_div (by linarith)).2 hx)

theorem part_mem : (x.2 - x.1) / numParts w x ∈ Icc (4 * w) (8 * w) := by
  have hn : (1 : ℝ) ≤ (numParts w x : ℝ) := by exact_mod_cast numParts_pos hw hx
  have h₁ : (numParts w x : ℝ) * (4 * w) ≤ x.2 - x.1 :=
    (le_div_iff₀ (by linarith)).1 (Nat.floor_le (div_nonneg (by linarith) (by linarith)))
  have h₂ : x.2 - x.1 < ((numParts w x : ℝ) + 1) * (4 * w) :=
    (div_lt_iff₀ (by linarith)).1 (Nat.lt_floor_add_one _)
  exact ⟨(le_div_iff₀ (by linarith)).2 (by linarith),
    (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩

theorem cut_numParts : cut w x (numParts w x) = x.2 := by
  have : (numParts w x : ℝ) ≠ 0 := by exact_mod_cast (numParts_pos hw hx).ne'
  rw [cut]
  field_simp
  ring

theorem cut_add_le {p q : ℕ} (h : p < q) : cut w x p + 4 * w ≤ cut w x q := by
  have := (part_mem hw hx).1
  have hpq : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
  simp only [cut]
  nlinarith

theorem cut_succ_mem (p : ℕ) : cut w x (p + 1) - cut w x p ∈ Icc (4 * w) (8 * w) := by
  convert part_mem hw hx using 1
  simp only [cut]
  push_cast
  ring

theorem left_le_cut (p : ℕ) : x.1 ≤ cut w x p :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg p) (by linarith [(part_mem hw hx).1]))

theorem cut_le_right {p : ℕ} (h : p ≤ numParts w x) : cut w x p ≤ x.2 := by
  refine le_of_le_of_eq ?_ (cut_numParts hw hx)
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · linarith [cut_add_le hw hx h]

theorem exists_mem_part {t : ℝ} (ht : t ∈ Icc x.1 x.2) :
    ∃ p : Fin (numParts w x), t ∈ Icc (cut w x p) (cut w x (p + 1)) := by
  set l := (x.2 - x.1) / numParts w x with hl
  have hl0 : 0 < l := by linarith [(part_mem hw hx).1]
  have hn := numParts_pos hw hx
  refine ⟨⟨min ⌊(t - x.1) / l⌋₊ (numParts w x - 1), by omega⟩, ?_, ?_⟩
  · have h : ((min ⌊(t - x.1) / l⌋₊ (numParts w x - 1) : ℕ) : ℝ) ≤ (t - x.1) / l :=
      (Nat.cast_le.2 (min_le_left _ _)).trans
        (Nat.floor_le (div_nonneg (by linarith [ht.1]) hl0.le))
    rw [le_div_iff₀ hl0] at h
    simp only [cut]
    linarith
  · rcases le_total ⌊(t - x.1) / l⌋₊ (numParts w x - 1) with h | h
    · simp only [min_eq_left h, cut, ← hl]
      have := (div_lt_iff₀ hl0).1 (Nat.lt_floor_add_one ((t - x.1) / l))
      push_cast
      linarith
    · simp only [min_eq_right h, Nat.sub_add_cancel hn, cut_numParts hw hx]
      exact ht.2

end Parts

/-- The width `w` is small enough for the bounds `m` and `M`, the margins `ν` and `ρ` and the
closeness `η`, about the arcs in the periods from `t₀`. -/
structure Fine (L : Link) (t₀ : Fin L.numComponents → ℝ) (m M ν ρ η w : ℝ) : Prop where
  bounds : Bounds L m M
  turn_pos : ∀ i, 0 < L.turn i (t₀ i)
  w_pos : 0 < w
  short : 20 * w < 1 / 2
  dot_small : 20 * M ^ 2 * w ≤ m ^ 2
  w_le_ν : 10 * w ≤ ν
  separated : ∀ i x y, Obstructed L true (i, x) → Obstructed L false (i, y) → 3 * ν ≤ |x - y|
  w_le_ρ : 10 * w ≤ ρ
  ρ_small : 32 * M ^ 2 * ρ ≤ m ^ 2
  η_pos : 0 < η
  near : ∀ b i j s t, Avoids L b (ν / 2) i s → Avoids L b (ν / 2) j t →
    ‖L.shadow i s - L.shadow j t‖ < η → i = j ∧ ∃ k : ℤ, |s - t - k| < ρ
  η_large : 1280 * M ^ 5 * w < η * m ^ 4
  margin : ∀ i, ∀ x ∈ arcs L i (t₀ i),
    4 * w ≤ x.2 - x.1 ∧ t₀ i + 2 * w < x.1 ∧ x.2 + 2 * w < t₀ i + 1
  apart : ∀ i, ∀ x ∈ arcs L i (t₀ i), ∀ y ∈ arcs L i (t₀ i), x.1 < y.1 → x.2 + 2 * w < y.1
  turn_beyond : ∀ i, ∀ x ∈ arcs L i (t₀ i), (∀ t ∈ Ico (x.1 - w) x.1, 0 < L.turn i t) ∧
    (∀ t ∈ Ioc x.2 (x.2 + w), 0 < L.turn i t) ∧
    ∀ t ∈ Icc (x.1 - w) (x.2 + w), w / 5 ≤ |t - x.1| → w / 5 ≤ |t - x.2| →
      50 * M ^ 2 * w ^ 2 < |L.turn i t|
  ahead : ∀ i, ∀ x ∈ arcs L i (t₀ i), ∀ a, (a = x.1 ∨ a = x.2) → ∀ T, 2 * w ≤ |T - a| →
    |T - a| ≤ 4 * w → ∀ t, |t - a| ≤ w →
      planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) *
        planeCross (L.shadow i T) (L.shadow i t) < 0

variable {L : Link}

/-- A link in general position about a well placed origin admits fine widths below any bound. -/
theorem exists_fine (hL : L.IsGeneric) (hc : L.IsCentred) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ m M ν ρ η w, w < δ ∧ Fine L t₀ m M ν ρ η w := by
  choose t₀ ht₀ using hc.exists_pos
  obtain ⟨m, M, hB⟩ := exists_bounds hL hc
  have hm := hB.pos
  have hM := hB.pos'
  obtain ⟨ν, hsep, hν⟩ := ((eventually_separated hL).and eventually_mem_nhdsWithin).exists
  have hρ : 0 < m ^ 2 / (32 * M ^ 2) := by positivity
  obtain ⟨η, hη, hnear⟩ := exists_near (L := L) (half_pos (show 0 < ν from hν)) hρ
  set ρ := m ^ 2 / (32 * M ^ 2) with hρdef
  have harcs : ∀ i, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ x ∈ arcs L i (t₀ i),
      (4 * w ≤ x.2 - x.1 ∧ t₀ i + 2 * w < x.1 ∧ x.2 + 2 * w < t₀ i + 1) ∧
      (∀ y ∈ arcs L i (t₀ i), x.1 < y.1 → x.2 + 2 * w < y.1) ∧
      ((∀ t ∈ Ico (x.1 - w) x.1, 0 < L.turn i t) ∧
        (∀ t ∈ Ioc x.2 (x.2 + w), 0 < L.turn i t) ∧
        ∀ t ∈ Icc (x.1 - w) (x.2 + w), w / 5 ≤ |t - x.1| → w / 5 ≤ |t - x.2| →
          50 * M ^ 2 * w ^ 2 < |L.turn i t|) ∧
      ∀ a, (a = x.1 ∨ a = x.2) → ∀ T, 2 * w ≤ |T - a| → |T - a| ≤ 4 * w →
        ∀ t, |t - a| ≤ w → planeCross (L.shadow i a) (deriv (deriv (L.shadow i)) a) *
          planeCross (L.shadow i T) (L.shadow i t) < 0 := fun i => by
    refine (finite_arcs hc i (t₀ i)).eventually_all.2 fun x hx => ?_
    obtain ⟨h, h₁, h₂⟩ := hx
    have hlt : ∀ {a b : ℝ}, a < b → ∀ᶠ w in 𝓝[>] (0 : ℝ), a + 4 * w < b := fun {a b} hab =>
      nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
    obtain ⟨c, hc₀, hturn⟩ := h.eventually_turn hc
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
    · filter_upwards [eventually_mem_nhdsWithin, hlt h.lt, hlt h₁, hlt h₂]
        with w hw e₁ e₂ e₃
      simp only [mem_Ioi] at hw
      exact ⟨by linarith, by linarith, by linarith⟩
    · refine (finite_arcs hc i (t₀ i)).eventually_all.2 fun y hy => ?_
      rcases lt_or_ge x.1 y.1 with hxy | hxy
      · filter_upwards [eventually_mem_nhdsWithin, hlt (h.lt_of_lt hy.1 hxy)] with w hw e _
        linarith [show 0 < w from hw]
      · exact Eventually.of_forall fun _ h => absurd h hxy.not_gt
    · filter_upwards [hturn, eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < c / (50 * M ^ 2) by positivity))]
        with w hwt hw hwc
      simp only [mem_Ioi, mem_Iio] at hw hwc
      rw [lt_div_iff₀ (by positivity)] at hwc
      exact ⟨hwt.1, hwt.2.1, fun t ht hta htb =>
        lt_of_lt_of_le (by nlinarith) (hwt.2.2 t ht hta htb)⟩
    · filter_upwards [eventually_ahead hB h.left_eq h.left_slope.ne,
        eventually_ahead hB h.right_eq h.right_slope.ne'] with w e₁ e₂
      rintro a (rfl | rfl)
      exacts [e₁, e₂]
  have hsmall : ∀ {a b : ℝ}, 0 < b → ∀ᶠ w in 𝓝[>] (0 : ℝ), a * w < b := fun {a b} hb =>
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
  obtain ⟨w, ⟨hall, hwδ⟩, hw, h₁, h₂, h₃, h₄, h₅⟩ := (((eventually_all.2 harcs).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hδ))).and
    (eventually_mem_nhdsWithin.and ((hsmall (a := 20) (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((hsmall (a := 20 * M ^ 2) (show 0 < m ^ 2 by positivity)).and
    ((hsmall (a := 10) (show 0 < ν from hν)).and ((hsmall (a := 10) hρ).and
    (hsmall (a := 1280 * M ^ 5) (show 0 < η * m ^ 4 by positivity)))))))).exists
  refine ⟨t₀, m, M, ν, ρ, η, w, hwδ, hB, ht₀, hw, h₁, h₂.le, h₃.le, hsep, h₄.le, ?_, hη, hnear, h₅,
    fun i x hx => (hall i x hx).1, fun i x hx => (hall i x hx).2.1,
    fun i x hx => (hall i x hx).2.2.1, fun i x hx => (hall i x hx).2.2.2⟩
  rw [hρdef]
  field_simp
  rfl

/-- A part of a clockwise arc. -/
abbrev Part (L : Link) (t₀ : Fin L.numComponents → ℝ) (w : ℝ) : Type :=
  Σ i : Fin L.numComponents, Σ x : arcs L i (t₀ i), Fin (numParts w x)

namespace Part

variable {t₀ : Fin L.numComponents → ℝ} {w ν : ℝ} (k : Part L t₀ w)

/-- The left end of a part. -/
def lo : ℝ := cut w k.2.1 k.2.2

/-- The right end of a part. -/
def hi : ℝ := cut w k.2.1 (k.2.2 + 1)

/-- The middle of a part. -/
def mid : ℝ := (k.lo + k.hi) / 2

open scoped Classical in
/-- A part is pushed over unless a point above it is near. -/
def side (ν : ℝ) : Bool := decide (Avoids L true ν k.1 k.mid)

theorem isArc : IsClockwiseArc L k.1 k.2.1.1.1 k.2.1.1.2 := k.2.1.2.1

end Part

namespace Fine

variable {t₀ : Fin L.numComponents → ℝ} {m M ν ρ η w : ℝ} (h : Fine L t₀ m M ν ρ η w)
  (k : Part L t₀ w)
include h

theorem length_mem : k.hi - k.lo ∈ Icc (4 * w) (8 * w) :=
  cut_succ_mem h.w_pos (h.margin _ _ k.2.1.2).1 _

theorem left_le_lo : k.2.1.1.1 ≤ k.lo := left_le_cut h.w_pos (h.margin _ _ k.2.1.2).1 _

theorem hi_le_right : k.hi ≤ k.2.1.1.2 := cut_le_right h.w_pos (h.margin _ _ k.2.1.2).1 k.2.2.2

theorem abs_sub_mid_le {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w)) : |t - k.mid| ≤ 5 * w := by
  have := (h.length_mem k).2
  exact abs_le.2 ⟨by simp only [Part.mid]; linarith [ht.1],
    by simp only [Part.mid]; linarith [ht.2]⟩

theorem turn_neg_part {t : ℝ} (ht : t ∈ Ioo k.lo k.hi) : L.turn k.1 t < 0 :=
  k.isArc.neg t ⟨(h.left_le_lo k).trans_lt ht.1, ht.2.trans_le (h.hi_le_right k)⟩

/-- The left end of a part is the end of its arc or is a step of four widths inside it. -/
theorem lo_eq_or : k.lo = k.2.1.1.1 ∨ k.2.1.1.1 + 4 * w ≤ k.lo := by
  rcases Nat.eq_zero_or_pos k.2.2 with e | e
  · left
    simp [Part.lo, cut, e]
  · right
    have := cut_add_le h.w_pos (h.margin _ _ k.2.1.2).1 (p := 0) e
    simpa [Part.lo, cut] using this

/-- The right end of a part is the end of its arc or is a step of four widths inside it. -/
theorem hi_eq_or : k.hi = k.2.1.1.2 ∨ k.hi + 4 * w ≤ k.2.1.1.2 := by
  have hx := (h.margin _ _ k.2.1.2).1
  rcases (show (k.2.2 : ℕ) + 1 ≤ _ from k.2.2.2).eq_or_lt with e | e
  · left
    rw [Part.hi, e, cut_numParts h.w_pos hx]
  · right
    simpa [cut_numParts h.w_pos hx, Part.hi] using cut_add_le h.w_pos hx e

theorem turn_lo_eq_zero_iff : L.turn k.1 k.lo = 0 ↔ k.lo = k.2.1.1.1 := by
  refine ⟨fun h0 => ?_, fun e => e ▸ k.isArc.left_eq⟩
  by_contra hne
  refine (k.isArc.neg _ ⟨(h.left_le_lo k).lt_of_ne' hne, ?_⟩).ne h0
  linarith [(h.length_mem k).1, h.hi_le_right k, h.w_pos]

theorem turn_hi_eq_zero_iff : L.turn k.1 k.hi = 0 ↔ k.hi = k.2.1.1.2 := by
  refine ⟨fun h0 => ?_, fun e => e ▸ k.isArc.right_eq⟩
  by_contra hne
  refine (k.isArc.neg _ ⟨?_, (h.hi_le_right k).lt_of_ne hne⟩).ne h0
  linarith [(h.length_mem k).1, h.left_le_lo k, h.w_pos]

/-- Away from the ends of the arcs the velocity is across the direction in the same sense as the
position. -/
theorem abs_cross_sub_turn_lt {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w))
    (hlo : L.turn k.1 k.lo = 0 → w / 5 ≤ |t - k.lo|)
    (hhi : L.turn k.1 k.hi = 0 → w / 5 ≤ |t - k.hi|) :
    |planeCross (L.shadow k.1 k.mid) (deriv (L.shadow k.1) t) - L.turn k.1 t| <
      |L.turn k.1 t| := by
  have hw := h.w_pos
  have h₁ : w / 5 ≤ |t - k.2.1.1.1| := by
    rcases h.lo_eq_or k with e | e
    · exact e ▸ hlo ((h.turn_lo_eq_zero_iff k).2 e)
    · exact le_abs.2 (.inl (by linarith [ht.1]))
  have h₂ : w / 5 ≤ |t - k.2.1.1.2| := by
    rcases h.hi_eq_or k with e | e
    · exact e ▸ hhi ((h.turn_hi_eq_zero_iff k).2 e)
    · exact le_abs.2 (.inr (by linarith [ht.2]))
  have h₃ := (h.turn_beyond _ _ k.2.1.2).2.2 t
    ⟨by linarith [h.left_le_lo k, ht.1], by linarith [h.hi_le_right k, ht.2]⟩ h₁ h₂
  refine lt_of_le_of_lt ((h.bounds.abs_planeCross_sub_turn_le t k.mid).trans ?_) h₃
  rw [abs_sub_comm]
  calc 2 * M ^ 2 * |t - k.mid| ^ 2 ≤ 2 * M ^ 2 * (5 * w) ^ 2 := by
        gcongr
        exact h.abs_sub_mid_le k ht
    _ = _ := by ring

theorem cross_ne {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w))
    (hlo : L.turn k.1 k.lo = 0 → w / 5 ≤ |t - k.lo|)
    (hhi : L.turn k.1 k.hi = 0 → w / 5 ≤ |t - k.hi|) :
    planeCross (L.shadow k.1 k.mid) (deriv (L.shadow k.1) t) ≠ 0 := fun e => by
  have := h.abs_cross_sub_turn_lt k ht hlo hhi
  rw [e, zero_sub, abs_neg] at this
  exact this.false

theorem cross_deriv_neg {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w))
    (hlo : L.turn k.1 k.lo = 0 → w / 5 ≤ |t - k.lo|)
    (hhi : L.turn k.1 k.hi = 0 → w / 5 ≤ |t - k.hi|) (hneg : L.turn k.1 t < 0) :
    planeCross (L.shadow k.1 k.mid) (deriv (L.shadow k.1) t) < 0 := by
  have := h.abs_cross_sub_turn_lt k ht hlo hhi
  rw [abs_of_neg hneg] at this
  linarith [(abs_lt.1 this).2]

theorem dot_pos {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w)) :
    m ^ 2 / 2 ≤ planeDot (L.shadow k.1 t) (L.shadow k.1 k.mid) := by
  have hM := h.bounds.pos'.le
  have h₁ : |planeDot (L.shadow k.1 k.mid - L.shadow k.1 t) (L.shadow k.1 k.mid)| ≤
      2 * (M * (5 * w)) * M := by
    refine (abs_planeDot_le _ _).trans ?_
    have hw := h.w_pos.le
    gcongr
    · refine (h.bounds.norm_shadow_sub_le t k.mid).trans ?_
      rw [abs_sub_comm]
      gcongr
      exact h.abs_sub_mid_le k ht
    · exact h.bounds.shadow_le _ _
  have h₂ : m ^ 2 ≤ planeDot (L.shadow k.1 k.mid) (L.shadow k.1 k.mid) :=
    h.bounds.sq_le_sqRadius k.mid
  rw [planeDot_sub_left] at h₁
  nlinarith [(abs_le.1 h₁).2, h.dot_small]

theorem avoids_mid : Avoids L (k.side ν) ν k.1 k.mid := by
  classical
  by_cases hav : Avoids L true ν k.1 k.mid
  · simp [Part.side, hav]
  · rw [show k.side ν = false by simp [Part.side, hav]]
    simp only [Avoids, not_forall, not_le] at hav
    obtain ⟨x, hx, hlt⟩ := hav
    intro y hy
    have := h.separated _ x y hx hy
    have := abs_sub_le x k.mid y
    rw [abs_sub_comm k.mid y] at this
    linarith [abs_nonneg (x - k.mid)]

theorem avoids {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w)) :
    Avoids L (k.side ν) (ν / 2) k.1 t := fun x hx => by
  linarith [(h.avoids_mid k).of_near (h.abs_sub_mid_le k ht) x hx, h.w_le_ν, h.w_pos]

theorem free {t : ℝ} (ht : t ∈ Icc (k.lo - w) (k.hi + w)) (p : Fin L.numComponents × ℝ)
    (hp : L.shadow p.1 p.2 = L.shadow k.1 t) (hne : ¬ SameParam p (k.1, t)) :
    if k.side ν then L.curve p.1 p.2 2 < L.curve k.1 t 2
    else L.curve k.1 t 2 < L.curve p.1 p.2 2 := by
  have hν : 0 < ν / 2 := by linarith [h.w_le_ν, h.w_pos]
  have hfar := h.avoids k ht t
  rcases lt_or_gt_of_ne (L.height_ne (p := p) (q := (k.1, t)) hp hne) with hz | hz <;>
    cases hb : k.side ν <;> simp only [hb] at hfar ⊢
  · exact absurd (hfar ⟨p, hp, by simpa using hz⟩) (by simpa using hν)
  · simpa using hz
  · simpa using hz
  · exact absurd (hfar ⟨p, hp, by simpa using hz⟩) (by simpa using hν)

end Fine

end Canon.Braiding
