/-
The cores of a family of closed curves at a crossing: the part outside the ball.
-/
import Canon.Lemmas.Skein.Homotopy.TraceArcs
import Canon.Lemmas.Skein.Homotopy.TraceTrack
import Canon.Lemmas.Skein.Homotopy.TraceSimpleLoops

/-!
# Closed curves through a crossing: the outer arcs

Let `κ j : ℝ → X`, `j : Fin n`, be pairwise disjoint simple closed curves of a space `X`, written
as curves of period one on the line, and let `φ : ℝ³ → X` be a map that is injective on the
standard ball such that the curves meet the image of the ball exactly in the cores of the
standard crossing: the curve `κ i₁` runs along the upper strand and the curve `κ i₂` along the
lower strand (`Skein.Homotopy.IsCrossingCores`).  This is the situation of the cores of the bands
of a framed link `L₊` at a crossing.

Outside the ball, the curves `κ i₁` and `κ i₂` consist of two arcs, the *outer arcs*
(`Skein.Homotopy.IsOuterPair`), which join the four ports in pairs.  If `i₁ ≠ i₂`, one outer arc
joins the two ends of the upper strand and the other the two ends of the lower strand.  If
`i₁ = i₂`, each outer arc joins an end of the upper strand to an end of the lower strand, in one
of two ways.  This file constructs the outer arcs
(`Skein.Homotopy.IsCrossingCores.exists_isOuterPair_of_ne`,
`Skein.Homotopy.IsCrossingCores.exists_isOuterPair_of_eq`).

## Main definitions and results

* `Skein.Homotopy.IsCrossingCores`: closed curves in standard position at a crossing.
* `Skein.Homotopy.IsOuterPair`: two disjoint arcs which meet a set `B` in their end points and
  make up the part outside `B` of a set `K`.
* `Skein.Homotopy.IsCrossingCores.exists_isOuterPair_of_ne`,
  `Skein.Homotopy.IsCrossingCores.exists_isOuterPair_of_eq`: the outer arcs at a crossing.
-/

open Set Function unitInterval

noncomputable section

namespace Skein.Homotopy

open KauffmanSphere (E3)

variable {X : Type*} [TopologicalSpace X]

/-! ### Arcs of a curve on the line -/

/-- The straight path between two real numbers stays between them. -/
theorem segment_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : I) : Path.segment a b t ∈ Icc a b := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
  have h0 := t.2.1
  have h1 := t.2.2
  constructor <;> nlinarith

/-- The straight path from `a` to `b > a` is at `a` only at its start. -/
theorem segment_eq_left_iff {a b : ℝ} (hab : a < b) (t : I) :
    Path.segment a b t = a ↔ t = 0 := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
  constructor
  · intro h
    have h' : (t : ℝ) * (b - a) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Subtype.ext h0
    · linarith
  · rintro rfl
    simp

/-- The straight path from `a` to `b > a` is at `b` only at its end. -/
theorem segment_eq_right_iff {a b : ℝ} (hab : a < b) (t : I) :
    Path.segment a b t = b ↔ t = 1 := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
  constructor
  · intro h
    have h' : ((t : ℝ) - 1) * (b - a) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Subtype.ext (by simpa [sub_eq_zero] using h0)
    · linarith
  · rintro rfl
    simp

/-- An arc shorter than one period of a curve on the line that takes the same value only at
parameters differing by an integer is an injective path. -/
theorem arc_injective {κ : C(ℝ, X)} (hκ : ∀ s s', κ s = κ s' → ∃ k : ℤ, s' = s + k) {a b : ℝ}
    (hab : a < b) (hb : b < a + 1) {x y : X} (hx : κ a = x) (hy : κ b = y) :
    Injective ((Path.segment a b).push κ hx hy) := by
  intro t t' h
  rw [Path.push_apply, Path.push_apply] at h
  obtain ⟨k, hk⟩ := hκ _ _ h
  have ht := segment_mem_Icc hab.le t
  have ht' := segment_mem_Icc hab.le t'
  have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
  have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
  have hk0 : k = 0 := by
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, add_zero] at hk
  exact (Path.segment_injective_of_ne hab.ne hk).symm

/-- An arc of a curve which meets a set only at its two end parameters meets it only at its two
ends as a path. -/
theorem arc_mem_imp {κ : C(ℝ, X)} {B : Set X} {a b : ℝ} (hab : a < b)
    (hB : ∀ s ∈ Icc a b, κ s ∈ B → s = a ∨ s = b) {x y : X} (hx : κ a = x) (hy : κ b = y) (t : I)
    (h : (Path.segment a b).push κ hx hy t ∈ B) : t = 0 ∨ t = 1 := by
  rcases hB _ (segment_mem_Icc hab.le t) h with h' | h'
  · exact Or.inl ((segment_eq_left_iff hab t).1 h')
  · exact Or.inr ((segment_eq_right_iff hab t).1 h')

/-- The points of an arc of a curve. -/
theorem range_arc (κ : C(ℝ, X)) {a b : ℝ} (hab : a ≤ b) {x y : X} (hx : κ a = x) (hy : κ b = y) :
    range ((Path.segment a b).push κ hx hy) = κ '' Icc a b := by
  rw [Path.range_push, Path.range_segment, segment_eq_Icc hab]

/-- A parameter of the interval `[t - 3 |c|, t + 3 |c|]`, read with speed `c` from `t`, lies in
`[-3, 3]`. -/
theorem div_mem_Icc {t c s : ℝ} (hc : c ≠ 0) (hs : s ∈ Icc (t - 3 * |c|) (t + 3 * |c|)) :
    (s - t) / c ∈ Icc (-3 : ℝ) 3 := by
  have h : |(s - t) / c| ≤ 3 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hc), abs_le]
    constructor <;> linarith [hs.1, hs.2]
  exact abs_le.1 h

/-- The point at `x ∈ [-3, 3]`, read with speed `c` from `t`, has its parameter in the interval
`[t - 3 |c|, t + 3 |c|]`. -/
theorem add_mul_mem_Icc {t c x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) :
    t + c * x ∈ Icc (t - 3 * |c|) (t + 3 * |c|) := by
  have h : |c * x| ≤ 3 * |c| := by
    rw [abs_mul]
    nlinarith [abs_nonneg c, abs_le.2 hx]
  have h' := abs_le.1 h
  constructor <;> linarith

/-- Every real number has a translate by an integer in a given period. -/
theorem exists_add_int_mem_Ico (lo s : ℝ) : ∃ k : ℤ, s + k ∈ Ico lo (lo + 1) := by
  have h0 := Int.fract_nonneg (s - lo)
  have h1 := Int.fract_lt_one (s - lo)
  have e : s + ((-⌊s - lo⌋ : ℤ) : ℝ) = lo + Int.fract (s - lo) := by
    rw [Int.fract]
    push_cast
    ring
  exact ⟨-⌊s - lo⌋, by rw [e]; exact ⟨by linarith, by linarith⟩⟩

/-- A point of the interval `[hi, lo + 1]` with a translate by an integer in `[lo, hi]` is an
end of the interval. -/
theorem eq_or_eq_of_add_int_mem {lo hi s : ℝ} {k : ℤ} (hs : s ∈ Icc hi (lo + 1))
    (hk : s + k ∈ Icc lo hi) : s = hi ∨ s = lo + 1 := by
  have h1 : (k : ℝ) ≤ 0 := by linarith [hk.2, hs.1]
  have h2 : (-1 : ℝ) ≤ k := by linarith [hk.1, hs.2]
  have h3 : k = 0 ∨ k = -1 := by
    have h1' : k ≤ 0 := by exact_mod_cast h1
    have h2' : -1 ≤ k := by exact_mod_cast h2
    omega
  rcases h3 with rfl | rfl
  · rw [Int.cast_zero, add_zero] at hk
    exact Or.inl (le_antisymm hk.2 hs.1)
  · push_cast at hk
    exact Or.inr (le_antisymm hs.2 (by linarith [hk.1]))

/-! ### Outer arcs -/

/-- The paths `u₁` and `u₃` are the *outer arcs* of the set `K` for the set `B`: they are
injective and disjoint, each meets `B` at most in its two end points, they lie in `K`, and they
contain the part of `K` outside `B`.  For a link through a crossing in a ball `B`, the set `K` is
the union of the cores of the bands through the ball. -/
structure IsOuterPair (K B : Set X) {p₁ q₁ p₃ q₃ : X} (u₁ : Path p₁ q₁) (u₃ : Path p₃ q₃) :
    Prop where
  /-- The first outer arc is injective. -/
  inj₁ : Injective u₁
  /-- The second outer arc is injective. -/
  inj₃ : Injective u₃
  /-- The outer arcs are disjoint. -/
  disjoint : Disjoint (range u₁) (range u₃)
  /-- The first outer arc meets `B` at most in its end points. -/
  outer₁ : ∀ t, u₁ t ∈ B → t = 0 ∨ t = 1
  /-- The second outer arc meets `B` at most in its end points. -/
  outer₃ : ∀ t, u₃ t ∈ B → t = 0 ∨ t = 1
  /-- The part of `K` outside `B` lies on the outer arcs. -/
  cover : K \ B ⊆ range u₁ ∪ range u₃
  /-- The outer arcs lie in `K`. -/
  subset : range u₁ ∪ range u₃ ⊆ K

namespace IsOuterPair

variable {K B : Set X} {p₁ q₁ p₃ q₃ : X} {u₁ : Path p₁ q₁} {u₃ : Path p₃ q₃}

/-- The first outer arc may be run backwards. -/
theorem symm₁ (h : IsOuterPair K B u₁ u₃) : IsOuterPair K B u₁.symm u₃ where
  inj₁ := h.inj₁.comp symm_bijective.injective
  inj₃ := h.inj₃
  disjoint := by rw [Path.symm_range]; exact h.disjoint
  outer₁ t ht := by
    rcases h.outer₁ (σ t) ht with h' | h'
    · exact Or.inr (symm_eq_zero.1 h')
    · exact Or.inl (symm_eq_one.1 h')
  outer₃ := h.outer₃
  cover := by rw [Path.symm_range]; exact h.cover
  subset := by rw [Path.symm_range]; exact h.subset

/-- The two outer arcs may be exchanged. -/
theorem swap (h : IsOuterPair K B u₁ u₃) : IsOuterPair K B u₃ u₁ where
  inj₁ := h.inj₃
  inj₃ := h.inj₁
  disjoint := h.disjoint.symm
  outer₁ := h.outer₃
  outer₃ := h.outer₁
  cover := by rw [union_comm]; exact h.cover
  subset := by rw [union_comm]; exact h.subset

/-- The second outer arc may be run backwards. -/
theorem symm₃ (h : IsOuterPair K B u₁ u₃) : IsOuterPair K B u₁ u₃.symm :=
  h.swap.symm₁.swap

end IsOuterPair

/-! ### Closed curves in standard position at a crossing -/

/-- The curves `κ j : ℝ → X`, `j : Fin n`, are pairwise disjoint simple closed curves, written
with period one, in standard position at a crossing seen through the map `φ : ℝ³ → X`: the map
`φ` is injective on the standard ball; the curve `κ i₁` runs along the core of the upper band of
the standard crossing, `κ i₁ (t₁ + c₁ x) = φ (x, 0, hill x)` for `x ∈ [-3, 3]`, and the curve
`κ i₂` along the core of the lower band, `κ i₂ (t₂ + c₂ y) = φ (0, y, -hill y)`, with speeds
`c₁, c₂ ≠ 0`; and every point of a curve in the image of the standard ball is one of these points
of the two strands. -/
structure IsCrossingCores {n : ℕ} (κ : Fin n → C(ℝ, X)) (φ : C(E3, X)) (i₁ i₂ : Fin n)
    (t₁ c₁ t₂ c₂ : ℝ) : Prop where
  /-- The curves have period one. -/
  periodic : ∀ j s, κ j (s + 1) = κ j s
  /-- Two parameter points with the same image lie on the same curve and differ by an integer. -/
  eq_imp : ∀ j j' s s', κ j s = κ j' s' → j = j' ∧ ∃ k : ℤ, s' = s + k
  /-- The chart is injective on the standard ball. -/
  injOn : InjOn φ standardBall
  /-- The speed along the upper strand is not zero. -/
  ne₁ : c₁ ≠ 0
  /-- The speed along the lower strand is not zero. -/
  ne₂ : c₂ ≠ 0
  /-- The curve `κ i₁` runs along the upper strand. -/
  over : ∀ x ∈ Icc (-3 : ℝ) 3, κ i₁ (t₁ + c₁ * x) = φ (overCore x)
  /-- The curve `κ i₂` runs along the lower strand. -/
  under : ∀ y ∈ Icc (-3 : ℝ) 3, κ i₂ (t₂ + c₂ * y) = φ (underCore y)
  /-- The curves meet the image of the ball only along the two strands. -/
  strand : ∀ j s p, p ∈ standardBall → κ j s = φ p →
    (j = i₁ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, p = overCore t ∧ ∃ k : ℤ, t₁ + c₁ * t = s + k) ∨
      (j = i₂ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, p = underCore t ∧ ∃ k : ℤ, t₂ + c₂ * t = s + k)

namespace IsCrossingCores

variable {n : ℕ} {κ : Fin n → C(ℝ, X)} {φ : C(E3, X)} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- The curves take the same value at parameters differing by an integer. -/
theorem apply_add_int (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (j : Fin n) (s : ℝ) (k : ℤ) :
    κ j (s + k) = κ j s := by
  have hp : Function.Periodic (κ j) 1 := h.periodic j
  have := hp.int_mul k s
  rwa [mul_one] at this

/-- The curve through the upper strand at a parameter of the interval of the strand. -/
theorem over_apply (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {s : ℝ}
    (hs : s ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|)) :
    (s - t₁) / c₁ ∈ Icc (-3 : ℝ) 3 ∧ κ i₁ s = φ (overCore ((s - t₁) / c₁)) := by
  have hmem : (s - t₁) / c₁ ∈ Icc (-3 : ℝ) 3 := div_mem_Icc h.ne₁ hs
  refine ⟨hmem, ?_⟩
  rw [← h.over _ hmem, mul_div_cancel₀ _ h.ne₁]
  congr 1
  ring

/-- The curve through the lower strand at a parameter of the interval of the strand. -/
theorem under_apply (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {s : ℝ}
    (hs : s ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|)) :
    (s - t₂) / c₂ ∈ Icc (-3 : ℝ) 3 ∧ κ i₂ s = φ (underCore ((s - t₂) / c₂)) := by
  have hmem : (s - t₂) / c₂ ∈ Icc (-3 : ℝ) 3 := div_mem_Icc h.ne₂ hs
  refine ⟨hmem, ?_⟩
  rw [← h.under _ hmem, mul_div_cancel₀ _ h.ne₂]
  congr 1
  ring

/-- The points of the upper strand lie in the image of the ball. -/
theorem over_mem (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {s : ℝ}
    (hs : s ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|)) : κ i₁ s ∈ φ '' standardBall :=
  ⟨_, overCore_mem_standardBall (h.over_apply hs).1, (h.over_apply hs).2.symm⟩

/-- The points of the lower strand lie in the image of the ball. -/
theorem under_mem (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {s : ℝ}
    (hs : s ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|)) : κ i₂ s ∈ φ '' standardBall :=
  ⟨_, underCore_mem_standardBall (h.under_apply hs).1, (h.under_apply hs).2.symm⟩

/-- A point of a curve in the image of the ball has its parameter, up to an integer, in the
interval of one of the two strands. -/
theorem mem_ball_imp (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {j : Fin n} {s : ℝ}
    (hs : κ j s ∈ φ '' standardBall) :
    (j = i₁ ∧ ∃ k : ℤ, s + k ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|)) ∨
      (j = i₂ ∧ ∃ k : ℤ, s + k ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|)) := by
  obtain ⟨p, hp, hps⟩ := hs
  rcases h.strand j s p hp hps.symm with ⟨rfl, t, ht, -, k, hk⟩ | ⟨rfl, t, ht, -, k, hk⟩
  · refine Or.inl ⟨rfl, k, ?_⟩
    rw [← hk]
    exact add_mul_mem_Icc ht
  · refine Or.inr ⟨rfl, k, ?_⟩
    rw [← hk]
    exact add_mul_mem_Icc ht

/-- The interval of the upper strand is shorter than a period. -/
theorem six_mul_abs_lt₁ (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) : 6 * |c₁| < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h0 := abs_nonneg c₁
  have hs : t₁ - 3 * |c₁| ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|) := ⟨le_rfl, by linarith⟩
  have hs' : t₁ - 3 * |c₁| + 1 ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|) :=
    ⟨by linarith, by linarith⟩
  have e : φ (overCore ((t₁ - 3 * |c₁| - t₁) / c₁)) =
      φ (overCore ((t₁ - 3 * |c₁| + 1 - t₁) / c₁)) := by
    rw [← (h.over_apply hs).2, ← (h.over_apply hs').2, h.periodic]
  have e' := overCore_injective (h.injOn (overCore_mem_standardBall (h.over_apply hs).1)
    (overCore_mem_standardBall (h.over_apply hs').1) e)
  have e'' := (div_left_inj' h.ne₁).1 e'
  linarith

/-- The interval of the lower strand is shorter than a period. -/
theorem six_mul_abs_lt₂ (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) : 6 * |c₂| < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h0 := abs_nonneg c₂
  have hs : t₂ - 3 * |c₂| ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|) := ⟨le_rfl, by linarith⟩
  have hs' : t₂ - 3 * |c₂| + 1 ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|) :=
    ⟨by linarith, by linarith⟩
  have e : φ (underCore ((t₂ - 3 * |c₂| - t₂) / c₂)) =
      φ (underCore ((t₂ - 3 * |c₂| + 1 - t₂) / c₂)) := by
    rw [← (h.under_apply hs).2, ← (h.under_apply hs').2, h.periodic]
  have e' := underCore_injective (h.injOn (underCore_mem_standardBall (h.under_apply hs).1)
    (underCore_mem_standardBall (h.under_apply hs').1) e)
  have e'' := (div_left_inj' h.ne₂).1 e'
  linarith

/-- If both strands lie on the same curve, no parameter of the interval of the upper strand
differs by an integer from a parameter of the interval of the lower strand. -/
theorem ne_add_int (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hi : i₁ = i₂) {s s' : ℝ}
    (hs : s ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|))
    (hs' : s' ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|)) (k : ℤ) : s' ≠ s + k := by
  intro hss'
  have e : φ (overCore ((s - t₁) / c₁)) = φ (underCore ((s' - t₂) / c₂)) := by
    rw [← (h.over_apply hs).2, ← (h.under_apply hs').2, hss', h.apply_add_int, hi]
  exact overCore_ne_underCore _ _ (h.injOn (overCore_mem_standardBall (h.over_apply hs).1)
    (underCore_mem_standardBall (h.under_apply hs').1) e)

/-- The base parameter of the lower strand may be changed by an integer. -/
theorem add_int (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (k : ℤ) :
    IsCrossingCores κ φ i₁ i₂ t₁ c₁ (t₂ + k) c₂ := by
  refine ⟨h.periodic, h.eq_imp, h.injOn, h.ne₁, h.ne₂, h.over, fun y hy => ?_,
    fun j s p hp hsp => ?_⟩
  · rw [← h.under y hy, ← h.apply_add_int i₂ (t₂ + c₂ * y) k]
    congr 1
    ring
  · rcases h.strand j s p hp hsp with h' | ⟨rfl, t, ht, rfl, k', hk'⟩
    · exact Or.inl h'
    · refine Or.inr ⟨rfl, t, ht, rfl, k' + k, ?_⟩
      push_cast
      linarith

/-- If both strands lie on the same curve, the interval of the lower strand can be moved by an
integer into the gap left by the interval of the upper strand in one period. -/
theorem exists_int_lt (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hi : i₁ = i₂) :
    ∃ k : ℤ, t₁ + 3 * |c₁| < t₂ + k - 3 * |c₂| ∧ t₂ + k + 3 * |c₂| < t₁ - 3 * |c₁| + 1 := by
  have h1 := abs_nonneg c₁
  have h2 := abs_nonneg c₂
  set lo₁ := t₁ - 3 * |c₁| with hlo₁
  set lo₂ := t₂ - 3 * |c₂| with hlo₂
  have hf0 := Int.fract_nonneg (lo₂ - lo₁)
  have hf1 := Int.fract_lt_one (lo₂ - lo₁)
  have hfl : lo₂ + ((-⌊lo₂ - lo₁⌋ : ℤ) : ℝ) = lo₁ + Int.fract (lo₂ - lo₁) := by
    rw [Int.fract]
    push_cast
    ring
  refine ⟨-⌊lo₂ - lo₁⌋, ?_, ?_⟩
  · by_contra hcon
    rw [not_lt] at hcon
    have hmem : lo₂ + ((-⌊lo₂ - lo₁⌋ : ℤ) : ℝ) ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|) := by
      rw [hfl]
      exact ⟨by linarith, by linarith⟩
    have hmem' : lo₂ ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|) := ⟨le_rfl, by linarith⟩
    refine h.ne_add_int hi hmem hmem' ⌊lo₂ - lo₁⌋ ?_
    push_cast
    ring
  · by_contra hcon
    rw [not_lt] at hcon
    have hmem : lo₁ ∈ Icc (t₁ - 3 * |c₁|) (t₁ + 3 * |c₁|) := ⟨le_rfl, by linarith⟩
    have hmem' : lo₁ + 1 - ((-⌊lo₂ - lo₁⌋ : ℤ) : ℝ) ∈ Icc (t₂ - 3 * |c₂|) (t₂ + 3 * |c₂|) := by
      constructor
      · linarith
      · linarith
    refine h.ne_add_int hi hmem hmem' (1 + ⌊lo₂ - lo₁⌋) ?_
    push_cast
    ring

/-- The values of the curve at the two ends of the interval of the upper strand are the two
ports of the upper strand, in the order given by the sign of the speed. -/
theorem over_ends (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    (κ i₁ (t₁ + 3 * |c₁|) = φ (overCore 3) ∧ κ i₁ (t₁ - 3 * |c₁|) = φ (overCore (-3))) ∨
      (κ i₁ (t₁ + 3 * |c₁|) = φ (overCore (-3)) ∧ κ i₁ (t₁ - 3 * |c₁|) = φ (overCore 3)) := by
  have h3 := h.over 3 ⟨by norm_num, by norm_num⟩
  have h3' := h.over (-3) ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne h.ne₁ with hc | hc
  · right
    rw [abs_of_neg hc, ← h3, ← h3']
    constructor <;> congr 1 <;> ring
  · left
    rw [abs_of_pos hc, ← h3, ← h3']
    constructor <;> congr 1 <;> ring

/-- The values of the curve at the two ends of the interval of the lower strand are the two
ports of the lower strand, in the order given by the sign of the speed. -/
theorem under_ends (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    (κ i₂ (t₂ + 3 * |c₂|) = φ (underCore 3) ∧ κ i₂ (t₂ - 3 * |c₂|) = φ (underCore (-3))) ∨
      (κ i₂ (t₂ + 3 * |c₂|) = φ (underCore (-3)) ∧ κ i₂ (t₂ - 3 * |c₂|) = φ (underCore 3)) := by
  have h3 := h.under 3 ⟨by norm_num, by norm_num⟩
  have h3' := h.under (-3) ⟨by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne h.ne₂ with hc | hc
  · right
    rw [abs_of_neg hc, ← h3, ← h3']
    constructor <;> congr 1 <;> ring
  · left
    rw [abs_of_pos hc, ← h3, ← h3']
    constructor <;> congr 1 <;> ring

/-- A point of a curve outside the image of the ball has a parameter, up to an integer, in any
given period outside the interval of the upper strand. -/
theorem exists_int_notMem (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {s : ℝ}
    (hs : κ i₁ s ∉ φ '' standardBall) :
    ∃ k : ℤ, s + k ∈ Ioo (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1) := by
  obtain ⟨k, hk⟩ := exists_add_int_mem_Ico (t₁ - 3 * |c₁|) s
  refine ⟨k, ?_, hk.2⟩
  by_contra hcon
  rw [not_lt] at hcon
  exact hs (h.apply_add_int i₁ s k ▸ h.over_mem ⟨hk.1, hcon⟩)

/-- **The outer arcs at a crossing of two different curves.**  If the two strands of the crossing
lie on two different curves, the parts of these two curves outside the ball are two arcs, each
joining the two ends of one strand. -/
theorem isOuterPair_of_ne (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂)
    {p₁ q₁ p₃ q₃ : X} (hp₁ : κ i₁ (t₁ + 3 * |c₁|) = p₁) (hq₁ : κ i₁ (t₁ - 3 * |c₁| + 1) = q₁)
    (hp₃ : κ i₂ (t₂ + 3 * |c₂|) = p₃) (hq₃ : κ i₂ (t₂ - 3 * |c₂| + 1) = q₃) :
    IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall)
      ((Path.segment (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1)).push (κ i₁) hp₁ hq₁)
      ((Path.segment (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1)).push (κ i₂) hp₃ hq₃) := by
  have h61 := h.six_mul_abs_lt₁
  have h62 := h.six_mul_abs_lt₂
  have hc₁ := abs_pos.2 h.ne₁
  have hc₂ := abs_pos.2 h.ne₂
  have hab₁ : t₁ + 3 * |c₁| < t₁ - 3 * |c₁| + 1 := by linarith
  have hab₂ : t₂ + 3 * |c₂| < t₂ - 3 * |c₂| + 1 := by linarith
  have key₁ : ∀ s ∈ Icc (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1), κ i₁ s ∈ φ '' standardBall →
      s = t₁ + 3 * |c₁| ∨ s = t₁ - 3 * |c₁| + 1 := by
    intro s hs hB
    rcases h.mem_ball_imp hB with ⟨-, k, hk⟩ | ⟨h', -⟩
    · exact eq_or_eq_of_add_int_mem hs hk
    · exact absurd h' hne
  have key₂ : ∀ s ∈ Icc (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1), κ i₂ s ∈ φ '' standardBall →
      s = t₂ + 3 * |c₂| ∨ s = t₂ - 3 * |c₂| + 1 := by
    intro s hs hB
    rcases h.mem_ball_imp hB with ⟨h', -⟩ | ⟨-, k, hk⟩
    · exact absurd h'.symm hne
    · exact eq_or_eq_of_add_int_mem hs hk
  refine ⟨arc_injective (fun s s' hss' => (h.eq_imp _ _ _ _ hss').2) hab₁ (by linarith) hp₁ hq₁,
    arc_injective (fun s s' hss' => (h.eq_imp _ _ _ _ hss').2) hab₂ (by linarith) hp₃ hq₃, ?_,
    arc_mem_imp hab₁ key₁ hp₁ hq₁, arc_mem_imp hab₂ key₂ hp₃ hq₃, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact hne (h.eq_imp _ _ _ _ ht'.symm).1
  · rw [range_arc _ hab₁.le, range_arc _ hab₂.le]
    rintro y ⟨hy | hy, hyB⟩
    · obtain ⟨s, rfl⟩ := hy
      obtain ⟨k, hk⟩ := h.exists_int_notMem hyB
      exact Or.inl ⟨s + k, ⟨hk.1.le, hk.2.le⟩, h.apply_add_int i₁ s k⟩
    · obtain ⟨s, rfl⟩ := hy
      obtain ⟨k, hk⟩ := exists_add_int_mem_Ico (t₂ - 3 * |c₂|) s
      refine Or.inr ⟨s + k, ⟨?_, hk.2.le⟩, h.apply_add_int i₂ s k⟩
      by_contra hcon
      rw [not_le] at hcon
      exact hyB (h.apply_add_int i₂ s k ▸ h.under_mem ⟨hk.1, hcon.le⟩)
  · rw [range_arc _ hab₁.le, range_arc _ hab₂.le]
    rintro y (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩)
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨s, rfl⟩

/-- **The outer arcs at a crossing of a curve with itself.**  If the two strands of the crossing
lie on the same curve, with the interval of the lower strand in the gap left by the interval of
the upper strand in one period, the part of this curve outside the ball consists of two arcs,
each joining an end of the upper strand to an end of the lower strand. -/
theorem isOuterPair_of_eq {i : Fin n} (h : IsCrossingCores κ φ i i t₁ c₁ t₂ c₂)
    (hlt : t₁ + 3 * |c₁| < t₂ - 3 * |c₂|) (hlt' : t₂ + 3 * |c₂| < t₁ - 3 * |c₁| + 1)
    {p₁ q₁ p₃ q₃ : X} (hp₁ : κ i (t₁ + 3 * |c₁|) = p₁) (hq₁ : κ i (t₂ - 3 * |c₂|) = q₁)
    (hp₃ : κ i (t₂ + 3 * |c₂|) = p₃) (hq₃ : κ i (t₁ - 3 * |c₁| + 1) = q₃) :
    IsOuterPair (range (κ i) ∪ range (κ i)) (φ '' standardBall)
      ((Path.segment (t₁ + 3 * |c₁|) (t₂ - 3 * |c₂|)).push (κ i) hp₁ hq₁)
      ((Path.segment (t₂ + 3 * |c₂|) (t₁ - 3 * |c₁| + 1)).push (κ i) hp₃ hq₃) := by
  have hc₁ := abs_pos.2 h.ne₁
  have hc₂ := abs_pos.2 h.ne₂
  have key₁ : ∀ s ∈ Icc (t₁ + 3 * |c₁|) (t₂ - 3 * |c₂|), κ i s ∈ φ '' standardBall →
      s = t₁ + 3 * |c₁| ∨ s = t₂ - 3 * |c₂| := by
    intro s hs hB
    rcases h.mem_ball_imp hB with ⟨-, k, hk⟩ | ⟨-, k, hk⟩
    · have hk0 : k = 0 := by
        have h1 : (k : ℝ) ≤ 0 := by linarith [hk.2, hs.1]
        have h2 : (-1 : ℝ) < k := by linarith [hk.1, hs.2]
        have h1' : k ≤ 0 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact Or.inl (le_antisymm hk.2 hs.1)
    · have hk0 : k = 0 := by
        have h1 : (0 : ℝ) ≤ k := by linarith [hk.1, hs.2]
        have h2 : (k : ℝ) < 1 := by linarith [hk.2, hs.1]
        have h1' : 0 ≤ k := by exact_mod_cast h1
        have h2' : k < 1 := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact Or.inr (le_antisymm hs.2 hk.1)
  have key₂ : ∀ s ∈ Icc (t₂ + 3 * |c₂|) (t₁ - 3 * |c₁| + 1), κ i s ∈ φ '' standardBall →
      s = t₂ + 3 * |c₂| ∨ s = t₁ - 3 * |c₁| + 1 := by
    intro s hs hB
    rcases h.mem_ball_imp hB with ⟨-, k, hk⟩ | ⟨-, k, hk⟩
    · have hk0 : k = -1 := by
        have h1 : (k : ℝ) < 0 := by linarith [hk.2, hs.1]
        have h2 : (-1 : ℝ) ≤ k := by linarith [hk.1, hs.2]
        have h1' : k < 0 := by exact_mod_cast h1
        have h2' : -1 ≤ k := by exact_mod_cast h2
        omega
      rw [hk0] at hk
      push_cast at hk
      exact Or.inr (le_antisymm hs.2 (by linarith [hk.1]))
    · have hk0 : k = 0 := by
        have h1 : (k : ℝ) ≤ 0 := by linarith [hk.2, hs.1]
        have h2 : (-1 : ℝ) < k := by linarith [hk.1, hs.2]
        have h1' : k ≤ 0 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact Or.inl (le_antisymm hk.2 hs.1)
  refine ⟨arc_injective (fun s s' hss' => (h.eq_imp _ _ _ _ hss').2) hlt (by linarith) hp₁ hq₁,
    arc_injective (fun s s' hss' => (h.eq_imp _ _ _ _ hss').2) hlt' (by linarith) hp₃ hq₃, ?_,
    arc_mem_imp hlt key₁ hp₁ hq₁, arc_mem_imp hlt' key₂ hp₃ hq₃, ?_, ?_⟩
  · rw [range_arc _ hlt.le, range_arc _ hlt'.le, Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
    obtain ⟨-, k, hk⟩ := h.eq_imp _ _ _ _ hss'
    have h1 : (k : ℝ) < 0 := by linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h2 : (-1 : ℝ) < k := by linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h1' : k < 0 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  · rw [range_arc _ hlt.le, range_arc _ hlt'.le, union_self]
    rintro y ⟨⟨s, rfl⟩, hyB⟩
    obtain ⟨k, hk⟩ := h.exists_int_notMem hyB
    rw [← h.apply_add_int i s k]
    by_cases h1 : s + k ≤ t₂ - 3 * |c₂|
    · exact Or.inl ⟨s + k, ⟨hk.1.le, h1⟩, rfl⟩
    · rw [not_le] at h1
      refine Or.inr ⟨s + k, ⟨?_, hk.2.le⟩, rfl⟩
      by_contra hcon
      rw [not_le] at hcon
      exact hyB (h.apply_add_int i s k ▸ h.under_mem ⟨h1.le, hcon.le⟩)
  · rw [range_arc _ hlt.le, range_arc _ hlt'.le]
    rintro y (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩)
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inl ⟨s, rfl⟩

/-- **The outer arcs at a crossing of two different curves, between the ports.**  If the two
strands of the crossing lie on two different curves, the parts of these two curves outside the
ball are two arcs: one from the east port to the west port and one from the north port to the
south port. -/
theorem exists_isOuterPair_of_ne (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂) :
    ∃ (u₁ : Path (φ (overCore 3)) (φ (overCore (-3))))
      (u₃ : Path (φ (underCore 3)) (φ (underCore (-3)))),
      IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall) u₁ u₃ := by
  rcases h.over_ends with ⟨hE, hW⟩ | ⟨hW, hE⟩ <;> rcases h.under_ends with ⟨hN, hS⟩ | ⟨hS, hN⟩
  · exact ⟨_, _, h.isOuterPair_of_ne hne hE ((h.periodic _ _).trans hW) hN
      ((h.periodic _ _).trans hS)⟩
  · exact ⟨_, _, (h.isOuterPair_of_ne hne hE ((h.periodic _ _).trans hW) hS
      ((h.periodic _ _).trans hN)).symm₃⟩
  · exact ⟨_, _, (h.isOuterPair_of_ne hne hW ((h.periodic _ _).trans hE) hN
      ((h.periodic _ _).trans hS)).symm₁⟩
  · exact ⟨_, _, (h.isOuterPair_of_ne hne hW ((h.periodic _ _).trans hE) hS
      ((h.periodic _ _).trans hN)).symm₁.symm₃⟩

/-- **The outer arcs at a crossing of a curve with itself, between the ports.**  If the two
strands of the crossing lie on the same curve, the part of this curve outside the ball consists
of two arcs: either one from the east port to the south port and one from the north port to the
west port, or one from the east port to the north port and one from the south port to the west
port. -/
theorem exists_isOuterPair_of_eq {i : Fin n} (h : IsCrossingCores κ φ i i t₁ c₁ t₂ c₂) :
    (∃ (u₁ : Path (φ (overCore 3)) (φ (underCore (-3))))
        (u₃ : Path (φ (underCore 3)) (φ (overCore (-3)))),
        IsOuterPair (range (κ i) ∪ range (κ i)) (φ '' standardBall) u₁ u₃) ∨
      ∃ (u₁ : Path (φ (overCore 3)) (φ (underCore 3)))
        (u₃ : Path (φ (underCore (-3))) (φ (overCore (-3)))),
        IsOuterPair (range (κ i) ∪ range (κ i)) (φ '' standardBall) u₁ u₃ := by
  obtain ⟨k, hk1, hk2⟩ := h.exists_int_lt rfl
  have h' := h.add_int k
  rcases h'.over_ends with ⟨hE, hW⟩ | ⟨hW, hE⟩ <;>
    rcases h'.under_ends with ⟨hN, hS⟩ | ⟨hS, hN⟩
  · exact Or.inl ⟨_, _, h'.isOuterPair_of_eq hk1 hk2 hE hS hN ((h.periodic _ _).trans hW)⟩
  · exact Or.inr ⟨_, _, h'.isOuterPair_of_eq hk1 hk2 hE hN hS ((h.periodic _ _).trans hW)⟩
  · exact Or.inr ⟨_, _, (h'.isOuterPair_of_eq hk1 hk2 hW hS hN
      ((h.periodic _ _).trans hE)).swap.symm₁.symm₃⟩
  · exact Or.inl ⟨_, _, (h'.isOuterPair_of_eq hk1 hk2 hW hN hS
      ((h.periodic _ _).trans hE)).swap.symm₁.symm₃⟩

end IsCrossingCores

end Skein.Homotopy
