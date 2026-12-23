/-
The faces of a diagram drawn in the lower half plane.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# The faces of a diagram drawn in the lower half plane

A diagram without lower ends consists of pieces one above the other, with strands between them. It
is drawn in the lower half plane by straight strands. The strands at a level between two pieces
leave gaps, and the gaps beside a piece go on.

The faces, which are the components of the half plane without the drawing, are thus given by colours
of the gaps that go on beside the pieces.

## Main definitions

* `Skein.WebDrawing.Numbers`: the numbers of strands of a diagram.
* `Skein.WebDrawing.Numbers.drawing`: its drawing.
* `Skein.WebDrawing.Numbers.IsColouring`: colours of the gaps which go on beside the pieces.

## Main results

* `Skein.WebDrawing.Numbers.IsColouring.eq_of_mem`: a point off the drawing has one colour.
* `Skein.WebDrawing.Numbers.isColouring_face`: a face gives colours of the gaps.
* `Skein.WebDrawing.Numbers.colour_face`, `Skein.WebDrawing.Numbers.IsColouring.face`: colours and
  faces away from the real line, with the pieces on their boundary.
-/

open Set

namespace Skein.WebDrawing

/-- With `a` strands on the left of a piece, the ends number `a` to `a + m - 1` come together in the
place number `a`. -/
def merge (a m i : ℕ) : ℕ := min i a + (i + 1 - (a + m))

/-- Merging keeps the order. -/
theorem merge_mono (a m : ℕ) : Monotone (merge a m) := fun i j h => by
  unfold merge
  omega

/-- The gaps on the two sides of a line with a piece on it. -/
theorem eq_of_merge {a m r g i : ℕ} (hg : g ≤ a + 1 + r) (hi : i ≤ a + m + r)
    (h₁ : ∀ j < i, merge a m j < g) (h₂ : ∀ j < a + m + r, i ≤ j → g ≤ merge a m j) :
    g ≤ a ∧ i = g ∨ a < g ∧ i + 1 = g + m := by
  have h₁ := h₁ (i - 1)
  have h₂ := h₂ i
  unfold merge at h₁ h₂
  omega

/-! ### Colours of the gaps beside a piece -/

variable {C : Type*}

/-- The colours `g` of the gaps below a piece with `i` strands on its left, `a` lower and `b` upper
ends, and the colours `g'` of the gaps above it: the gaps beside the piece go on. -/
def Continues (i a b : ℕ) (g g' : ℕ → C) : Prop :=
  (∀ j ≤ i, g' j = g j) ∧ ∀ j, i ≤ j → g' (j + b) = g (j + a)

/-- The relation is symmetric. -/
theorem Continues.symm {i a b : ℕ} {g g' : ℕ → C} (h : Continues i a b g g') :
    Continues i b a g' g :=
  ⟨fun j hj => (h.1 j hj).symm, fun j hj => (h.2 j hj).symm⟩

/-- Two pieces side by side exchange their heights. -/
theorem Continues.exchange {i a b t c d : ℕ} {g g₁ h : ℕ → C} (h₁ : Continues i a b g g₁)
    (h₂ : Continues (i + b + t) c d g₁ h) :
    ∃ g₂, Continues (i + a + t) c d g g₂ ∧ Continues i a b g₂ h := by
  refine ⟨fun j => if j ≤ i + a + t then g j else h (j - a + b), ⟨fun j hj => if_pos hj,
    fun j hj => ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
  · have e : g (j + c) = h (j - a + b + d) := by
      rw [h₂.2 (j - a + b) (by omega), show j - a + b + c = j - a + c + b by omega,
        h₁.2 (j - a + c) (by omega)]
      congr 1
      omega
    beta_reduce
    split_ifs with hd
    · obtain ⟨rfl, rfl⟩ : j = i + a + t ∧ d = 0 := by omega
      rw [e, show i + a + t - a + b + 0 = i + b + t by omega, h₂.1 _ le_rfl,
        show i + b + t = i + t + b by omega, h₁.2 _ (by omega)]
      congr 1
      omega
    · rw [e]
      congr 1
      omega
  · beta_reduce
    rw [if_pos (by omega), h₂.1 j (by omega), h₁.1 j hj]
  · beta_reduce
    split_ifs with ha
    · rw [h₂.1 _ (by omega), h₁.2 j hj]
    · congr 1
      omega

/-! ### The strands at one level -/

/-- A number lies in a gap between the values of a monotone sequence. -/
theorem exists_count {f : ℕ → ℝ} (hf : Monotone f) (x : ℝ) (n : ℕ) :
    ∃ g ≤ n, ∀ q < n, f q ≤ x ↔ q < g := by
  classical
  by_cases h : ∃ q, q < n ∧ x < f q
  · obtain ⟨h₁, h₂⟩ := Nat.find_spec h
    refine ⟨Nat.find h, h₁.le, fun q hq => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · by_contra hge
      exact absurd (h₂.trans_le (hf (not_lt.1 hge))) hlt.not_gt
    · by_contra hge
      exact Nat.find_min h hlt ⟨hq, not_le.1 hge⟩
  · push Not at h
    exact ⟨n, le_rfl, fun q hq => ⟨fun _ => hq, fun _ => h q hq⟩⟩

/-- The real part, at the relative height `y`, of the strand which is at `i` at the height `0`, at
`u i` at the height `1` and at `v i` at the height `-1`. -/
noncomputable def strand (u v : ℕ → ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  i + max y 0 * (u i - i) + max (-y) 0 * (v i - i)

/-- The point `(x, y)` lies in the gap number `j` between `k` strands, or on its boundary. -/
def InGap (k : ℕ) (u v : ℕ → ℝ) (j : ℕ) (x y : ℝ) : Prop :=
  (∀ i < j, strand u v i y ≤ x) ∧ ∀ i < k, j ≤ i → x ≤ strand u v i y

variable {k : ℕ} {u v : ℕ → ℝ}

/-- The upper half of a strand. -/
theorem strand_of_nonneg {i : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    strand u v i y = (1 - y) * i + y * u i := by
  rw [strand, max_eq_left hy, max_eq_right (by linarith)]
  ring

/-- The lower half of a strand. -/
theorem strand_of_nonpos {i : ℕ} {y : ℝ} (hy : y ≤ 0) :
    strand u v i y = (1 + y) * i - y * v i := by
  rw [strand, max_eq_right hy, max_eq_left (by linarith)]
  ring

/-- The strands keep their order. -/
theorem strand_mono (hu : Monotone u) (hv : Monotone v) {y : ℝ} (h₀ : -1 ≤ y) (h₁ : y ≤ 1) :
    Monotone fun i => strand u v i y := fun i j h => by
  have hp : (i : ℝ) ≤ j := by exact_mod_cast h
  have hu := hu h
  have hv := hv h
  beta_reduce
  rcases le_total 0 y with h0 | h0
  · rw [strand_of_nonneg h0, strand_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1 - y)
    have := mul_le_mul_of_nonneg_left hu h0
    linarith
  · rw [strand_of_nonpos h0, strand_of_nonpos h0]
    have := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 1 + y)
    have := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ -y)
    linarith

/-- The strands are continuous. -/
theorem continuous_strand {i : ℕ} : Continuous (strand u v i) := by
  unfold strand
  fun_prop

/-- Each point lies in a gap. -/
theorem exists_inGap (hu : Monotone u) (hv : Monotone v) (x : ℝ) {y : ℝ}
    (h₀ : k = 0 ∨ -1 ≤ y) (h₁ : y ≤ 1) : ∃ j ≤ k, InGap k u v j x y := by
  classical
  by_cases h : ∃ i, i < k ∧ x < strand u v i y
  · obtain ⟨hk, hx⟩ := Nat.find_spec h
    refine ⟨Nat.find h, hk.le, fun i hi => ?_, fun i _ hi => hx.le.trans
      (strand_mono hu hv (h₀.resolve_left (by omega)) h₁ hi)⟩
    by_contra hlt
    exact Nat.find_min h hi ⟨hi.trans hk, not_le.1 hlt⟩
  · push Not at h
    exact ⟨k, le_rfl, h, fun i hi hi' => absurd hi hi'.not_gt⟩

/-- On the way to the middle of a gap one meets no strand. -/
theorem InGap.lineMap_ne {j : ℕ} {x y : ℝ} (h : InGap k u v j x y) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {i : ℕ} (hi : i < k) :
    (1 - s) * x + s * (j - 1 / 2) ≠ strand u v i ((1 - s) * y) := by
  have e : strand u v i ((1 - s) * y) = (1 - s) * strand u v i y + s * i := by
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    have e₁ : max ((1 - s) * y) 0 = (1 - s) * max y 0 := by
      rw [mul_max_of_nonneg _ _ h1, mul_zero]
    have e₂ : max (-((1 - s) * y)) 0 = (1 - s) * max (-y) 0 := by
      rw [mul_max_of_nonneg _ _ h1, mul_zero, mul_neg]
    rw [strand, strand, e₁, e₂]
    ring
  rw [e]
  rcases lt_or_ge i j with hij | hij
  · have hij' : (i + 1 : ℝ) ≤ j := by exact_mod_cast hij
    have h₁ := mul_le_mul_of_nonneg_left (h.1 i hij) (by linarith [hs.2] : 0 ≤ 1 - s)
    have h₂ := mul_lt_mul_of_pos_left (by linarith : (i : ℝ) < j - 1 / 2) hs.1
    exact (by linarith : _ < _).ne'
  · have hij' : (j : ℝ) ≤ i := by exact_mod_cast hij
    have h₁ := mul_le_mul_of_nonneg_left (h.2 i hi hij) (by linarith [hs.2] : 0 ≤ 1 - s)
    have h₂ := mul_lt_mul_of_pos_left (by linarith : (j - 1 / 2 : ℝ) < i) hs.1
    exact (by linarith : _ < _).ne

/-! ### Pieces one above the other -/

/-- The numbers of strands in a diagram without lower ends whose pieces lie one above the other. -/
structure Numbers where
  /-- The number of pieces. -/
  length : ℕ
  /-- The number of strands below the piece number `j`, which is that above the piece before. -/
  width : ℕ → ℕ
  /-- The number of strands on the left of a piece. -/
  left : ℕ → ℕ
  /-- The number of strands on the right of a piece. -/
  right : ℕ → ℕ
  /-- The number of lower ends of a piece. -/
  lower : ℕ → ℕ
  /-- The number of upper ends of a piece. -/
  upper : ℕ → ℕ
  width_zero : width 0 = 0
  width_eq : ∀ j < length, width j = left j + lower j + right j
  width_succ : ∀ j < length, width (j + 1) = left j + upper j + right j

namespace Numbers

variable (W : Numbers)

/-- The height of a level: the level above the last piece has the height zero. -/
noncomputable def height (L : ℕ) : ℝ := 2 * L - 2 * W.length

/-- The places at the height of a piece, which has the place number `W.left j`. -/
noncomputable def place (j q : ℕ) : ℝ :=
  if q < W.left j then q else if q = W.left j then q + (W.lower j + W.upper j - 1) / 2
    else q - 1 + (W.lower j + W.upper j) / 2

/-- The point of a piece. -/
noncomputable def point (j : ℕ) : ℂ := ⟨W.place j (W.left j), W.height j + 1⟩

/-- Where the strand number `i` below a piece arrives at its height. -/
noncomputable def low (j i : ℕ) : ℝ := W.place j (merge (W.left j) (W.lower j) i)

/-- Where the strand number `i` above a piece arrives at its height. -/
noncomputable def up (j i : ℕ) : ℝ := W.place j (merge (W.left j) (W.upper j) i)

/-- The drawing of the diagram. -/
def drawing : Set ℂ :=
  {z | ∃ j < W.length, z = W.point j ∨
    (W.height j ≤ z.im ∧ z.im ≤ W.height j + 1 ∧ ∃ i < W.width j,
      z.re = (1 - (z.im - W.height j)) * i + (z.im - W.height j) * W.low j i) ∨
    W.height j + 1 ≤ z.im ∧ z.im ≤ W.height (j + 1) ∧ ∃ i < W.width (j + 1),
      z.re = (1 + (z.im - W.height (j + 1))) * i - (z.im - W.height (j + 1)) * W.up j i}

/-- The strands at the level number `L`. -/
noncomputable def strand (L : ℕ) : ℕ → ℝ → ℝ :=
  WebDrawing.strand (W.low L) (W.up (L - 1))

/-- The closed region number `i` at the level number `L`, between two strands. -/
def region (L i : ℕ) : Set ℂ :=
  {z | (L = 0 ∨ -1 ≤ z.im - W.height L) ∧ z.im - W.height L ≤ 1 ∧
    InGap (W.width L) (W.low L) (W.up (L - 1)) i z.re (z.im - W.height L)}

/-- The middle of the gap number `i` at the level number `L`. -/
noncomputable def gap (L i : ℕ) : ℂ := ⟨i - 1 / 2, W.height L⟩

variable {W}

/-- The next level is higher by two. -/
theorem height_succ (L : ℕ) : W.height (L + 1) = W.height L + 2 := by
  unfold height
  push_cast
  ring

/-- The last level is the real line. -/
theorem height_length : W.height W.length = 0 := sub_self _

/-- The order of the levels. -/
theorem height_le_height {j L : ℕ} : W.height j ≤ W.height L ↔ j ≤ L := by
  simp [height]

/-- The order of the levels. -/
theorem height_lt_height {j L : ℕ} : W.height j < W.height L ↔ j < L := by
  simp [height]

/-- There is room between two places. -/
theorem place_add_lt (W : Numbers) (j q : ℕ) : W.place j q + 1 / 4 < W.place j (q + 1) := by
  have h₁ : (0 : ℝ) ≤ W.lower j := by positivity
  have h₂ : (0 : ℝ) ≤ W.upper j := by positivity
  unfold place
  push_cast
  split_ifs <;> first | omega | linarith

/-- The places at the height of a piece are in order. -/
theorem place_strictMono (j : ℕ) : StrictMono (W.place j) :=
  strictMono_nat_of_lt_succ fun q => by linarith [W.place_add_lt j q]

/-- The place of a piece is in the middle of its ends. -/
theorem place_left (j : ℕ) :
    W.place j (W.left j) = W.left j + (W.lower j + W.upper j - 1) / 2 := by
  simp [place]

/-- The strands on the left of a piece are vertical. -/
theorem place_merge_of_lt {j m i : ℕ} (h : i < W.left j) :
    W.place j (merge (W.left j) m i) = i := by
  rw [show merge (W.left j) m i = i by unfold merge; omega, place, if_pos h]

/-- The ends of a piece come together. -/
theorem merge_of_le {a m i : ℕ} (h : a ≤ i) (h' : i < a + m) : merge a m i = a := by
  unfold merge
  omega

/-- The strands on the right of a piece. -/
theorem place_merge_of_le {j m i : ℕ} (h : W.left j + m ≤ i) :
    W.place j (merge (W.left j) m i) = i - m + (W.lower j + W.upper j) / 2 := by
  have e : merge (W.left j) m i + m = i + 1 := by unfold merge; omega
  have e' : (merge (W.left j) m i : ℝ) = i + 1 - m := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast e
  rw [place, if_neg (by omega), if_neg (by omega), e']
  ring

/-- The strands below a piece keep their order. -/
theorem low_mono (j : ℕ) : Monotone (W.low j) :=
  (place_strictMono _).monotone.comp (merge_mono _ _)

/-- The strands above a piece keep their order. -/
theorem up_mono (j : ℕ) : Monotone (W.up j) :=
  (place_strictMono _).monotone.comp (merge_mono _ _)

/-- Between two pieces the drawing consists of the strands. -/
theorem exists_strand {L : ℕ} {z : ℂ} (hz : z ∈ W.drawing) (h₀ : L = 0 ∨ -1 < z.im - W.height L)
    (h₁ : z.im - W.height L < 1) : ∃ i < W.width L, z.re = W.strand L i (z.im - W.height L) := by
  obtain ⟨j, hj, rfl | ⟨h₂, h₃, i, hi, hz⟩ | ⟨h₂, h₃, i, hi, hz⟩⟩ := hz
  · have h₃ : L = 0 ∨ W.height L < W.height (j + 1) :=
      h₀.imp_right fun h => by rw [height_succ]; simp only [point] at h; linarith
    have h₄ : W.height j < W.height L := by simp only [point] at h₁; linarith
    rw [height_lt_height] at h₃ h₄
    omega
  · obtain rfl : j = L := by
      have h₄ : L = 0 ∨ W.height L < W.height (j + 1) :=
        h₀.imp_right fun h => by rw [height_succ]; linarith
      have h₅ : W.height j < W.height (L + 1) := by rw [height_succ]; linarith
      rw [height_lt_height] at h₄ h₅
      omega
    exact ⟨i, hi, by rw [strand, strand_of_nonneg (by linarith), hz]⟩
  · obtain rfl : j + 1 = L := by
      have h₄ : L = 0 ∨ W.height L < W.height (j + 2) :=
        h₀.imp_right fun h => by rw [height_succ]; linarith
      have h₅ : W.height j < W.height L := by linarith
      rw [height_lt_height] at h₄ h₅
      omega
    exact ⟨i, hi, by rw [strand, strand_of_nonpos (by linarith), hz, Nat.add_sub_cancel]⟩

/-- The strands are part of the drawing. -/
theorem mem_drawing_of_strand {L i : ℕ} {z : ℂ} (hL : L ≤ W.length) (hi : i < W.width L)
    (h₀ : L = 0 ∨ -1 ≤ z.im - W.height L) (h₁ : z.im - W.height L ≤ 1) (hN : z.im ≤ 0)
    (hz : z.re = W.strand L i (z.im - W.height L)) : z ∈ W.drawing := by
  rcases lt_or_ge (W.height L) z.im with h0 | h0
  · have hL' : L < W.length := by
      rw [← height_lt_height (W := W), height_length]
      exact h0.trans_le hN
    exact ⟨L, hL', .inr (.inl ⟨h0.le, by linarith, i, hi,
      by rw [hz, strand, strand_of_nonneg (by linarith)]⟩)⟩
  · obtain - | L := L
    · simp [W.width_zero] at hi
    have h₀ := h₀.resolve_left (by omega)
    exact ⟨L, hL, .inr (.inr ⟨by rw [height_succ] at h₀; linarith, h0, i, hi,
      by rw [hz, strand, strand_of_nonpos (by linarith), Nat.add_sub_cancel]⟩)⟩

/-- The places at the height of a piece are part of the drawing. -/
theorem place_mem_drawing {j q : ℕ} (hj : j < W.length) (hq : q < W.left j + 1 + W.right j) :
    (⟨W.place j q, W.height j + 1⟩ : ℂ) ∈ W.drawing := by
  have hw := W.width_eq j hj
  have key : ∀ i < W.width j, merge (W.left j) (W.lower j) i = q →
      (⟨W.place j q, W.height j + 1⟩ : ℂ) ∈ W.drawing := fun i hi h =>
    ⟨j, hj, .inr (.inl ⟨by simp, le_rfl, i, hi, by simp [low, h]⟩)⟩
  rcases lt_trichotomy q (W.left j) with h | h | h
  · exact key q (by omega) (by unfold merge; omega)
  · exact ⟨j, hj, .inl (by rw [point, h])⟩
  · exact key (q + W.lower j - 1) (by omega) (by unfold merge; omega)

/-- At the height of a piece only the places belong to the drawing. -/
theorem exists_place {j : ℕ} {z : ℂ} (hz : z ∈ W.drawing) (h : z.im = W.height j + 1) :
    ∃ q, z.re = W.place j q := by
  obtain ⟨l, hl, rfl | ⟨h₂, h₃, i, hi, hz⟩ | ⟨h₂, h₃, i, hi, hz⟩⟩ := hz
  · obtain rfl : l = j := by
      have := add_right_cancel h
      exact le_antisymm (height_le_height.1 this.le) (height_le_height.1 this.ge)
    exact ⟨_, rfl⟩
  · obtain rfl : l = j := by
      have h₄ : W.height l < W.height (j + 1) := by rw [height_succ]; linarith
      have h₅ : W.height j ≤ W.height l := by linarith
      rw [height_lt_height] at h₄
      rw [height_le_height] at h₅
      omega
    exact ⟨_, hz.trans (by rw [h, add_sub_cancel_left, sub_self, zero_mul, zero_add, one_mul, low])⟩
  · obtain rfl : l = j := by
      have h₄ : W.height j < W.height (l + 1) := by linarith
      have h₅ : W.height l ≤ W.height j := by linarith
      rw [height_lt_height] at h₄
      rw [height_le_height] at h₅
      omega
    exact ⟨_, hz.trans (by rw [h, height_succ, up]; ring)⟩

/-! ### Regions -/

/-- The regions are closed. -/
theorem isClosed_region (L i : ℕ) : IsClosed (W.region L i) := by
  have h (j : ℕ) : Continuous fun z : ℂ => W.strand L j (z.im - W.height L) :=
    continuous_strand.comp (by fun_prop)
  have h₀ : IsClosed {z : ℂ | L = 0 ∨ -1 ≤ z.im - W.height L} := by
    rw [ofPred_or]
    exact isClosed_const.union (isClosed_le continuous_const (by fun_prop))
  simp only [region, InGap, ofPred_and, ofPred_forall]
  refine h₀.inter ((isClosed_le (by fun_prop) continuous_const).inter (.inter ?_ ?_))
  · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (h j) (by fun_prop)
  · exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (h j)

/-- The regions cover the half plane. -/
theorem exists_region {z : ℂ} (hz : z.im ≤ 0) :
    ∃ L ≤ W.length, ∃ i ≤ W.width L, z ∈ W.region L i := by
  have h₁ := Nat.lt_floor_add_one ((z.im - W.height 0 + 1) / 2)
  have h₂ : ⌊(z.im - W.height 0 + 1) / 2⌋₊ = 0 ∨
      (⌊(z.im - W.height 0 + 1) / 2⌋₊ : ℝ) ≤ (z.im - W.height 0 + 1) / 2 := by
    rcases le_total 0 ((z.im - W.height 0 + 1) / 2) with h | h
    · exact .inr (Nat.floor_le h)
    · exact .inl (Nat.floor_of_nonpos h)
  generalize ⌊(z.im - W.height 0 + 1) / 2⌋₊ = L at h₁ h₂
  have e : W.height L = W.height 0 + 2 * L := by
    simp only [height, Nat.cast_zero]
    ring
  have h₃ : L = 0 ∨ -1 ≤ z.im - W.height L := h₂.imp_right fun h => by rw [e]; linarith
  have h₄ : z.im - W.height L ≤ 1 := by rw [e]; linarith
  obtain ⟨i, hi, hi'⟩ := exists_inGap (k := W.width L) (W.low_mono L) (W.up_mono (L - 1)) z.re
    (h₃.imp_left fun h => by rw [h, W.width_zero]) h₄
  refine ⟨L, ?_, i, hi, h₃, h₄, hi'⟩
  rcases h₃ with rfl | h₃
  · exact Nat.zero_le _
  · have : W.height L < W.height (W.length + 1) := by
      rw [height_succ, height_length]
      linarith
    rw [height_lt_height] at this
    omega

/-- The middles of the gaps lie in the regions. -/
theorem gap_mem_region (L i : ℕ) : W.gap L i ∈ W.region L i := by
  simp only [region, gap, mem_ofPred_eq, sub_self, zero_le_one, true_and, InGap,
    strand_of_nonneg le_rfl, sub_zero, one_mul, zero_mul, add_zero]
  refine ⟨.inr (by norm_num), fun j hj => ?_, fun j _ hj => ?_⟩
  · have : (j + 1 : ℝ) ≤ i := by exact_mod_cast hj
    linarith
  · have : (i : ℝ) ≤ j := by exact_mod_cast hj
    linarith

/-- The middles of the gaps lie in the half plane. -/
theorem im_gap_nonpos {L : ℕ} (hL : L ≤ W.length) (i : ℕ) : (W.gap L i).im ≤ 0 := by
  rw [← height_length (W := W)]
  exact height_le_height.2 hL

variable (W) in
/-- The half plane without the drawing. -/
def outside : Set ℂ := {z | z.im ≤ 0} \ W.drawing

/-- From a point of a region one gets to the middle of the gap without meeting the drawing. -/
theorem lineMap_gap_mem {L i : ℕ} {z : ℂ} (hL : L ≤ W.length) (hz : z.im ≤ 0)
    (h : z ∈ W.region L i) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    AffineMap.lineMap z (W.gap L i) s ∈ W.outside := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  have hs₁ : 0 ≤ 1 - s := by linarith [hs.2]
  refine ⟨((convex_Iic (0 : ℝ)).linear_preimage Complex.imLm).lineMap_mem hz (im_gap_nonpos hL i)
    ⟨hs.1.le, hs.2⟩, fun hw => ?_⟩
  have him : (AffineMap.lineMap z (W.gap L i) s).im - W.height L =
      (1 - s) * (z.im - W.height L) := by
    simp [AffineMap.lineMap_apply_module, gap]
    ring
  obtain ⟨j, hj, e⟩ := exists_strand (L := L) hw
    (h₀.imp_right fun h => by
      rw [him]
      have := mul_le_mul_of_nonneg_left h hs₁
      linarith [hs.1])
    (by
      rw [him]
      have := mul_le_mul_of_nonneg_left h₁ hs₁
      linarith [hs.1])
  rw [him] at e
  refine h₂.lineMap_ne hs hj ?_
  rw [← Numbers.strand, ← e]
  simp [AffineMap.lineMap_apply_module, gap]

/-- The gaps beside a piece go on. -/
theorem region_succ {j i i' : ℕ} {z : ℂ} (hj : j < W.length) (hi : i ≤ W.width j)
    (hi' : i' ≤ W.width (j + 1)) (hz : z ∉ W.drawing) (h : z ∈ W.region j i)
    (h' : z ∈ W.region (j + 1) i') : i ≤ W.left j ∧ i' = i ∨
      ∃ q, W.left j ≤ q ∧ i = q + W.lower j ∧ i' = q + W.upper j := by
  have him : z.im = W.height j + 1 := by
    have h₁ := h.2.1
    have h₂ := h'.1.resolve_left (by omega)
    rw [height_succ] at h₂
    linarith
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  obtain ⟨g, hg, hq⟩ := exists_count (place_strictMono (W := W) j).monotone z.re
    (W.left j + 1 + W.right j)
  have h₁ := h.2.2
  have h₂ := h'.2.2
  rw [show z.im - W.height j = 1 by linarith] at h₁
  rw [show z.im - W.height (j + 1) = -1 by rw [height_succ]; linarith] at h₂
  simp only [InGap, strand_of_nonneg zero_le_one, strand_of_nonpos (neg_nonpos.2 zero_le_one),
    sub_self, zero_mul, zero_add, one_mul, add_neg_cancel, neg_mul, sub_neg_eq_add,
    Nat.add_sub_cancel] at h₁ h₂
  have key : ∀ {m i : ℕ}, i ≤ W.left j + m + W.right j →
      (∀ s < i, W.place j (merge (W.left j) m s) ≤ z.re) →
      (∀ s < W.left j + m + W.right j, i ≤ s → z.re ≤ W.place j (merge (W.left j) m s)) →
      g ≤ W.left j ∧ i = g ∨ W.left j < g ∧ i + 1 = g + m := by
    intro m i hi h₁ h₂
    have hlt : ∀ s < W.left j + m + W.right j,
        merge (W.left j) m s < W.left j + 1 + W.right j := fun s hs => by
      unfold merge
      omega
    refine eq_of_merge hg hi (fun s hs => (hq _ (hlt s (by omega))).1 (h₁ s hs)) fun s hs hs' => ?_
    by_contra hlt'
    have e := (h₂ s hs hs').antisymm ((hq _ (hlt s hs)).2 (not_le.1 hlt'))
    have := place_mem_drawing hj (hlt s hs)
    rw [← e, ← him] at this
    exact hz this
  have h₃ := key (hw ▸ hi) h₁.1 (hw ▸ h₁.2)
  have h₄ := key (hw' ▸ hi') h₂.1 (hw' ▸ h₂.2)
  rcases h₃ with ⟨ha, rfl⟩ | ⟨ha, e₃⟩
  · exact .inl ⟨ha, by omega⟩
  · exact .inr ⟨g - 1, by omega, by omega, by omega⟩

/-! ### Colours of the regions -/

variable (W) in
/-- Colours of the gaps at all levels which go on beside the pieces. -/
def IsColouring (g : ℕ → ℕ → C) : Prop :=
  ∀ j < W.length, Continues (W.left j) (W.lower j) (W.upper j) (g j) (g (j + 1))

/-- The colours on the right of all strands are the same everywhere. -/
theorem IsColouring.apply_width_add {g : ℕ → ℕ → C} (hg : W.IsColouring g) {L : ℕ}
    (hL : L ≤ W.length) (i : ℕ) : g L (W.width L + i) = g 0 i := by
  induction L with
  | zero => rw [W.width_zero, Nat.zero_add]
  | succ L ih =>
    rw [← ih (by omega), W.width_eq L hL, W.width_succ L hL]
    have h := (hg L hL).2 (W.left L + W.right L + i) (by omega)
    convert h using 2 <;> omega

/-- A point off the drawing has one colour. -/
theorem IsColouring.eq_of_mem {g : ℕ → ℕ → C} (hg : W.IsColouring g) {L L' i i' : ℕ} {z : ℂ}
    (hL : L ≤ W.length) (hL' : L' ≤ W.length) (hi : i ≤ W.width L) (hi' : i' ≤ W.width L')
    (hz : z ∈ W.outside) (h : z ∈ W.region L i) (h' : z ∈ W.region L' i') : g L i = g L' i' := by
  wlog hLL : L ≤ L' generalizing L L' i i'
  · exact (this hL' hL hi' hi h' h (le_of_not_ge hLL)).symm
  rcases hLL.eq_or_lt with rfl | hlt
  · have key : ∀ {r s : ℕ}, r < s → s ≤ W.width L → z ∈ W.region L r → z ∈ W.region L s → False :=
      fun hrs hs h h' => hz.2 (mem_drawing_of_strand hL (hrs.trans_le hs) h.1 h.2.1 hz.1
        ((h.2.2.2 _ (hrs.trans_le hs) le_rfl).antisymm (h'.2.2.1 _ hrs)))
    rcases lt_trichotomy i i' with hii | rfl | hii
    exacts [(key hii hi' h h').elim, rfl, (key hii hi h' h).elim]
  · obtain rfl : L' = L + 1 := by
      have h₁ := h.2.1
      have h₂ := h'.1.resolve_left (by omega)
      have : W.height L' ≤ W.height (L + 1) := by rw [height_succ]; linarith
      rw [height_le_height] at this
      omega
    obtain ⟨h₁, rfl⟩ | ⟨q, hq, rfl, rfl⟩ := region_succ (by omega) hi hi' hz.2 h h'
    · exact ((hg L (by omega)).1 _ h₁).symm
    · exact ((hg L (by omega)).2 _ hq).symm

variable (W) in
/-- The closed set of all regions with a property. -/
def regions (P : ℕ → ℕ → Prop) : Set ℂ :=
  ⋃ L ∈ Iic W.length, ⋃ i ∈ {i | i ≤ W.width L ∧ P L i}, W.region L i

/-- Unions of regions are closed. -/
theorem isClosed_regions (P : ℕ → ℕ → Prop) : IsClosed (W.regions P) :=
  (finite_Iic _).isClosed_biUnion fun L _ =>
    ((finite_Iic (W.width L)).subset fun _ h => h.1).isClosed_biUnion fun i _ =>
      isClosed_region L i

/-- The points of a union of regions. -/
theorem mem_regions_iff {P : ℕ → ℕ → Prop} {z : ℂ} : z ∈ W.regions P ↔
    ∃ L ≤ W.length, ∃ i ≤ W.width L, P L i ∧ z ∈ W.region L i := by
  simp only [regions, mem_iUnion, mem_Iic, mem_ofPred_eq, exists_prop, and_assoc]

/-- A connected set off the drawing has one colour. -/
theorem IsColouring.subset_regions {g : ℕ → ℕ → C} (hg : W.IsColouring g) {F : Set ℂ}
    (hF : IsPreconnected F) (hsub : F ⊆ W.outside) {c : C} {z : ℂ} (hz : z ∈ F)
    (hzc : z ∈ W.regions fun L i => g L i = c) :
    F ⊆ W.regions (fun L i => g L i = c) ∧ Disjoint F (W.regions fun L i => g L i ≠ c) := by
  have hcov : F ⊆ W.regions (fun L i => g L i = c) ∪ W.regions fun L i => g L i ≠ c :=
    fun w hw => by
      obtain ⟨L, hL, i, hi, h⟩ := exists_region (hsub hw).1
      rcases eq_or_ne (g L i) c with e | e
      exacts [.inl (mem_regions_iff.2 ⟨L, hL, i, hi, e, h⟩),
        .inr (mem_regions_iff.2 ⟨L, hL, i, hi, e, h⟩)]
  have hdis : Disjoint F (W.regions fun L i => g L i ≠ c) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hne
    obtain ⟨w, hw, h₁, h₂⟩ := isPreconnected_closed_iff.1 hF _ _ (isClosed_regions _)
      (isClosed_regions _) hcov ⟨z, hz, hzc⟩ hne
    obtain ⟨L, hL, i, hi, e, h⟩ := mem_regions_iff.1 h₁
    obtain ⟨L', hL', i', hi', e', h'⟩ := mem_regions_iff.1 h₂
    exact e' ((hg.eq_of_mem hL hL' hi hi' (hsub hw) h h').symm.trans e)
  exact ⟨fun w hw => (hcov hw).resolve_right (disjoint_left.1 hdis hw), hdis⟩

/-! ### Faces -/

variable (W) in
/-- The face of a point: its component in the half plane without the drawing. -/
abbrev face (p : ℂ) : Set ℂ := connectedComponentIn W.outside p

variable {p : ℂ}

/-- A face is the face of each of its points. -/
theorem face_eq {z : ℂ} (h : z ∈ W.face p) : W.face p = W.face z :=
  connectedComponentIn_eq h

/-- The middles of the gaps are not in the drawing. -/
theorem gap_mem {L : ℕ} (hL : L ≤ W.length) (i : ℕ) : W.gap L i ∈ W.outside := by
  simpa using lineMap_gap_mem hL (im_gap_nonpos hL i) (gap_mem_region L i)
    (right_mem_Ioc.2 one_pos)

/-- A point of a region lies in the same face as the middle of the gap. -/
theorem gap_mem_face_iff {L i : ℕ} {z : ℂ} (hL : L ≤ W.length) (hz : z ∈ W.outside)
    (h : z ∈ W.region L i) : W.gap L i ∈ W.face p ↔ z ∈ W.face p := by
  have hc : IsPreconnected (AffineMap.lineMap z (W.gap L i) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (ContinuousAffineMap.lineMap (R := ℝ) z _).continuous.continuousOn
  have key : W.gap L i ∈ W.face z := by
    refine hc.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩ ?_
      ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using hz
    · exact lineMap_gap_mem hL hz.1 h ⟨h0, hs.2⟩
  refine ⟨fun h => ?_, fun h => face_eq h ▸ key⟩
  rw [face_eq h, ← face_eq key]
  exact mem_connectedComponentIn hz

/-- The closure of a face holds the regions of its gaps. -/
theorem mem_closure_face {L i : ℕ} {z : ℂ} (hL : L ≤ W.length) (hz : W.gap L i ∈ W.face p)
    (h : z ∈ W.region L i) (hd : z.im ≤ 0) : z ∈ closure (W.face p) := by
  have hc : IsPreconnected (AffineMap.lineMap z (W.gap L i) '' Ioc (0 : ℝ) 1) :=
    isPreconnected_Ioc.image _ (ContinuousAffineMap.lineMap (R := ℝ) z _).continuous.continuousOn
  rw [face_eq hz]
  refine closure_mono (hc.subset_connectedComponentIn ⟨1, right_mem_Ioc.2 one_pos, by simp⟩ ?_) ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact lineMap_gap_mem hL hd h hs
  · refine image_closure_subset_closure_image
      (ContinuousAffineMap.lineMap (R := ℝ) z _).continuous ?_
    rw [closure_Ioc zero_ne_one]
    exact ⟨0, left_mem_Icc.2 zero_le_one, AffineMap.lineMap_apply_zero z _⟩

/-- At the height of a piece, the middle of a gap lies in a region below and in one above. -/
theorem mem_region_of_place {j g i i' : ℕ} (hj : j < W.length)
    (h : g ≤ W.left j ∧ i = g ∧ i' = g ∨
      ∃ q, W.left j ≤ q ∧ g = q + 1 ∧ i = q + W.lower j ∧ i' = q + W.upper j) :
    (⟨W.place j g - 1 / 4, W.height j + 1⟩ : ℂ) ∈ W.outside ∧
      (⟨W.place j g - 1 / 4, W.height j + 1⟩ : ℂ) ∈ W.region j i ∧
        (⟨W.place j g - 1 / 4, W.height j + 1⟩ : ℂ) ∈ W.region (j + 1) i' := by
  have hlt : ∀ {s}, s < g → W.place j s < W.place j g - 1 / 4 := fun {s} hs => by
    have h₁ := place_add_lt W j s
    have h₂ := (place_strictMono (W := W) j).monotone (Nat.succ_le_of_lt hs)
    rw [Nat.succ_eq_add_one] at h₂
    linarith
  have hge : ∀ {s}, g ≤ s → W.place j g - 1 / 4 < W.place j s := fun hs => by
    have := (place_strictMono (W := W) j).monotone hs
    linarith
  refine ⟨⟨?_, fun hd => ?_⟩, ?_, ?_⟩
  · have h₁ : W.height (j + 1) ≤ W.height W.length := height_le_height.2 hj
    rw [height_succ, height_length] at h₁
    exact (by linarith : W.height j + 1 ≤ 0)
  · obtain ⟨q, hq⟩ := exists_place hd rfl
    rcases lt_or_ge q g with h | h
    · exact (hlt h).ne' hq
    · exact (hge h).ne hq
  all_goals
    simp only [region, InGap, mem_ofPred_eq, height_succ,
      show W.height j + 1 - W.height j = 1 by ring,
      show W.height j + 1 - (W.height j + 2) = -1 by ring, le_rfl,
      strand_of_nonneg zero_le_one, strand_of_nonpos (neg_nonpos.2 zero_le_one),
      sub_self, zero_mul, zero_add, one_mul, add_neg_cancel, neg_mul, sub_neg_eq_add,
      Nat.add_sub_cancel, low, up]
    refine ⟨.inr (by norm_num), by norm_num, fun s hs => (hlt ?_).le,
      fun s hs hs' => (hge ?_).le⟩ <;>
    · unfold merge
      rcases h with h | ⟨q, h⟩ <;> omega

open Classical in
variable (W) in
/-- The colours of the gaps given by a set. -/
noncomputable def colour (F : Set ℂ) (L i : ℕ) : Bool :=
  decide (W.gap L (min i (W.width L)) ∈ F)

/-- A gap has the colour of its middle. -/
theorem colour_eq_true_iff {F : Set ℂ} {L i : ℕ} :
    W.colour F L i = true ↔ W.gap L (min i (W.width L)) ∈ F := by
  simp [colour]

/-- A face gives colours of the gaps which go on. -/
theorem isColouring_face : W.IsColouring (W.colour (W.face p)) := by
  intro j hj
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := mem_region_of_place hj (.inl ⟨hi, rfl, rfl⟩)
    rw [Bool.eq_iff_iff, colour_eq_true_iff, colour_eq_true_iff,
      min_eq_left (by omega : i ≤ W.width j), min_eq_left (by omega : i ≤ W.width (j + 1)),
      gap_mem_face_iff hj.le h₁ h₂, gap_mem_face_iff (L := j + 1) hj h₁ h₃]
  · obtain ⟨h₁, h₂, h₃⟩ := mem_region_of_place hj
      (.inr ⟨min i (W.left j + W.right j), by omega, rfl, rfl, rfl⟩)
    rw [Bool.eq_iff_iff, colour_eq_true_iff, colour_eq_true_iff,
      (by omega : min (i + W.upper j) (W.width (j + 1)) = min i (W.left j + W.right j) + W.upper j),
      (by omega : min (i + W.lower j) (W.width j) = min i (W.left j + W.right j) + W.lower j),
      gap_mem_face_iff hj.le h₁ h₂, gap_mem_face_iff (L := j + 1) hj h₁ h₃]

/-- The point of a piece lies in the regions below it. -/
theorem point_mem_region_iff {j i : ℕ} (hj : j < W.length) (hi : i ≤ W.width j) :
    W.point j ∈ W.region j i ↔ W.left j ≤ i ∧ i ≤ W.left j + W.lower j := by
  have hw := W.width_eq j hj
  simp only [region, InGap, mem_ofPred_eq, point, show W.height j + 1 - W.height j = 1 by ring,
    le_rfl, true_and, strand_of_nonneg zero_le_one, sub_self, zero_mul, zero_add, one_mul, low,
    (place_strictMono _).le_iff_le]
  refine ⟨fun ⟨_, h₁, h₂⟩ => ?_, fun h => ⟨.inr (by norm_num), fun s hs => ?_, fun s hs hs' => ?_⟩⟩
  · have h₁ := h₁ (i - 1)
    have h₂ := h₂ i
    unfold merge at h₁ h₂
    omega
  all_goals
    unfold merge
    omega

/-- The point of a piece lies in the regions above it. -/
theorem point_mem_region_succ_iff {j i : ℕ} (hj : j < W.length) (hi : i ≤ W.width (j + 1)) :
    W.point j ∈ W.region (j + 1) i ↔ W.left j ≤ i ∧ i ≤ W.left j + W.upper j := by
  have hw := W.width_succ j hj
  simp only [region, InGap, mem_ofPred_eq, point, height_succ,
    show W.height j + 1 - (W.height j + 2) = -1 by ring, le_rfl,
    strand_of_nonpos (neg_nonpos.2 zero_le_one), zero_mul, zero_add, one_mul, add_neg_cancel,
    neg_mul, sub_neg_eq_add, Nat.add_sub_cancel, up, (place_strictMono _).le_iff_le]
  refine ⟨fun ⟨_, _, h₁, h₂⟩ => ?_,
    fun h => ⟨.inr trivial, by norm_num, fun s hs => ?_, fun s hs hs' => ?_⟩⟩
  · have h₁ := h₁ (i - 1)
    have h₂ := h₂ i
    unfold merge at h₁ h₂
    omega
  all_goals
    unfold merge
    omega

/-- The colours of the gaps given by a face which does not touch the real line: the outer gaps are
not in the face, some gap is, and the points of the pieces below its gaps are in its closure. -/
theorem colour_face (hp : p ∈ W.outside) (hF : Disjoint (W.face p) {z | z.im = 0}) :
    (∀ i, W.colour (W.face p) 0 i = false) ∧ (∀ i, W.colour (W.face p) W.length i = false) ∧
      (∃ L ≤ W.length, ∃ i, W.colour (W.face p) L i = true) ∧
      ∀ j < W.length, ∀ i, W.left j ≤ i → i ≤ W.left j + W.upper j →
        W.colour (W.face p) (j + 1) i = true → W.point j ∈ closure (W.face p) := by
  have htop : ∀ i, W.colour (W.face p) W.length i = false := fun i =>
    Bool.eq_false_iff.2 fun h => disjoint_left.1 hF (colour_eq_true_iff.1 h) height_length
  refine ⟨fun i => ?_, htop, ?_, fun j hj i hi hi' h => ?_⟩
  · rw [← isColouring_face.apply_width_add le_rfl i]
    exact htop _
  · obtain ⟨L, hL, i, hi, h⟩ := exists_region hp.1
    refine ⟨L, hL, i, ?_⟩
    rw [colour_eq_true_iff, min_eq_left hi, gap_mem_face_iff hL hp h]
    exact mem_connectedComponentIn hp
  · have hw := W.width_succ j hj
    rw [colour_eq_true_iff, min_eq_left (by omega)] at h
    refine mem_closure_face (L := j + 1) hj h
      ((point_mem_region_succ_iff hj (by omega)).2 ⟨hi, hi'⟩) ?_
    have h₁ : W.height (j + 1) ≤ W.height W.length := height_le_height.2 hj
    rw [height_succ, height_length] at h₁
    exact (by linarith : W.height j + 1 ≤ 0)

/-- The face of a coloured gap when the outer gaps are not coloured: it does not touch the real
line, and each piece whose point is in its closure has a coloured gap beside it. -/
theorem IsColouring.face {g : ℕ → ℕ → Bool} (hg : W.IsColouring g) (h₀ : ∀ i, g 0 i = false)
    (h₁ : ∀ i, g W.length i = false) {L i : ℕ} (hL : L ≤ W.length) (h : g L i = true) :
    W.gap L i ∈ W.outside ∧ Disjoint (W.face (W.gap L i)) {z | z.im = 0} ∧
      ∀ j < W.length, W.point j ∈ closure (W.face (W.gap L i)) →
        (∃ s, W.left j ≤ s ∧ s ≤ W.left j + W.lower j ∧ g j s = true) ∨
          ∃ s, W.left j ≤ s ∧ s ≤ W.left j + W.upper j ∧ g (j + 1) s = true := by
  have hi : i ≤ W.width L := by
    by_contra hi
    have := hg.apply_width_add hL (i - W.width L)
    rw [Nat.add_sub_cancel' (by omega), h, h₀] at this
    exact absurd this (by simp)
  have hgap := gap_mem hL i
  obtain ⟨hF, hF'⟩ := hg.subset_regions isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) (mem_connectedComponentIn hgap)
    (mem_regions_iff.2 ⟨L, hL, i, hi, h, gap_mem_region L i⟩)
  refine ⟨hgap, hF'.mono_right fun z hz => ?_, fun j hj hj' => ?_⟩
  · have e : z.im - W.height W.length = 0 := by rw [height_length, sub_zero]; exact hz
    obtain ⟨i, hi, h⟩ := exists_inGap (k := W.width W.length) (W.low_mono W.length)
      (W.up_mono (W.length - 1)) z.re (y := z.im - W.height W.length)
      (.inr (by rw [e]; norm_num)) (by rw [e]; norm_num)
    exact mem_regions_iff.2 ⟨_, le_rfl, i, hi, by simp [h₁ i], .inr (by rw [e]; norm_num),
      by rw [e]; norm_num, h⟩
  · obtain ⟨L', hL', s, hs, hs', hr⟩ :=
      mem_regions_iff.1 (closure_minimal hF (isClosed_regions _) hj')
    have h₂ : L' = 0 ∨ W.height L' ≤ W.height (j + 1) :=
      hr.1.imp_right fun h => by rw [height_succ]; dsimp only [point] at h; linarith
    have h₃ : W.height j ≤ W.height L' := by
      have := hr.2.1
      dsimp only [point] at this
      linarith
    rw [height_le_height] at h₂ h₃
    obtain rfl | rfl : L' = j ∨ L' = j + 1 := by omega
    · obtain ⟨h₄, h₅⟩ := (point_mem_region_iff hj hs).1 hr
      exact .inl ⟨s, h₄, h₅, hs'⟩
    · obtain ⟨h₄, h₅⟩ := (point_mem_region_succ_iff hj hs).1 hr
      exact .inr ⟨s, h₄, h₅, hs'⟩

end Numbers

end Skein.WebDrawing
