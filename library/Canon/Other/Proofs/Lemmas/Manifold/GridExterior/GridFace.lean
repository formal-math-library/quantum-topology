import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Chains of grid points within a unit box

A grid face is a finite set of integer points which are pairwise comparable and differ by at most
one in each coordinate; the faces of the Kuhn subdivision of space are of this kind. The vertices
of positive weight of a point `p` in such a face are among the points `⌈p - θ⌉`, `θ ∈ [0, 1)`,
which lie on one grid face. So grid faces placed by strictly monotone coordinates do not overlap.

## Main results

* `Canon.IsGridFace.eq_ceil`: a vertex of positive weight is a rounding of the point.
* `Canon.IsGridFace.weight_eq`: grid faces on a rectilinear grid do not overlap.
-/

open Finset

namespace Canon

open PLDisc (IsWeight)

variable {ι V : Type*}

/-- A set of vertices is a grid face for the integer coordinates `coord` when its points are
pairwise comparable and lie in a unit box. -/
def IsGridFace (coord : V → ι → ℤ) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, (coord u ≤ coord v ∨ coord v ≤ coord u) ∧ coord u ≤ coord v + 1

/-- A function on the integers, continued to the line by straight segments. -/
noncomputable def gridInterp (X : ℤ → ℝ) (x : ℝ) : ℝ :=
  X ⌊x⌋ + Int.fract x * (X (⌊x⌋ + 1) - X ⌊x⌋)

/-- The continuation is linear on each unit segment, both ends included. -/
theorem gridInterp_add (X : ℤ → ℝ) (m : ℤ) {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    gridInterp X (m + b) = X m + b * (X (m + 1) - X m) := by
  rcases h1.lt_or_eq with h | rfl
  · simp [gridInterp, Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.2 ⟨h0, h⟩,
      Int.fract_eq_self.2 ⟨h0, h⟩]
  · simp [gridInterp]

/-- A strictly monotone function continues to a strictly monotone one. -/
theorem gridInterp_strictMono {X : ℤ → ℝ} (hX : StrictMono X) : StrictMono (gridInterp X) := by
  intro x y hxy
  have hd : ∀ m, 0 < X (m + 1) - X m := fun m => sub_pos.2 (hX (lt_add_one m))
  rcases (Int.floor_le_floor hxy.le).lt_or_eq with h | h
  · calc gridInterp X x < X ⌊x⌋ + 1 * (X (⌊x⌋ + 1) - X ⌊x⌋) :=
          (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_right (Int.fract_lt_one x) (hd _))
      _ = X (⌊x⌋ + 1) := by ring
      _ ≤ X ⌊y⌋ := hX.monotone h
      _ ≤ gridInterp X y := le_add_of_nonneg_right (mul_nonneg (Int.fract_nonneg y) (hd _).le)
  · rw [gridInterp, gridInterp, ← h, Int.fract, Int.fract, ← h]
    exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_right (by linarith) (hd _))

variable {coord : V → ι → ℤ} {s t : Finset V} {a b : V → ℝ}

/-- A subset of a grid face is a grid face. -/
theorem IsGridFace.subset (h : IsGridFace coord t) (hst : s ⊆ t) : IsGridFace coord s :=
  fun u hu v hv => h u (hst hu) v (hst hv)

/-- In a grid face every coordinate takes two neighbouring values only. -/
theorem IsGridFace.exists_floor (h : IsGridFace coord s) (hne : s.Nonempty) (i : ι) :
    ∃ m, ∀ v ∈ s, coord v i = m ∨ coord v i = m + 1 := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image s (coord · i) hne
  refine ⟨coord v i, fun w hw => ?_⟩
  have h1 := (h w hw v hv).2 i
  have h2 := hmin w hw
  simp only [Pi.add_apply, Pi.one_apply] at h1
  omega

/-- Interpolating a mean over a grid face gives the mean of the interpolated places. -/
theorem IsGridFace.gridInterp_sum (h : IsGridFace coord s) (ha : IsWeight s a) (X : ℤ → ℝ)
    (i : ι) :
    gridInterp X (∑ v ∈ s, a v * coord v i) = ∑ v ∈ s, a v * X (coord v i) := by
  classical
  obtain ⟨m, hm⟩ := h.exists_floor
    (nonempty_of_sum_ne_zero (ne_of_eq_of_ne ha.sum_eq one_ne_zero)) i
  set b := ∑ v ∈ s with coord v i = m + 1, a v with hb
  have hb1 : b ≤ 1 := ha.sum_eq ▸
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => ha.nonneg v
  have hsplit : ∀ g : ℤ → ℝ, ∑ v ∈ s, a v * g (coord v i) = g m + b * (g (m + 1) - g m) := by
    intro g
    have he : ∀ v ∈ s, a v * g (coord v i) =
        a v * g m + (if coord v i = m + 1 then a v else 0) * (g (m + 1) - g m) := fun v hv => by
      rcases hm v hv with h' | h' <;> simp [h']; ring
    rw [sum_congr rfl he, sum_add_distrib, ← sum_mul, ← sum_mul, ha.sum_eq, one_mul, hb,
      sum_filter]
  rw [show ∑ v ∈ s, a v * (coord v i : ℝ) = (m : ℝ) + b * (((m + 1 : ℤ) : ℝ) - m) from
    hsplit fun x => (x : ℝ), hsplit, Int.cast_add, Int.cast_one, add_sub_cancel_left, mul_one,
    gridInterp_add X m (sum_nonneg fun v _ => ha.nonneg v) hb1]

/-- A vertex `v` of positive weight of a grid face is the rounding `⌈p - θ⌉` of the mean `p`, for
`θ` the weight of the vertices above `v`. -/
theorem IsGridFace.eq_ceil (h : IsGridFace coord s) (ha : IsWeight s a) {v : V} (hv : v ∈ s)
    (hpos : 0 < a v) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i, coord v i = ⌈(∑ u ∈ s, a u * coord u i) - θ⌉ := by
  classical
  set θ := ∑ u ∈ s with coord v < coord u, a u with hθ
  have hθ0 : 0 ≤ θ := sum_nonneg fun u _ => ha.nonneg u
  -- disjoint sets of vertices other than `v` weigh at most `1 - a v` together
  have hle : ∀ A ⊆ s, v ∉ A → ∑ u ∈ A, a u ≤ 1 - a v := by
    intro A hA hvA
    rw [← ha.sum_eq, ← add_sum_erase s a hv, add_sub_cancel_left]
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => mem_erase.2 ⟨fun e => hvA (e ▸ hu), hA hu⟩) fun u _ _ => ha.nonneg u
  have hθ1 : θ ≤ 1 - a v := hle _ (filter_subset _ _) (by simp)
  refine ⟨θ, hθ0, by linarith, fun i => ?_⟩
  obtain ⟨m, hm⟩ := h.exists_floor ⟨v, hv⟩ i
  set b := ∑ u ∈ s with coord u i = m + 1, a u with hb
  have hb0 : 0 ≤ b := sum_nonneg fun u _ => ha.nonneg u
  have hp : (∑ u ∈ s, a u * coord u i : ℝ) = m + b := by
    have he : ∀ u ∈ s, a u * coord u i = a u * m + if coord u i = m + 1 then a u else 0 :=
      fun u hu => by rcases hm u hu with h' | h' <;> simp [h']; ring
    rw [sum_congr rfl he, sum_add_distrib, ← sum_mul, ha.sum_eq, one_mul, ← sum_filter]
  rw [hp, eq_comm, Int.ceil_eq_iff]
  rcases hm v hv with hvi | hvi <;> rw [hvi]
  · have hbθ : b ≤ θ := by
      refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => ha.nonneg u
      obtain ⟨hu, hui⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨hu, lt_of_le_of_ne ((h v hv u hu).1.resolve_right fun hle' => by
        have h' : coord u i ≤ coord v i := hle' i
        omega) fun e => by
          have h' : coord v i = coord u i := congrFun e i
          omega⟩
    constructor <;> linarith
  · have hθb : θ + a v ≤ b := by
      rw [hθ, add_comm, ← sum_insert (by simp)]
      refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => ha.nonneg u
      rcases mem_insert.1 hu with rfl | hu
      · exact mem_filter.2 ⟨hv, hvi⟩
      obtain ⟨hu, hlt⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨hu, ?_⟩
      have hvu : coord v i ≤ coord u i := hlt.le i
      rcases hm u hu with h' | h' <;> omega
    have hb1 : b ≤ 1 := ha.sum_eq ▸
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => ha.nonneg u
    push_cast
    constructor <;> linarith

/-- Two roundings of one point are comparable and differ by at most one. -/
theorem isGridFace_of_eq_ceil {p : ι → ℝ}
    (h : ∀ v ∈ s, ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i, coord v i = ⌈p i - θ⌉) : IsGridFace coord s := by
  intro u hu v hv
  obtain ⟨θ, h0, h1, hθ⟩ := h u hu
  obtain ⟨φ, g0, g1, hφ⟩ := h v hv
  refine ⟨(le_total φ θ).imp (fun hle i => ?_) (fun hle i => ?_), fun i => ?_⟩
  · rw [hθ, hφ]; exact Int.ceil_le_ceil (by linarith)
  · rw [hθ, hφ]; exact Int.ceil_le_ceil (by linarith)
  · rw [Pi.add_apply, Pi.one_apply, hθ, hφ, ← Int.ceil_add_one]
    exact Int.ceil_le_ceil (by linarith)

/-- Weights of total zero on a grid face with mean zero vanish. -/
theorem IsGridFace.eq_zero_of_sum (hinj : Function.Injective coord) :
    ∀ {s : Finset V}, IsGridFace coord s → ∀ d : V → ℝ, ∑ v ∈ s, d v = 0 →
      (∀ i, ∑ v ∈ s, d v * coord v i = 0) → ∀ v ∈ s, d v = 0 := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro h d hd0 hd v hv
    obtain ⟨w, hw, hmax⟩ := exists_maximalFor coord s ⟨v, hv⟩
    have hwd : d w = 0 := by
      rcases (s.erase w).eq_empty_or_nonempty with he | hne
      · rwa [← add_sum_erase s d hw, he, sum_empty, add_zero] at hd0
      obtain ⟨w', hw', hmax'⟩ := exists_maximalFor coord (s.erase w) hne
      have hww : coord w' ≤ coord w := (h w' (mem_of_mem_erase hw') w hw).1.elim id
        fun hle => hmax (mem_of_mem_erase hw') hle
      obtain ⟨i, hi⟩ : ∃ i, coord w' i < coord w i := by
        by_contra hc
        simp only [not_exists, not_lt] at hc
        exact (mem_erase.1 hw').1 (hinj (le_antisymm hww hc))
      have he : ∀ u ∈ s.erase w, coord u i = coord w i - 1 := fun u hu => by
        have h1 : coord u ≤ coord w' := (h u (mem_of_mem_erase hu) w' (mem_of_mem_erase hw')).1.elim
          id fun hle => hmax' hu hle
        have h2 := (h w hw u (mem_of_mem_erase hu)).2 i
        have h1i : coord u i ≤ coord w' i := h1 i
        simp only [Pi.add_apply, Pi.one_apply] at h2
        omega
      have hi0 := hd i
      rw [← add_sum_erase s _ hw, sum_congr rfl fun u hu => by rw [he u hu], ← sum_mul] at hi0
      rw [← add_sum_erase s d hw] at hd0
      rw [eq_neg_of_add_eq_zero_right hd0] at hi0
      push_cast at hi0
      linarith
    by_cases hvw : v = w
    · rwa [hvw]
    refine ih (s.erase w) (erase_ssubset hw) (h.subset (erase_subset _ _)) d ?_ (fun i => ?_) v
      (mem_erase.2 ⟨hvw, hv⟩)
    · rwa [← add_sum_erase s d hw, hwd, zero_add] at hd0
    · have := hd i
      rwa [← add_sum_erase s _ hw, hwd, zero_mul, zero_add] at this

/-- On a rectilinear grid with strictly increasing planes, a point of grid faces has one weight. -/
theorem IsGridFace.weight_eq (hinj : Function.Injective coord) {X : ι → ℤ → ℝ}
    (hX : ∀ i, StrictMono (X i)) (hs : IsGridFace coord s) (ht : IsGridFace coord t)
    (ha : IsWeight s a) (hb : IsWeight t b)
    (he : ∀ i, ∑ v ∈ s, a v * X i (coord v i) = ∑ v ∈ t, b v * X i (coord v i)) : a = b := by
  classical
  have hp : ∀ i, (∑ v ∈ s, a v * coord v i : ℝ) = ∑ v ∈ t, b v * coord v i := by
    refine fun i => (gridInterp_strictMono (hX i)).injective ?_
    rw [hs.gridInterp_sum ha, ht.gridInterp_sum hb]
    exact he i
  set u := {v ∈ s | 0 < a v} ∪ {v ∈ t | 0 < b v} with hu
  have hout : ∀ v ∉ u, a v = 0 ∧ b v = 0 := fun v hv => by
    simp only [hu, mem_union, mem_filter, not_or, not_and, not_lt] at hv
    exact ⟨if h : v ∈ s then le_antisymm (hv.1 h) (ha.nonneg v) else ha.eq_zero v h,
      if h : v ∈ t then le_antisymm (hv.2 h) (hb.nonneg v) else hb.eq_zero v h⟩
  have hface : IsGridFace coord u := isGridFace_of_eq_ceil
    (p := fun i => (∑ v ∈ s, a v * coord v i : ℝ)) fun v hv => by
      rcases mem_union.1 hv with hv' | hv' <;> obtain ⟨hv', hpos⟩ := mem_filter.1 hv'
      · exact hs.eq_ceil ha hv' hpos
      · simp only [hp]
        exact ht.eq_ceil hb hv' hpos
  have sum_u : ∀ (r : Finset V) (c g : V → ℝ), IsWeight r c → (∀ v ∉ u, c v = 0) →
      ∑ v ∈ u, c v * g v = ∑ v ∈ r, c v * g v := fun r c g hc h0 => by
    refine Eq.trans (sum_subset (subset_union_left (s₂ := r)) fun v _ hv => ?_) ?_
    · rw [h0 v hv, zero_mul]
    · exact (sum_subset subset_union_right fun v _ hv => by rw [hc.eq_zero v hv, zero_mul]).symm
  have hzero := hface.eq_zero_of_sum hinj (fun v => a v - b v) (by
    have h1 := sum_u s a 1 ha fun v hv => (hout v hv).1
    have h2 := sum_u t b 1 hb fun v hv => (hout v hv).2
    simp only [Pi.one_apply, mul_one, ha.sum_eq] at h1
    simp only [Pi.one_apply, mul_one, hb.sum_eq] at h2
    rw [sum_sub_distrib, h1, h2, sub_self]) fun i => by
    simp only [sub_mul, sum_sub_distrib]
    rw [sum_u s a _ ha fun v hv => (hout v hv).1, sum_u t b _ hb fun v hv => (hout v hv).2, hp,
      sub_self]
  funext v
  by_cases hv : v ∈ u
  · exact sub_eq_zero.1 (hzero v hv)
  · rw [(hout v hv).1, (hout v hv).2]

end Canon
