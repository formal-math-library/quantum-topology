/-
The plane model of the neighbourhood of an edge which is collapsed.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Squares and the collapse of a segment

The neighbourhood of a vertex with `k` darts in a thickened fat graph is laid out in the square
`[-1, 1]²` as a cone on its boundary, four units of angle to each sector, in such a way that the
first and last units run along the right side.  Two such squares make a rectangle, in which the
segment between the centres is collapsed to a point by a map fixed on the boundary.

* `Surface.FatGraph.squareLoop`, `Surface.FatGraph.angleParam`: the boundary of the square.
* `Surface.FatGraph.corner`: the cone on a unit of angle.
* `Surface.FatGraph.collapseSegment`: the collapse of the segment.
-/

noncomputable section

open Set

namespace Surface

namespace FatGraph

/-- The boundary of the square, from the middle of the right side round by the top. -/
def squareLoop (s : ℝ) : ℝ × ℝ :=
  (min 1 (max (-1) (max (1 - s) (s - 5))),
    max (min 1 (min (1 + s) (3 - s))) (max (-1) (s - 7)))

section

variable {s : ℝ}

/-- The upper half of the right side. -/
theorem squareLoop_of_le_zero (h₁ : -1 ≤ s) (h₂ : s ≤ 0) : squareLoop s = (1, 1 + s) := by
  rw [squareLoop, max_eq_left (show s - 5 ≤ 1 - s by linarith),
    max_eq_right (show (-1 : ℝ) ≤ 1 - s by linarith),
        min_eq_left (show (1 : ℝ) ≤ 1 - s by linarith),
    min_eq_left (show 1 + s ≤ 3 - s by linarith), min_eq_right (show 1 + s ≤ (1 : ℝ) by linarith),
    max_eq_left (show s - 7 ≤ (-1 : ℝ) by linarith),
        max_eq_left (show (-1 : ℝ) ≤ 1 + s by linarith)]

/-- The top. -/
theorem squareLoop_of_le_two (h₁ : 0 ≤ s) (h₂ : s ≤ 2) : squareLoop s = (1 - s, 1) := by
  rw [squareLoop, max_eq_left (show s - 5 ≤ 1 - s by linarith),
    max_eq_right (show (-1 : ℝ) ≤ 1 - s by linarith),
        min_eq_right (show 1 - s ≤ (1 : ℝ) by linarith),
    min_eq_left (le_min (show 1 ≤ 1 + s by linarith) (show (1 : ℝ) ≤ 3 - s by linarith)),
    max_eq_left (show s - 7 ≤ (-1 : ℝ) by linarith), max_eq_left (show (-1 : ℝ) ≤ 1 by norm_num)]

/-- The left side. -/
theorem squareLoop_of_le_four (h₁ : 2 ≤ s) (h₂ : s ≤ 4) : squareLoop s = (-1, 3 - s) := by
  rw [squareLoop, max_eq_left (max_le (show 1 - s ≤ (-1 : ℝ) by linarith)
      (show s - 5 ≤ (-1 : ℝ) by linarith)), min_eq_right (show (-1 : ℝ) ≤ 1 by norm_num),
    min_eq_right (show 3 - s ≤ 1 + s by linarith), min_eq_right (show 3 - s ≤ (1 : ℝ) by linarith),
    max_eq_left (show s - 7 ≤ (-1 : ℝ) by linarith),
        max_eq_left (show (-1 : ℝ) ≤ 3 - s by linarith)]

/-- The bottom. -/
theorem squareLoop_of_le_six (h₁ : 4 ≤ s) (h₂ : s ≤ 6) : squareLoop s = (s - 5, -1) := by
  rw [squareLoop, max_eq_right (show 1 - s ≤ s - 5 by linarith),
    max_eq_right (show (-1 : ℝ) ≤ s - 5 by linarith),
        min_eq_right (show s - 5 ≤ (1 : ℝ) by linarith),
    min_eq_right (show 3 - s ≤ 1 + s by linarith), min_eq_right (show 3 - s ≤ (1 : ℝ) by linarith),
    max_eq_left (show s - 7 ≤ (-1 : ℝ) by linarith),
        max_eq_right (show 3 - s ≤ (-1 : ℝ) by linarith)]

/-- The lower half of the right side. -/
theorem squareLoop_of_le_seven (h₁ : 6 ≤ s) (_h₂ : s ≤ 7) : squareLoop s = (1, s - 7) := by
  rw [squareLoop, max_eq_right (show 1 - s ≤ s - 5 by linarith),
    max_eq_right (show (-1 : ℝ) ≤ s - 5 by linarith),
        min_eq_left (show (1 : ℝ) ≤ s - 5 by linarith),
    min_eq_right (show 3 - s ≤ 1 + s by linarith), min_eq_right (show 3 - s ≤ (1 : ℝ) by linarith),
    max_eq_right (show -1 ≤ s - 7 by linarith), max_eq_right (show 3 - s ≤ s - 7 by linarith)]

/-- The pieces of the boundary of the square. -/
theorem squareLoop_cases (hs : s ∈ Icc (-1 : ℝ) 7) :
    (s ≤ 0 ∧ squareLoop s = (1, 1 + s)) ∨ (0 ≤ s ∧ s ≤ 2 ∧ squareLoop s = (1 - s, 1)) ∨
      (2 ≤ s ∧ s ≤ 4 ∧ squareLoop s = (-1, 3 - s)) ∨
      (4 ≤ s ∧ s ≤ 6 ∧ squareLoop s = (s - 5, -1)) ∨ (6 ≤ s ∧ squareLoop s = (1, s - 7)) := by
  obtain ⟨h₁, h₂⟩ := hs
  rcases le_total s 0 with h | h
  · exact .inl ⟨h, squareLoop_of_le_zero h₁ h⟩
  rcases le_total s 2 with h' | h'
  · exact .inr (.inl ⟨h, h', squareLoop_of_le_two h h'⟩)
  rcases le_total s 4 with h'' | h''
  · exact .inr (.inr (.inl ⟨h', h'', squareLoop_of_le_four h' h''⟩))
  rcases le_total s 6 with h₆ | h₆
  · exact .inr (.inr (.inr (.inl ⟨h'', h₆, squareLoop_of_le_six h'' h₆⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h₆, squareLoop_of_le_seven h₆ h₂⟩)))

end

theorem continuous_squareLoop : Continuous squareLoop := by
  unfold squareLoop
  fun_prop

/-- The loop runs on the boundary of the square. -/
theorem norm_squareLoop {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 7) : ‖squareLoop s‖ = 1 := by
  obtain ⟨h₁, h₂⟩ := hs
  rcases squareLoop_cases ⟨h₁, h₂⟩ with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    rw [e, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs] <;>
    refine le_antisymm (max_le (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)) ?_ <;>
    simp

/-- It is injective except at its ends. -/
theorem squareLoop_eq {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 7) (ht : t ∈ Icc (-1 : ℝ) 7)
    (h : squareLoop s = squareLoop t) : s = t ∨ (s = -1 ∧ t = 7) ∨ (s = 7 ∧ t = -1) := by
  obtain ⟨h₁, h₂⟩ := hs
  obtain ⟨h₃, h₄⟩ := ht
  rcases squareLoop_cases ⟨h₁, h₂⟩ with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    rcases squareLoop_cases ⟨h₃, h₄⟩ with ⟨_, f⟩ | ⟨_, _, f⟩ | ⟨_, _, f⟩ | ⟨_, _, f⟩ | ⟨_, f⟩ <;>
    rw [e, f, Prod.mk.injEq] at h <;> grind

/-- It passes every point of the boundary. -/
theorem exists_squareLoop_eq {v : ℝ × ℝ} (h : ‖v‖ = 1) :
    ∃ s ∈ Icc (-1 : ℝ) 7, squareLoop s = v := by
  obtain ⟨a, b⟩ := v
  rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs] at h
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 (h ▸ le_max_left |a| |b|)
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 (h ▸ le_max_right |a| |b|)
  rcases max_choice |a| |b| with e | e <;> rw [e] at h <;>
    rcases (abs_eq zero_le_one).1 h with rfl | rfl
  · rcases le_total 0 b with hb | hb
    · exact ⟨b - 1, ⟨by linarith, by linarith⟩, by
        rw [squareLoop_of_le_zero (by linarith) (by linarith), add_sub_cancel]⟩
    · exact ⟨b + 7, ⟨by linarith, by linarith⟩, by
        rw [squareLoop_of_le_seven (by linarith) (by linarith), add_sub_cancel_right]⟩
  · exact ⟨3 - b, ⟨by linarith, by linarith⟩, by
      rw [squareLoop_of_le_four (by linarith) (by linarith), sub_sub_cancel]⟩
  · exact ⟨1 - a, ⟨by linarith, by linarith⟩, by
      rw [squareLoop_of_le_two (by linarith) (by linarith), sub_sub_cancel]⟩
  · exact ⟨a + 5, ⟨by linarith, by linarith⟩, by
      rw [squareLoop_of_le_six (by linarith) (by linarith), add_sub_cancel_right]⟩

/-- Away from the right side the loop is where the collapse is fixed. -/
theorem squareLoop_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 6) :
    (squareLoop s).1 = -1 ∨ |(squareLoop s).2| = 1 := by
  obtain ⟨h₁, h₂⟩ := hs
  rcases squareLoop_cases (s := s) ⟨by linarith, by linarith⟩ with
    ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> rw [e] <;> grind

/-- The angles `[0, 4k]` onto the parameters of the loop: the first and last units onto the halves
of the right side, the rest affinely. -/
def angleParam (k : ℕ) (θ : ℝ) : ℝ :=
  θ - 1 + (6 / (4 * k - 2) - 1) * max 0 (min (θ - 1) (4 * k - 2))

section

variable {k : ℕ} (hk : 0 < k)
include hk

omit hk in
theorem angleParam_zero (k : ℕ) : angleParam k 0 = -1 := by
  simp [angleParam]

omit hk in
theorem angleParam_of_le {θ : ℝ} (h : θ ≤ 1) : angleParam k θ = θ - 1 := by
  rw [angleParam, max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero, add_zero]

theorem angleParam_of_ge {θ : ℝ} (h : 4 * k - 1 ≤ θ) : angleParam k θ = θ - 4 * k + 7 := by
  have : (1 : ℝ) ≤ k := mod_cast hk
  have h0 : (4 * k - 2 : ℝ) ≠ 0 := by linarith
  rw [angleParam, min_eq_right (by linarith), max_eq_right (by linarith), sub_mul,
    div_mul_cancel₀ _ h0]
  ring

omit hk in
theorem angleParam_of_mem {θ : ℝ} (h : θ ∈ Icc (1 : ℝ) (4 * k - 1)) :
    angleParam k θ = 6 / (4 * k - 2) * (θ - 1) := by
  rw [angleParam, min_eq_left (by linarith [h.2]), max_eq_right (by linarith [h.1])]
  ring

theorem strictMono_angleParam : StrictMono (angleParam k) := by
  have hk' : (1 : ℝ) ≤ k := mod_cast hk
  have hc : (0 : ℝ) < 6 / (4 * k - 2) := div_pos (by norm_num) (by linarith)
  intro a b hab
  unfold angleParam
  have h₁ : max 0 (min (a - 1) (4 * k - 2 : ℝ)) ≤ max 0 (min (b - 1) (4 * k - 2)) :=
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have h₂ : max 0 (min (b - 1) (4 * k - 2 : ℝ)) - max 0 (min (a - 1) (4 * k - 2)) ≤ b - a := by
    grind
  rcases h₁.eq_or_lt with e | e
  · rw [e]
    linarith
  · nlinarith [mul_pos hc (sub_pos.2 e)]

theorem angleParam_mem {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) (4 * k)) :
    angleParam k θ ∈ Icc (-1 : ℝ) 7 := by
  have h₀ := angleParam_zero k
  have h₁ := angleParam_of_ge hk (θ := (4 * k : ℝ)) (by linarith)
  constructor
  · exact h₀ ▸ (strictMono_angleParam hk).monotone h.1
  · exact le_of_le_of_eq ((strictMono_angleParam hk).monotone h.2) (by rw [h₁]; ring)

omit hk in
theorem continuous_angleParam (k : ℕ) : Continuous (angleParam k) := by
  unfold angleParam
  fun_prop

/-- Every point of the boundary is passed at an angle in `[0, 4k]`. -/
theorem exists_angle {v : ℝ × ℝ} (h : ‖v‖ = 1) :
    ∃ θ ∈ Icc (0 : ℝ) (4 * k), squareLoop (angleParam k θ) = v := by
  obtain ⟨s, hs, hsv⟩ := exists_squareLoop_eq h
  have hk' : (1 : ℝ) ≤ k := mod_cast hk
  have h₁ := angleParam_of_ge hk (θ := (4 * k : ℝ)) (by linarith)
  have := intermediate_value_Icc (show (0 : ℝ) ≤ 4 * k by linarith)
    (continuous_angleParam k).continuousOn
    (show s ∈ Icc (angleParam k 0) (angleParam k (4 * k)) by
      rw [angleParam_zero k, h₁]; exact ⟨hs.1, by linarith [hs.2]⟩)
  obtain ⟨θ, hθ, e⟩ := this
  exact ⟨θ, hθ, by rw [e, hsv]⟩

/-- Two angles of one point are equal or the two ends. -/
theorem angle_eq {θ η : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (4 * k)) (hη : η ∈ Icc (0 : ℝ) (4 * k))
    (h : squareLoop (angleParam k θ) = squareLoop (angleParam k η)) :
    θ = η ∨ (θ = 0 ∧ η = 4 * k) ∨ (θ = 4 * k ∧ η = 0) := by
  have hi := (strictMono_angleParam hk).injective
  have h₀ := angleParam_zero k
  have h₇ : angleParam k (4 * k) = 7 := by rw [angleParam_of_ge hk (by linarith)]; ring
  rcases squareLoop_eq (angleParam_mem hk hθ) (angleParam_mem hk hη) h with e | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact .inl (hi e)
  · exact .inr (.inl ⟨hi (e.trans h₀.symm), hi (e'.trans h₇.symm)⟩)
  · exact .inr (.inr ⟨hi (e.trans h₇.symm), hi (e'.trans h₀.symm)⟩)

end

/-- The angle of a point of a quadrant, from `0` on the first axis to `2` on the second. -/
def cornerAngle (p : ℝ × ℝ) : ℝ :=
  (max p.1 p.2 + p.2 - p.1) / max p.1 p.2

theorem cornerAngle_mem {p : ℝ × ℝ} (h₁ : 0 ≤ p.1) (h₂ : 0 ≤ p.2) :
    cornerAngle p ∈ Icc (0 : ℝ) 2 := by
  rcases eq_or_lt_of_le (h₁.trans (le_max_left p.1 p.2)) with h | h
  · simp [cornerAngle, ← h]
  · rw [cornerAngle, mem_Icc, div_le_iff₀ h, le_div_iff₀ h]
    constructor <;> grind

/-- The cone on a boundary arc of the square: the quadrant runs over the angles from `θ`, by `ε`
to one side. -/
def corner (k : ℕ) (θ ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  max p.1 p.2 • squareLoop (angleParam k (θ + ε * cornerAngle p))

/-- The norm of a point of the cone. -/
theorem norm_corner {k : ℕ} (hk : 0 < k) {θ ε : ℝ} {p : ℝ × ℝ} (h₁ : 0 ≤ p.1)
    (hθ : θ + ε * cornerAngle p ∈ Icc (0 : ℝ) (4 * k)) : ‖corner k θ ε p‖ = max p.1 p.2 := by
  rw [corner, norm_smul, norm_squareLoop (angleParam_mem hk hθ), mul_one, Real.norm_eq_abs,
    abs_of_nonneg (h₁.trans (le_max_left _ _))]

/-- The cone is continuous on the quadrant. -/
theorem continuousOn_corner {k : ℕ} (hk : 0 < k) {θ ε : ℝ} {s : Set (ℝ × ℝ)}
    (hs : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ θ + ε * cornerAngle p ∈ Icc (0 : ℝ) (4 * k)) :
    ContinuousOn (corner k θ ε) s := by
  intro p hp
  by_cases h0 : max p.1 p.2 = 0
  · have e : corner k θ ε p = 0 := by simp [corner, h0]
    rw [ContinuousWithinAt, e, tendsto_zero_iff_norm_tendsto_zero]
    have ht : Filter.Tendsto (fun q : ℝ × ℝ => max q.1 q.2) (nhdsWithin p s) (nhds 0) :=
      h0 ▸ ((continuous_fst.max continuous_snd).tendsto p).mono_left nhdsWithin_le_nhds
    refine Filter.Tendsto.congr' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (norm_corner hk (hs q hq).1 (hs q hq).2.2).symm
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_fst.max continuous_snd).continuousAt.smul ?_
    refine (continuous_squareLoop.comp (continuous_angleParam k)).continuousAt.comp ?_
    refine continuousAt_const.add (continuousAt_const.mul ?_)
    exact ((continuous_fst.max continuous_snd).add continuous_snd |>.sub
      continuous_fst).continuousAt.div (continuous_fst.max continuous_snd).continuousAt h0

/-- The collapse of the segment between `(0, 0)` and `(2, 0)` to its middle. -/
def collapseSegment (v : ℝ × ℝ) : ℝ × ℝ :=
  (1 + (|v.2| * (v.1 - 1) + (2 - 2 * |v.2|) * (max (v.1 - 2) 0 - max (-v.1) 0)), v.2)

theorem continuous_collapseSegment : Continuous collapseSegment := by
  unfold collapseSegment
  fun_prop

/-- On the boundary of the rectangle nothing moves. -/
theorem collapseSegment_of_boundary {v : ℝ × ℝ} (h : |v.2| = 1 ∨ v.1 = -1 ∨ v.1 = 3) :
    collapseSegment v = v := by
  refine Prod.ext ?_ rfl
  simp only [collapseSegment]
  rcases h with h | h | h
  · rw [h]; ring
  · rw [h, max_eq_right (by norm_num : (-1 : ℝ) - 2 ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) ≤ -(-1))]
    ring
  · rw [h, max_eq_left (by norm_num : (0 : ℝ) ≤ 3 - 2),
      max_eq_right (by norm_num : -(3 : ℝ) ≤ 0)]
    ring

/-- The segment goes to its middle. -/
theorem collapseSegment_segment {x : ℝ} (h : x ∈ Icc (0 : ℝ) 2) :
    collapseSegment (x, 0) = (1, 0) := by
  refine Prod.ext ?_ rfl
  simp [collapseSegment, max_eq_right (show x - 2 ≤ 0 by linarith [h.2]), h.1]

/-- The rectangle made of the two squares. -/
def rectangle : Set (ℝ × ℝ) :=
  Icc (-1) 3 ×ˢ Icc (-1) 1

theorem collapseSegment_mem {v : ℝ × ℝ} (h : v ∈ rectangle) : collapseSegment v ∈ rectangle := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
  have hy : |v.2| ≤ 1 := abs_le.2 ⟨h₃, h₄⟩
  have hy' := abs_nonneg v.2
  refine ⟨⟨?_, ?_⟩, h₃, h₄⟩ <;> simp only [collapseSegment]
  all_goals
    rcases max_cases (v.1 - 2) 0 with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases max_cases (-v.1) 0 with ⟨f, _⟩ | ⟨f, _⟩ <;> rw [e, f] <;> nlinarith

/-- The collapse is onto. -/
theorem exists_collapseSegment_eq {v : ℝ × ℝ} (h : v ∈ rectangle) :
    ∃ u ∈ rectangle, collapseSegment u = v := by
  obtain ⟨h₁, h₃⟩ := h
  have hl : collapseSegment ((-1 : ℝ), v.2) = (-1, v.2) :=
    collapseSegment_of_boundary (.inr (.inl rfl))
  have hr : collapseSegment ((3 : ℝ), v.2) = (3, v.2) :=
    collapseSegment_of_boundary (.inr (.inr rfl))
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 3 by norm_num)
    (f := fun x => (collapseSegment (x, v.2)).1)
    ((continuous_fst.comp (continuous_collapseSegment.comp (by fun_prop))).continuousOn)
    (show v.1 ∈ Icc ((collapseSegment ((-1 : ℝ), v.2)).1) ((collapseSegment ((3 : ℝ), v.2)).1) by
      rw [hl, hr]; exact h₁)
  exact ⟨(x, v.2), ⟨hx, h₃⟩, Prod.ext e rfl⟩

/-- Only points of the segment are brought together. -/
theorem collapseSegment_eq {u v : ℝ × ℝ} (hv : v ∈ rectangle)
    (h : collapseSegment u = collapseSegment v) :
    u = v ∨ (u.1 ∈ Icc (0 : ℝ) 2 ∧ u.2 = 0 ∧ v.1 ∈ Icc (0 : ℝ) 2 ∧ v.2 = 0) := by
  have hy : u.2 = v.2 := by simpa [collapseSegment] using congrArg Prod.snd h
  have hx := congrArg Prod.fst h
  simp only [collapseSegment, hy] at hx
  have hy' : |v.2| ≤ 1 := abs_le.2 ⟨hv.2.1, hv.2.2⟩
  rcases (abs_nonneg v.2).eq_or_lt with h0 | h0
  · have hv0 : v.2 = 0 := abs_eq_zero.1 h0.symm
    rw [← h0] at hx
    by_cases he : u.1 = v.1
    · exact .inl (Prod.ext he hy)
    · refine .inr ⟨?_, hy.trans hv0, ?_, hv0⟩ <;> constructor <;> grind
  · refine .inl (Prod.ext ?_ hy)
    have hm : ∀ a b : ℝ, a < b →
        |v.2| * (a - 1) + (2 - 2 * |v.2|) * (max (a - 2) 0 - max (-a) 0) <
        |v.2| * (b - 1) + (2 - 2 * |v.2|) * (max (b - 2) 0 - max (-b) 0) := by
      intro a b hab
      have h₁ : max (a - 2) 0 ≤ max (b - 2) 0 := max_le_max (by linarith) le_rfl
      have h₂ : max (-b) 0 ≤ max (-a) 0 := max_le_max (by linarith) le_rfl
      nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hab 1) h0]
    rcases lt_trichotomy u.1 v.1 with h' | h' | h'
    · exact absurd hx (by linarith [hm _ _ h'] : _ ≠ _)
    · exact h'
    · exact absurd hx (by linarith [hm _ _ h'] : _ ≠ _)

end FatGraph

end Surface

end
