/-
The arcs of the points of order N on the edges of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.FaceDisc
import Canon.Lemmas.NormalSurfaces.BallCells.RegionTiling
import Canon.Lemmas.NormalSurfaces.Pattern.Points
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The arcs of the points on the edges

A point of order `N` owns the part of the edges within half a step of it.  Round the rim of a face
these arcs follow one another in the order of the numbers of the points, so in the round model
they are the cells of a loop.

* `NormalSurfaces.Point.arc`: the arc of a point.
* `NormalSurfaces.faceRimPoint`: the rim of a face, with a step between successive points.
* `NormalSurfaces.isRimLoop_faceCoord`: in the round model it runs once round the circle.
* `NormalSurfaces.rimSet_key`: its cells are the arcs.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric NormalSurface

namespace NormalSurfaces

variable {N : ℕ} {a : Fin 4}

/-- The part of the edges within half a step of the point `p`. -/
def Point.arc (p : Point N) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | (∃ a b, ∀ c, c ≠ a → c ≠ b → (x : Fin 4 → ℝ) c = 0) ∧
    ∀ c, |((N : ℝ) + 1) * (x : Fin 4 → ℝ) c - p.1 c| ≤ 1 / 2}

/-- Relabellings move arcs with their points. -/
theorem Point.image_permPoint_arc (σ : Equiv.Perm (Fin 4)) (p : Point N) :
    permPoint σ '' p.arc = (p.map σ).arc := by
  ext y
  obtain ⟨x, rfl⟩ := (permPoint σ).surjective y
  rw [(permPoint σ).injective.mem_set_image]
  refine and_congr ⟨fun ⟨u, v, h⟩ => ⟨σ u, σ v, fun c hu hv => ?_⟩,
    fun ⟨u, v, h⟩ => ⟨σ.symm u, σ.symm v, fun c hu hv => ?_⟩⟩
    ⟨fun h c => ?_, fun h c => ?_⟩
  · obtain ⟨d, rfl⟩ := σ.surjective c
    rw [permPoint_apply]
    exact h d (fun e => hu (congrArg σ e)) (fun e => hv (congrArg σ e))
  · rw [← permPoint_apply σ x c]
    exact h _ (fun e => hu (by simp [← e])) (fun e => hv (by simp [← e]))
  · obtain ⟨d, rfl⟩ := σ.surjective c
    rw [permPoint_apply, Point.map_apply]
    exact h d
  · have := h (σ c)
    rwa [permPoint_apply, Point.map_apply] at this

/-- The arc of a point meets only the faces of the point. -/
theorem Point.onFace_of_mem_arc {p : Point N} {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ p.arc)
    (ha : x ∈ faceSet a) : p.OnFace a := by
  have h := hx.2 a
  rw [show (x : Fin 4 → ℝ) a = 0 from ha, mul_zero, zero_sub, abs_neg, Nat.abs_cast] at h
  have : (p.1 a : ℝ) < 1 := by linarith
  exact Nat.lt_one_iff.1 (by exact_mod_cast this)

/-- An arc meets a face in its sides only. -/
theorem Point.faceSet_inter_arc_subset (p : Point N) :
    faceSet a ∩ p.arc ⊆ faceBoundary a := by
  rintro x ⟨ha, ⟨u, v, h⟩, -⟩
  have key : ∀ a u v : Fin 4, ∃ c, c ≠ a ∧ c ≠ u ∧ c ≠ v := by decide
  obtain ⟨c, hca, hcu, hcv⟩ := key a u v
  exact ⟨ha, c, hca, h c hcu hcv⟩

/-- The weights of the point at distance `t` along a triangle with sides of length `n`. -/
noncomputable def rimWeight (n t : ℝ) (i : Fin 3) : ℝ :=
  max (n - ‖((t - i.val * n : ℝ) : AddCircle (3 * n))‖) 0

/-- The weights repeat after three sides. -/
theorem rimWeight_periodic (n : ℝ) : Function.Periodic (rimWeight n) (3 * n) := fun t => by
  funext i
  rw [rimWeight, rimWeight, show t + 3 * n - i.val * n = t - i.val * n + 3 * n by ring,
    AddCircle.coe_add_period]

/-- The weights change no faster than the parameter. -/
theorem abs_rimWeight_sub_le (n s t : ℝ) (i : Fin 3) :
    |rimWeight n s i - rimWeight n t i| ≤ |s - t| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show n - ‖((s - i.val * n : ℝ) : AddCircle (3 * n))‖ -
    (n - ‖((t - i.val * n : ℝ) : AddCircle (3 * n))‖) =
      ‖((t - i.val * n : ℝ) : AddCircle (3 * n))‖ -
      ‖((s - i.val * n : ℝ) : AddCircle (3 * n))‖ by ring]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← AddCircle.coe_sub, show t - i.val * n - (s - i.val * n) = t - s by ring, abs_sub_comm]
  exact QuotientAddGroup.norm_mk_le_norm

/-- A weight near the interval of one period is a tent at its corner or at the next copy. -/
theorem rimWeight_eq {n x : ℝ} (hn : 0 < n) (h1 : -(2 * n) ≤ x) (h2 : x ≤ 3 * n) :
    max (n - ‖(x : AddCircle (3 * n))‖) 0 = max (max (n - |x|) (n - |x - 3 * n|)) 0 := by
  have hp : (3 * n) ≠ 0 := by positivity
  have habs : |3 * n| = 3 * n := abs_of_pos (by positivity)
  rcases le_or_gt |x| (3 * n / 2) with h | h
  · rw [(AddCircle.norm_coe_eq_abs_iff (3 * n) hp).2 (by rwa [habs])]
    obtain ⟨h3, h4⟩ := abs_le.1 h
    rw [max_eq_left (a := n - |x|) (b := n - |x - 3 * n|) (by
      have := le_abs_self (x - 3 * n); have := neg_abs_le (x - 3 * n)
      rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith)]
  · rcases abs_cases x with ⟨e, hx⟩ | ⟨e, hx⟩
    · rw [e] at h
      rw [show ((x : ℝ) : AddCircle (3 * n)) = ((x - 3 * n : ℝ) : AddCircle (3 * n)) by
        rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]]
      have e' : |x - 3 * n| = 3 * n - x := by rw [abs_of_nonpos (by linarith)]; ring
      rw [(AddCircle.norm_coe_eq_abs_iff (3 * n) hp).2 (by rw [habs, e']; linarith),
        max_eq_right (a := n - |x|) (by rw [e, e']; linarith)]
    · rw [e] at h
      rw [← AddCircle.coe_add_period (3 * n) x,
        (AddCircle.norm_coe_eq_abs_iff (3 * n) hp).2
          (by rw [habs, abs_le]; constructor <;> linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ x + 3 * n by linarith)]
      rw [max_eq_right (show n - (x + 3 * n) ≤ 0 by linarith), max_eq_right (max_le (by linarith)
        (by have := neg_abs_le (x - 3 * n); linarith))]

/-- The weights on each of the three sides. -/
theorem rimWeight_sides {n s : ℝ} (hn : 0 < n) (h0 : 0 ≤ s) (h3 : s ≤ 3 * n) :
    (s ≤ n ∧ rimWeight n s 0 = n - s ∧ rimWeight n s 1 = s ∧ rimWeight n s 2 = 0) ∨
    (n ≤ s ∧ s ≤ 2 * n ∧ rimWeight n s 0 = 0 ∧ rimWeight n s 1 = 2 * n - s ∧
      rimWeight n s 2 = s - n) ∨
    (2 * n ≤ s ∧ rimWeight n s 0 = s - 2 * n ∧ rimWeight n s 1 = 0 ∧
      rimWeight n s 2 = 3 * n - s) := by
  have e : ∀ i : Fin 3, rimWeight n s i =
      max (max (n - |s - i.val * n|) (n - |s - i.val * n - 3 * n|)) 0 := fun i => by
    refine rimWeight_eq hn ?_ ?_ <;> fin_cases i <;> simp <;> linarith
  simp only [e, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, one_mul, sub_zero]
  rcases le_or_gt s n with hs | hs
  · refine .inl ⟨hs, ?_⟩
    rw [abs_of_nonneg h0, abs_of_nonpos (show s - 3 * n ≤ 0 by linarith),
      abs_of_nonpos (show s - n ≤ 0 by linarith),
      abs_of_nonpos (show s - n - 3 * n ≤ 0 by linarith),
      abs_of_nonpos (show s - 2 * n ≤ 0 by linarith),
      abs_of_nonpos (show s - 2 * n - 3 * n ≤ 0 by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [max_def] <;> split_ifs <;> linarith
  rcases le_or_gt s (2 * n) with hs' | hs'
  · refine .inr (.inl ⟨hs.le, hs', ?_⟩)
    rw [abs_of_nonneg h0, abs_of_nonpos (show s - 3 * n ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ s - n by linarith),
      abs_of_nonpos (show s - n - 3 * n ≤ 0 by linarith),
      abs_of_nonpos (show s - 2 * n ≤ 0 by linarith),
      abs_of_nonpos (show s - 2 * n - 3 * n ≤ 0 by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [max_def] <;> split_ifs <;> linarith
  · refine .inr (.inr ⟨hs'.le, ?_⟩)
    rw [abs_of_nonneg h0, abs_of_nonpos (show s - 3 * n ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ s - n by linarith),
      abs_of_nonpos (show s - n - 3 * n ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ s - 2 * n by linarith),
      abs_of_nonpos (show s - 2 * n - 3 * n ≤ 0 by linarith)]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [max_def] <;> split_ifs <;> linarith

/-- The weights have sum `n`, and one of them is zero. -/
theorem rimWeight_spec {n : ℝ} (hn : 0 < n) (t : ℝ) :
    rimWeight n t 0 + rimWeight n t 1 + rimWeight n t 2 = n ∧ ∃ i, rimWeight n t i = 0 := by
  obtain ⟨s, hs, e⟩ := (rimWeight_periodic n).exists_mem_Ico₀ (by positivity) t
  rw [e]
  rcases rimWeight_sides hn hs.1 hs.2.le with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · exact ⟨by linarith, 2, h.2.2⟩
  · exact ⟨by linarith, 0, h.1⟩
  · exact ⟨by linarith, 1, h.2.1⟩

/-- The rim of the face opposite `a`, one unit of the parameter between successive points. -/
noncomputable def faceRimPoint (N : ℕ) (a : Fin 4) (t : ℝ) : stdSimplex ℝ (Fin 4) :=
  ⟨a.insertNth 0 fun i => rimWeight ((N : ℝ) + 1) t i / ((N : ℝ) + 1), fun c => by
    refine Fin.succAboveCases a ?_ (fun i => ?_) c
    · simp
    · simp only [Fin.insertNth_apply_succAbove]
      exact div_nonneg (le_max_right _ _) (by positivity), by
    rw [Fin.sum_univ_succAbove _ a, Fin.sum_univ_three]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add, ← add_div]
    rw [(rimWeight_spec (by positivity) t).1, div_self (by positivity)]⟩

/-- The coordinates of the rim, as a family. -/
theorem coe_faceRimPoint (N : ℕ) (a : Fin 4) (t : ℝ) : (faceRimPoint N a t : Fin 4 → ℝ) =
    a.insertNth 0 fun i => rimWeight ((N : ℝ) + 1) t i / ((N : ℝ) + 1) := rfl

/-- The coordinates of the rim. -/
theorem faceRimPoint_succAbove (N : ℕ) (a : Fin 4) (t : ℝ) (i : Fin 3) :
    ((N : ℝ) + 1) * (faceRimPoint N a t : Fin 4 → ℝ) (a.succAbove i) =
      rimWeight ((N : ℝ) + 1) t i := by
  rw [coe_faceRimPoint, Fin.insertNth_apply_succAbove, mul_div_cancel₀ _ (by positivity)]

/-- The rim has no coordinate at the opposite corner. -/
theorem faceRimPoint_mem_faceSet (N : ℕ) (a : Fin 4) (t : ℝ) : faceRimPoint N a t ∈ faceSet a :=
  show (faceRimPoint N a t : Fin 4 → ℝ) a = 0 by rw [coe_faceRimPoint, Fin.insertNth_apply_same]

/-- The rim consists of the sides. -/
theorem faceRimPoint_mem_faceBoundary (N : ℕ) (a : Fin 4) (t : ℝ) :
    faceRimPoint N a t ∈ faceBoundary a := by
  obtain ⟨i, hi⟩ := (rimWeight_spec (n := (N : ℝ) + 1) (by positivity) t).2
  refine ⟨faceRimPoint_mem_faceSet N a t, a.succAbove i, Fin.succAbove_ne a i, ?_⟩
  rw [← faceRimPoint_succAbove N a t i] at hi
  exact (mul_eq_zero.1 hi).resolve_left (by positivity)

/-- The rim repeats after three sides. -/
theorem faceRimPoint_periodic (N : ℕ) (a : Fin 4) :
    Function.Periodic (faceRimPoint N a) ((3 * (N + 1) : ℕ) : ℝ) := fun t => by
  refine Subtype.ext (funext fun c => ?_)
  show (faceRimPoint N a _ : Fin 4 → ℝ) c = _
  rw [coe_faceRimPoint, show ((3 * (N + 1) : ℕ) : ℝ) = 3 * ((N : ℝ) + 1) by push_cast; ring,
    rimWeight_periodic]
  rfl

/-- The rim is continuous. -/
theorem continuous_faceRimPoint (N : ℕ) (a : Fin 4) : Continuous (faceRimPoint N a) := by
  refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
  refine Fin.succAboveCases a ?_ (fun i => ?_) c
  · simpa using continuous_const
  · simp only [Fin.insertNth_apply_succAbove]
    refine ((LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous).div_const _
    simpa [Real.dist_eq] using abs_rimWeight_sub_le _ s t i

/-- The rim has no double point in the first round. -/
theorem injOn_faceRimPoint (N : ℕ) (a : Fin 4) :
    InjOn (faceRimPoint N a) (Ico 0 ((3 * (N + 1) : ℕ) : ℝ)) := by
  intro s hs t ht e
  push_cast at hs ht
  have hn : (0 : ℝ) < N + 1 := by positivity
  have h : ∀ i, rimWeight ((N : ℝ) + 1) s i = rimWeight ((N : ℝ) + 1) t i := fun i => by
    rw [← faceRimPoint_succAbove N a, ← faceRimPoint_succAbove N a, e]
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rcases rimWeight_sides hn hs.1 hs.2.le with ⟨u1, a0, a1, a2⟩ | ⟨u1, v1, a0, a1, a2⟩ |
      ⟨u1, a0, a1, a2⟩ <;>
    rcases rimWeight_sides hn ht.1 ht.2.le with ⟨u2, b0, b1, b2⟩ | ⟨u2, v2, b0, b1, b2⟩ |
      ⟨u2, b0, b1, b2⟩ <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

/-- Every point of the sides is on the rim. -/
theorem exists_faceRimPoint_eq (N : ℕ) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceBoundary a) :
    ∃ t ∈ Ico 0 ((3 * (N + 1) : ℕ) : ℝ), faceRimPoint N a t = x := by
  set n : ℝ := (N : ℝ) + 1
  have hn : 0 < n := by positivity
  set u : Fin 3 → ℝ := fun i => n * (x : Fin 4 → ℝ) (a.succAbove i) with hu
  have hsum : u 0 + u 1 + u 2 = n := by
    have h : ∑ c, (x : Fin 4 → ℝ) c = 1 := x.2.2
    rw [Fin.sum_univ_succAbove _ a, show (x : Fin 4 → ℝ) a = 0 from hx.1, Fin.sum_univ_three] at h
    simp only [u, ← mul_add]
    rw [show (x : Fin 4 → ℝ) (a.succAbove 0) + (x : Fin 4 → ℝ) (a.succAbove 1) +
      (x : Fin 4 → ℝ) (a.succAbove 2) = 1 by linarith, mul_one]
  have hpos : ∀ i, 0 ≤ u i := fun i => mul_nonneg hn.le (x.2.1 _)
  obtain ⟨i, hi⟩ : ∃ i, u i = 0 := by
    obtain ⟨c, hc, h0⟩ := hx.2
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
    exact ⟨i, by simp [u, h0]⟩
  have hp := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2
  obtain ⟨s, hs0, hs3, hs⟩ : ∃ s, 0 ≤ s ∧ s ≤ 3 * n ∧ ∀ j, rimWeight n s j = u j := by
    have pick : ∀ s, 0 ≤ s → s ≤ 3 * n →
        (s ≤ n → u 0 = n - s ∧ u 1 = s ∧ u 2 = 0) →
        (n ≤ s → s ≤ 2 * n → u 0 = 0 ∧ u 1 = 2 * n - s ∧ u 2 = s - n) →
        (2 * n ≤ s → u 0 = s - 2 * n ∧ u 1 = 0 ∧ u 2 = 3 * n - s) →
        ∃ s, 0 ≤ s ∧ s ≤ 3 * n ∧ ∀ j, rimWeight n s j = u j := by
      intro s h0 h3 c1 c2 c3
      refine ⟨s, h0, h3, fun j => ?_⟩
      rcases rimWeight_sides hn h0 h3 with ⟨r, e⟩ | ⟨r, r', e⟩ | ⟨r, e⟩
      · have := c1 r; fin_cases j <;> simp <;> linarith
      · have := c2 r r'; fin_cases j <;> simp <;> linarith
      · have := c3 r; fin_cases j <;> simp <;> linarith
    fin_cases i <;> simp at hi
    · refine pick (n + u 2) (by linarith) (by linarith) ?_ ?_ ?_ <;> intros <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    · by_cases h00 : u 0 = n
      · refine pick 0 le_rfl (by linarith) ?_ ?_ ?_ <;> intros <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
      · refine pick (2 * n + u 0) (by linarith) (by linarith) ?_ ?_ ?_ <;> intros <;>
          refine ⟨?_, ?_, ?_⟩ <;> linarith
    · refine pick (u 1) (by linarith) (by linarith) ?_ ?_ ?_ <;> intros <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨t, ht, e⟩ := (faceRimPoint_periodic N a).exists_mem_Ico₀
    (by positivity) s
  refine ⟨t, ht, ?_⟩
  rw [← e]
  refine Subtype.ext (funext fun c => ?_)
  refine Fin.succAboveCases a ?_ (fun j => ?_) c
  · exact (faceRimPoint_mem_faceSet N a s).trans hx.1.symm
  · exact mul_left_cancel₀ hn.ne' ((faceRimPoint_succAbove N a s j).trans (hs j))

/-- At the number of a point the rim is the point. -/
theorem rimWeight_key {p : Point N} (hp : p.OnFace a) (i : Fin 3) :
    rimWeight ((N : ℝ) + 1) (p.key a) i = p.1 (a.succAbove i) := by
  obtain ⟨h1, h2⟩ := hp.weights
  have hk := Point.key_lt hp
  have hk' : (p.key a : ℝ) ≤ 3 * ((N : ℝ) + 1) := by exact_mod_cast hk.le
  simp only [Point.key, Point.rimNumber] at hk hk' ⊢
  have c1 : (p.1 (a.succAbove 0) : ℝ) + p.1 (a.succAbove 1) + p.1 (a.succAbove 2) = N + 1 := by
    exact_mod_cast h1
  have p0 : (0 : ℝ) ≤ p.1 (a.succAbove 0) := Nat.cast_nonneg _
  have p1 : (0 : ℝ) ≤ p.1 (a.succAbove 1) := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ p.1 (a.succAbove 2) := Nat.cast_nonneg _
  split_ifs at hk hk' ⊢ with e2 e0
  · have : (p.1 (a.succAbove 2) : ℝ) = 0 := by exact_mod_cast e2
    rcases rimWeight_sides (show (0 : ℝ) < N + 1 by positivity) (Nat.cast_nonneg _) hk' with
      ⟨r, w⟩ | ⟨r, r', w⟩ | ⟨r, w⟩ <;> fin_cases i <;> simp at w ⊢ <;> linarith
  · have : (p.1 (a.succAbove 0) : ℝ) = 0 := by exact_mod_cast e0
    push_cast at hk' ⊢
    rcases rimWeight_sides (show (0 : ℝ) < N + 1 by positivity) (show (0 : ℝ) ≤
      (N : ℝ) + 1 + p.1 (a.succAbove 2) by positivity) hk' with
      ⟨r, w⟩ | ⟨r, r', w⟩ | ⟨r, w⟩ <;> fin_cases i <;> simp at w ⊢ <;> linarith
  · have : (p.1 (a.succAbove 1) : ℝ) = 0 := by
      exact_mod_cast (h2.resolve_left e0).resolve_right e2
    have q0 : (1 : ℝ) ≤ p.1 (a.succAbove 0) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 e0
    push_cast at hk' ⊢
    rcases rimWeight_sides (show (0 : ℝ) < N + 1 by positivity) (show (0 : ℝ) ≤
      2 * ((N : ℝ) + 1) + p.1 (a.succAbove 0) by positivity) hk' with
      ⟨r, w⟩ | ⟨r, r', w⟩ | ⟨r, w⟩ <;> fin_cases i <;> simp at w ⊢ <;> linarith

/-- The part of a face in the arc of one of its points is the rim within half a step of it. -/
theorem image_faceRimPoint_Icc {p : Point N} (hp : p.OnFace a) :
    faceRimPoint N a '' Icc ((p.key a : ℝ) - 1 / 2) ((p.key a : ℝ) + 1 / 2) =
      faceSet a ∩ p.arc := by
  have hn : (0 : ℝ) < N + 1 := by positivity
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨faceRimPoint_mem_faceSet N a t, ?_, fun c => ?_⟩
    · obtain ⟨-, c, hca, hc⟩ := faceRimPoint_mem_faceBoundary N a t
      have key : ∀ a c : Fin 4, c ≠ a → ∃ u v, ∀ d, d ≠ u → d ≠ v → d = a ∨ d = c := by decide
      obtain ⟨u, v, h⟩ := key a c hca
      refine ⟨u, v, fun d hu hv => ?_⟩
      rcases h d hu hv with rfl | rfl
      exacts [faceRimPoint_mem_faceSet N d t, hc]
    refine Fin.succAboveCases a ?_ (fun i => ?_) c
    · rw [show (faceRimPoint N a t : Fin 4 → ℝ) a = 0 from faceRimPoint_mem_faceSet N a t, hp]
      norm_num
    · rw [faceRimPoint_succAbove, ← rimWeight_key hp]
      exact (abs_rimWeight_sub_le _ _ _ i).trans (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · rintro x ⟨hxa, hx⟩
    obtain ⟨t, ht, rfl⟩ := exists_faceRimPoint_eq N (p.faceSet_inter_arc_subset ⟨hxa, hx⟩)
    have hk := Point.key_lt hp
    have hk' : (p.key a : ℝ) ≤ 3 * ((N : ℝ) + 1) := by exact_mod_cast hk.le
    have hk1 : (p.key a : ℝ) + 1 ≤ 3 * ((N : ℝ) + 1) := by exact_mod_cast hk
    push_cast at ht
    have h : ∀ i, |rimWeight ((N : ℝ) + 1) t i - rimWeight ((N : ℝ) + 1) (p.key a) i| ≤ 1 / 2 :=
      fun i => by rw [← faceRimPoint_succAbove, rimWeight_key hp]; exact hx.2 _
    obtain ⟨h0, h0'⟩ := abs_le.1 (h 0)
    obtain ⟨h1, h1'⟩ := abs_le.1 (h 1)
    obtain ⟨h2, h2'⟩ := abs_le.1 (h 2)
    have int : ∀ m : ℕ, (p.key a : ℝ) - m ≤ 1 / 2 → (m : ℝ) - p.key a ≤ 1 / 2 → p.key a = m := by
      intro m u v
      have u' : (p.key a : ℝ) < m + 1 := by linarith
      have v' : (m : ℝ) < p.key a + 1 := by linarith
      have : p.key a < m + 1 := by exact_mod_cast u'
      have : m < p.key a + 1 := by exact_mod_cast v'
      omega
    have per := faceRimPoint_periodic N a
    suffices H : |t - p.key a| ≤ 1 / 2 ∨
        |t + ((3 * (N + 1) : ℕ) : ℝ) - p.key a| ≤ 1 / 2 ∨
        |t - ((3 * (N + 1) : ℕ) : ℝ) - p.key a| ≤ 1 / 2 by
      rcases H with e | e | e
      · exact ⟨t, ⟨by linarith [(abs_le.1 e).1], by linarith [(abs_le.1 e).2]⟩, rfl⟩
      · exact ⟨_, ⟨by linarith [(abs_le.1 e).1], by linarith [(abs_le.1 e).2]⟩, per t⟩
      · exact ⟨_, ⟨by linarith [(abs_le.1 e).1], by linarith [(abs_le.1 e).2]⟩, per.sub_eq t⟩
    push_cast
    rcases rimWeight_sides hn ht.1 ht.2.le with ⟨r, a0, a1, a2⟩ | ⟨r, r', a0, a1, a2⟩ |
      ⟨r, a0, a1, a2⟩ <;>
      rcases rimWeight_sides hn (Nat.cast_nonneg _) hk' with ⟨q, b0, b1, b2⟩ |
        ⟨q, q', b0, b1, b2⟩ | ⟨q, b0, b1, b2⟩ <;>
      simp only [abs_le] <;>
      first
        | (left; constructor <;> linarith)
        | (have := int 0 (by push_cast; linarith) (by push_cast; linarith)
           have : (p.key a : ℝ) = 0 := by exact_mod_cast this
           right
           right
           constructor <;> linarith)
        | (have := int (N + 1) (by push_cast; linarith) (by push_cast; linarith)
           have : (p.key a : ℝ) = N + 1 := by exact_mod_cast this
           left; constructor <;> linarith)
        | (have := int (2 * (N + 1)) (by push_cast; linarith) (by push_cast; linarith)
           have : (p.key a : ℝ) = 2 * ((N : ℝ) + 1) := by exact_mod_cast this
           left; constructor <;> linarith)

/-- In the round model the rim runs once round the circle. -/
theorem isRimLoop_faceCoord (N : ℕ) (a : Fin 4) :
    IsRimLoop (fun t => faceCoord a (faceRimPoint N a t)) (3 * (N + 1)) where
  continuous := (continuous_faceCoord a).comp_continuous (continuous_faceRimPoint N a)
    (faceRimPoint_mem_faceSet N a)
  periodic t := congrArg (faceCoord a) (faceRimPoint_periodic N a t)
  injOn s hs t ht e := injOn_faceRimPoint N a hs ht
    (injOn_faceCoord a (faceRimPoint_mem_faceSet N a s) (faceRimPoint_mem_faceSet N a t) e)
  image_eq := by
    refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((norm_faceCoord_eq_one_iff
        (faceRimPoint_mem_faceSet N a t)).2 (faceRimPoint_mem_faceBoundary N a t))
    · obtain ⟨x, hx, rfl⟩ := (image_faceCoord a).superset (sphere_subset_closedBall hu)
      obtain ⟨t, ht, rfl⟩ := exists_faceRimPoint_eq N
        ((norm_faceCoord_eq_one_iff hx).1 (mem_sphere_zero_iff_norm.1 hu))
      exact ⟨t, ht, rfl⟩

/-- The cells of the loop are the arcs. -/
theorem rimSet_key {S : Set (Point N)} (hS : ∀ p ∈ S, p.OnFace a) :
    rimSet (fun t => faceCoord a (faceRimPoint N a t)) (Point.key a '' S) =
      faceCoord a '' (faceSet a ∩ ⋃ p ∈ S, p.arc) := by
  rw [rimSet, biUnion_image, inter_iUnion₂, image_iUnion₂]
  refine iUnion₂_congr fun p hp => ?_
  rw [rimCell, ← image_faceRimPoint_Icc (hS p hp), image_image]

end NormalSurfaces
