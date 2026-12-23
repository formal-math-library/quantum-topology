/-
Smooth curves in `ℝ × ℝ × ℝ` that are vertical straight segments, run at unit speed, near both of
their end points: a strand that moves sideways between the heights `0` and `1`, and an arch whose
two feet stand at the same height. Tangles assembled from such curves can be put on top of each
other without any corner to smooth. The last part gives a path from one curve to another that moves
each point along a segment and pushes it sideways on the way, for isotopies between tangles.
Nothing here depends on the definition of a tangle.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Tangle.Curves
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Shift

open Set
open scoped ContDiff

namespace TangleB.Curve

/-! ### Two auxiliary profiles -/

/-- A smooth step: `0` for `t ≤ 1/3`, `1` for `t ≥ 2/3`, strictly increasing in between. -/
noncomputable def smoothStep (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t - 1)

/-- A smooth hump: equal to `t` for `t ≤ 1/3` and to `1 - t` for `t ≥ 2/3`, it rises up to
`t = 1/2` and falls afterwards. -/
noncomputable def smoothHump (t : ℝ) : ℝ :=
  t + (1 - 2 * t) * smoothStep t

/-- The curve `γ` run forwards (`fwd = true`) or backwards (`fwd = false`) over `[0, 1]`. -/
def directed (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  γ (if fwd then t else 1 - t)

/-- The step is smooth. -/
theorem smoothStep_contDiff : ContDiff ℝ ∞ smoothStep :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step vanishes up to `1/3`. -/
theorem smoothStep_of_le {t : ℝ} (h : t ≤ 1 / 3) : smoothStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step equals `1` from `2/3` on. -/
theorem smoothStep_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : smoothStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step vanishes exactly up to `1/3`. -/
theorem smoothStep_eq_zero_iff {t : ℝ} : smoothStep t = 0 ↔ t ≤ 1 / 3 := by
  unfold smoothStep
  rw [Real.smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

/-- The step equals `1` exactly from `2/3` on. -/
theorem smoothStep_eq_one_iff {t : ℝ} : smoothStep t = 1 ↔ 2 / 3 ≤ t := by
  unfold smoothStep
  rw [Real.smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

/-- The step is non-negative. -/
theorem smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t :=
  Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The step is monotone. -/
theorem smoothStep_monotone : Monotone smoothStep := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The step is strictly increasing on `[1/3, 2/3]`. -/
theorem smoothStep_lt_of_lt {s t : ℝ} (hs : 1 / 3 ≤ s) (ht : t ≤ 2 / 3) (h : s < t) :
    smoothStep s < smoothStep t :=
  Real.smoothTransition_lt_of_lt (by linarith) (by linarith) (by linarith)

/-- The step takes the value `1/2` only at `1/2`. -/
theorem smoothStep_eq_half_iff {t : ℝ} : smoothStep t = 1 / 2 ↔ t = 1 / 2 := by
  unfold smoothStep
  rw [Real.smoothTransition_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- Before `1/2` the step is below `1/2`. -/
theorem smoothStep_lt_half {t : ℝ} (h : t < 1 / 2) : smoothStep t < 1 / 2 :=
  Real.smoothTransition_lt_half (by linarith)

/-- After `1/2` the step is above `1/2`. -/
theorem half_lt_smoothStep {t : ℝ} (h : 1 / 2 < t) : 1 / 2 < smoothStep t :=
  Real.half_lt_smoothTransition (by linarith)

/-- The step is differentiable. -/
theorem smoothStep_differentiableAt (t : ℝ) : DifferentiableAt ℝ smoothStep t :=
  (smoothStep_contDiff.differentiable (by simp)).differentiableAt

/-- The derivative of the step is non-negative. -/
theorem deriv_smoothStep_nonneg (t : ℝ) : 0 ≤ deriv smoothStep t :=
  smoothStep_monotone.deriv_nonneg

/-- At `1/2` the step has slope `6`. -/
theorem smoothStep_hasDerivAt_half : HasDerivAt smoothStep 6 (1 / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition 2 (3 * (1 / 2 : ℝ) - 1) := by
    have e : (3 : ℝ) * (1 / 2) - 1 = 1 / 2 := by norm_num
    rw [e]; exact Real.smoothTransition_hasDerivAt_half
  have h := h2.comp (1 / 2 : ℝ) h1
  norm_num at h
  exact h

/-- The hump is smooth. -/
theorem smoothHump_contDiff : ContDiff ℝ ∞ smoothHump :=
  contDiff_id.add ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul smoothStep_contDiff)

/-- Up to `1/3` the hump is the identity. -/
theorem smoothHump_of_le {t : ℝ} (h : t ≤ 1 / 3) : smoothHump t = t := by
  simp [smoothHump, smoothStep_of_le h]

/-- From `2/3` on the hump is `t ↦ 1 - t`. -/
theorem smoothHump_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : smoothHump t = 1 - t := by
  simp [smoothHump, smoothStep_of_ge h]; ring

/-- The hump is a convex combination of `t` and `1 - t`. -/
theorem smoothHump_eq (t : ℝ) :
    smoothHump t = t * (1 - smoothStep t) + (1 - t) * smoothStep t := by
  unfold smoothHump; ring

/-- The hump is positive on `(0, 1)`. -/
theorem smoothHump_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < smoothHump t := by
  have a := smoothStep_nonneg t
  have b := smoothStep_le_one t
  rw [smoothHump_eq]
  rcases eq_or_lt_of_le a with h | h
  · rw [← h]; simpa using h0
  · have : 0 < (1 - t) * smoothStep t := mul_pos (by linarith) h
    have : 0 ≤ t * (1 - smoothStep t) := mul_nonneg h0.le (by linarith)
    linarith

/-- The hump is below `1` on `(0, 1)`. -/
theorem smoothHump_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : smoothHump t < 1 := by
  have a := smoothStep_nonneg t
  have b := smoothStep_le_one t
  rw [smoothHump_eq]
  rcases eq_or_lt_of_le b with h | h
  · rw [h]; linarith
  · have : 0 < (1 - t) * (1 - smoothStep t) := mul_pos (by linarith) (by linarith)
    have : 0 ≤ t * smoothStep t := mul_nonneg h0.le a
    nlinarith

/-- The hump takes the value `1/2` at `1/2`. -/
theorem smoothHump_half : smoothHump (1 / 2) = 1 / 2 := by
  simp [smoothHump]

/-- Away from `1/2` the hump stays below `1/2`. -/
theorem smoothHump_lt_half {t : ℝ} (h : t ≠ 1 / 2) : smoothHump t < 1 / 2 := by
  unfold smoothHump
  rcases lt_or_gt_of_ne h with h | h
  · have := smoothStep_lt_half h
    nlinarith
  · have := half_lt_smoothStep h
    nlinarith

/-- The derivative of the hump. -/
theorem smoothHump_hasDerivAt (t : ℝ) :
    HasDerivAt smoothHump (1 + ((-2) * smoothStep t + (1 - 2 * t) * deriv smoothStep t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  exact (hasDerivAt_id t).add (h1.mul (smoothStep_differentiableAt t).hasDerivAt)

/-- The plane curve `t ↦ (smoothStep t, smoothHump t)` is regular: at every parameter one of the
two derivatives is non-zero. -/
theorem deriv_smoothStep_or_smoothHump_ne_zero (t : ℝ) :
    deriv smoothStep t ≠ 0 ∨ deriv smoothHump t ≠ 0 := by
  rw [(smoothHump_hasDerivAt t).deriv]
  have hd := deriv_smoothStep_nonneg t
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · right
    have := smoothStep_lt_half h
    have : 0 ≤ (1 - 2 * t) * deriv smoothStep t := mul_nonneg (by linarith) hd
    linarith
  · left
    rw [h, smoothStep_hasDerivAt_half.deriv]; norm_num
  · right
    have := half_lt_smoothStep h
    have : (1 - 2 * t) * deriv smoothStep t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
    linarith

/-- The plane curve `t ↦ (smoothStep t, smoothHump t)` is injective. -/
theorem smoothStep_smoothHump_injective {s t : ℝ} (h1 : smoothStep s = smoothStep t)
    (h2 : smoothHump s = smoothHump t) : s = t := by
  rcases le_or_gt s (1 / 3) with hs | hs
  · have ht : t ≤ 1 / 3 := smoothStep_eq_zero_iff.1 (h1 ▸ smoothStep_of_le hs)
    rwa [smoothHump_of_le hs, smoothHump_of_le ht] at h2
  rcases le_or_gt (2 / 3) s with hs' | hs'
  · have ht : 2 / 3 ≤ t := smoothStep_eq_one_iff.1 (h1 ▸ smoothStep_of_ge hs')
    rw [smoothHump_of_ge hs', smoothHump_of_ge ht] at h2
    linarith
  have ht : 1 / 3 < t := by
    by_contra hc
    have := smoothStep_of_le (not_lt.1 hc)
    rw [← h1, smoothStep_eq_zero_iff] at this
    linarith
  have ht' : t < 2 / 3 := by
    by_contra hc
    have := smoothStep_of_ge (not_lt.1 hc)
    rw [← h1, smoothStep_eq_one_iff] at this
    linarith
  rcases lt_trichotomy s t with h | h | h
  · exact absurd h1 (smoothStep_lt_of_lt hs.le ht'.le h).ne
  · exact h
  · exact absurd h1 (smoothStep_lt_of_lt ht.le hs'.le h).ne'

/-- The derivative of a curve in `ℝ³` given by its three coordinates. -/
theorem deriv_triple {f g h : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (hh : DifferentiableAt ℝ h t) :
    deriv (fun s => (f s, g s, h s)) t = (deriv f t, deriv g t, deriv h t) :=
  (hf.hasDerivAt.prodMk (hg.hasDerivAt.prodMk hh.hasDerivAt)).deriv

/-! ### Curves run backwards -/

/-- The parameter change of `directed` maps `[0, 1]` to itself. -/
theorem directed_param_mem (fwd : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (if fwd then t else 1 - t) ∈ Icc (0 : ℝ) 1 := by
  cases fwd
  · exact ⟨by simp only [Bool.false_eq_true, if_false]; linarith [ht.2],
      by simp only [Bool.false_eq_true, if_false]; linarith [ht.1]⟩
  · simpa using ht

/-- The parameter change of `directed` maps `(0, 1)` to itself. -/
theorem directed_param_mem_Ioo (fwd : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (if fwd then t else 1 - t) ∈ Ioo (0 : ℝ) 1 := by
  cases fwd
  · exact ⟨by simp only [Bool.false_eq_true, if_false]; linarith [ht.2],
      by simp only [Bool.false_eq_true, if_false]; linarith [ht.1]⟩
  · simpa using ht

/-- The parameter change of `directed` is injective. -/
theorem directed_param_injective (fwd : Bool) {s t : ℝ}
    (h : (if fwd then s else 1 - s) = if fwd then t else 1 - t) : s = t := by
  cases fwd
  · simp only [Bool.false_eq_true, if_false] at h; linarith
  · simpa using h

/-- A smooth curve stays smooth when run backwards. -/
theorem directed_contDiff (fwd : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (directed fwd γ) := by
  cases fwd
  · exact h.comp (contDiff_const.sub contDiff_id)
  · exact h

/-- A regular curve stays regular when run backwards. -/
theorem directed_deriv_ne_zero (fwd : Bool) {γ : ℝ → ℝ × ℝ × ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, deriv (directed fwd γ) t ≠ 0 := by
  intro t ht
  cases fwd
  · have e : directed false γ = fun x => γ (1 - x) := rfl
    rw [e, deriv_comp_const_sub]
    exact neg_ne_zero.2 (h _ (directed_param_mem false ht))
  · exact h t ht

/-- The initial point of a curve run forwards or backwards. -/
theorem directed_zero (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) :
    directed fwd γ 0 = γ (if fwd then 0 else 1) := by
  cases fwd <;> simp [directed]

/-- The final point of a curve run forwards or backwards. -/
theorem directed_one (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) :
    directed fwd γ 1 = γ (if fwd then 1 else 0) := by
  cases fwd <;> simp [directed]

/-- The middle point of a curve does not depend on the direction in which it is run. -/
theorem directed_half (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) : directed fwd γ (1 / 2) = γ (1 / 2) := by
  cases fwd
  · simp only [directed, Bool.false_eq_true, if_false]; norm_num
  · rfl

/-- An injective curve stays injective when run backwards. -/
theorem directed_injective (fwd : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (h : ∀ s t, γ s = γ t → s = t)
    {s t : ℝ} (hst : directed fwd γ s = directed fwd γ t) : s = t :=
  directed_param_injective fwd (h _ _ hst)

/-- Disjoint curves stay disjoint in whichever directions they are run. -/
theorem directed_ne {γ γ' : ℝ → ℝ × ℝ × ℝ} (h : ∀ s t, γ s ≠ γ' t) (fwd fwd' : Bool) (s t : ℝ) :
    directed fwd γ s ≠ directed fwd' γ' t :=
  h _ _

/-- The parameter change of `directed` maps the initial parameter to an end parameter. -/
theorem directed_param_zero (fwd : Bool) :
    (if fwd then (0 : ℝ) else 1 - 0) = 0 ∨ (if fwd then (0 : ℝ) else 1 - 0) = 1 := by
  cases fwd <;> simp

/-- The parameter change of `directed` maps the final parameter to an end parameter. -/
theorem directed_param_one (fwd : Bool) :
    (if fwd then (1 : ℝ) else 1 - 1) = 0 ∨ (if fwd then (1 : ℝ) else 1 - 1) = 1 := by
  cases fwd <;> simp

/-! ### Vertical strands in a box of height one -/

/-- The points `c + i`, for `0 < c < 1` and `i < n`, lie strictly between `0` and `max 1 n`. -/
theorem offset_mem {c : ℝ} (h0 : 0 < c) (h1 : c < 1) {n : ℕ} (i : Fin n) :
    0 < c + ((i : ℕ) : ℝ) ∧ c + ((i : ℕ) : ℝ) < max 1 (n : ℝ) := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
  exact ⟨by positivity, lt_max_of_lt_right (by linarith)⟩

/-- The points `c + i` are pairwise different. -/
theorem offset_injective (c : ℝ) (n : ℕ) :
    Function.Injective fun i : Fin n => c + ((i : ℕ) : ℝ) :=
  fun _ _ hij => Fin.ext (Nat.cast_injective (add_left_cancel hij))

/-- Between its end points a vertical strand of height `1` over a point strictly between `0` and
`w` stays in the open box of width `w` and height `1`. -/
theorem strand_mem_box {x w : ℝ} (hx : 0 < x ∧ x < w) (down : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (strand x 1 down t).1 ∧ (strand x 1 down t).1 < w ∧ -1 < (strand x 1 down t).2.1 ∧
      (strand x 1 down t).2.1 < 1 ∧ 0 < (strand x 1 down t).2.2 ∧ (strand x 1 down t).2.2 < 1 :=
  ⟨hx.1, hx.2, by norm_num, by norm_num, (strand_snd_snd_mem_Ioo x one_pos down ht).1,
    (strand_snd_snd_mem_Ioo x one_pos down ht).2⟩

/-- The initial point of a vertical strand of height `1` over a point strictly between `0` and
`w` lies on the line `y = 0` of the bottom or top face of the box of width `w` and height `1`. -/
theorem strand_zero_mem_ends {x w : ℝ} (hx : 0 < x ∧ x < w) (down : Bool) :
    0 < (strand x 1 down 0).1 ∧ (strand x 1 down 0).1 < w ∧ (strand x 1 down 0).2.1 = 0 ∧
      ((strand x 1 down 0).2.2 = 0 ∨ (strand x 1 down 0).2.2 = 1) := by
  rw [strand_zero]
  exact ⟨hx.1, hx.2, rfl, by cases down <;> simp⟩

/-- The final point of a vertical strand of height `1` over a point strictly between `0` and `w`
lies on the line `y = 0` of the bottom or top face of the box of width `w` and height `1`. -/
theorem strand_one_mem_ends {x w : ℝ} (hx : 0 < x ∧ x < w) (down : Bool) :
    0 < (strand x 1 down 1).1 ∧ (strand x 1 down 1).1 < w ∧ (strand x 1 down 1).2.1 = 0 ∧
      ((strand x 1 down 1).2.2 = 0 ∨ (strand x 1 down 1).2.2 = 1) := by
  rw [strand_one]
  exact ⟨hx.1, hx.2, rfl, by cases down <;> simp⟩

/-! ### Strands that move sideways -/

/-- The strand from `(a, 0, 0)` to `(a + d, 0, 1)` whose height is its parameter: it is vertical
up to the height `1/3` and from the height `2/3` on; in between it moves sideways by `d` and
leaves the plane `y = 0`, reaching `y = e / 4` at the height `1/2`. -/
noncomputable def crossArc (a d e : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a + d * smoothStep t, e * (smoothStep t * (1 - smoothStep t)), t)

/-- A sideways strand is smooth. -/
theorem crossArc_contDiff (a d e : ℝ) : ContDiff ℝ ∞ (crossArc a d e) := by
  have h := smoothStep_contDiff
  exact (contDiff_const.add (contDiff_const.mul h)).prodMk
    ((contDiff_const.mul (h.mul (contDiff_const.sub h))).prodMk contDiff_id)

/-- The height of a point of a sideways strand is its parameter. -/
theorem crossArc_height (a d e t : ℝ) : (crossArc a d e t).2.2 = t :=
  rfl

/-- A sideways strand has non-zero velocity. -/
theorem crossArc_deriv_ne_zero (a d e t : ℝ) : deriv (crossArc a d e) t ≠ 0 := by
  have h := smoothStep_differentiableAt t
  change deriv (fun t => (a + d * smoothStep t, e * (smoothStep t * (1 - smoothStep t)), t)) t ≠ 0
  rw [deriv_triple (by fun_prop) (by fun_prop) (by fun_prop)]
  simp

/-- A sideways strand is injective. -/
theorem crossArc_injective (a d e : ℝ) (s t : ℝ) (h : crossArc a d e s = crossArc a d e t) :
    s = t :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h

/-- Up to the height `1/3` a sideways strand is the vertical segment over its foot. -/
theorem crossArc_of_le (a d e : ℝ) {t : ℝ} (h : t ≤ 1 / 3) : crossArc a d e t = (a, 0, t) := by
  simp [crossArc, smoothStep_of_le h]

/-- From the height `2/3` on a sideways strand is the vertical segment under its head. -/
theorem crossArc_of_ge (a d e : ℝ) {t : ℝ} (h : 2 / 3 ≤ t) :
    crossArc a d e t = (a + d, 0, t) := by
  simp [crossArc, smoothStep_of_ge h]

/-- The foot of a sideways strand. -/
theorem crossArc_zero (a d e : ℝ) : crossArc a d e 0 = (a, 0, 0) :=
  crossArc_of_le a d e (by norm_num)

/-- The head of a sideways strand. -/
theorem crossArc_one (a d e : ℝ) : crossArc a d e 1 = (a + d, 0, 1) :=
  crossArc_of_ge a d e (by norm_num)

/-- The middle point of a sideways strand. -/
theorem crossArc_half (a d e : ℝ) : crossArc a d e (1 / 2) = (a + d / 2, e / 4, 1 / 2) := by
  have h : smoothStep (1 / 2) = 1 / 2 := smoothStep_eq_half_iff.2 rfl
  simp only [crossArc, h, Prod.mk.injEq]
  refine ⟨by ring, by ring, trivial⟩

/-- Two sideways strands with different feet, different heads and different values of `e` are
disjoint. -/
theorem crossArc_ne {a d e a' d' e' : ℝ} (ha : a ≠ a') (hb : a + d ≠ a' + d') (he : e ≠ e')
    (s t : ℝ) : crossArc a d e s ≠ crossArc a' d' e' t := by
  intro h
  have hst : s = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  subst hst
  have hx : a + d * smoothStep s = a' + d' * smoothStep s := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hy : e * (smoothStep s * (1 - smoothStep s)) = e' * (smoothStep s * (1 - smoothStep s)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h0 : smoothStep s * (1 - smoothStep s) = 0 := by
    have : (e - e') * (smoothStep s * (1 - smoothStep s)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 he)
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rw [h1] at hx
    exact ha (by linarith)
  · have h2 : smoothStep s = 1 := by linarith
    rw [h2] at hx
    exact hb (by linarith)

/-- The velocity of a sideways strand at its middle point: it moves sideways at the rate `6 d`,
in a plane parallel to the plane `y = 0`. -/
theorem crossArc_hasDerivAt_half (a d e : ℝ) :
    HasDerivAt (crossArc a d e) (6 * d, 0, 1) (1 / 2) := by
  have hs := smoothStep_hasDerivAt_half
  have h12 : smoothStep (1 / 2) = 1 / 2 := smoothStep_eq_half_iff.2 rfl
  have hx : HasDerivAt (fun t => a + d * smoothStep t) (6 * d) (1 / 2) := by
    simpa [mul_comm] using (hs.const_mul d).const_add a
  have hy : HasDerivAt (fun t => e * (smoothStep t * (1 - smoothStep t))) 0 (1 / 2) := by
    have h1 : HasDerivAt (fun t => 1 - smoothStep t) (-6) (1 / 2) := by
      simpa using hs.const_sub 1
    have h2 := (hs.mul h1).const_mul e
    rw [h12] at h2
    have h3 : e * (6 * (1 - 1 / 2) + 1 / 2 * -6) = 0 := by norm_num
    rw [h3] at h2
    exact h2
  exact hx.prodMk (hy.prodMk (hasDerivAt_id _))

/-- The displacement of a sideways strand from the plane `y = 0` has the sign of `e`; it is
`e` times a quantity that is positive strictly between the heights `1/3` and `2/3`. -/
theorem smoothStep_mul_one_sub_nonneg (t : ℝ) : 0 ≤ smoothStep t * (1 - smoothStep t) :=
  mul_nonneg (smoothStep_nonneg t) (by linarith [smoothStep_le_one t])

/-- Strictly between the heights `1/3` and `2/3` a sideways strand with `e ≠ 0` is off the plane
`y = 0`. -/
theorem smoothStep_mul_one_sub_pos {t : ℝ} (h1 : 1 / 3 < t) (h2 : t < 2 / 3) :
    0 < smoothStep t * (1 - smoothStep t) := by
  have a : 0 < smoothStep t := by
    rcases (smoothStep_nonneg t).lt_or_eq with h | h
    · exact h
    · exact absurd (smoothStep_eq_zero_iff.1 h.symm) (not_le.2 h1)
  have b : smoothStep t < 1 := by
    rcases (smoothStep_le_one t).lt_or_eq with h | h
    · exact h
    · exact absurd (smoothStep_eq_one_iff.1 h) (not_le.2 h2)
  exact mul_pos a (by linarith)

/-- A point `a + d σ` with `0 ≤ σ ≤ 1` lies between bounds that hold for `a` and for `a + d`. -/
theorem add_mul_mem_Ioo {a d l u σ : ℝ} (ha : l < a) (hau : a < u) (hb : l < a + d)
    (hbu : a + d < u) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : l < a + d * σ ∧ a + d * σ < u := by
  have e1 : a + d * σ = (1 - σ) * a + σ * (a + d) := by ring
  have e2 : l = (1 - σ) * l + σ * l := by ring
  have e3 : u = (1 - σ) * u + σ * u := by ring
  rcases le_or_gt σ (1 / 2) with h | h
  · have p1 : (1 - σ) * l < (1 - σ) * a := mul_lt_mul_of_pos_left ha (by linarith)
    have p2 : σ * l ≤ σ * (a + d) := mul_le_mul_of_nonneg_left hb.le h0
    have p3 : (1 - σ) * a < (1 - σ) * u := mul_lt_mul_of_pos_left hau (by linarith)
    have p4 : σ * (a + d) ≤ σ * u := mul_le_mul_of_nonneg_left hbu.le h0
    constructor <;> linarith
  · have p1 : (1 - σ) * l ≤ (1 - σ) * a := mul_le_mul_of_nonneg_left ha.le (by linarith)
    have p2 : σ * l < σ * (a + d) := mul_lt_mul_of_pos_left hb (by linarith)
    have p3 : (1 - σ) * a ≤ (1 - σ) * u := mul_le_mul_of_nonneg_left hau.le (by linarith)
    have p4 : σ * (a + d) < σ * u := mul_lt_mul_of_pos_left hbu (by linarith)
    constructor <;> linarith

/-- Between its end points a sideways strand with `|e| ≤ 1` stays in the open box of width `w`
and height `1`, when its foot and its head lie strictly between `0` and `w`. -/
theorem crossArc_mem_box {a d e w : ℝ} (ha : 0 < a) (haw : a < w) (hb : 0 < a + d)
    (hbw : a + d < w) (he : |e| ≤ 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (crossArc a d e t).1 ∧ (crossArc a d e t).1 < w ∧ -1 < (crossArc a d e t).2.1 ∧
      (crossArc a d e t).2.1 < 1 ∧ 0 < (crossArc a d e t).2.2 ∧ (crossArc a d e t).2.2 < 1 := by
  have h0 := smoothStep_nonneg t
  have h1 := smoothStep_le_one t
  have hx := add_mul_mem_Ioo ha haw hb hbw h0 h1
  have hq : 0 ≤ smoothStep t * (1 - smoothStep t) := mul_nonneg h0 (by linarith)
  have hq1 : smoothStep t * (1 - smoothStep t) < 1 := by nlinarith
  have hy : |e * (smoothStep t * (1 - smoothStep t))| < 1 := by
    rw [abs_mul, abs_of_nonneg hq]
    calc |e| * (smoothStep t * (1 - smoothStep t)) ≤ 1 * (smoothStep t * (1 - smoothStep t)) :=
          mul_le_mul_of_nonneg_right he hq
      _ < 1 := by linarith
  have hy' := abs_lt.1 hy
  exact ⟨hx.1, hx.2, hy'.1, hy'.2, ht.1, ht.2⟩

/-- The two end points of a sideways strand lie on the lines `y = 0` of the bottom and top faces
of the box of width `w` and height `1`, when its foot and its head lie strictly between `0` and
`w`. -/
theorem crossArc_mem_ends {a d w : ℝ} (e : ℝ) (ha : 0 < a) (haw : a < w) (hb : 0 < a + d)
    (hbw : a + d < w) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    0 < (crossArc a d e t).1 ∧ (crossArc a d e t).1 < w ∧ (crossArc a d e t).2.1 = 0 ∧
      ((crossArc a d e t).2.2 = 0 ∨ (crossArc a d e t).2.2 = 1) := by
  rcases ht with rfl | rfl
  · rw [crossArc_zero]; exact ⟨ha, haw, rfl, Or.inl rfl⟩
  · rw [crossArc_one]; exact ⟨hb, hbw, rfl, Or.inr rfl⟩

/-! ### Arches -/

/-- The arch in the plane `y = 0` from `(a, 0, z₀)` to `(a + d, 0, z₀)`, where `z₀ = 0` for
`top = false` and `z₀ = 1` for `top = true`: it leaves its first foot vertically, turns once at
the height `1/2`, over the point `a + d / 2`, and arrives vertically at its second foot. -/
noncomputable def bendArc (a d : ℝ) (top : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a + d * smoothStep t, 0, if top then 1 - smoothHump t else smoothHump t)

/-- An arch is smooth. -/
theorem bendArc_contDiff (a d : ℝ) (top : Bool) : ContDiff ℝ ∞ (bendArc a d top) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => a + d * smoothStep t :=
    contDiff_const.add (contDiff_const.mul smoothStep_contDiff)
  cases top
  · exact h.prodMk (contDiff_const.prodMk smoothHump_contDiff)
  · exact h.prodMk (contDiff_const.prodMk (contDiff_const.sub smoothHump_contDiff))

/-- An arch of non-zero span has non-zero velocity. -/
theorem bendArc_deriv_ne_zero (a : ℝ) {d : ℝ} (hd : d ≠ 0) (top : Bool) (t : ℝ) :
    deriv (bendArc a d top) t ≠ 0 := by
  have hs := smoothStep_differentiableAt t
  have hh : DifferentiableAt ℝ smoothHump t := (smoothHump_hasDerivAt t).differentiableAt
  intro h0
  have key : deriv smoothStep t = 0 ∧ deriv smoothHump t = 0 := by
    cases top
    · change deriv (fun t => (a + d * smoothStep t, (0 : ℝ), smoothHump t)) t = 0 at h0
      rw [deriv_triple (by fun_prop) (by fun_prop) hh] at h0
      have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
      rw [deriv_const_add, deriv_const_mul _ hs] at hx
      exact ⟨(mul_eq_zero.1 hx).resolve_left hd, hz⟩
    · change deriv (fun t => (a + d * smoothStep t, (0 : ℝ), 1 - smoothHump t)) t = 0 at h0
      rw [deriv_triple (by fun_prop) (by fun_prop) (by fun_prop)] at h0
      have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hx hz
      rw [deriv_const_add, deriv_const_mul _ hs] at hx
      rw [deriv_const_sub] at hz
      exact ⟨(mul_eq_zero.1 hx).resolve_left hd, neg_eq_zero.1 hz⟩
  rcases deriv_smoothStep_or_smoothHump_ne_zero t with h | h
  · exact h key.1
  · exact h key.2

/-- An arch of non-zero span is injective. -/
theorem bendArc_injective (a : ℝ) {d : ℝ} (hd : d ≠ 0) (top : Bool) (s t : ℝ)
    (h : bendArc a d top s = bendArc a d top t) : s = t := by
  have hx : a + d * smoothStep s = a + d * smoothStep t := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  simp only [bendArc] at hz
  refine smoothStep_smoothHump_injective (mul_left_cancel₀ hd (by linarith)) ?_
  cases top
  · simpa using hz
  · simp only [if_true] at hz; linarith

/-- Up to the parameter `1/3` an arch is the vertical segment over its first foot. -/
theorem bendArc_of_le (a d : ℝ) (top : Bool) {t : ℝ} (h : t ≤ 1 / 3) :
    bendArc a d top t = (a, 0, if top then 1 - t else t) := by
  simp [bendArc, smoothStep_of_le h, smoothHump_of_le h]

/-- From the parameter `2/3` on an arch is the vertical segment over its second foot. -/
theorem bendArc_of_ge (a d : ℝ) (top : Bool) {t : ℝ} (h : 2 / 3 ≤ t) :
    bendArc a d top t = (a + d, 0, if top then t else 1 - t) := by
  cases top <;> simp [bendArc, smoothStep_of_ge h, smoothHump_of_ge h]

/-- The first foot of an arch. -/
theorem bendArc_zero (a d : ℝ) (top : Bool) :
    bendArc a d top 0 = (a, 0, if top then 1 else 0) := by
  rw [bendArc_of_le a d top (by norm_num)]; simp

/-- The second foot of an arch. -/
theorem bendArc_one (a d : ℝ) (top : Bool) :
    bendArc a d top 1 = (a + d, 0, if top then 1 else 0) := by
  rw [bendArc_of_ge a d top (by norm_num)]; simp

/-- The turning point of an arch. -/
theorem bendArc_half (a d : ℝ) (top : Bool) :
    bendArc a d top (1 / 2) = (a + d / 2, 0, 1 / 2) := by
  have h : smoothStep (1 / 2) = 1 / 2 := smoothStep_eq_half_iff.2 rfl
  have h' : smoothHump (1 / 2) = 1 / 2 := by simp [smoothHump]
  cases top <;> simp only [bendArc, h, h', Prod.mk.injEq] <;> norm_num <;> ring

/-- Between its feet an arch stays in the open box of width `w` and height `1`, when both feet
lie strictly between `0` and `w`. -/
theorem bendArc_mem_box {a d w : ℝ} (ha : 0 < a) (haw : a < w) (hb : 0 < a + d)
    (hbw : a + d < w) (top : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (bendArc a d top t).1 ∧ (bendArc a d top t).1 < w ∧ -1 < (bendArc a d top t).2.1 ∧
      (bendArc a d top t).2.1 < 1 ∧ 0 < (bendArc a d top t).2.2 ∧ (bendArc a d top t).2.2 < 1 := by
  have hx := add_mul_mem_Ioo ha haw hb hbw (smoothStep_nonneg t) (smoothStep_le_one t)
  have h2 := smoothHump_pos ht.1 ht.2
  have h3 := smoothHump_lt_one ht.1 ht.2
  cases top
  · exact ⟨hx.1, hx.2, by norm_num [bendArc], by norm_num [bendArc], by simpa [bendArc] using h2,
      by simpa [bendArc] using h3⟩
  · exact ⟨hx.1, hx.2, by norm_num [bendArc], by norm_num [bendArc], by simpa [bendArc] using h3,
      by simpa [bendArc] using h2⟩

/-- The two feet of an arch lie on the line `y = 0` of the bottom face (for `top = false`) or of
the top face (for `top = true`) of the box of width `w` and height `1`, when they lie strictly
between `0` and `w`. -/
theorem bendArc_mem_ends {a d w : ℝ} (ha : 0 < a) (haw : a < w) (hb : 0 < a + d)
    (hbw : a + d < w) (top : Bool) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    0 < (bendArc a d top t).1 ∧ (bendArc a d top t).1 < w ∧ (bendArc a d top t).2.1 = 0 ∧
      ((bendArc a d top t).2.2 = 0 ∨ (bendArc a d top t).2.2 = 1) := by
  rcases ht with rfl | rfl
  · rw [bendArc_zero]; exact ⟨ha, haw, rfl, by cases top <;> simp⟩
  · rw [bendArc_one]; exact ⟨hb, hbw, rfl, by cases top <;> simp⟩

/-! ### Coordinates of the velocity -/

/-- The `x`-coordinate of the velocity of a differentiable curve is the derivative of its
`x`-coordinate. -/
theorem deriv_fst {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t).1 = deriv (fun s => (γ s).1) t := by
  have h := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h.deriv.symm

/-- The `y`-coordinate of the velocity of a differentiable curve is the derivative of its
`y`-coordinate. -/
theorem deriv_snd_fst {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t).2.1 = deriv (fun s => (γ s).2.1) t := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h.deriv.symm

/-- The `z`-coordinate of the velocity of a differentiable curve is the derivative of its
`z`-coordinate. -/
theorem deriv_snd_snd {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t).2.2 = deriv (fun s => (γ s).2.2) t := by
  have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h.deriv.symm

/-- A function that vanishes at `a` and is positive just after `a` has non-negative derivative
at `a`. -/
theorem deriv_nonneg_of_pos_right {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f a) (ha : f a = 0) (hpos : ∀ t ∈ Ioo a b, 0 < f t) :
    0 ≤ deriv f a := by
  have h := hf.hasDerivAt.tendsto_slope_zero_right
  refine ge_of_tendsto h ?_
  have hmem : Ioo (0 : ℝ) (b - a) ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with t ht
  have h1 := hpos (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [ha, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.1.le) h1.le

/-- A function that vanishes at `b` and is positive just before `b` has non-positive derivative
at `b`. -/
theorem deriv_nonpos_of_pos_left {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableAt ℝ f b) (hb : f b = 0) (hpos : ∀ t ∈ Ioo a b, 0 < f t) :
    deriv f b ≤ 0 := by
  have h := hf.hasDerivAt.tendsto_slope_zero_left
  refine le_of_tendsto h ?_
  have hmem : Ioo (a - b) (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Iio 0) :=
    Ioo_mem_nhdsLT (by linarith)
  filter_upwards [hmem] with t ht
  have h1 := hpos (b + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hb, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht.2.le) h1.le

/-- At `0` the hump has slope `1`. -/
theorem deriv_smoothHump_zero : deriv smoothHump 0 = 1 := by
  have h : smoothHump =ᶠ[nhds 0] fun t => t := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    exact smoothHump_of_le (le_of_lt ht)
  rw [h.deriv_eq]
  exact deriv_id 0

/-- At `1` the hump has slope `-1`. -/
theorem deriv_smoothHump_one : deriv smoothHump 1 = -1 := by
  have h : smoothHump =ᶠ[nhds 1] fun t => 1 - t := by
    filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    exact smoothHump_of_ge (le_of_lt ht)
  rw [h.deriv_eq]
  simp

/-! ### Paths between curves -/

/-- The point at time `s` of a path from the curve `γ` to the curve `γ'`: every point moves along
the straight segment to the point of `γ'` with the same parameter, and in between its
`y`-coordinate `Y` is replaced by `(1 - κ) Y + κ e` with `κ = s (1 - s) t (1 - t)`, which pushes
the curve towards the plane `y = e`. -/
noncomputable def pushPath (e : ℝ) (γ γ' : ℝ → ℝ × ℝ × ℝ) (s t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - s) * (γ t).1 + s * (γ' t).1,
    (1 - s * (1 - s) * (t * (1 - t))) * ((1 - s) * (γ t).2.1 + s * (γ' t).2.1) +
      s * (1 - s) * (t * (1 - t)) * e,
    (1 - s) * (γ t).2.2 + s * (γ' t).2.2)

/-- The path is jointly smooth in the time and the parameter. -/
theorem pushPath_contDiff (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushPath e γ γ' p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγ.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ' p.2 := hγ'.comp contDiff_snd
  unfold pushPath
  fun_prop

/-- Each stage of the path is a smooth curve. -/
theorem pushPath_contDiff_right (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (s : ℝ) : ContDiff ℝ ∞ (pushPath e γ γ' s) :=
  (pushPath_contDiff e hγ hγ').comp (contDiff_const.prodMk contDiff_id)

/-- The path starts at the first curve. -/
theorem pushPath_zero (e : ℝ) (γ γ' : ℝ → ℝ × ℝ × ℝ) : pushPath e γ γ' 0 = γ := by
  funext t
  simp [pushPath]

/-- The path ends at the second curve. -/
theorem pushPath_one (e : ℝ) (γ γ' : ℝ → ℝ × ℝ × ℝ) : pushPath e γ γ' 1 = γ' := by
  funext t
  simp [pushPath]

/-- The initial point does not move along the path when the two curves start at the same
point. -/
theorem pushPath_apply_zero (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (h : γ 0 = γ' 0) (s : ℝ) :
    pushPath e γ γ' s 0 = γ 0 := by
  simp only [pushPath, ← h, mul_zero, zero_mul, sub_zero, one_mul, add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The final point does not move along the path when the two curves end at the same point. -/
theorem pushPath_apply_one (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (h : γ 1 = γ' 1) (s : ℝ) :
    pushPath e γ γ' s 1 = γ 1 := by
  simp only [pushPath, ← h, sub_self, mul_zero, zero_mul, sub_zero, one_mul, add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The amount by which the path pushes lies between `0` and `1/16`. -/
theorem pushPath_amount_mem {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ s * (1 - s) * (t * (1 - t)) ∧ s * (1 - s) * (t * (1 - t)) ≤ 1 / 16 := by
  have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
  have h2 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h3 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

/-- A point of the path lies in the open box of width `w` and height `h` when the points that
it joins do and `e` lies between `-1` and `1`. -/
theorem pushPath_mem_box {e w h : ℝ} (he : |e| ≤ 1) {γ γ' : ℝ → ℝ × ℝ × ℝ} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : 0 < (γ t).1 ∧ (γ t).1 < w ∧ -1 < (γ t).2.1 ∧ (γ t).2.1 < 1 ∧ 0 < (γ t).2.2 ∧
      (γ t).2.2 < h)
    (hγ' : 0 < (γ' t).1 ∧ (γ' t).1 < w ∧ -1 < (γ' t).2.1 ∧ (γ' t).2.1 < 1 ∧ 0 < (γ' t).2.2 ∧
      (γ' t).2.2 < h) :
    0 < (pushPath e γ γ' s t).1 ∧ (pushPath e γ γ' s t).1 < w ∧
      -1 < (pushPath e γ γ' s t).2.1 ∧ (pushPath e γ γ' s t).2.1 < 1 ∧
      0 < (pushPath e γ γ' s t).2.2 ∧ (pushPath e γ γ' s t).2.2 < h := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hγ
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hγ'
  obtain ⟨k0, k1⟩ := pushPath_amount_mem hs ht
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have s0 := hs.1
  have s1 : 0 ≤ 1 - s := by linarith [hs.2]
  have conv : ∀ {l u p q : ℝ}, l < p → p < u → l < q → q < u →
      l < (1 - s) * p + s * q ∧ (1 - s) * p + s * q < u := by
    intro l u p q hp hpu hq hqu
    rcases eq_or_lt_of_le s0 with h0 | h0
    · rw [← h0]; constructor <;> linarith
    · constructor <;> nlinarith
  obtain ⟨x1, x2⟩ := conv a1 a2 b1 b2
  obtain ⟨y1, y2⟩ := conv a3 a4 b3 b4
  obtain ⟨z1, z2⟩ := conv a5 a6 b5 b6
  refine ⟨x1, x2, ?_, ?_, z1, z2⟩
  · change -1 < (1 - s * (1 - s) * (t * (1 - t))) * ((1 - s) * (γ t).2.1 + s * (γ' t).2.1) +
      s * (1 - s) * (t * (1 - t)) * e
    nlinarith
  · change (1 - s * (1 - s) * (t * (1 - t))) * ((1 - s) * (γ t).2.1 + s * (γ' t).2.1) +
      s * (1 - s) * (t * (1 - t)) * e < 1
    nlinarith

/-- The `x`-coordinate of the velocity of a stage of the path. -/
theorem deriv_pushPath_fst (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (s t : ℝ) :
    (deriv (pushPath e γ γ' s) t).1 =
      (1 - s) * deriv (fun u => (γ u).1) t + s * deriv (fun u => (γ' u).1) t := by
  have hd : DifferentiableAt ℝ (pushPath e γ γ' s) t :=
    ((pushPath_contDiff_right e hγ hγ' s).differentiable (by simp)) t
  have h1 : DifferentiableAt ℝ (fun u => (γ u).1) t :=
    ((hγ.fst.differentiable (by simp)) t)
  have h2 : DifferentiableAt ℝ (fun u => (γ' u).1) t :=
    ((hγ'.fst.differentiable (by simp)) t)
  rw [deriv_fst hd]
  exact ((h1.hasDerivAt.const_mul (1 - s)).add (h2.hasDerivAt.const_mul s)).deriv

/-- The `z`-coordinate of the velocity of a stage of the path. -/
theorem deriv_pushPath_height (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (s t : ℝ) :
    (deriv (pushPath e γ γ' s) t).2.2 =
      (1 - s) * deriv (fun u => (γ u).2.2) t + s * deriv (fun u => (γ' u).2.2) t := by
  have hd : DifferentiableAt ℝ (pushPath e γ γ' s) t :=
    ((pushPath_contDiff_right e hγ hγ' s).differentiable (by simp)) t
  have h1 : DifferentiableAt ℝ (fun u => (γ u).2.2) t :=
    ((hγ.snd.snd.differentiable (by simp)) t)
  have h2 : DifferentiableAt ℝ (fun u => (γ' u).2.2) t :=
    ((hγ'.snd.snd.differentiable (by simp)) t)
  rw [deriv_snd_snd hd]
  exact ((h1.hasDerivAt.const_mul (1 - s)).add (h2.hasDerivAt.const_mul s)).deriv

/-- A differentiable function that is the identity on `[0, 1]` has derivative `1` at every point
of `[0, 1]`. -/
theorem deriv_eq_one_of_eqOn {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableAt ℝ f t) (h : ∀ u ∈ Icc (0 : ℝ) 1, f u = u) : deriv f t = 1 := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  rw [← hf.derivWithin hu, derivWithin_congr (f := fun u => u) h (h t ht)]
  exact derivWithin_id' t (Icc (0 : ℝ) 1) hu

/-- When both curves are parametrised by the height over `[0, 1]`, so is every stage of the path
between them. -/
theorem pushPath_height (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : (γ t).2.2 = t)
    (h' : (γ' t).2.2 = t) (s : ℝ) : (pushPath e γ γ' s t).2.2 = t := by
  change (1 - s) * (γ t).2.2 + s * (γ' t).2.2 = t
  rw [h, h']
  ring

/-- When both curves are parametrised by the height over `[0, 1]`, the stages of the path
between them have non-zero velocity there. -/
theorem pushPath_deriv_ne_zero_of_height (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (h : ∀ u ∈ Icc (0 : ℝ) 1, (γ u).2.2 = u)
    (h' : ∀ u ∈ Icc (0 : ℝ) 1, (γ' u).2.2 = u) (s : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (pushPath e γ γ' s) t ≠ 0 := by
  intro h0
  have hz := deriv_pushPath_height e hγ hγ' s t
  rw [h0, deriv_eq_one_of_eqOn ht ((hγ.snd.snd.differentiable (by simp)) t) h,
    deriv_eq_one_of_eqOn ht ((hγ'.snd.snd.differentiable (by simp)) t) h'] at hz
  have : ((0 : ℝ × ℝ × ℝ)).2.2 = 0 := rfl
  rw [this] at hz
  linarith

/-- Two paths that push towards opposite sides stay disjoint: if the curves `γ₀`, `γ₁` at the
start are disjoint, the curves `γ₀'`, `γ₁'` at the end are disjoint, the end points are shared
and distinct, and at both times the first curve is on the side of `e` of the second, then at
every time the stage of the first path does not meet the stage of the second at the same
parameter. -/
theorem pushPath_ne {e : ℝ} (he : e * e = 1) {γ₀ γ₁ γ₀' γ₁' : ℝ → ℝ × ℝ × ℝ} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : γ₀ 0 = γ₀' 0) (h1 : γ₀ 1 = γ₀' 1) (h0' : γ₁ 0 = γ₁' 0) (h1' : γ₁ 1 = γ₁' 1)
    (hne : γ₀ t ≠ γ₁ t) (hne' : γ₀' t ≠ γ₁' t)
    (hside : 0 ≤ e * ((γ₀ t).2.1 - (γ₁ t).2.1)) (hside' : 0 ≤ e * ((γ₀' t).2.1 - (γ₁' t).2.1)) :
    pushPath e γ₀ γ₀' s t ≠ pushPath (-e) γ₁ γ₁' s t := by
  rcases eq_or_lt_of_le hs.1 with hs0 | hs0
  · rw [← hs0, pushPath_zero, pushPath_zero]
    exact hne
  rcases eq_or_lt_of_le hs.2 with hs1 | hs1
  · rw [hs1, pushPath_one, pushPath_one]
    exact hne'
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · rw [← ht0, pushPath_apply_zero e h0, pushPath_apply_zero (-e) h0']
    rw [← ht0] at hne
    exact hne
  rcases eq_or_lt_of_le ht.2 with ht1 | ht1
  · rw [ht1, pushPath_apply_one e h1, pushPath_apply_one (-e) h1']
    rw [ht1] at hne
    exact hne
  intro h
  have hy : (1 - s * (1 - s) * (t * (1 - t))) * ((1 - s) * (γ₀ t).2.1 + s * (γ₀' t).2.1) +
      s * (1 - s) * (t * (1 - t)) * e =
    (1 - s * (1 - s) * (t * (1 - t))) * ((1 - s) * (γ₁ t).2.1 + s * (γ₁' t).2.1) +
      s * (1 - s) * (t * (1 - t)) * (-e) := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  obtain ⟨k0, k1⟩ := pushPath_amount_mem hs ht
  have kpos : 0 < s * (1 - s) * (t * (1 - t)) :=
    mul_pos (mul_pos hs0 (by linarith)) (mul_pos ht0 (by linarith))
  have hY : 0 ≤ (1 - s) * (e * ((γ₀ t).2.1 - (γ₁ t).2.1)) +
      s * (e * ((γ₀' t).2.1 - (γ₁' t).2.1)) :=
    add_nonneg (mul_nonneg (by linarith) hside) (mul_nonneg hs0.le hside')
  have key : (1 - s * (1 - s) * (t * (1 - t))) *
      ((1 - s) * (e * ((γ₀ t).2.1 - (γ₁ t).2.1)) + s * (e * ((γ₀' t).2.1 - (γ₁' t).2.1))) +
      2 * (s * (1 - s) * (t * (1 - t))) * (e * e) = 0 := by
    linear_combination e * hy
  rw [he] at key
  have : 0 ≤ (1 - s * (1 - s) * (t * (1 - t))) *
      ((1 - s) * (e * ((γ₀ t).2.1 - (γ₁ t).2.1)) + s * (e * ((γ₀' t).2.1 - (γ₁' t).2.1))) :=
    mul_nonneg (by linarith) hY
  linarith

/-- A stage of a path before its end is injective on `[0, 1]` when the `x`-coordinate increases
strictly along the first curve and weakly along the second. -/
theorem pushPath_injOn_of_fst (e : ℝ) {γ γ' : ℝ → ℝ × ℝ × ℝ}
    (hγ : StrictMonoOn (fun u => (γ u).1) (Icc (0 : ℝ) 1))
    (hγ' : MonotoneOn (fun u => (γ' u).1) (Icc (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : pushPath e γ γ' s t = pushPath e γ γ' s t') : t = t' := by
  have hx : (1 - s) * (γ t).1 + s * (γ' t).1 = (1 - s) * (γ t').1 + s * (γ' t').1 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have s1 : 0 < 1 - s := by linarith [hs.2]
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · have a := hγ ht ht' hlt
    have b := hγ' ht ht' hlt.le
    simp only at a b
    nlinarith [mul_lt_mul_of_pos_left a s1, mul_le_mul_of_nonneg_left b hs.1]
  · exact heq
  · have a := hγ ht' ht hgt
    have b := hγ' ht' ht hgt.le
    simp only at a b
    nlinarith [mul_lt_mul_of_pos_left a s1, mul_le_mul_of_nonneg_left b hs.1]

/-! ### Velocities of curves that are vertical near their ends -/

/-- A curve that, near the parameter `t`, runs along a vertical line with the height
`z + v * s` at the parameter `s` has the velocity `(0, 0, v)` at `t`. -/
theorem deriv_eq_of_eventually_vertical {γ : ℝ → ℝ × ℝ × ℝ} {t x y z v : ℝ}
    (h : ∀ᶠ s in nhds t, γ s = (x, y, z + v * s)) : deriv γ t = (0, 0, v) := by
  have h3 : HasDerivAt (fun s : ℝ => z + v * s) v t := by
    simpa using ((hasDerivAt_id t).const_mul v).const_add z
  have hd : HasDerivAt (fun s : ℝ => ((x, y, z + v * s) : ℝ × ℝ × ℝ)) (0, 0, v) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk h3)
  exact (Filter.EventuallyEq.deriv_eq h).trans hd.deriv

/-- Before the parameter `1/3` a sideways strand rises vertically at unit speed. -/
theorem deriv_crossArc_of_lt (a d e : ℝ) {t : ℝ} (h : t < 1 / 3) :
    deriv (crossArc a d e) t = (0, 0, 1) := by
  apply deriv_eq_of_eventually_vertical (x := a) (y := 0) (z := 0)
  filter_upwards [Iio_mem_nhds h] with s hs
  rw [crossArc_of_le a d e (le_of_lt hs)]
  simp

/-- After the parameter `2/3` a sideways strand rises vertically at unit speed. -/
theorem deriv_crossArc_of_gt (a d e : ℝ) {t : ℝ} (h : 2 / 3 < t) :
    deriv (crossArc a d e) t = (0, 0, 1) := by
  apply deriv_eq_of_eventually_vertical (x := a + d) (y := 0) (z := 0)
  filter_upwards [Ioi_mem_nhds h] with s hs
  rw [crossArc_of_ge a d e (le_of_lt hs)]
  simp

/-- Before the parameter `1/3` an arch leaves its first foot vertically at unit speed. -/
theorem deriv_bendArc_of_lt (a d : ℝ) (top : Bool) {t : ℝ} (h : t < 1 / 3) :
    deriv (bendArc a d top) t = (0, 0, if top then -1 else 1) := by
  cases top
  · apply deriv_eq_of_eventually_vertical (x := a) (y := 0) (z := 0)
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [bendArc_of_le a d false (le_of_lt hs)]
    simp
  · apply deriv_eq_of_eventually_vertical (x := a) (y := 0) (z := 1)
    filter_upwards [Iio_mem_nhds h] with s hs
    rw [bendArc_of_le a d true (le_of_lt hs)]
    simp [sub_eq_add_neg]

/-- After the parameter `2/3` an arch arrives at its second foot vertically at unit speed. -/
theorem deriv_bendArc_of_gt (a d : ℝ) (top : Bool) {t : ℝ} (h : 2 / 3 < t) :
    deriv (bendArc a d top) t = (0, 0, if top then 1 else -1) := by
  cases top
  · apply deriv_eq_of_eventually_vertical (x := a + d) (y := 0) (z := 1)
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [bendArc_of_ge a d false (le_of_lt hs)]
    simp [sub_eq_add_neg]
  · apply deriv_eq_of_eventually_vertical (x := a + d) (y := 0) (z := 0)
    filter_upwards [Ioi_mem_nhds h] with s hs
    rw [bendArc_of_ge a d true (le_of_lt hs)]
    simp

/-! ### A strand that moves sideways and back -/

/-- A strand between the heights `0` and `2` that moves sideways from `x = a` to `x = a + d`
below the height `1` and back above it, bulging both times towards the side of the sign of `e`:
a sideways strand followed by the opposite one. -/
noncomputable def turnArc (a d e : ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (a + d * (smoothStep (2 * t) - smoothStep (2 * t - 1)),
    e * (smoothStep (2 * t) * (1 - smoothStep (2 * t)) +
      smoothStep (2 * t - 1) * (1 - smoothStep (2 * t - 1))),
    2 * t)

/-- A strand that moves sideways and back is smooth. -/
theorem turnArc_contDiff (a d e : ℝ) : ContDiff ℝ ∞ (turnArc a d e) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (2 * t) :=
    smoothStep_contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (2 * t - 1) :=
    smoothStep_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  unfold turnArc
  fun_prop

/-- Up to the parameter `2/3` a strand that moves sideways and back is its first half, run at
double speed. -/
theorem turnArc_of_le (a d e : ℝ) {t : ℝ} (h : t ≤ 2 / 3) :
    turnArc a d e t = crossArc a d e (2 * t) := by
  have h0 : smoothStep (2 * t - 1) = 0 := smoothStep_of_le (by linarith)
  simp [turnArc, crossArc, h0]

/-- From the parameter `1/3` on a strand that moves sideways and back is its second half, the
opposite sideways strand moved up by `1` and run at double speed. -/
theorem turnArc_of_ge (a d e : ℝ) {t : ℝ} (h : 1 / 3 ≤ t) :
    turnArc a d e t = crossArc (a + d) (-d) e (2 * t - 1) + (0, 0, 1) := by
  have h1 : smoothStep (2 * t) = 1 := smoothStep_of_ge (by linarith)
  simp only [turnArc, crossArc, h1, sub_self, mul_zero, zero_add, Prod.mk_add_mk, add_zero,
    Prod.mk.injEq]
  refine ⟨by ring, trivial, by ring⟩

/-- The height along a strand that moves sideways and back. -/
theorem turnArc_height (a d e t : ℝ) : (turnArc a d e t).2.2 = 2 * t :=
  rfl

/-- The sideways displacement of a strand that moves sideways and back lies between `0` and
`1`. -/
theorem turnArc_shift_mem (t : ℝ) :
    0 ≤ smoothStep (2 * t) - smoothStep (2 * t - 1) ∧
      smoothStep (2 * t) - smoothStep (2 * t - 1) ≤ 1 := by
  have h1 := smoothStep_monotone (show 2 * t - 1 ≤ 2 * t by linarith)
  have h2 := smoothStep_le_one (2 * t)
  have h3 := smoothStep_nonneg (2 * t - 1)
  constructor <;> linarith

/-- A strand that moves sideways and back has non-zero velocity. -/
theorem turnArc_deriv_ne_zero (a d e t : ℝ) : deriv (turnArc a d e) t ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (turnArc a d e) t :=
    (turnArc_contDiff a d e).differentiable (by simp) t
  have hz := deriv_snd_snd hd
  rw [h0] at hz
  have h2 : deriv (fun s => (turnArc a d e s).2.2) t = 2 := by
    change deriv (fun s : ℝ => 2 * s) t = 2
    simp
  rw [h2] at hz
  have : ((0 : ℝ × ℝ × ℝ)).2.2 = 0 := rfl
  rw [this] at hz
  norm_num at hz

/-- A strand that moves sideways and back is injective. -/
theorem turnArc_injective (a d e : ℝ) (s t : ℝ) (h : turnArc a d e s = turnArc a d e t) :
    s = t := by
  have hz : 2 * s = 2 * t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  linarith

/-- Two strands that move sideways and back are disjoint when they start over different points,
reach different points at the middle height, and bulge towards opposite sides. -/
theorem turnArc_ne {a d e a' d' e' : ℝ} (ha : a ≠ a') (hb : a + d ≠ a' + d') (he : e ≠ e')
    (s t : ℝ) : turnArc a d e s ≠ turnArc a' d' e' t := by
  intro h
  have hst : s = t := by
    have hz : 2 * s = 2 * t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    linarith
  subst hst
  have hx : a + d * (smoothStep (2 * s) - smoothStep (2 * s - 1)) =
      a' + d' * (smoothStep (2 * s) - smoothStep (2 * s - 1)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have hy : e * (smoothStep (2 * s) * (1 - smoothStep (2 * s)) +
      smoothStep (2 * s - 1) * (1 - smoothStep (2 * s - 1))) =
      e' * (smoothStep (2 * s) * (1 - smoothStep (2 * s)) +
        smoothStep (2 * s - 1) * (1 - smoothStep (2 * s - 1))) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have n1 := smoothStep_mul_one_sub_nonneg (2 * s)
  have n2 := smoothStep_mul_one_sub_nonneg (2 * s - 1)
  have hsum : smoothStep (2 * s) * (1 - smoothStep (2 * s)) +
      smoothStep (2 * s - 1) * (1 - smoothStep (2 * s - 1)) = 0 := by
    have : (e - e') * (smoothStep (2 * s) * (1 - smoothStep (2 * s)) +
        smoothStep (2 * s - 1) * (1 - smoothStep (2 * s - 1))) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) he
    · exact h1
  have z1 : smoothStep (2 * s) * (1 - smoothStep (2 * s)) = 0 := by linarith
  have z2 : smoothStep (2 * s - 1) * (1 - smoothStep (2 * s - 1)) = 0 := by linarith
  rcases mul_eq_zero.1 z1 with u | u
  · -- below the first move: both steps vanish
    have u' : smoothStep (2 * s - 1) = 0 := by
      have := smoothStep_monotone (show 2 * s - 1 ≤ 2 * s by linarith)
      linarith [smoothStep_nonneg (2 * s - 1)]
    rw [u, u'] at hx
    exact ha (by linarith)
  · have u1 : smoothStep (2 * s) = 1 := by linarith
    rcases mul_eq_zero.1 z2 with v | v
    · rw [u1, v] at hx
      exact hb (by linarith)
    · have v1 : smoothStep (2 * s - 1) = 1 := by linarith
      rw [u1, v1] at hx
      exact ha (by linarith)

/-- The foot of a strand that moves sideways and back. -/
theorem turnArc_zero (a d e : ℝ) : turnArc a d e 0 = (a, 0, 0) := by
  rw [turnArc_of_le a d e (by norm_num), mul_zero, crossArc_zero]

/-- The head of a strand that moves sideways and back stands over its foot. -/
theorem turnArc_one (a d e : ℝ) : turnArc a d e 1 = (a, 0, 2) := by
  rw [turnArc_of_ge a d e (by norm_num)]
  have : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  rw [this, crossArc_one]
  simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  refine ⟨by ring, trivial, by norm_num⟩

/-- Between its end points a strand that moves sideways and back lies in the open box of width
`w` and height `2`, when its foot and its turning point lie over points strictly between `0`
and `w` and `e` lies between `-1` and `1`. -/
theorem turnArc_mem_box {a d e w : ℝ} (ha : 0 < a) (haw : a < w) (hb : 0 < a + d)
    (hbw : a + d < w) (he : |e| ≤ 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (turnArc a d e t).1 ∧ (turnArc a d e t).1 < w ∧ -1 < (turnArc a d e t).2.1 ∧
      (turnArc a d e t).2.1 < 1 ∧ 0 < (turnArc a d e t).2.2 ∧ (turnArc a d e t).2.2 < 2 := by
  obtain ⟨b0, b1⟩ := turnArc_shift_mem t
  have hx := add_mul_mem_Ioo ha haw hb hbw b0 b1
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have n1 := smoothStep_mul_one_sub_nonneg (2 * t)
  have n2 := smoothStep_mul_one_sub_nonneg (2 * t - 1)
  have m1 : smoothStep (2 * t) * (1 - smoothStep (2 * t)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (smoothStep (2 * t) - 1 / 2)]
  have m2 : smoothStep (2 * t - 1) * (1 - smoothStep (2 * t - 1)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (smoothStep (2 * t - 1) - 1 / 2)]
  refine ⟨hx.1, hx.2, ?_, ?_, ?_, ?_⟩
  · change -1 < e * (smoothStep (2 * t) * (1 - smoothStep (2 * t)) +
      smoothStep (2 * t - 1) * (1 - smoothStep (2 * t - 1)))
    nlinarith
  · change e * (smoothStep (2 * t) * (1 - smoothStep (2 * t)) +
      smoothStep (2 * t - 1) * (1 - smoothStep (2 * t - 1))) < 1
    nlinarith
  · change 0 < 2 * t
    linarith [ht.1]
  · change 2 * t < 2
    linarith [ht.2]

/-- The velocity of a strand that moves sideways and back, on its first half. -/
theorem deriv_turnArc_of_lt (a d e : ℝ) {t : ℝ} (h : t < 2 / 3) :
    deriv (turnArc a d e) t = deriv (fun u => crossArc a d e (2 * u + 0)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Iio_mem_nhds h] with u hu
  rw [turnArc_of_le a d e (le_of_lt hu), add_zero]

/-- The velocity of a strand that moves sideways and back, on its second half. -/
theorem deriv_turnArc_of_gt (a d e : ℝ) {t : ℝ} (h : 1 / 3 < t) :
    deriv (turnArc a d e) t =
      deriv (fun u => (fun v => crossArc (a + d) (-d) e v + (0, 0, 1)) (2 * u + -1)) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds h] with u hu
  rw [turnArc_of_ge a d e (le_of_lt hu)]
  rfl

end TangleB.Curve
