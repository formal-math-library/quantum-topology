import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.LineJumps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Swing

/-!
# A meridian and the horizontal line under a top

Let the link meet the plane across the first axis in a top at the height `4 * M` and, otherwise,
only in points of norm at most `M / 2` outside a vertical strip around the top. Then the meridian
given by the edges of the strip can be moved, off the link, to the horizontal line at the height
`2 * M`, through paths of pairs that are linear in the time.

## Main definitions

* `SphereTurn.rolledLine`, `SphereTurn.IsAroundTop`.

## Main results

* `ClarkMorrisonWalker.isForgotten_meridianLoop_iff_rolledLine`.
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition sin cos)
open scoped Real

namespace Canon

open SphereTurn SphereIsotopy

namespace SphereTurn

/-- The line over `q` rolled about the first axis by the angle `θ`. -/
def rolledLine (θ : ℝ) (q : ℝ × ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  homPoint (Link.roll θ (vertVector q (π * smoothTransition s))) (sin (π * smoothTransition s))

theorem rolledLine_zero (q : ℝ × ℝ) : rolledLine 0 q = lineLoop q := by
  funext s
  simp only [rolledLine, Link.roll_zero]
  rfl

theorem sin_pi_smoothTransition_nonneg (x : ℝ) : 0 ≤ sin (π * smoothTransition x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (smoothTransition.nonneg x))
    (mul_le_of_le_one_right Real.pi_pos.le (smoothTransition.le_one x))

theorem sin_pi_smoothTransition_eq_zero {x : ℝ} :
    sin (π * smoothTransition x) = 0 ↔ x ≤ 0 ∨ 1 ≤ x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hx
    simp only [not_or, not_le] at hx
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (smoothTransition.pos_of_pos hx.1))
      (mul_lt_of_lt_one_right Real.pi_pos (smoothTransition.lt_one_of_lt_one hx.2))).ne' h
  · rcases h with h | h
    · simp [smoothTransition.zero_of_nonpos h]
    · simp [smoothTransition.one_of_one_le h]

/-- The weight of the meridian as a path of pairs. -/
def meridianWeight (s : ℝ) : ℝ :=
  sin (π * smoothTransition (2 * s)) + sin (π * smoothTransition (2 - 2 * s))

/-- The part of the meridian along the second axis, as a path of pairs. -/
def meridianSide (a b s : ℝ) : ℝ :=
  a * sin (π * smoothTransition (2 * s)) + b * sin (π * smoothTransition (2 - 2 * s))

/-- The vertical part of the meridian, as a path of pairs. -/
def meridianHeight (s : ℝ) : ℝ :=
  cos (π * smoothTransition (2 * s)) + cos (π * smoothTransition (2 - 2 * s)) + 1

theorem meridianWeight_nonneg (s : ℝ) : 0 ≤ meridianWeight s :=
  add_nonneg (sin_pi_smoothTransition_nonneg _) (sin_pi_smoothTransition_nonneg _)

theorem meridianLoop_zero_eq (a b s : ℝ) :
    meridianLoop 0 a b s =
      homPoint !₂[0, meridianSide a b s, meridianHeight s] (meridianWeight s) := by
  rw [meridianLoop, joinLoops]
  split_ifs with h
  · have h' : smoothTransition (2 - 2 * s) = 1 := smoothTransition.one_of_one_le (by linarith)
    simp [lineLoop, vertPoint, vertVector, meridianWeight, meridianSide, meridianHeight, h',
      mul_comm a]
  · have h' : smoothTransition (2 * s) = 1 := smoothTransition.one_of_one_le (by linarith)
    rw [show 1 - (2 * s - 1) = 2 - 2 * s by ring]
    simp [lineLoop, vertPoint, vertVector, meridianWeight, meridianSide, meridianHeight, h',
      mul_comm b]

end SphereTurn

/-- Above the level `H` outside the strip, or below it inside the strip: a pair of the point
`(0, Y, Z)` and the weight `w`. -/
def SphereTurn.IsAroundTop (H a b Y Z w : ℝ) : Prop :=
  H * w ≤ Z ∧ (Y ≤ a * w ∨ b * w ≤ Y) ∨ Z ≤ H * w ∧ a * w ≤ Y ∧ Y ≤ b * w

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link} {M a b : ℝ}

/-- Paths of pairs around the top give loops off the link. -/
theorem isPairLoopOff_of_isAroundTop (hM : 0 < M) (ha : a < 0) (hb : 0 < b)
    (hA : ∀ i t, A.curve i t 0 = 0 → A.curve i t = !₂[0, 0, 4 * M] ∨
      (‖A.curve i t‖ ≤ M / 2 ∧ A.curve i t 1 ∉ Icc a b))
    {Y Z w : ℝ → ℝ} (hne : ∀ s, Y s ≠ 0 ∨ Z s ≠ 0 ∨ w s ≠ 0)
    (hw : ∀ s, s ≤ 0 ∨ 1 ≤ s → w s = 0)
    (h : ∀ s, 0 ≤ w s ∧ IsAroundTop (2 * M) a b (Y s) (Z s) (w s)) :
    A.IsPairLoopOff (fun s => !₂[0, Y s, Z s]) w where
  ne_zero s := by
    rcases hne s with h' | h' | h'
    · exact .inl fun e => h' (by simpa using congrArg (fun v => v 1) e)
    · exact .inl fun e => h' (by simpa using congrArg (fun v => v 2) e)
    · exact .inr h'
  eq_zero := hw
  ne_curve s hs i t e := by
    have hpos : 0 < w s := (h s).1.lt_of_ne' hs
    have e₀ : A.curve i t 0 = 0 := by simpa using congrArg (fun v => v 0) e
    have e₁ : Y s = w s * A.curve i t 1 := by
      rw [e]
      simp [mul_inv_cancel_left₀ hs]
    have e₂ : Z s = w s * A.curve i t 2 := by
      rw [e]
      simp [mul_inv_cancel_left₀ hs]
    have hT := (h s).2
    rw [IsAroundTop, e₁, e₂, mul_comm (2 * M), mul_comm a, mul_comm b] at hT
    simp only [mul_le_mul_iff_right₀ hpos] at hT
    rcases hA i t e₀ with hp | ⟨hn, hy⟩
    · simp only [hp, Matrix.cons_val_one, Matrix.cons_val] at hT
      rcases hT with ⟨-, h' | h'⟩ | ⟨h', -⟩ <;> linarith
    · have h2 := (abs_le.1 ((PiLp.norm_apply_le (A.curve i t) 2).trans hn)).2
      rcases hT with ⟨h', -⟩ | ⟨-, h'⟩
      · linarith
      · exact hy h'

/-- The meridian of the strip is forgotten with the horizontal line under the top. -/
theorem isForgotten_meridianLoop_iff_rolledLine (hM : 0 < M) (ha : a < 0) (hb : 0 < b)
    (hA : ∀ i t, A.curve i t 0 = 0 → A.curve i t = !₂[0, 0, 4 * M] ∨
      (‖A.curve i t‖ ≤ M / 2 ∧ A.curve i t 1 ∉ Icc a b)) :
    IsForgotten cls A (meridianLoop 0 a b) ↔
      IsForgotten cls A (rolledLine (π / 2) (0, 2 * M)) := by
  let φA : ℝ → ℝ := fun s =>
    cos (π * smoothTransition (2 * s)) - 2 * M * sin (π * smoothTransition (2 * s))
  let φB : ℝ → ℝ := fun s =>
    cos (π * smoothTransition (2 - 2 * s)) - 2 * M * sin (π * smoothTransition (2 - 2 * s))
  let φ : ℝ → ℝ := fun s => φA s + φB s + 1
  let Y₁ : ℝ → ℝ → ℝ := fun x s =>
    meridianSide a b s + x * (max (φB s) 0 - max (φA s) 0)
  let w₁ : ℝ → ℝ → ℝ := fun x s => meridianWeight s + x * max (-φ s) 0
  let Z₁ : ℝ → ℝ → ℝ := fun x s => (1 - x) * φ s + 2 * M * w₁ x s
  let α : ℝ → ℝ := fun s => π * smoothTransition s
  let Y₂ : ℝ → ℝ → ℝ := fun x s => (1 - x) * Y₁ 1 s + x * -cos (α s)
  let w₂ : ℝ → ℝ → ℝ := fun x s => (1 - x) * w₁ 1 s + x * sin (α s)
  have hsA := fun s => sin_pi_smoothTransition_nonneg (2 * s)
  have hsB := fun s => sin_pi_smoothTransition_nonneg (2 - 2 * s)
  have hm0 := meridianWeight_nonneg
  -- the values at the ends
  have hstart : ∀ s, s ≤ 0 → φA s = 1 ∧ φB s = -1 ∧ meridianSide a b s = 0 ∧
      meridianWeight s = 0 := fun s hs => by
    have h₁ : smoothTransition (2 * s) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have h₂ : smoothTransition (2 - 2 * s) = 1 := smoothTransition.one_of_one_le (by linarith)
    simp [φA, φB, meridianSide, meridianWeight, h₁, h₂]
  have hend : ∀ s, 1 ≤ s → φA s = -1 ∧ φB s = 1 ∧ meridianSide a b s = 0 ∧
      meridianWeight s = 0 := fun s hs => by
    have h₁ : smoothTransition (2 * s) = 1 := smoothTransition.one_of_one_le (by linarith)
    have h₂ : smoothTransition (2 - 2 * s) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp [φA, φB, meridianSide, meridianWeight, h₁, h₂]
  have hmid : ∀ s, meridianWeight s = 0 → s ≤ 0 ∨ 1 ≤ s ∨ φ s = -1 := fun s h => by
    have hA0 := sin_pi_smoothTransition_eq_zero.1
      (le_antisymm (by rw [meridianWeight] at h; linarith [hsB s]) (hsA s))
    have hB0 := sin_pi_smoothTransition_eq_zero.1
      (le_antisymm (by rw [meridianWeight] at h; linarith [hsA s]) (hsB s))
    rcases le_or_gt s 0 with hs | hs
    · exact .inl hs
    rcases le_or_gt 1 s with hs' | hs'
    · exact .inr (.inl hs')
    have h₁ : 1 ≤ 2 * s := hA0.resolve_left (by linarith)
    have h₂ : 1 ≤ 2 - 2 * s := hB0.resolve_left (by linarith)
    refine .inr (.inr ?_)
    simp [φ, φA, φB, smoothTransition.one_of_one_le h₁, smoothTransition.one_of_one_le h₂]
  have hw0 : ∀ x s, s ≤ 0 ∨ 1 ≤ s → w₁ x s = 0 := fun x s hs => by
    rcases hs with hs | hs
    · obtain ⟨e₁, e₂, -, e₄⟩ := hstart s hs
      simp [w₁, φ, e₁, e₂, e₄]
    · obtain ⟨e₁, e₂, -, e₄⟩ := hend s hs
      simp [w₁, φ, e₁, e₂, e₄]
  -- the sides
  have hside : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s, 0 ≤ w₁ x s ∧
      IsAroundTop (2 * M) a b (Y₁ x s) (Z₁ x s) (w₁ x s) := fun x hx s => by
    have hw : 0 ≤ w₁ x s := add_nonneg (hm0 s) (mul_nonneg hx.1 (le_max_right _ _))
    refine ⟨hw, ?_⟩
    rcases le_total s (1 / 2) with hs | hs
    · have h₂ : smoothTransition (2 - 2 * s) = 1 := smoothTransition.one_of_one_le (by linarith)
      have hB : φB s = -1 := by simp [φB, h₂]
      have hS : meridianSide a b s = a * meridianWeight s := by
        simp [meridianSide, meridianWeight, h₂]
      simp only [Y₁, Z₁, w₁, φ, hB, hS, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num),
        neg_add_cancel_right]
      rcases le_total 0 (φA s) with hA' | hA'
      · rw [max_eq_left hA', max_eq_right (show -φA s ≤ 0 by linarith)]
        exact .inl ⟨by nlinarith [hx.2], .inl (by nlinarith [hx.1])⟩
      · rw [max_eq_right hA', max_eq_left (show 0 ≤ -φA s by linarith)]
        exact .inr ⟨by nlinarith [hx.2], by nlinarith [mul_nonneg hx.1 (neg_nonneg.2 hA')],
          by nlinarith [mul_nonneg hb.le (mul_nonneg hx.1 (neg_nonneg.2 hA')), hm0 s]⟩
    · have h₁ : smoothTransition (2 * s) = 1 := smoothTransition.one_of_one_le (by linarith)
      have hA' : φA s = -1 := by simp [φA, h₁]
      have hS : meridianSide a b s = b * meridianWeight s := by
        simp [meridianSide, meridianWeight, h₁]
      simp only [Y₁, Z₁, w₁, φ, hA', hS, max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num),
        show -1 + φB s + 1 = φB s by ring]
      rcases le_total 0 (φB s) with hB | hB
      · rw [max_eq_left hB, max_eq_right (show -φB s ≤ 0 by linarith)]
        exact .inl ⟨by nlinarith [hx.2], .inr (by nlinarith [hx.1])⟩
      · rw [max_eq_right hB, max_eq_left (show 0 ≤ -φB s by linarith)]
        exact .inr ⟨by nlinarith [hx.2],
          by nlinarith [mul_nonneg (neg_nonneg.2 ha.le) (mul_nonneg hx.1 (neg_nonneg.2 hB)), hm0 s],
          by nlinarith [mul_nonneg hb.le (mul_nonneg hx.1 (neg_nonneg.2 hB))]⟩
  have hYends : ∀ s, (s ≤ 0 → Y₁ 1 s = -1) ∧ (1 ≤ s → Y₁ 1 s = 1) := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · obtain ⟨e₁, e₂, e₃, -⟩ := hstart s hs
      simp [Y₁, e₁, e₂, e₃]
    · obtain ⟨e₁, e₂, e₃, -⟩ := hend s hs
      simp [Y₁, e₁, e₂, e₃]
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1,
      A.IsPairLoopOff (fun s => !₂[0, Y₁ x s, Z₁ x s]) (w₁ x) := fun x hx =>
    isPairLoopOff_of_isAroundTop hM ha hb hA (fun s => by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨eY, eZ, ew⟩ := hcon
      have hm : meridianWeight s = 0 := by
        simp only [w₁] at ew
        linarith [hm0 s, mul_nonneg hx.1 (le_max_right (-φ s) 0)]
      simp only [Z₁, ew, mul_zero, add_zero] at eZ
      rcases hmid s hm with hs | hs | hs
      · obtain ⟨e₁, e₂, e₃, -⟩ := hstart s hs
        simp [Y₁, φ, e₁, e₂, e₃] at eY eZ
        linarith
      · obtain ⟨e₁, e₂, e₃, -⟩ := hend s hs
        simp [Y₁, φ, e₁, e₂, e₃] at eY eZ
        linarith
      · simp only [w₁, hm, hs, zero_add, neg_neg, max_eq_left zero_le_one, mul_one] at ew
        simp [ew, hs] at eZ) (hw0 x) (hside x hx)
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1,
      A.IsPairLoopOff (fun s => !₂[0, Y₂ x s, 2 * M * w₂ x s]) (w₂ x) := fun x hx =>
    isPairLoopOff_of_isAroundTop hM ha hb hA (fun s => by
      by_contra hcon
      simp only [not_or, not_not] at hcon
      obtain ⟨eY, -, ew⟩ := hcon
      have hsin := sin_pi_smoothTransition_nonneg s
      have h₁ := (hside 1 ⟨zero_le_one, le_rfl⟩ s).1
      simp only [w₂, α] at ew
      have hs : s ≤ 0 ∨ 1 ≤ s := by
        rcases hx.1.lt_or_eq with hx0 | rfl
        · refine sin_pi_smoothTransition_eq_zero.1 ?_
          nlinarith [mul_nonneg (sub_nonneg.2 hx.2) h₁]
        · simp only [w₁, sub_zero, one_mul, zero_mul, add_zero] at ew
          rcases hmid s (by linarith [hm0 s, le_max_right (-φ s) 0]) with h' | h' | h'
          · exact .inl h'
          · exact .inr h'
          · rw [h', neg_neg, max_eq_left zero_le_one] at ew
            linarith [hm0 s]
      rcases hs with hs | hs
      · simp [Y₂, α, (hYends s).1 hs, smoothTransition.zero_of_nonpos hs] at eY
        linarith
      · simp [Y₂, α, (hYends s).2 hs, smoothTransition.one_of_one_le hs] at eY)
      (fun s hs => by simp [w₂, α, hw0 1 s hs, sin_pi_smoothTransition_eq_zero.2 hs])
      fun s => by
        refine ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hx.2) (hside 1 ⟨zero_le_one, le_rfl⟩ s).1)
          (mul_nonneg hx.1 (sin_pi_smoothTransition_nonneg s)), ?_⟩
        by_cases h' : Y₂ x s ≤ a * w₂ x s ∨ b * w₂ x s ≤ Y₂ x s
        · exact .inl ⟨le_rfl, h'⟩
        · simp only [not_or, not_le] at h'
          exact .inr ⟨le_rfl, h'.1.le, h'.2.le⟩
  have hT : Continuous fun z : ℝ × ℝ => π * smoothTransition (2 * z.2) :=
    continuous_const.mul (smoothTransition.continuous.comp (continuous_const.mul continuous_snd))
  have hT' : Continuous fun z : ℝ × ℝ => π * smoothTransition (2 - 2 * z.2) :=
    continuous_const.mul (smoothTransition.continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_snd)))
  have hT'' : Continuous fun z : ℝ × ℝ => π * smoothTransition z.2 :=
    continuous_const.mul (smoothTransition.continuous.comp continuous_snd)
  have k1 := isForgotten_iff_of_pairs (cls := cls) (Y := fun x s => !₂[0, Y₁ x s, Z₁ x s])
    (w := w₁) ?_ ?_ h1
  rotate_left
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp [Y₁, Z₁, w₁, φ, φA, φB, meridianSide, meridianWeight] <;> fun_prop
  · simp only [uncurry_def, w₁, φ, φA, φB, meridianWeight]
    fun_prop
  have k2 := isForgotten_iff_of_pairs (cls := cls) (Y := fun x s => !₂[0, Y₂ x s, 2 * M * w₂ x s])
    (w := w₂) ?_ ?_ h2
  rotate_left
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;>
      simp [Y₂, w₂, α, Y₁, w₁, φ, φA, φB, meridianSide, meridianWeight] <;> fun_prop
  · simp only [uncurry_def, w₂, α, w₁, φ, φA, φB, meridianWeight]
    fun_prop
  have e0 : meridianLoop 0 a b = fun s => homPoint !₂[0, Y₁ 0 s, Z₁ 0 s] (w₁ 0 s) := by
    funext s
    simp [meridianLoop_zero_eq, Y₁, Z₁, w₁, φ, φA, φB, meridianHeight, meridianWeight]
    ring_nf
  have e1 : (fun s => homPoint !₂[0, Y₁ 1 s, Z₁ 1 s] (w₁ 1 s)) =
      fun s => homPoint !₂[0, Y₂ 0 s, 2 * M * w₂ 0 s] (w₂ 0 s) := by
    funext s
    simp [Z₁, Y₂, w₂]
  have e2 : (fun s => homPoint !₂[0, Y₂ 1 s, 2 * M * w₂ 1 s] (w₂ 1 s)) =
      rolledLine (π / 2) (0, 2 * M) := by
    funext s
    simp [rolledLine, Y₂, w₂, α, Link.roll, vertVector, mul_comm]
  rw [e0, k1, e1, k2, e2]

end ClarkMorrisonWalker

end Canon

end
