/-
The trivial state of a node of a clasper: the three components in layers.
-/
import Canon.Lemmas.Knot.TubeIsotopyExtension
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SlotSqueeze

/-!
# The three components at a node in layers

In the trivial state of a node the three components keep their shadow and lie in layers, the slot
`0` on top and the slot `2` at the bottom: the standard solid tori are lifted inside `8/5`.  The
layers come apart: each component is squeezed into its slot and let down.  The isotopy is
supported in a compact part of the chart domain of the node, off the clasped solid tori.

## Main definitions

* `SkeinStructure.NullType.layeredTube k`: the solid torus at the slot `k` in the trivial state.

## Main results

* `SkeinStructure.NullType.exists_squeeze`: the ambient isotopy onto the squeezed solid tori.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- Inside `8/5` the height is raised by `l`, beyond `17/10` not at all. -/
def liftHeight (l : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + l * smoothTransition (10 * (17 / 10 - p.2.re)), p.2)

/-- The lift is smooth, also in the amount. -/
theorem contDiff_liftHeight : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => liftHeight q.1 q.2 :=
  ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub
      (Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))))))).prodMk
    (contDiff_snd.comp contDiff_snd)

/-- The Jacobian of the lift is positive. -/
theorem det_fderiv_liftHeight_pos (l : ℝ) (p : ℝ × ℂ) :
    0 < (fderiv ℝ (liftHeight l) p).det := by
  have hre := Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have hσ : HasDerivAt (fun x : ℝ => l * smoothTransition (10 * (17 / 10 - x)))
      (deriv (fun x : ℝ => l * smoothTransition (10 * (17 / 10 - x))) p.2.re) p.2.re := by
    refine DifferentiableAt.hasDerivAt ((differentiableAt_const _).mul ?_)
    exact ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).comp _
      ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id))
  have h : HasFDerivAt (liftHeight l) _ p :=
    (hasFDerivAt_fst.add (hσ.comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.re) p hre)).prodMk
      hasFDerivAt_snd
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]

/-- The lift is injective. -/
theorem injective_liftHeight (l : ℝ) : Function.Injective (liftHeight l) := by
  intro p q h
  have h2 : p.2 = q.2 := (congrArg Prod.snd h :)
  have h1 : p.1 + l * smoothTransition (10 * (17 / 10 - p.2.re)) =
      q.1 + l * smoothTransition (10 * (17 / 10 - q.2.re)) := (congrArg Prod.fst h :)
  rw [h2] at h1
  exact Prod.ext (add_right_cancel h1) h2

/-- Beyond `17/10` lift and squeeze move nothing. -/
theorem liftHeight_slotSqueeze_of_le (l s : ℝ) {p : ℝ × ℂ} (h : 17 / 10 ≤ p.2.re) :
    liftHeight l (slotSqueeze s p) = p := by
  rw [slotSqueeze_of_le s h, liftHeight, smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The symmetries of the band are smooth. -/
theorem contDiff_stdFlip (b : Bool) : ContDiff ℝ ∞ (stdFlip b) := by
  cases b
  · have e : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := by
      funext p; simp [stdFlip]
    rw [e]
    exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  · have e : stdFlip true = fun p : ℝ × ℂ => (-p.1, (26 / 5 : ℂ) - Complex.conjCLE p.2) := by
      funext p; simp [stdFlip]
    rw [e]
    exact contDiff_fst.neg.prodMk (contDiff_const.sub (Complex.conjCLE.contDiff.comp contDiff_snd))

/-- The rotations to the slots have Jacobian `1`. -/
theorem det_fderiv_slotRot (k : Fin 3) (p : ℝ × ℂ) : (fderiv ℝ (slotRot k) p).det = 1 := by
  let R : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ (slotDir k)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  rw [show slotRot k = R from rfl, R.fderiv, ContinuousLinearMap.det]
  have e : (R : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id (Algebra.lmul ℝ ℂ (slotDir k)) := by
    refine LinearMap.ext fun q => ?_
    simp [R]
  rw [e, LinearMap.det_prodMap, LinearMap.det_id, ← Algebra.norm_apply,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, norm_slotDir]
  norm_num

/-- The lifted and squeezed point of the standard solid torus. -/
def movedTube (l s : ℝ) (q : ℝ × ℂ) : ℝ × ℂ := liftHeight l (slotSqueeze s (stdTube q))

/-- Bounds for the standard solid torus of radius `2`. -/
theorem stdTube_bounds (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |(stdTube (t, w)).1| ≤ 7 / 20 ∧ -(11 / 10) ≤ (stdTube (t, w)).2.re ∧
      (stdTube (t, w)).2.re ≤ 31 / 10 ∧ |(stdTube (t, w)).2.im| ≤ 21 / 10 := by
  obtain ⟨hρ1, hρ2, him⟩ := stdTube_radius_mem hw
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  rw [abs_le] at him
  rw [a1, a2, a3, abs_le, abs_le]
  have := Real.sin_le_one (3 * t)
  have := Real.neg_one_le_sin (3 * t)
  have := Real.sin_le_one t
  have := Real.neg_one_le_sin t
  have := Real.cos_le_one t
  have := Real.neg_one_le_cos t
  refine ⟨⟨by linarith, by linarith⟩, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The squeezed point of the standard solid torus: at the times in `[0, 1]` the abscissa stays
above `-11/10` and the ordinate below `21/10`; inside `17/10` the abscissa stays there. -/
theorem squeezed_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    -(11 / 10) ≤ (slotSqueeze s (stdTube (t, w))).2.re ∧
      |(slotSqueeze s (stdTube (t, w))).2.im| ≤ 21 / 10 ∧
      ((stdTube (t, w)).2.re ≤ 17 / 10 → (slotSqueeze s (stdTube (t, w))).2.re ≤ 17 / 10) := by
  obtain ⟨-, hx0, hx1, hy⟩ := stdTube_bounds t hw
  set p := stdTube (t, w)
  obtain ⟨hw0, hw1⟩ := squeezeIm_mem hs p.2.re
  refine ⟨?_, ?_, fun hx => ?_⟩
  · rcases le_or_gt p.2.re (17 / 10) with hx | hx
    · obtain ⟨hX0, hX1⟩ := squeezeRe_one_mem hx (by linarith)
      show -(11 / 10) ≤ squeezeRe s p.2.re
      simp only [squeezeRe] at hX0 ⊢
      nlinarith [hs.1, hs.2]
    · rw [slotSqueeze_of_le s hx.le]
      linarith
  · show |p.2.im * squeezeIm s p.2.re| ≤ 21 / 10
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ squeezeIm s p.2.re by linarith)]
    nlinarith [abs_nonneg p.2.im]
  · obtain ⟨hX0, hX1⟩ := squeezeRe_one_mem hx (by linarith)
    show squeezeRe s p.2.re ≤ 17 / 10
    simp only [squeezeRe] at hX1 ⊢
    nlinarith [hs.1, hs.2]

/-- The squeezed solid torus of a slot reaches no further than `8/5` along another slot. -/
theorem re_squeezed_le {k k' : Fin 3} (h : k' ≠ k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ((starRingEnd ℂ) (slotDir k') * (slotDir k * (slotSqueeze s (stdTube (t, w))).2)).re ≤
      8 / 5 := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr1 : Real.sqrt 3 < 174 / 100 := by nlinarith
  have h1 : (starRingEnd ℂ) (slotDir k') * slotDir k' = 1 := by
    rw [Complex.conj_mul', norm_slotDir]
    simp
  obtain ⟨hx0, hx3, hx1, hy⟩ := stdTube_bounds t hw
  obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem hw
  obtain ⟨-, a2, a3⟩ := stdTube_coords t w
  set p := stdTube (t, w) with hp
  have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  obtain ⟨b, hb, hk⟩ : ∃ b : ℝ, (b = Real.sqrt 3 / 2 ∨ b = -(Real.sqrt 3 / 2)) ∧
      slotDir k = slotDir k' * ⟨-1 / 2, b⟩ := by
    rcases slotDir_eq_mul_of_ne h with hk | hk
    exacts [⟨_, Or.inl rfl, hk⟩, ⟨_, Or.inr rfl, hk⟩]
  rw [hk, mul_assoc, ← mul_assoc, h1, one_mul, Complex.mul_re]
  show -1 / 2 * squeezeRe s p.2.re - b * (p.2.im * squeezeIm s p.2.re) ≤ 8 / 5
  have hb2 : b ^ 2 = 3 / 4 := by rcases hb with rfl | rfl <;> nlinarith
  have hbabs : |b| ≤ 87 / 100 := by rcases hb with rfl | rfl <;> rw [abs_le] <;> constructor <;>
    linarith
  -- at the time `0`
  have h0 : -1 / 2 * p.2.re - b * p.2.im ≤ 8 / 5 := by
    rw [a2, a3]
    set X := -1 / 2 * Real.cos t - b * Real.sin t with hX
    have hX2 : X ^ 2 ≤ 1 := by
      have e : X ^ 2 + (-1 / 2 * Real.sin t + -b * -Real.cos t) ^ 2 = 1 := by
        rw [hX]
        linear_combination (1 / 4 + b ^ 2) * hcs + hb2
      nlinarith [sq_nonneg (-1 / 2 * Real.sin t + -b * -Real.cos t)]
    have : X ≤ 1 := by nlinarith
    nlinarith
  -- at the time `1`
  have h1' : -1 / 2 * squeezeRe 1 p.2.re - b * (p.2.im * squeezeIm 1 p.2.re) ≤ 8 / 5 := by
    rcases le_or_gt p.2.re (17 / 10) with hx | hx
    · obtain ⟨hX0, hX1⟩ := squeezeRe_one_mem hx (by linarith)
      have hY : |p.2.im * squeezeIm 1 p.2.re| ≤ 21 / 10 := by
        obtain ⟨hw0, hw1⟩ := squeezeIm_mem (s := 1) ⟨zero_le_one, le_rfl⟩ p.2.re
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ squeezeIm 1 p.2.re by linarith)]
        nlinarith [abs_nonneg p.2.im]
      have := abs_mul b (p.2.im * squeezeIm 1 p.2.re)
      have := mul_le_mul hbabs hY (abs_nonneg _) (by norm_num)
      have := neg_abs_le (b * (p.2.im * squeezeIm 1 p.2.re))
      linarith
    · have e := slotSqueeze_of_le 1 hx.le
      have e1 : squeezeRe 1 p.2.re = p.2.re := congrArg (fun q : ℝ × ℂ => q.2.re) e
      have e2 : p.2.im * squeezeIm 1 p.2.re = p.2.im := congrArg (fun q : ℝ × ℂ => q.2.im) e
      rw [e1, e2]
      exact h0
  obtain ⟨hs0, hs1⟩ := hs
  simp only [squeezeRe, squeezeIm] at h1' ⊢
  nlinarith

/-- The amount by which the component at a slot is lifted in the trivial state. -/
def layer : Fin 3 → ℝ := ![5 / 8, 0, -(5 / 8)]

/-- The standard solid torus at the slot `k` of a node in the trivial state. -/
def layeredTube (k : Fin 3) (q : ℝ × ℂ) : ℝ × ℂ := slotRot k (liftHeight (layer k) (stdTube q))

/-- The layers are at most `5/8` from the middle. -/
theorem abs_layer_le (k : Fin 3) : |layer k| ≤ 5 / 8 := by
  fin_cases k <;> norm_num [layer, abs_le]

/-- Different layers are at least `5/8` apart. -/
theorem le_abs_layer_sub {k k' : Fin 3} (h : k ≠ k') : 5 / 8 ≤ |layer k - layer k'| := by
  fin_cases k <;> fin_cases k' <;> simp_all [layer, le_abs] <;> norm_num

/-- The schedule of the descent: in the second half. -/
def liftTime (u : ℝ) : ℝ := 1 - smoothTransition (2 * u - 1)

/-- The schedule of the squeeze: in the first half. -/
def squeezeTime (u : ℝ) : ℝ := smoothTransition (2 * u)

/-- The two schedules overlap at no time. -/
theorem time_cases (u : ℝ) : liftTime u = 1 ∨ squeezeTime u = 1 := by
  rcases le_or_gt u (1 / 2) with h | h
  · exact Or.inl (by rw [liftTime, smoothTransition.zero_of_nonpos (by linarith)]; ring)
  · exact Or.inr (smoothTransition.one_of_one_le (by linarith))

/-- The lift is between `0` and `1`. -/
theorem liftTime_mem (u : ℝ) : liftTime u ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothTransition.nonneg (2 * u - 1)
  have h2 := smoothTransition.le_one (2 * u - 1)
  constructor <;> simp only [liftTime] <;> linarith

/-- The squeeze time is between `0` and `1`. -/
theorem squeezeTime_mem (u : ℝ) : squeezeTime u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- **The components in different layers stay off each other.** -/
theorem movedTube_ne {k k' : Fin 3} (hne : k ≠ k') (u t t' : ℝ) {w w' : ℂ} (hw : ‖w‖ < 6 / 5)
    (hw' : ‖w'‖ < 6 / 5) :
    slotRot k (movedTube (layer k * liftTime u) (squeezeTime u) (t, w)) ≠
      slotRot k' (movedTube (layer k' * liftTime u) (squeezeTime u) (t', w')) := by
  intro heq
  have hs := squeezeTime_mem u
  set p := stdTube (t, w) with hp
  set q := stdTube (t', w') with hq
  have h2 : slotDir k * (slotSqueeze (squeezeTime u) p).2 =
      slotDir k' * (slotSqueeze (squeezeTime u) q).2 := (congrArg Prod.snd heq :)
  have hconj : ∀ j : Fin 3, ∀ z : ℂ, (starRingEnd ℂ) (slotDir j) * (slotDir j * z) = z := by
    intro j z
    rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
    simp
  rcases time_cases u with h | h
  · -- the heights are apart
    have hxp : (slotSqueeze (squeezeTime u) p).2.re ≤ 8 / 5 := by
      have := re_squeezed_le hne hs t' (w := w') (by linarith)
      rwa [← h2, hconj] at this
    have hxq : (slotSqueeze (squeezeTime u) q).2.re ≤ 8 / 5 := by
      have := re_squeezed_le hne.symm hs t (w := w) (by linarith)
      rwa [h2, hconj] at this
    have h1 : p.1 + layer k * liftTime u = q.1 + layer k' * liftTime u := by
      have := congrArg Prod.fst heq
      simp only [slotRot, movedTube, liftHeight] at this
      rw [← hp, ← hq, smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith)] at this
      simpa [slotSqueeze] using this
    have hh : ∀ {τ : ℝ} {z : ℂ}, ‖z‖ < 6 / 5 → |(stdTube (τ, z)).1| < 31 / 100 := by
      intro τ z hz
      have := (abs_le.1 (Complex.abs_im_le_norm z))
      have := Real.sin_le_one (3 * τ)
      have := Real.neg_one_le_sin (3 * τ)
      rw [(stdTube_coords τ z).1, abs_lt]
      constructor <;> linarith
    have h3 := abs_lt.1 (hh (τ := t) hw)
    have h4 := abs_lt.1 (hh (τ := t') hw')
    rw [← hp] at h3
    rw [← hq] at h4
    rw [h] at h1
    rcases le_abs.1 (le_abs_layer_sub hne) with h5 | h5 <;> linarith
  · -- the sectors are apart
    rw [h] at h2
    obtain ⟨b, hb, hk⟩ : ∃ b : ℝ, (b = Real.sqrt 3 / 2 ∨ b = -(Real.sqrt 3 / 2)) ∧
        slotDir k' = slotDir k * ⟨-1 / 2, b⟩ := by
      rcases slotDir_eq_mul_of_ne hne with hk | hk
      exacts [⟨_, Or.inl rfl, hk⟩, ⟨_, Or.inr rfl, hk⟩]
    rw [hk, mul_assoc] at h2
    have hz := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    have hdom : ∀ {τ : ℝ} {z : ℂ}, ‖z‖ ≤ 2 → stdTube (τ, z) ∈ diskLeafDomain := fun hz' =>
      (stdTube_mem_leafDomain_of_norm_le_two _ hz').1.1
    have s1 := abs_im_slotSqueeze_one_lt (hdom (τ := t) (z := w) (by linarith))
    have s2 := abs_im_slotSqueeze_one_lt (hdom (τ := t') (z := w') (by linarith))
    rw [← hp] at s1
    rw [← hq] at s2
    rw [hz, Complex.mul_re, Complex.mul_im] at s1
    rw [abs_lt] at s1 s2
    have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    rcases hb with rfl | rfl <;> simp only at s1 <;> nlinarith

/-- The open set in which the components move: a part of the chart domain of a node, off the
clasped solid tori. -/
def moveSet (tw : Fin 3 → Bool) : Set (ℝ × ℂ) :=
  {p | |p.1| < 19 / 20 ∧ (‖p.2‖ < 59 / 20 ∨ ∃ k : Fin 3,
      1 / 10 < ((starRingEnd ℂ) (slotDir k) * p.2).re ∧
        ((starRingEnd ℂ) (slotDir k) * p.2).re < 17 / 5 ∧
        |((starRingEnd ℂ) (slotDir k) * p.2).im| < 43 / 20)} \
    ⋃ j : Fin 3, (fun x : ℝ × ℂ => slotRot j (stdFlip (tw j) (stdTube x))) ''
      (Icc (-π) π ×ˢ Metric.closedBall (0 : ℂ) 1)

/-- The compact part of the chart domain outside which nothing moves. -/
def moveBox : Set (ℝ × ℂ) :=
  {p | |p.1| ≤ 19 / 20 ∧ (‖p.2‖ ≤ 59 / 20 ∨ ∃ k : Fin 3,
      1 / 10 ≤ ((starRingEnd ℂ) (slotDir k) * p.2).re ∧
        ((starRingEnd ℂ) (slotDir k) * p.2).re ≤ 17 / 5 ∧
        |((starRingEnd ℂ) (slotDir k) * p.2).im| ≤ 43 / 20)}

/-- The part is compact. -/
theorem isCompact_moveBox : IsCompact moveBox := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_norm.comp continuous_snd) continuous_const).union ?_)
    change IsClosed {p : ℝ × ℂ | ∃ k : Fin 3, 1 / 10 ≤ ((starRingEnd ℂ) (slotDir k) * p.2).re ∧
      ((starRingEnd ℂ) (slotDir k) * p.2).re ≤ 17 / 5 ∧
      |((starRingEnd ℂ) (slotDir k) * p.2).im| ≤ 43 / 20}
    rw [Set.ofPred_exists]
    refine isClosed_iUnion_of_finite fun k => ?_
    have hc : Continuous fun p : ℝ × ℂ => (starRingEnd ℂ) (slotDir k) * p.2 :=
      continuous_const.mul continuous_snd
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      ((isClosed_le (Complex.continuous_re.comp hc) continuous_const).inter
        (isClosed_le (continuous_abs.comp (Complex.continuous_im.comp hc)) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 6)).subset ?_
    rintro p ⟨h1, h2⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    refine ⟨by linarith, ?_⟩
    rcases h2 with h2 | ⟨k, h3, h4, h5⟩
    · linarith
    · have e : ‖(starRingEnd ℂ) (slotDir k) * p.2‖ = ‖p.2‖ := by
        rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul]
      rw [← e]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((starRingEnd ℂ) (slotDir k) * p.2).re)]
      linarith

/-- The part lies in the chart domain of a node. -/
theorem moveBox_subset_nodeDomain : moveBox ⊆ nodeDomain := by
  rintro p ⟨h1, h2 | ⟨k, h3, h4, h5⟩⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · refine Or.inr (mem_iUnion.2 ⟨k, (p.1, (starRingEnd ℂ) (slotDir k) * p.2),
      ⟨by show |p.1| < 1; linarith, by show 0 < _; linarith, by show _ < _; linarith,
        by show |_| < _; linarith⟩, Prod.ext rfl ?_⟩)
    show slotDir k * ((starRingEnd ℂ) (slotDir k) * p.2) = p.2
    rw [← mul_assoc, Complex.mul_conj', norm_slotDir]
    simp

/-- The set in which the components move is open. -/
theorem isOpen_moveSet (tw : Fin 3 → Bool) : IsOpen (moveSet tw) := by
  refine IsOpen.sdiff ?_ (isClosed_iUnion_of_finite fun j => (IsCompact.isClosed ?_))
  · refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).union ?_)
    change IsOpen {p : ℝ × ℂ | ∃ k : Fin 3, 1 / 10 < ((starRingEnd ℂ) (slotDir k) * p.2).re ∧
      ((starRingEnd ℂ) (slotDir k) * p.2).re < 17 / 5 ∧
      |((starRingEnd ℂ) (slotDir k) * p.2).im| < 43 / 20}
    rw [Set.ofPred_exists]
    refine isOpen_iUnion fun k => ?_
    have hc : Continuous fun p : ℝ × ℂ => (starRingEnd ℂ) (slotDir k) * p.2 :=
      continuous_const.mul continuous_snd
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp hc)).inter
      ((isOpen_lt (Complex.continuous_re.comp hc) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hc)) continuous_const))
  · refine (isCompact_Icc.prod (isCompact_closedBall _ _)).image ?_
    exact (contDiff_slotRot j).continuous.comp
      ((contDiff_stdFlip (tw j)).continuous.comp contDiff_stdTube.continuous)

/-- The moved components stay in that set. -/
theorem movedTube_mem_moveSet (tw : Fin 3 → Bool) (k : Fin 3) {l s : ℝ} (hl : |l| ≤ 5 / 8)
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    slotRot k (movedTube l s (t, w)) ∈ moveSet tw := by
  have hw2 : ‖w‖ ≤ 2 := by linarith
  obtain ⟨hh, hx0, hx1, hy⟩ := stdTube_bounds t hw2
  obtain ⟨hX0, hY, hX1⟩ := squeezed_bounds hs t hw2
  set p := stdTube (t, w) with hp
  have hz : (starRingEnd ℂ) (slotDir k) * (slotRot k (movedTube l s (t, w))).2 =
      (slotSqueeze s p).2 := by
    show (starRingEnd ℂ) (slotDir k) * (slotDir k * (slotSqueeze s p).2) = _
    rw [← mul_assoc, Complex.conj_mul', norm_slotDir]
    simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show |p.1 + l * smoothTransition _| < 19 / 20
    have h0 := smoothTransition.nonneg (10 * (17 / 10 - (slotSqueeze s p).2.re))
    have h1 := smoothTransition.le_one (10 * (17 / 10 - (slotSqueeze s p).2.re))
    rw [abs_le] at hl
    have hh' : |p.1| ≤ 3 / 10 := by
      have := (abs_le.1 (Complex.abs_im_le_norm w))
      have := Real.sin_le_one (3 * t)
      have := Real.neg_one_le_sin (3 * t)
      rw [hp, (stdTube_coords t w).1, abs_le]
      constructor <;> linarith
    rw [abs_le] at hh'
    rw [abs_lt]
    constructor <;> nlinarith
  · rcases le_or_gt p.2.re (17 / 10) with hx | hx
    · refine Or.inl ?_
      have e : ‖(slotRot k (movedTube l s (t, w))).2‖ = ‖(slotSqueeze s p).2‖ := by
        show ‖slotDir k * (slotSqueeze s p).2‖ = _
        rw [norm_mul, norm_slotDir, one_mul]
      rw [e]
      have hn := Complex.sq_norm (slotSqueeze s p).2
      rw [Complex.normSq_apply] at hn
      have := hX1 hx
      rw [abs_le] at hY
      nlinarith [norm_nonneg (slotSqueeze s p).2]
    · refine Or.inr ⟨k, ?_⟩
      rw [hz, slotSqueeze_of_le s hx.le]
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨_, ⟨j, rfl⟩, ⟨t', w'⟩, ⟨-, hw'⟩, he⟩
    rw [mem_closedBall_zero_iff] at hw'
    simp only at he
    obtain ⟨-, hu0, hu1, -⟩ := stdTube_bounds t' (w := w') (by linarith)
    have hre : 2 < (stdFlip (tw j) (stdTube (t', w'))).2.re := by
      rw [stdFlip]
      split <;> simp <;> linarith
    by_cases hjk : j = k
    · subst hjk
      have e := slotRot_injective j he
      rcases le_or_gt p.2.re (17 / 10) with hx | hx
      · have := hX1 hx
        rw [e] at hre
        exact absurd (show (slotSqueeze s p).2.re ≤ 17 / 10 from this) (not_le.2 (by
          have : (slotSqueeze s p).2.re = (movedTube l s (t, w)).2.re := rfl
          linarith))
      · rw [movedTube, liftHeight_slotSqueeze_of_le l s hx.le] at e
        exact stdTube_ne_stdFlip_stdTube (tw j) t t' hw2 (by linarith) e.symm
    · have hb := re_squeezed_le hjk hs t hw2
      have h2 : slotDir j * (stdFlip (tw j) (stdTube (t', w'))).2 =
          slotDir k * (slotSqueeze s p).2 := (congrArg Prod.snd he :)
      rw [← h2, ← mul_assoc, Complex.conj_mul', norm_slotDir] at hb
      simp only [Complex.ofReal_one, one_pow, one_mul] at hb
      linarith

/-- **The layers come apart.** An ambient isotopy of `ℝ × ℂ`, supported in a compact part of the
chart domain of a node and fixing the three clasped solid tori, squeezes the solid tori of the
trivial state into their slots. -/
theorem exists_squeeze (tw : Fin 3 → Bool) :
    ∃ ψ : ℝ → (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞ ∧
      (∀ s p, p ∉ moveBox → ψ s p = p) ∧
      (∀ s (j : Fin 3) t w, ‖w‖ ≤ 1 → ψ s (slotRot j (stdFlip (tw j) (stdTube (t, w)))) =
        slotRot j (stdFlip (tw j) (stdTube (t, w)))) ∧
      ∀ k t w, ‖w‖ ≤ 1 →
        ψ 1 (layeredTube k (t, w)) = slotRot k (slotSqueeze 1 (stdTube (t, w))) := by
  let K : ℝ → Fin 3 → ℝ × ℂ → ℝ × ℂ := fun u k q =>
    slotRot k (movedTube (layer k * liftTime u) (squeezeTime u) q)
  have hl : ∀ k u, |layer k * liftTime u| ≤ 5 / 8 := fun k u => by
    obtain ⟨h0, h1⟩ := liftTime_mem u
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_layer_le k, abs_nonneg (layer k)]
  have hct : ContDiff ℝ ∞ liftTime :=
    contDiff_const.sub (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hst : ContDiff ℝ ∞ squeezeTime :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hK : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => K p.1 k p.2 := fun k =>
    (contDiff_slotRot k).comp (contDiff_liftHeight.comp
      (((contDiff_const.mul (hct.comp contDiff_fst))).prodMk (contDiff_slotSqueeze.comp
        ((hst.comp contDiff_fst).prodMk (contDiff_stdTube.comp contDiff_snd)))))
  have hper : ∀ u k t x, K u k (t + 2 * π, x) = K u k (t, x) := fun u k t x => by
    simp only [K, movedTube, stdTube_add_two_pi]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t x y, ‖x‖ < 6 / 5 → ‖y‖ < 6 / 5 →
      K u i (s, x) = K u j (t, y) → i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u _ i j s t x y hx hy h
    by_cases hij : i = j
    · subst hij
      have h' := injective_slotSqueeze (squeezeTime_mem u)
        (injective_liftHeight _ (slotRot_injective i h))
      have hre : ∀ {z : ℂ}, ‖z‖ < 6 / 5 → -40 < z.re := fun {z} hz => by
        linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]
      obtain ⟨hxy, m, hm⟩ := exists_int_of_stdTube_eq (hre hx) (hre hy) h'
      exact ⟨rfl, hxy, -m, by push_cast; linarith⟩
    · exact absurd h (movedTube_ne hij u s t hx hy)
  have hinv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ < 6 / 5 →
      ∃ e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ, (e : ℝ × ℂ →L[ℝ] ℝ × ℂ) = fderiv ℝ (K u i) (t, x) := by
    intro u _ i t x hx
    have hd1 := (contDiff_slotRot i).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd2 : Differentiable ℝ (liftHeight (layer i * liftTime u)) :=
      ((contDiff_liftHeight.comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ (liftHeight (layer i * liftTime u)))).differentiable (by simp)
    have hd3 : Differentiable ℝ (slotSqueeze (squeezeTime u)) :=
      ((contDiff_slotSqueeze.comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ (slotSqueeze (squeezeTime u)))).differentiable (by simp)
    have hd4 := contDiff_stdTube.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hpos4 : (fderiv ℝ stdTube (t, x)).det ≠ 0 := by
      rw [det_fderiv_stdTube]
      have := (abs_le.1 (Complex.abs_re_le_norm x)).1
      have : 0 < 2 + x.re / 20 := by linarith
      positivity
    have hne : (fderiv ℝ (K u i) (t, x)).det ≠ 0 := by
      rw [show K u i = slotRot i ∘ liftHeight (layer i * liftTime u) ∘
          slotSqueeze (squeezeTime u) ∘ stdTube from rfl,
        fderiv_comp _ (hd1 _) ((hd2 _).comp _ ((hd3 _).comp _ (hd4 _))),
        fderiv_comp _ (hd2 _) ((hd3 _).comp _ (hd4 _)), fderiv_comp _ (hd3 _) (hd4 _)]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_ne_zero ?_ (mul_ne_zero (det_fderiv_liftHeight_pos _ _).ne'
        (mul_ne_zero (det_fderiv_slotSqueeze_pos (squeezeTime_mem u) _).ne' hpos4))
      rw [← ContinuousLinearMap.det, det_fderiv_slotRot]
      exact one_ne_zero
    exact ⟨(fderiv ℝ (K u i) (t, x)).toContinuousLinearEquivOfDetNeZero hne, rfl⟩
  obtain ⟨ψ, hψ, hψ0, hψ1, hψW⟩ := Knot.exists_diffeomorph_family_of_tubeFamily hK hper
    zero_lt_one (by norm_num : (1 : ℝ) < 6 / 5) hinj hinv (isOpen_moveSet tw)
    fun u _ i t x hx => movedTube_mem_moveSet tw i (hl i u) (squeezeTime_mem u) t hx
  refine ⟨ψ, hψ, hψ0, fun s p hp => hψW s p fun h => hp ?_, fun s j t w hw => ?_,
    fun k t w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1
    refine ⟨h1.le, h2.imp le_of_lt ?_⟩
    rintro ⟨k, a, b, d⟩
    exact ⟨k, a.le, b.le, d.le⟩
  · refine hψW s _ fun h => h.2 (mem_iUnion.2 ⟨j, ?_⟩)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, t + m * (2 * π) ∈ Ico (-π) π := by
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos t (-π)
      rw [zsmul_eq_mul, show -π + 2 * π = π by ring] at hm
      exact ⟨m, hm⟩
    refine ⟨(t + m * (2 * π), w), ⟨⟨hm.1, hm.2.le⟩, mem_closedBall_zero_iff.2 hw⟩, ?_⟩
    exact congrArg (fun z => slotRot j (stdFlip (tw j) z))
      ((show Function.Periodic (fun τ : ℝ => stdTube (τ, w)) (2 * π) from
        fun τ => stdTube_add_two_pi τ w).int_mul m t)
  · have h0 : K 0 k (t, w) = layeredTube k (t, w) := by
      have e1 : liftTime 0 = 1 := by
        rw [liftTime, smoothTransition.zero_of_nonpos (by norm_num)]
        ring
      have e2 : squeezeTime 0 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
      simp [K, movedTube, layeredTube, slotSqueeze_zero, e1, e2]
    have h1 : K 1 k (t, w) = slotRot k (slotSqueeze 1 (stdTube (t, w))) := by
      have e1 : liftTime 1 = 0 := by
        rw [liftTime, show (2 : ℝ) * 1 - 1 = 1 by norm_num, smoothTransition.one]
        ring
      have e2 : squeezeTime 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
      simp [K, movedTube, liftHeight, e1, e2]
    rw [← h0, ← h1]
    exact hψ1 _ t w hw

end SkeinStructure.NullType

end
