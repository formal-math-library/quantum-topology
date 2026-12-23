/-
The component of an attaching link that arises at the birth of a 1-handle and a 2-handle.
-/
import Canon.Lemmas.Published5.Cerf.BirthCritical
import Canon.Published5.Cerf.Parallel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The new component after a birth

After the birth of a 1-handle and a 2-handle, the new component of the attaching link is a closed
curve on the cubic `x₁² = x₀³ - η x₀` in the plane of the first two coordinates of a chart.  We show
that it runs about the oval of the cubic, and that it crosses a sphere in the level once.

## Main results

* `Published5.Cerf.range_of_cubic`: closed curves on the cubic.
* `Published5.Cerf.BirthCore.range_curve`: the new component runs about the oval.
* `Published5.Cerf.BirthCore.exists_sphere`: it crosses a sphere in the level once.
* `Published5.Cerf.BirthCore.nondegenerate_and_index`: the two new critical points.
-/

open Manifold Metric Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published5.Cerf

/-- A closed immersed curve on the cubic `b² = a³ - η a` runs about its oval: the first coordinate
takes exactly the values between `-√η` and `0`. -/
theorem range_of_cubic {η : ℝ} (hη : 0 < η) {a b : ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic a T)
    (hne : ∀ t, deriv a t ≠ 0 ∨ deriv b t ≠ 0) (h : ∀ t, b t ^ 2 = a t ^ 3 - η * a t) :
    range a = Icc (-√η) 0 := by
  have hs := Real.sqrt_pos.2 hη
  have hs2 := Real.sq_sqrt hη.le
  have hfac : ∀ y, y ^ 3 - η * y = y * (y - √η) * (y + √η) := fun y => by
    linear_combination y * hs2
  -- the extremal values
  have hext : ∀ t, deriv a t = 0 → b t = 0 ∧ (a t = 0 ∨ a t = √η ∨ a t = -√η) := by
    intro t h0
    have h1 : deriv b t ≠ 0 := (hne t).resolve_left (not_not.2 h0)
    have h2 : HasDerivAt (fun t => b t ^ 2) (2 * b t * deriv b t) t := by
      have := (hb t).hasDerivAt.fun_pow 2
      simpa using this
    have h3 : HasDerivAt (fun t => b t ^ 2) (3 * a t ^ 2 * deriv a t - η * deriv a t) t := by
      rw [funext h]
      have := ((ha t).hasDerivAt.fun_pow 3).fun_sub ((ha t).hasDerivAt.const_mul η)
      simpa using this
    have h4 := h2.unique h3
    rw [h0, mul_zero, mul_zero, sub_zero] at h4
    have h5 : b t = 0 := by
      have := (mul_eq_zero.1 h4).resolve_right h1
      linarith
    have h6 := h t
    rw [h5, hfac, zero_pow two_ne_zero] at h6
    refine ⟨h5, ?_⟩
    rcases mul_eq_zero.1 h6.symm with h7 | h7
    · exact (mul_eq_zero.1 h7).imp id fun h8 => Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  have hc : IsCompact (range a) := by
    rw [← hper.image_Icc hT 0]
    exact isCompact_Icc.image ha.continuous
  obtain ⟨_, ⟨t₁, rfl⟩, h1⟩ := hc.exists_isLeast (range_nonempty a)
  obtain ⟨_, ⟨t₂, rfl⟩, h2⟩ := hc.exists_isGreatest (range_nonempty a)
  have e1 := (hext t₁ (IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h1 (mem_range_self t)))).2
  have e2 := (hext t₂ (IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h2 (mem_range_self t)))).2
  -- the first coordinate is not constant
  have hlt : a t₁ < a t₂ := by
    refine (h1 (mem_range_self t₂)).lt_of_ne fun heq => ?_
    have h3 : ∀ t, a t = a t₁ := fun t =>
      le_antisymm ((h2 (mem_range_self t)).trans_eq heq.symm) (h1 (mem_range_self t))
    have h4 : ∀ t, deriv a t = 0 := fun t => by rw [funext h3, deriv_const]
    have h5 : b = fun _ => 0 := funext fun t => (hext t (h4 t)).1
    refine (hne 0).elim (fun h => h (h4 0)) fun h => h ?_
    rw [h5, deriv_const]
  have hrange : ∀ y, a t₁ ≤ y → y ≤ a t₂ → y ∈ range a := fun y hy hy' =>
    mem_range_of_exists_le_of_exists_ge ha.continuous ⟨t₁, hy⟩ ⟨t₂, hy'⟩
  have h3 : a t₂ ≠ √η := by
    intro h4
    obtain ⟨t, ht⟩ := hrange (√η / 2) (by rcases e1 with h | h | h <;> linarith) (by linarith)
    have h5 := h t
    rw [ht, hfac] at h5
    nlinarith [sq_nonneg (b t), mul_pos (mul_pos hs hs) hs]
  have h4 : a t₂ = 0 := by
    rcases e2 with h | h | h
    · exact h
    · exact (h3 h).elim
    · rcases e1 with h' | h' | h' <;> linarith
  have h5 : a t₁ = -√η := by
    rcases e1 with h | h | h
    · linarith
    · linarith
    · exact h
  refine Subset.antisymm ?_ fun y hy => hrange y (h5.trans_le hy.1) (hy.2.trans_eq h4.symm)
  rintro _ ⟨t, rfl⟩
  exact ⟨h5.symm.trans_le (h1 (mem_range_self t)), (h2 (mem_range_self t)).trans_eq h4⟩

/-- There is a closed immersed curve on the cubic `b² = a³ - η a` only if `η` is positive. -/
theorem pos_of_cubic {η : ℝ} {a b : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic b T) (hne : ∀ t, deriv a t ≠ 0 ∨ deriv b t ≠ 0)
    (h : ∀ t, b t ^ 2 = a t ^ 3 - η * a t) : 0 < η := by
  by_contra hη
  push Not at hη
  have hext : ∀ t, deriv b t = 0 → a t = 0 ∧ b t = 0 := by
    intro t h0
    have h1 : deriv a t ≠ 0 := (hne t).resolve_right (not_not.2 h0)
    have h2 : HasDerivAt (fun t => b t ^ 2) (2 * b t * deriv b t) t := by
      have := (hb t).hasDerivAt.fun_pow 2
      simpa using this
    have h3 : HasDerivAt (fun t => b t ^ 2) (3 * a t ^ 2 * deriv a t - η * deriv a t) t := by
      rw [funext h]
      have := ((ha t).hasDerivAt.fun_pow 3).fun_sub ((ha t).hasDerivAt.const_mul η)
      simpa using this
    have h4 := h2.unique h3
    rw [h0, mul_zero, ← sub_mul] at h4
    have h5 := (mul_eq_zero.1 h4.symm).resolve_right h1
    have h6 : a t = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (a t)])
    refine ⟨h6, pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
    rw [h t, h6]
    ring
  have hc : IsCompact (range b) := by
    rw [← hper.image_Icc hT 0]
    exact isCompact_Icc.image hb.continuous
  obtain ⟨_, ⟨t₁, rfl⟩, h1⟩ := hc.exists_isLeast (range_nonempty b)
  obtain ⟨_, ⟨t₂, rfl⟩, h2⟩ := hc.exists_isGreatest (range_nonempty b)
  have e1 := (hext t₁ (IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h1 (mem_range_self t)))).2
  have e2 := (hext t₂ (IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun t => h2 (mem_range_self t)))).2
  have h3 : b = fun _ => 0 := funext fun t =>
    le_antisymm ((h2 (mem_range_self t)).trans_eq e2) (e1.symm.trans_le (h1 (mem_range_self t)))
  have h4 : ∀ t, deriv b t = 0 := fun t => by rw [h3, deriv_const]
  have h5 : a = fun _ => 0 := funext fun t => (hext t (h4 t)).1
  refine (hne 0).elim (fun h => h ?_) fun h => h (h4 0)
  rw [h5, deriv_const]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The solid torus `i` of the attaching link `L` lies in a ball of the chart `c` in which the
cutting function is the model after a birth, and the last two coordinates are the coordinates of the
disc, up to the factor `δ`. -/
structure BirthCore (L : AttachingLink M) (i : Fin L.numTubes)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (r η δ : ℝ) : Prop where
  /-- The chart is smooth. -/
  mem_maximalAtlas : c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M
  /-- The chart contains the ball. -/
  closedBall_subset : closedBall 0 r ⊆ c.target
  /-- In the ball the cutting function is the model. -/
  cut_symm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r, L.cut (c.symm x) = birthModel (-η) x
  /-- The solid torus lies in the ball. -/
  tube_eq : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r,
    L.tube i (t, w) = c.symm x ∧ x 2 = δ * w.re ∧ x 3 = δ * w.im

namespace BirthCore

variable {L : AttachingLink M} {i : Fin L.numTubes}
  {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {r η δ : ℝ} {w : ℂ}

/-- The parallels of the component in the coordinates of the chart. -/
def curve (_ : BirthCore L i c r η δ) (w : ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  c (L.tube i (t, w))

/-- The solid torus lies in the chart. -/
theorem tube_mem_source (h : BirthCore L i c r η δ) (hw : ‖w‖ ≤ 1) (t : ℝ) :
    L.tube i (t, w) ∈ c.source := by
  obtain ⟨x, hx, hxt, -⟩ := h.tube_eq t w hw
  exact hxt ▸ c.map_target (h.closedBall_subset (ball_subset_closedBall hx))

/-- The properties of the curves. -/
theorem curve_mem (h : BirthCore L i c r η δ) (hw : ‖w‖ ≤ 1) (t : ℝ) :
    ‖h.curve w t‖ < r ∧ h.curve w t 2 = δ * w.re ∧ h.curve w t 3 = δ * w.im ∧
      h.curve w t 1 ^ 2 = h.curve w t 0 ^ 3 - η * h.curve w t 0 + (δ * ‖w‖) ^ 2 := by
  obtain ⟨x, hx, hxt, hx2, hx3⟩ := h.tube_eq t w hw
  have h1 : h.curve w t = x := by
    rw [curve, hxt, c.right_inv (h.closedBall_subset (ball_subset_closedBall hx))]
  have h2 := h.cut_symm x (ball_subset_closedBall hx)
  rw [← hxt, L.isTubeFamily.apply_eq_zero, birthModel, hx2, hx3] at h2
  have h3 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h1]
  exact ⟨mem_ball_zero_iff.1 hx, hx2, hx3, by rw [mul_pow, h3]; linarith⟩

/-- The properties of the core. -/
theorem core_mem (h : BirthCore L i c r η δ) (t : ℝ) :
    ‖h.curve 0 t‖ < r ∧ h.curve 0 t 2 = 0 ∧ h.curve 0 t 3 = 0 ∧
      h.curve 0 t 1 ^ 2 = h.curve 0 t 0 ^ 3 - η * h.curve 0 t 0 := by
  simpa using h.curve_mem (w := 0) (by simp) t

/-- The curves are smooth. -/
theorem contDiff_curve (h : BirthCore L i c r η δ) (hw : ‖w‖ ≤ 1) : ContDiff ℝ ∞ (h.curve w) :=
  contMDiff_iff_contDiff.1 ((contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).comp_contMDiff
    ((L.isTubeFamily.contMDiff i).comp (contMDiff_id.prodMk contMDiff_const))
      (h.tube_mem_source hw))

/-- The curves are immersed. -/
theorem deriv_curve_ne_zero (h : BirthCore L i c r η δ) (hw : ‖w‖ ≤ 1) (t : ℝ) :
    deriv (h.curve w) t ≠ 0 := by
  have hc := mDifferentiable_of_mem_maximalAtlas h.mem_maximalAtlas
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t => L.tube i (t, w)) t :=
    ((L.isTubeFamily.contMDiff i).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (h.curve w) t = _ :=
    mfderiv_comp t (hc.mdifferentiableAt (h.tube_mem_source hw t)) h1
  intro h0
  refine L.mfderiv_tube_ne_zero i hw t (ContinuousLinearMap.ext fun v => ?_)
  refine hc.mfderiv_injective (h.tube_mem_source hw t) ?_
  have h3 : fderiv ℝ (h.curve w) t = 0 := by
    ext
    rw [fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [mfderiv_eq_fderiv, h3] at h2
  exact (congrArg (fun φ => φ v) h2).symm.trans
    (map_zero (mfderiv (𝓡 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c (L.tube i (t, w)))).symm

/-- The derivatives of the coordinates of the curves. -/
theorem hasDerivAt_curve (h : BirthCore L i c r η δ) (hw : ‖w‖ ≤ 1) (j : Fin 4) (t : ℝ) :
    HasDerivAt (fun t => h.curve w t j) (deriv (h.curve w) t j) t :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    ((h.contDiff_curve hw).differentiable (by simp) t).hasDerivAt

/-- The first two coordinates of the curves are immersed. -/
theorem deriv_ne_zero_or (h : BirthCore L i c r η δ) (hw : ‖w‖ ≤ 1) (t : ℝ) :
    deriv (fun t => h.curve w t 0) t ≠ 0 ∨ deriv (fun t => h.curve w t 1) t ≠ 0 := by
  by_contra hn
  push Not at hn
  have h2 : (fun t => h.curve w t 2) = fun _ => δ * w.re := funext fun t => (h.curve_mem hw t).2.1
  have h3 : (fun t => h.curve w t 3) = fun _ => δ * w.im := funext fun t => (h.curve_mem hw t).2.2.1
  refine h.deriv_curve_ne_zero hw t (PiLp.ext fun j => ?_)
  rw [← (h.hasDerivAt_curve hw j t).deriv]
  fin_cases j
  · exact hn.1
  · exact hn.2
  · exact (congrArg (fun f => deriv f t) h2).trans (deriv_const t _)
  · exact (congrArg (fun f => deriv f t) h3).trans (deriv_const t _)

/-- The parameter is positive. -/
theorem pos (h : BirthCore L i c r η δ) : 0 < η :=
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  pos_of_cubic (fun t => (h.hasDerivAt_curve h0 0 t).differentiableAt)
    (fun t => (h.hasDerivAt_curve h0 1 t).differentiableAt) Real.two_pi_pos
    (fun t => congrArg (fun z => c z 1) (L.isTubeFamily.periodic i t 0)) (h.deriv_ne_zero_or h0)
    fun t => (h.core_mem t).2.2.2

/-- The component runs about the oval of the cubic. -/
theorem range_curve (h : BirthCore L i c r η δ) : range (fun t => h.curve 0 t 0) = Icc (-√η) 0 :=
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  range_of_cubic h.pos (fun t => (h.hasDerivAt_curve h0 0 t).differentiableAt)
    (fun t => (h.hasDerivAt_curve h0 1 t).differentiableAt) Real.two_pi_pos
    (fun t => congrArg (fun z => c z 0) (L.isTubeFamily.periodic i t 0)) (h.deriv_ne_zero_or h0)
    fun t => (h.core_mem t).2.2.2

/-- The oval lies in the ball. -/
theorem lt_of_mem_Icc (h : BirthCore L i c r η δ) {y : ℝ} (hy : y ∈ Icc 0 √η) :
    0 < r ∧ y ^ 2 + (η * y - y ^ 3) < r ^ 2 := by
  obtain ⟨t, ht⟩ := h.range_curve.ge ⟨neg_le_neg hy.2, neg_nonpos.2 hy.1⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.core_mem t
  have ht' : h.curve 0 t 0 = -y := ht
  have h5 : ‖h.curve 0 t‖ ^ 2 = y ^ 2 + (η * y - y ^ 3) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h2, h3, h4, ht']
    ring
  have h6 := (norm_nonneg _).trans_lt h1
  exact ⟨h6, h5.symm.trans_lt (by gcongr)⟩

/-- The extremal point of the oval shows that the ball is not small. -/
theorem sqrt_lt (h : BirthCore L i c r η δ) : √η < r := by
  obtain ⟨h1, h2⟩ := h.lt_of_mem_Icc (right_mem_Icc.2 (Real.sqrt_nonneg η))
  have h3 := Real.sq_sqrt h.pos.le
  refine lt_of_pow_lt_pow_left₀ 2 h1.le ?_
  have h4 : √η ^ 3 = η * √η := by rw [pow_succ, h3]
  linarith

/-! ### The sphere that the component crosses -/

/-- The sphere `x₀³ - η x₀ + x₂² + x₃² = 0`, `x₁ = 0`, `x₀ ≥ 0`, as an image of the unit sphere. -/
def belt (η : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√η * ((1 + y 0) / 2), 0, √(η * √η * (3 + y 0) / 8) * y 1, √(η * √η * (3 + y 0) / 8) * y 2]

/-- The coordinates of a point of the unit sphere. -/
theorem sq_add_sq_of_mem_sphere {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphere 0 1) :
    y 1 ^ 2 + y 2 ^ 2 = 1 - y 0 ^ 2 ∧ -1 ≤ y 0 ∧ y 0 ≤ 1 := by
  have h1 : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  rw [mem_sphere_zero_iff_norm.1 hy] at h1
  refine ⟨by linarith, ?_⟩
  constructor <;> nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]

/-- The sphere in the coordinates of the chart. -/
theorem belt_mem (h : BirthCore L i c r η δ) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphere 0 1) :
    ‖belt η y‖ < r ∧ birthModel (-η) (belt η y) = 0 := by
  obtain ⟨h1, h2, h3⟩ := sq_add_sq_of_mem_sphere hy
  have hs := Real.sqrt_pos.2 h.pos
  have hs2 := Real.sq_sqrt h.pos.le
  have hm : √(η * √η * (3 + y 0) / 8) ^ 2 = η * √η * (3 + y 0) / 8 :=
    Real.sq_sqrt (by have := h.pos; have : 0 ≤ 3 + y 0 := by linarith
                     positivity)
  have hs3 : √η ^ 3 = η * √η := by rw [pow_succ, hs2]
  have h4 : belt η y 2 ^ 2 + belt η y 3 ^ 2 = η * belt η y 0 - belt η y 0 ^ 3 := by
    have e : belt η y 2 ^ 2 + belt η y 3 ^ 2 =
        √(η * √η * (3 + y 0) / 8) ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by
      simp [belt]
      ring
    rw [e, hm, h1]
    simp [belt]
    linear_combination ((1 + y 0) ^ 3 / 8) * hs3
  have h5 : belt η y 1 = 0 := by simp [belt]
  have h6 : belt η y 0 ∈ Icc 0 √η := by
    have h7 : belt η y 0 = √η * ((1 + y 0) / 2) := by simp [belt]
    rw [h7]
    exact ⟨by have : 0 ≤ 1 + y 0 := by linarith
              positivity, by nlinarith⟩
  obtain ⟨h7, h8⟩ := h.lt_of_mem_Icc h6
  refine ⟨lt_of_pow_lt_pow_left₀ 2 h7.le ?_, ?_⟩
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h5]
    linarith
  · rw [birthModel, h5]
    linarith

/-- The sphere is embedded. -/
theorem injOn_belt (hη : 0 < η) : InjOn (belt η) (sphere 0 1) := by
  intro y hy z hz hyz
  have hs := Real.sqrt_pos.2 hη
  have h0 : y 0 = z 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) hyz
    simp [belt, hs.ne'] at this
    linarith
  have h1 := (sq_add_sq_of_mem_sphere hz).2.1
  have hm : √(η * √η * (3 + z 0) / 8) ≠ 0 :=
    (Real.sqrt_pos.2 (by have : 0 < 3 + z 0 := by linarith
                         positivity)).ne'
  refine PiLp.ext fun j => ?_
  fin_cases j
  · exact h0
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hyz
    simp only [belt, h0] at this
    exact mul_left_cancel₀ hm this
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hyz
    simp only [belt, h0] at this
    exact mul_left_cancel₀ hm this

/-- The sphere is continuous. -/
theorem continuous_belt : Continuous (belt η) := by
  unfold belt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- The component crosses a sphere in the level once. -/
theorem exists_sphere (h : BirthCore L i c r η δ) :
    ∃ (t₀ : ℝ) (S : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) (g : M → ℝ),
      Continuous S ∧ Function.Injective S ∧
      (∀ y, L.cut (S y) = 0 ∧ g (S y) = 0 ∧ ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ g (S y)) ∧
      (∀ t, L.tube i (t, 0) ∈ range S ↔ ∃ k : ℤ, t - t₀ = k * (2 * Real.pi)) ∧
      deriv (fun t => g (L.tube i (t, 0))) t₀ ≠ 0 := by
  have hmem {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ sphere 0 1) :
      belt η y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r :=
    mem_closedBall_zero_iff.2 (h.belt_mem hy).1.le
  obtain ⟨t₀, ht₀⟩ := h.range_curve.ge ⟨neg_nonpos.2 (Real.sqrt_nonneg η), le_rfl⟩
  have ht₀' : h.curve 0 t₀ 0 = 0 := ht₀
  have hzero {t : ℝ} (ht : h.curve 0 t 0 = 0) : L.tube i (t, 0) = c.symm 0 := by
    obtain ⟨-, h2, h3, h4⟩ := h.core_mem t
    have h5 : h.curve 0 t = 0 := by
      ext j
      fin_cases j
      · exact ht
      · simpa [ht] using h4
      · exact h2
      · exact h3
    rw [← h5, curve, c.left_inv (h.tube_mem_source (by simp) t)]
  refine ⟨t₀, fun y => c.symm (belt η y), fun z => c z 1, ?_, fun y z hyz => ?_,
    fun y => ⟨?_, ?_, ?_⟩, fun t => ⟨?_, ?_⟩, ?_⟩
  · exact c.continuousOn_symm.comp_continuous (continuous_belt.comp continuous_subtype_val)
      fun y => h.closedBall_subset (hmem y.2)
  · exact Subtype.ext (injOn_belt h.pos y.2 z.2 (c.symm.injOn (h.closedBall_subset (hmem y.2))
      (h.closedBall_subset (hmem z.2)) hyz))
  · rw [h.cut_symm _ (hmem y.2), (h.belt_mem y.2).2]
  · show c (c.symm (belt η y)) 1 = 0
    rw [c.right_inv (h.closedBall_subset (hmem y.2))]
    simp [belt]
  · have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 1 :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
    exact h1.contMDiff.contMDiffAt.comp _ ((contMDiffOn_of_mem_maximalAtlas
      h.mem_maximalAtlas).contMDiffAt
        (c.open_source.mem_nhds (c.map_target (h.closedBall_subset (hmem y.2)))))
  · rintro ⟨y, hy⟩
    have h1 : h.curve 0 t = belt η y := by
      rw [curve, ← hy, c.right_inv (h.closedBall_subset (hmem y.2))]
    have h2 : h.curve 0 t 0 ∈ Icc (-√η) 0 := h.range_curve.le ⟨t, rfl⟩
    have h3 : h.curve 0 t 0 = √η * ((1 + (y : EuclideanSpace ℝ (Fin 3)) 0) / 2) := by
      rw [h1]
      simp [belt]
    have h4 := (sq_add_sq_of_mem_sphere y.2).2.1
    have h5 : h.curve 0 t 0 = 0 := le_antisymm h2.2 (by
      rw [h3]
      have : 0 ≤ 1 + (y : EuclideanSpace ℝ (Fin 3)) 0 := by linarith
      positivity)
    exact (L.isTubeFamily.injective i i t t₀ 0 0 (by simp) (by simp)
      ((hzero h5).trans (hzero ht₀').symm)).2.2
  · rintro ⟨k, hk⟩
    have h1 : Function.Periodic (fun t => L.tube i (t, 0)) (2 * Real.pi) := fun t =>
      L.isTubeFamily.periodic i t 0
    have h2 : L.tube i (t, 0) = L.tube i (t₀, 0) := by
      rw [show t = t₀ + k * (2 * Real.pi) by linarith]
      exact (h1.int_mul k) t₀
    refine ⟨⟨EuclideanSpace.single 0 (-1), by simp⟩, ?_⟩
    rw [h2, hzero ht₀']
    refine congrArg c.symm (PiLp.ext fun j => ?_)
    fin_cases j <;> simp [belt]
  · exact (h.deriv_ne_zero_or (by simp) t₀).resolve_left (not_not.2 (IsLocalMax.deriv_eq_zero
      (Filter.Eventually.of_forall fun t => (h.range_curve.le ⟨t, rfl⟩).2.trans_eq ht₀'.symm)))

/-! ### The new critical points -/

/-- The critical points of the model are critical points of the cutting function. -/
theorem nondegenerate_and_index (h : BirthCore L i c r η δ) {a : ℝ} (ha : 3 * a ^ 2 = η) :
    L.cut (c.symm (EuclideanSpace.single 0 a)) = -2 * a ^ 3 ∧
      IsNondegenerateCriticalPointB (𝓡 4) L.cut (c.symm (EuclideanSpace.single 0 a)) ∧
      morseIndexB (𝓡 4) L.cut (c.symm (EuclideanSpace.single 0 a)) =
        {j : Fin 4 | ![6 * a, -2, 2, 2] j < 0}.ncard := by
  set x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 a with hx
  have h0 : a ≠ 0 := fun h0 => h.pos.ne' (by rw [← ha, h0]; norm_num)
  have hx0 : x 0 = a := by simp [hx]
  have hxr : ‖x‖ < r := by
    refine lt_of_le_of_lt ?_ h.sqrt_lt
    rw [hx, PiLp.norm_single, Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg a])
  have hxt : x ∈ c.target := h.closedBall_subset (mem_closedBall_zero_iff.2 hxr.le)
  have h1 : L.cut =ᶠ[𝓝 (c.symm x)] birthModel (-η) ∘ c := by
    have h2 : ∀ᶠ z in 𝓝 (c.symm x), ‖c z‖ < r := by
      refine (c.continuousAt (c.map_target hxt)).norm.eventually (isOpen_Iio.mem_nhds ?_)
      show ‖c (c.symm x)‖ < r
      rwa [c.right_inv hxt]
    filter_upwards [c.open_source.mem_nhds (c.map_target hxt), h2] with z hz hz'
    have h3 := h.cut_symm (c z) (mem_closedBall_zero_iff.2 hz'.le)
    rwa [c.left_inv hz] at h3
  refine ⟨?_, ?_⟩
  · rw [h.cut_symm _ (mem_closedBall_zero_iff.2 hxr.le), birthModel, ← ha]
    simp [hx]
    ring
  · have h2 := nondegenerate_and_index_of_eventuallyEq h.mem_maximalAtlas (c.map_target hxt) h1
    rw [c.right_inv hxt, fderiv_birthModel_eq_zero_iff, hx0] at h2
    exact h2 (by simp [hx, ha]) h0

end BirthCore

end Published5.Cerf
