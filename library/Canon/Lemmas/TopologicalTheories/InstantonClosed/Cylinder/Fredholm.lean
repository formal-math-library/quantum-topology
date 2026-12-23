/-
An operator `d/dt + A + B(t)` on bounded paths with Green operators at both ends has kernel and
cokernel of finite dimension.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Fredholm theory on the cylinder without compact operators

The equation `v' + A v + B(t) v = f` for paths in a Hilbert space is read against a space of test
vectors on which `A` is defined.  An end operator is a Green operator of the equation with a
constant `B` which is, up to a small error, finite dimensional and Lipschitz in time.  If `B(t)`
tends to the constants of two end operators, bounded solutions of the homogeneous equation form a
space of finite dimension, as they are determined by values of their low modes on a finite grid,
and the right hand sides of bounded solutions have finite codimension, as a parametrix inverts the
equation up to a small and a finite rank error.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsWeakPath i A B f v`: the equation against test vectors.
* `FarTopology.InstantonClosed.Cylinder.IsWeak i A B f v`: the same for a constant `A`.
* `FarTopology.InstantonClosed.Cylinder.IsEndOperator i A B₀ G`: a Green operator of an end.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_finiteDimensional_solutions`: the kernel.
* `FarTopology.InstantonClosed.Cylinder.exists_finiteDimensional_cokernel`: the cokernel.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The equation `v' + A(t) v + B(t) v = f` against the test vectors `i φ`. -/
def IsWeakPath (i : S →ₗ[ℝ] H) (A : ℝ → S →ₗ[ℝ] H) (B : ℝ → H →L[ℝ] H) (f v : ℝ → H) : Prop :=
  ∀ φ t, HasDerivAt (fun s => ⟪v s, i φ⟫) (⟪f t, i φ⟫ - ⟪v t, A t φ⟫ - ⟪B t (v t), i φ⟫) t

/-- The equation `v' + A v + B(t) v = f` against the test vectors `i φ`. -/
def IsWeak (i A : S →ₗ[ℝ] H) (B : ℝ → H →L[ℝ] H) (f v : ℝ → H) : Prop :=
  IsWeakPath i (fun _ => A) B f v

/-- A Green operator for the equation with the constant term `B₀`, finite dimensional and
Lipschitz in time up to small errors. -/
structure IsEndOperator (i A : S →ₗ[ℝ] H) (B₀ : H →L[ℝ] H)
    (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) : Prop where
  /-- It solves the equation. -/
  isWeak : ∀ f : ℝ →ᵇ H, IsWeak i A (fun _ => B₀) f (G f)
  /-- Bounded solutions are unique. -/
  eq_zero : ∀ v : ℝ →ᵇ H, IsWeak i A (fun _ => B₀) 0 v → v = 0
  /-- It is close to operators with values in spaces of finite dimension, Lipschitz in time. -/
  exists_low : ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
    FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
      ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|

variable {i A : S →ₗ[ℝ] H} {B B' : ℝ → H →L[ℝ] H} {f f' v v' : ℝ → H}

namespace IsWeakPath

variable {A' : ℝ → S →ₗ[ℝ] H}

/-- Solutions add. -/
theorem add (h : IsWeakPath i A' B f v) (h' : IsWeakPath i A' B f' v') :
    IsWeakPath i A' B (f + f') (v + v') := fun φ t => by
  simp only [Pi.add_apply, inner_add_left, map_add]
  exact ((h φ t).add (h' φ t)).congr_deriv (by ring)

/-- Solutions scale. -/
theorem smul (h : IsWeakPath i A' B f v) (c : ℝ) :
    IsWeakPath i A' B (c • f) (c • v) := fun φ t => by
  simp only [Pi.smul_apply, real_inner_smul_left, map_smul]
  exact ((h φ t).const_mul c).congr_deriv (by ring)

/-- Solutions subtract. -/
theorem sub (h : IsWeakPath i A' B f v) (h' : IsWeakPath i A' B f' v') :
    IsWeakPath i A' B (f - f') (v - v') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

/-- Another term of order zero changes the right hand side. -/
theorem change (h : IsWeakPath i A' B f v) (B' : ℝ → H →L[ℝ] H) :
    IsWeakPath i A' B' (fun t => f t + (B' t - B t) (v t)) v := fun φ t => by
  refine (h φ t).congr_deriv ?_
  simp only [sub_apply, inner_add_left, inner_sub_left]
  ring

/-- The product with a function of time. -/
theorem timeSmul (h : IsWeakPath i A' B f v) {χ d : ℝ → ℝ} (hχ : ∀ t, HasDerivAt χ (d t) t) :
    IsWeakPath i A' B (fun t => χ t • f t + d t • v t) (fun t => χ t • v t) := fun φ t => by
  simp only [inner_add_left, real_inner_smul_left, map_smul]
  exact ((hχ t).mul (h φ t)).congr_deriv (by ring)

/-- The translated solution solves the translated equation. -/
theorem comp_add_time (h : IsWeakPath i A' B f v) (c : ℝ) :
    IsWeakPath i (fun t => A' (t + c)) (fun t => B (t + c)) (fun t => f (t + c))
      (fun t => v (t + c)) :=
  fun φ t => (h φ (t + c)).comp_add_const t c

/-- An equation holds for another operator which is the same wherever the solution is not
zero. -/
theorem congr_operator {A A' : ℝ → S →ₗ[ℝ] H} (h : IsWeakPath i A' B f v)
    (hA : ∀ t, v t = 0 ∨ A t = A' t) : IsWeakPath i A B f v := fun φ t => by
  refine (h φ t).congr_deriv ?_
  rcases hA t with h0 | h1
  · simp [h0]
  · rw [h1]

end IsWeakPath

namespace IsWeak

/-- Solutions add. -/
theorem add (h : IsWeak i A B f v) (h' : IsWeak i A B f' v') :
    IsWeak i A B (f + f') (v + v') :=
  IsWeakPath.add h h'

/-- Solutions scale. -/
theorem smul (h : IsWeak i A B f v) (c : ℝ) : IsWeak i A B (c • f) (c • v) :=
  IsWeakPath.smul h c

/-- Solutions subtract. -/
theorem sub (h : IsWeak i A B f v) (h' : IsWeak i A B f' v') :
    IsWeak i A B (f - f') (v - v') :=
  IsWeakPath.sub h h'

/-- Another term of order zero changes the right hand side. -/
theorem change (h : IsWeak i A B f v) (B' : ℝ → H →L[ℝ] H) :
    IsWeak i A B' (fun t => f t + (B' t - B t) (v t)) v :=
  IsWeakPath.change h B'

/-- The product with a function of time. -/
theorem timeSmul (h : IsWeak i A B f v) {χ d : ℝ → ℝ} (hχ : ∀ t, HasDerivAt χ (d t) t) :
    IsWeak i A B (fun t => χ t • f t + d t • v t) (fun t => χ t • v t) :=
  IsWeakPath.timeSmul h hχ

end IsWeak

/-- An end operator gives the bounded solution. -/
theorem IsEndOperator.apply_eq {B₀ : H →L[ℝ] H} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator i A B₀ G) {f v : ℝ →ᵇ H} (h : IsWeak i A (fun _ => B₀) f v) :
    G f = v := by
  refine sub_eq_zero.1 (hG.eq_zero _ ?_)
  have h' := (hG.isWeak f).sub h
  rwa [sub_self] at h'

/-- A smooth step from zero to one in the unit time after `c`, with a bound of its derivative that
does not depend on `c`. -/
theorem exists_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, ∃ χ d : ℝ → ℝ,
    (∀ t, HasDerivAt χ (d t) t) ∧ Continuous d ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ c → χ t = 0) ∧ (∀ t, c + 1 ≤ t → χ t = 1) ∧ (∀ t, |d t| ≤ C) ∧
      ∀ t, t < c ∨ c + 1 < t → d t = 0 := by
  have hs : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have hc : Continuous (deriv smoothTransition) := hs.continuous_deriv le_rfl
  have h0 : ∀ t, t < 0 ∨ 1 < t → deriv smoothTransition t = 0 := fun t ht => by
    rcases ht with h | h
    · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun s (hs : s < 0) =>
        smoothTransition.zero_of_nonpos hs.le).deriv_eq]
      simp
    · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun s (hs : 1 < s) =>
        smoothTransition.one_of_one_le hs.le).deriv_eq]
      simp
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun c => ⟨fun t => smoothTransition (t - c),
    fun t => deriv smoothTransition (t - c), fun t => ?_, hc.comp (continuous_sub_right c),
    fun t => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun t ht => smoothTransition.zero_of_nonpos (sub_nonpos.2 ht),
    fun t ht => smoothTransition.one_of_one_le (by linarith), fun t => ?_,
    fun t ht => h0 _ (ht.imp (fun h => by linarith) fun h => by linarith)⟩⟩
  · exact ((hs.differentiable one_ne_zero _).hasDerivAt.comp_sub_const t c)
  · by_cases h : t - c ∈ Icc (0 : ℝ) 1
    · exact le_max_of_le_left (hC _ h)
    · show |deriv smoothTransition (t - c)| ≤ _
      rw [h0 _ (by simp only [mem_Icc, not_and_or, not_le] at h; exact h), abs_zero]
      exact le_max_right _ _

/-- A path of operators times a bounded continuous function. -/
def scalePath (χ : ℝ → ℝ) (hχ : Continuous χ) {C : ℝ} (hC : ∀ t, |χ t| ≤ C)
    (m : ℝ →ᵇ (H →L[ℝ] H)) : ℝ →ᵇ (H →L[ℝ] H) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => χ t • m t) (hχ.smul m.continuous)
    (C * ‖m‖) fun t => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hC t) (m.norm_coe_le_norm t) (norm_nonneg _)
      ((abs_nonneg _).trans (hC t))

/-- The value of the scaled path. -/
@[simp]
theorem scalePath_apply (χ : ℝ → ℝ) (hχ : Continuous χ) {C : ℝ} (hC : ∀ t, |χ t| ≤ C)
    (m : ℝ →ᵇ (H →L[ℝ] H)) (t : ℝ) : scalePath χ hχ hC m t = χ t • m t := rfl

variable {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- At one end a solution is controlled by its values on the step. -/
theorem norm_mul_le_of_isWeak {B₀ : H →L[ℝ] H} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator i A B₀ G) {χ d : ℝ → ℝ} {Cd η R : ℝ} (hχ : ∀ t, HasDerivAt χ (d t) t)
    (hd : Continuous d) (hχ01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hdC : ∀ t, |d t| ≤ Cd) (hη : 0 ≤ η)
    (hB : ∀ t, χ t ≠ 0 → ‖B t - B₀‖ ≤ η) {v : ℝ →ᵇ H} (hv : IsWeak i A B 0 v) (hR : 0 ≤ R)
    (hmid : ∀ t, d t ≠ 0 → ‖v t‖ ≤ R) (t : ℝ) :
    ‖χ t • v t‖ ≤ ‖G‖ * (Cd * R + η * ‖v‖) := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hχ1 : ∀ t, |χ t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩
  have hCd : 0 ≤ Cd := (abs_nonneg _).trans (hdC 0)
  let u : ℝ →ᵇ H := mulOp (scalePath χ hχc hχ1
    (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) v
  let g : ℝ →ᵇ H := mulOp (scalePath χ hχc hχ1
      (BoundedContinuousFunction.const ℝ B₀ - B)) v +
    mulOp (scalePath d hd hdC
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H))) v
  have hweak : IsWeak i A (fun _ => B₀) g u := by
    have h := (hv.timeSmul hχ).change fun _ => B₀
    convert h using 1
    · funext s
      simp [g, smul_sub]
      abel
    · funext s
      simp [u]
  have hu : G g = u := hG.apply_eq hweak
  have hg : ‖g‖ ≤ Cd * R + η * ‖v‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_
    have hgs : g s = χ s • (B₀ - B s) (v s) + d s • v s := by simp [g]
    rw [hgs, add_comm (Cd * R)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rcases eq_or_ne (χ s) 0 with h | h
      · simp only [h, zero_smul, norm_zero]
        positivity
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 s)).trans ?_
        refine ((B₀ - B s).le_opNorm _).trans ?_
        exact mul_le_mul ((norm_sub_rev _ _).trans_le (hB s h)) (v.norm_coe_le_norm s)
          (norm_nonneg _) hη
    · rcases eq_or_ne (d s) 0 with h | h
      · simp only [h, zero_smul, norm_zero]
        positivity
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hdC s) (hmid s h) (norm_nonneg _) hCd
  calc ‖χ t • v t‖ = ‖G g t‖ := by rw [hu]; simp [u]
    _ ≤ ‖G g‖ := (G g).norm_coe_le_norm t
    _ ≤ _ := (G.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _))

variable (hp : IsEndOperator i A Bp Gp) (hm : IsEndOperator i A Bm Gm)
  (hBp : ∀ η > 0, ∃ a, ∀ t, a ≤ t → ‖B t - Bp‖ ≤ η)
  (hBm : ∀ η > 0, ∃ a, ∀ t, t ≤ -a → ‖B t - Bm‖ ≤ η)

include hp hm hBp hBm in
/-- A bounded solution of the homogeneous equation is bounded by its values on a compact
interval. -/
theorem exists_norm_le_of_isWeak :
    ∃ a K : ℝ, 0 ≤ a ∧ 0 ≤ K ∧ ∀ (v : ℝ →ᵇ H), IsWeak i A B 0 v → ∀ R : ℝ,
      (∀ t, |t| ≤ a → ‖v t‖ ≤ R) → ‖v‖ ≤ K * R := by
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  set η := 1 / (2 * (‖Gp‖ + ‖Gm‖ + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηG : ∀ g, 0 ≤ g → g ≤ ‖Gp‖ + ‖Gm‖ → g * η ≤ 1 / 2 := fun g h0 h => by
    rw [hη, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨a₁, ha₁⟩ := hBp η hη0
  obtain ⟨a₂, ha₂⟩ := hBm η hη0
  set a := |a₁| + |a₂| with ha
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep a
  obtain ⟨ξ, e, hξ, he, hξ01, hξ0, hξ1, heC, he0⟩ := hstep (-a - 1)
  refine ⟨a + 1, 2 * ((‖Gp‖ + ‖Gm‖) * Cd + 1), by positivity, by positivity,
    fun v hv R hR => ?_⟩
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (by rw [abs_zero]; positivity))
  have hle : ∀ t, ‖v t‖ ≤ ((‖Gp‖ + ‖Gm‖) * Cd + 1) * R + ‖v‖ / 2 := fun t => by
    rcases le_or_gt |t| (a + 1) with ht | ht
    · have hRR : R ≤ ((‖Gp‖ + ‖Gm‖) * Cd + 1) * R :=
        le_mul_of_one_le_left hR0 (le_add_of_nonneg_left (by positivity))
      linarith [hR t ht, norm_nonneg v]
    have hfin : ∀ g, 0 ≤ g → g ≤ ‖Gp‖ + ‖Gm‖ →
        g * (Cd * R + η * ‖v‖) ≤ ((‖Gp‖ + ‖Gm‖) * Cd + 1) * R + ‖v‖ / 2 := fun g h0 h => by
      have h1 := mul_le_mul_of_nonneg_right h (mul_nonneg hCd hR0)
      have h2 := mul_le_mul_of_nonneg_right (hηG g h0 h) (norm_nonneg v)
      linarith
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      have h := norm_mul_le_of_isWeak hp hχ hd hχ01 hdC hη0.le (fun s hs => ha₁ s (by
          have : a < s := lt_of_not_ge fun h => hs (hχ0 s h)
          linarith [le_abs_self a₁, abs_nonneg a₂])) hv hR0 (fun s hs => hR s ?_) t
      · rw [hχ1 t ht.le, one_smul] at h
        exact h.trans (hfin _ (norm_nonneg Gp) (le_add_of_nonneg_right (norm_nonneg Gm)))
      · have h1 : a ≤ s := le_of_not_gt fun h => hs (hd0 s (.inl h))
        have h2 : s ≤ a + 1 := le_of_not_gt fun h => hs (hd0 s (.inr h))
        exact abs_le.2 ⟨by linarith [abs_nonneg a₁, abs_nonneg a₂], h2⟩
    · rw [abs_of_neg h0] at ht
      have h := norm_mul_le_of_isWeak hm (χ := fun s => 1 - ξ s) (d := fun s => -e s)
          (fun s => by simpa using (hξ s).const_sub 1) he.neg
          (fun s => ⟨by linarith [(hξ01 s).2], by linarith [(hξ01 s).1]⟩)
          (fun s => by simpa using heC s) hη0.le (fun s hs => ha₂ s (by
          have : s < -a := lt_of_not_ge fun h => hs (by rw [hξ1 s (by linarith)]; ring)
          linarith [le_abs_self a₂, abs_nonneg a₁])) hv hR0 (fun s hs => hR s ?_) t
      · rw [hξ0 t (by linarith), sub_zero, one_smul] at h
        exact h.trans (hfin _ (norm_nonneg Gm) (le_add_of_nonneg_left (norm_nonneg Gp)))
      · have h1 : -a - 1 ≤ s := le_of_not_gt fun h => hs (by simp [he0 s (.inl h)])
        have h2 : s ≤ -a - 1 + 1 := le_of_not_gt fun h => hs (by simp [he0 s (.inr h)])
        exact abs_le.2 ⟨by linarith, by linarith [abs_nonneg a₁, abs_nonneg a₂]⟩
  have := (BoundedContinuousFunction.norm_le (by positivity)).2 hle
  linarith

include hp hm hBp hBm in
/-- **The kernel.**  The bounded solutions of the homogeneous equation form a space of finite
dimension. -/
theorem exists_finiteDimensional_solutions :
    ∃ K : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ K ∧ ∀ v : ℝ →ᵇ H, IsWeak i A B 0 v → v ∈ K := by
  obtain ⟨a, C, ha, hC, hbd⟩ := exists_norm_le_of_isWeak hp hm hBp hBm
  let K : Submodule ℝ (ℝ →ᵇ H) :=
    { carrier := {v | IsWeak i A B 0 v}
      zero_mem' := fun φ t => by simpa using hasDerivAt_const t (0 : ℝ)
      add_mem' := fun {x y} hx hy => by
        have h := hx.add hy
        rwa [add_zero] at h
      smul_mem' := fun c x hx => by
        have h := hx.smul c
        rwa [smul_zero] at h }
  refine ⟨K, ?_, fun v hv => hv⟩
  set M := mulOp (BoundedContinuousFunction.const ℝ Bp - B)
  have hfix : ∀ v ∈ K, Gp (M v) = v := fun v hv => hp.apply_eq (by
    convert hv.change fun _ => Bp using 1
    funext s
    simp [M])
  obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ :=
    hp.exists_low (1 / (4 * (C * ‖M‖ + 1))) (by positivity)
  set h := 1 / (4 * (C * ‖M‖ + 1) * (|L| + 1)) with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (a / h)
  let Φ : K →ₗ[ℝ] (Finset.Icc (-(n : ℤ)) n → W) := LinearMap.pi fun j =>
    LinearMap.codRestrict W ((BoundedContinuousFunction.evalCLM ℝ (((j : ℤ) : ℝ) * h)).toLinearMap
      ∘ₗ G₀.toLinearMap ∘ₗ M.toLinearMap ∘ₗ K.subtype) fun v => hmem _ _
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun v hv => ?_)
  have hmid : ∀ t, |t| ≤ a → ‖(v : ℝ →ᵇ H) t‖ ≤
      (1 / (4 * (C * ‖M‖ + 1)) + |L| * h) * (‖M‖ * ‖(v : ℝ →ᵇ H)‖) := fun t ht => by
    have hle : |t / h| ≤ n := by
      rw [abs_div, abs_of_pos hh0]
      exact (div_le_div_of_nonneg_right ht hh0.le).trans hn
    obtain ⟨hlo, hhi⟩ := abs_le.1 hle
    have hj : ⌊t / h⌋ ∈ Finset.Icc (-(n : ℤ)) n := Finset.mem_Icc.2
      ⟨Int.le_floor.2 (by simpa using hlo), Int.floor_le_iff.2 (by simp; linarith)⟩
    have h0 : G₀ (M v) ((⌊t / h⌋ : ℝ) * h) = 0 :=
      congrArg (fun w : W => (w : H)) (congrFun hv ⟨_, hj⟩)
    have hdist : |t - (⌊t / h⌋ : ℝ) * h| ≤ h := by
      rw [show t - (⌊t / h⌋ : ℝ) * h = (t / h - ⌊t / h⌋) * h by field_simp, abs_mul,
        abs_of_pos hh0, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
      exact mul_le_of_le_one_left hh0.le (by linarith [Int.lt_floor_add_one (t / h)])
    have h1 : ‖(Gp - G₀) (M v) t‖ ≤ 1 / (4 * (C * ‖M‖ + 1)) * ‖M v‖ :=
      (((Gp - G₀) (M v)).norm_coe_le_norm t).trans (((Gp - G₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hclose (norm_nonneg _)))
    have h2 : ‖G₀ (M v) t‖ ≤ |L| * h * ‖M v‖ := by
      have h3 := hlip (M v) ((⌊t / h⌋ : ℝ) * h) t
      rw [h0, sub_zero] at h3
      refine h3.trans ?_
      rw [mul_right_comm |L| h]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)) hdist
        (abs_nonneg _) (by positivity)
    calc ‖(v : ℝ →ᵇ H) t‖ = ‖(Gp - G₀) (M v) t + G₀ (M v) t‖ := by
          rw [sub_apply, BoundedContinuousFunction.sub_apply, sub_add_cancel, hfix v v.2]
      _ ≤ (1 / (4 * (C * ‖M‖ + 1)) + |L| * h) * ‖M v‖ := by
          rw [add_mul]
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := mul_le_mul_of_nonneg_left (M.le_opNorm _) (by positivity)
  have hv' := hbd v v.2 _ hmid
  have hsmall : C * ((1 / (4 * (C * ‖M‖ + 1)) + |L| * h) * ‖M‖) ≤ 1 / 2 := by
    have h1 : |L| * h ≤ 1 / (4 * (C * ‖M‖ + 1)) := by
      rw [hh, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg L, mul_nonneg hC (norm_nonneg M)]
    calc C * ((1 / (4 * (C * ‖M‖ + 1)) + |L| * h) * ‖M‖)
        = C * ‖M‖ * (1 / (4 * (C * ‖M‖ + 1)) + |L| * h) := by ring
      _ ≤ C * ‖M‖ * (2 / (4 * (C * ‖M‖ + 1))) := by
          refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl h1).trans_eq ?_) (by positivity)
          ring
      _ ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg hC (norm_nonneg M)]
  refine Subtype.ext (norm_le_zero_iff.1 ?_)
  nlinarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (v : ℝ →ᵇ H))]

/-- A term of order zero small near infinity, applied after an operator which is close to finite
dimensional ones, Lipschitz in time, is close to finite rank. -/
theorem exists_finiteRank_of_low {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hlow : ∀ δ > 0, ∃ (W : Submodule ℝ H) (L : ℝ) (G₀ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      FiniteDimensional ℝ W ∧ (∀ f t, G₀ f t ∈ W) ∧ ‖G - G₀‖ ≤ δ ∧
        ∀ f s t, ‖G₀ f t - G₀ f s‖ ≤ L * ‖f‖ * |t - s|) (m : ℝ →ᵇ (H →L[ℝ] H))
    (hm : ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ η) (Q : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) {ζ : ℝ}
    (hζ : 0 < ζ) :
    ∃ K : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), FiniteDimensional ℝ (LinearMap.range K.toLinearMap) ∧
      ‖mulOp m ∘L G ∘L Q - K‖ ≤ ζ := by
  obtain ⟨a, ha⟩ := hm (ζ / (2 * (‖G ∘L Q‖ + 1))) (by positivity)
  set θ : ℝ → ℝ := fun t => max 0 (min 1 (a + 1 - |t|)) with hθ
  have hθc : Continuous θ := by fun_prop
  have hθ01 : ∀ t, θ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hθ1 : ∀ t, |θ t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [(hθ01 t).1], (hθ01 t).2⟩
  obtain ⟨K, hK, hKle⟩ := exists_finiteRank_mulOp_comp (m := scalePath θ hθc hθ1 m) (a := a + 1)
    (G := G ∘L Q) (fun t ht => by
      have : θ t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [this])
    (fun δ hδ => by
      obtain ⟨W, L, G₀, hW, hmem, hclose, hlip⟩ := hlow (δ / (‖Q‖ + 1)) (by positivity)
      refine ⟨W, |L| * ‖Q‖, G₀ ∘L Q, hW, fun f t => hmem _ _, ?_, fun f s t => ?_⟩
      · rw [← ContinuousLinearMap.sub_comp]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        refine (mul_le_mul_of_nonneg_right hclose (norm_nonneg Q)).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg Q]
      · refine (hlip (Q f) s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        rw [mul_assoc]
        exact mul_le_mul (le_abs_self L) (Q.le_opNorm f) (norm_nonneg _) (abs_nonneg L))
    (half_pos hζ)
  refine ⟨K, hK, ?_⟩
  have hrest : ‖mulOp (m - scalePath θ hθc hθ1 m)‖ ≤ ζ / (2 * (‖G ∘L Q‖ + 1)) := by
    refine norm_mulOp_le_of_forall (by positivity) fun t => ?_
    rw [BoundedContinuousFunction.sub_apply, scalePath_apply]
    rcases le_or_gt a |t| with h | h
    · rw [show m t - θ t • m t = (1 - θ t) • m t by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hθ01 t).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hθ01 t).1])).trans (ha t h)
    · have : θ t = 1 := by
        rw [hθ]
        simp only [min_eq_left (by linarith : (1 : ℝ) ≤ a + 1 - |t|), max_eq_right zero_le_one]
      rw [this, one_smul, sub_self, norm_zero]
      positivity
  have hsplit : mulOp m ∘L G ∘L Q - K =
      mulOp (m - scalePath θ hθc hθ1 m) ∘L (G ∘L Q) +
        (mulOp (scalePath θ hθc hθ1 m) ∘L (G ∘L Q) - K) := by
    ext f t
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_add, Pi.add_apply,
      Pi.sub_apply, mulOp_apply]
    abel
  rw [hsplit]
  refine (ContinuousLinearMap.opNorm_add_le _ _).trans ?_
  have h1 := (ContinuousLinearMap.opNorm_comp_le (mulOp (m - scalePath θ hθc hθ1 m)) (G ∘L Q)).trans
    (mul_le_mul_of_nonneg_right hrest (norm_nonneg (G ∘L Q)))
  have h2 : ζ / (2 * (‖G ∘L Q‖ + 1)) * ‖G ∘L Q‖ ≤ ζ / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (G ∘L Q)]
  linarith

/-- A term of order zero small near infinity, applied after an end operator, is close to finite
rank. -/
theorem IsEndOperator.exists_finiteRank {B₀ : H →L[ℝ] H} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hG : IsEndOperator i A B₀ G) (m : ℝ →ᵇ (H →L[ℝ] H))
    (hm : ∀ η > 0, ∃ a, ∀ t, a ≤ |t| → ‖m t‖ ≤ η) (Q : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) {ζ : ℝ}
    (hζ : 0 < ζ) :
    ∃ K : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), FiniteDimensional ℝ (LinearMap.range K.toLinearMap) ∧
      ‖mulOp m ∘L G ∘L Q - K‖ ≤ ζ :=
  exists_finiteRank_of_low hG.exists_low m hm Q hζ

include hp hm hBp hBm in
/-- **The cokernel.**  Up to a space of finite dimension every bounded continuous right hand side
has a bounded solution. -/
theorem exists_finiteDimensional_cokernel [CompleteSpace H] :
    ∃ V : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ V ∧
      ∀ f : ℝ →ᵇ H, ∃ v g : ℝ →ᵇ H, IsWeak i A B g v ∧ f - g ∈ V := by
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep (-2)
  obtain ⟨ξ, e, hξ, he, hξ01, hξ0, hξ1, heC, he0⟩ := hstep 1
  set p : ℝ → ℝ := fun t => max 0 (min 1 t) with hp'
  have hpc : Continuous p := by fun_prop
  have hp01 : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h1 : ∀ {q : ℝ → ℝ}, (∀ t, q t ∈ Icc (0 : ℝ) 1) → ∀ t, |q t| ≤ 1 := fun h t =>
    abs_le.2 ⟨by linarith [(h t).1], (h t).2⟩
  have hξ'01 : ∀ t, 1 - ξ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [(hξ01 t).2], by linarith [(hξ01 t).1]⟩
  have hp'01 : ∀ t, 1 - p t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [(hp01 t).2], by linarith [(hp01 t).1]⟩
  set one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hξc : Continuous ξ := continuous_iff_continuousAt.2 fun t => (hξ t).continuousAt
  set Qp := mulOp (scalePath p hpc (h1 hp01) one)
  set Qm := mulOp (scalePath (fun t => 1 - p t) (continuous_const.sub hpc) (h1 hp'01) one)
  set mp := scalePath d hd hdC one +
    scalePath χ hχc (h1 hχ01) (B - BoundedContinuousFunction.const ℝ Bp)
  set mm := scalePath (fun t => -e t) he.neg (C := Cd) (fun t => by simpa using heC t) one +
    scalePath (fun t => 1 - ξ t) (continuous_const.sub hξc) (h1 hξ'01)
      (B - BoundedContinuousFunction.const ℝ Bm)
  obtain ⟨Kp, hKp, hKp'⟩ := hp.exists_finiteRank mp (fun η hη => by
    obtain ⟨a, ha⟩ := hBp η hη
    refine ⟨|a| + 3, fun t ht => ?_⟩
    have hd' : d t = 0 := hd0 t (by
      rcases le_abs.1 ht with h | h
      · exact .inr (by linarith [abs_nonneg a])
      · exact .inl (by linarith [abs_nonneg a]))
    show ‖d t • one t + χ t • (B t - Bp)‖ ≤ η
    rw [hd', zero_smul, zero_add, norm_smul, Real.norm_eq_abs]
    rcases le_abs.1 ht with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h1 hχ01 t)).trans
        (ha t (by linarith [le_abs_self a]))
    · rw [hχ0 t (by linarith [abs_nonneg a]), abs_zero, zero_mul]
      exact hη.le) Qp (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨Km, hKm, hKm'⟩ := hm.exists_finiteRank mm (fun η hη => by
    obtain ⟨a, ha⟩ := hBm η hη
    refine ⟨|a| + 3, fun t ht => ?_⟩
    have he' : e t = 0 := he0 t (by
      rcases le_abs.1 ht with h | h
      · exact .inr (by linarith [abs_nonneg a])
      · exact .inl (by linarith [abs_nonneg a]))
    show ‖(-e t) • one t + (1 - ξ t) • (B t - Bm)‖ ≤ η
    rw [he', neg_zero, zero_smul, zero_add, norm_smul, Real.norm_eq_abs]
    rcases le_abs.1 ht with h | h
    · rw [hξ1 t (by linarith [abs_nonneg a]), sub_self, abs_zero, zero_mul]
      exact hη.le
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h1 hξ'01 t)).trans
        (ha t (by linarith [le_abs_self a]))) Qm (show (0 : ℝ) < 1 / 4 by norm_num)
  set T := mulOp mp ∘L Gp ∘L Qp + mulOp mm ∘L Gm ∘L Qm
  set K := Kp + Km
  have hsmall : ‖-(T - K)‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg,
      show T - K = (mulOp mp ∘L Gp ∘L Qp - Kp) + (mulOp mm ∘L Gm ∘L Qm - Km) by
      simp only [T, K]; abel]
    linarith [norm_add_le (mulOp mp ∘L Gp ∘L Qp - Kp) (mulOp mm ∘L Gm ∘L Qm - Km)]
  set U := Units.oneSub (-(T - K)) hsmall
  have hfin : FiniteDimensional ℝ (LinearMap.range K.toLinearMap) := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := LinearMap.range Kp.toLinearMap ⊔ LinearMap.range Km.toLinearMap) ?_
    rintro _ ⟨f, rfl⟩
    exact Submodule.add_mem_sup ⟨f, rfl⟩ ⟨f, rfl⟩
  refine ⟨LinearMap.range K.toLinearMap, hfin, fun f => ?_⟩
  set r := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f
  have hr : r + (T r - K r) = f := by
    have h := congrArg (fun L : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => L f) U.mul_inv
    simp only [U, r, Units.val_oneSub, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      neg_apply] at h ⊢
    refine Eq.trans ?_ h
    abel
  set up := Gp (Qp r)
  set um := Gm (Qm r)
  refine ⟨mulOp (scalePath χ hχc (h1 hχ01) one) up +
    mulOp (scalePath (fun t => 1 - ξ t) (continuous_const.sub hξc) (h1 hξ'01) one) um, r + T r,
    ?_, ⟨-r, ?_⟩⟩
  · have hup := ((hp.isWeak (Qp r)).timeSmul hχ).change B
    have hum := ((hm.isWeak (Qm r)).timeSmul (χ := fun t => 1 - ξ t) (d := fun t => -e t)
      (fun t => by simpa using (hξ t).const_sub 1)).change B
    convert hup.add hum using 1
    · funext t
      have hpr : χ t • (p t • r t) + (1 - ξ t) • ((1 - p t) • r t) = r t := by
        have ha : χ t * p t = p t := by
          rcases le_or_gt t 0 with h | h
          · rw [show p t = 0 from max_eq_left ((min_le_right _ _).trans h), mul_zero]
          · rw [hχ1 t (by linarith), one_mul]
        have hb : (1 - ξ t) * (1 - p t) = 1 - p t := by
          rcases le_or_gt t 1 with h | h
          · rw [hξ0 t h, sub_zero, one_mul]
          · rw [show p t = 1 by simp [hp', min_eq_left h.le], sub_self, mul_zero]
        rw [smul_smul, smul_smul, ha, hb, ← add_smul, add_sub_cancel, one_smul]
      conv_lhs => rw [BoundedContinuousFunction.add_apply, ← hpr]
      simp [T, mp, mm, one, Qp, Qm, smul_sub]
      module
    · funext t
      simp [one, up, um]
  · simp only [← hr, map_neg, ContinuousLinearMap.coe_coe]
    abel

end FarTopology.InstantonClosed.Cylinder
