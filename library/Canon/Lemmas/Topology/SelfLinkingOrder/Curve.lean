/-
The curve of a knot and its push-off: bounds and local dependence of the Gauss integrand.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Family
import Canon.Lemmas.Topology.SelfLinkingOrder.Integral

/-!
# The Gauss integrand of a knot and its push-off

For a knot `M` with a field `ν` along it, the Gauss integrand of the curve of `M` and the curve
pushed off by `ε • ν`

* is bounded in terms of a bound for the velocity and a lower bound for the distance of the two
  points (`SelfLinkingOrder.abs_gaussIntegrand_curve_le`);
* depends only on the knot and the field near the two parameters
  (`SelfLinkingOrder.gaussIntegrand_congr_of_eqOn`, for the normal part of a field).

`SelfLinkingOrder.exists_pos_forall_pushLinking`: for all small `ε`, the push-off does not meet the
knot, and the linking integral is the limiting one.
-/

open Set Function Filter Real GaussLinking ParametrizedKnot
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace SelfLinkingOrder

/-- The coordinates of a vector are bounded by its Euclidean length. -/
theorem norm_coords_le (v : EuclideanSpace ℝ (Fin 3)) : ‖coords v‖ ≤ ‖v‖ := by
  rw [coords_apply]
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨PiLp.norm_apply_le v 0, PiLp.norm_apply_le v 1, PiLp.norm_apply_le v 2⟩

/-- The Euclidean length of a vector in terms of its coordinates. -/
theorem sqrt_dot3_coords (v : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (dot3 (coords v) (coords v)) = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, coords_apply]
  congr 1
  simp only [dot3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

/-- The curve of a knot is smooth. -/
theorem contDiff_curve (M : ParametrizedKnot) : ContDiff ℝ ∞ M.curve :=
  coords.contDiff.comp (M.contDiff'.comp (contDiff_const.mul contDiff_id))

/-- A smooth field along the circle is smooth in coordinates. -/
theorem contDiff_circleField {ν : Circle → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ fun t => ν (Circle.exp t)) : ContDiff ℝ ∞ (circleField ν) :=
  coords.contDiff.comp (hν.comp (contDiff_const.mul contDiff_id))

/-- The derivative of a field along the circle in coordinates. -/
theorem hasDerivAt_circleField {ν : Circle → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ fun t => ν (Circle.exp t)) (t : ℝ) : HasDerivAt (circleField ν)
      (coords ((2 * π) • deriv (fun s => ν (Circle.exp s)) (2 * π * t))) t := by
  have hd : DifferentiableAt ℝ (fun s => ν (Circle.exp s)) (2 * π * t) :=
    (hν.differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 := HasDerivAt.scomp t hd.hasDerivAt h1
  exact coords.hasFDerivAt.comp_hasDerivAt t h2

/-- A continuous function of the angle that only depends on the point of the circle is
bounded. -/
theorem exists_forall_norm_le {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f)
    (hper : ∀ t t', Circle.exp t = Circle.exp t' → f t = f t') : ∃ C, 0 ≤ C ∧ ∀ t, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  obtain ⟨t₁, ht₁, he⟩ := exists_mem_Icc_exp_eq (Circle.exp t)
  rw [hper t t₁ he.symm]
  exact (hC t₁ ht₁).trans (le_max_left _ _)

/-- For all small `ε > 0`, the push-off of a knot by `ε` times a nowhere zero normal field does not
meet the knot, and the linking integral of the knot with it is the limiting one. -/
theorem exists_pos_forall_pushLinking (M : ParametrizedKnot) {ν : Circle → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ fun t => ν (Circle.exp t))
    (hn : ∀ t, ⟪ν (Circle.exp t), deriv (fun t => M.toFun (Circle.exp t)) t⟫_ℝ = 0)
    (h0 : ∀ z, ν z ≠ 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, (∀ s t, M.curve s ≠ M.curve t + ε • circleField ν t) ∧
      M.pushLinking ν ε = M.limPushLinking ν := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hγ : ContDiff ℝ 2 M.curve := (contDiff_curve M).of_le h2
  have hνc : ContDiff ℝ 2 (circleField ν) := (contDiff_circleField hν).of_le h2
  obtain ⟨ε₀, hε₀, hne⟩ := FramedTangleB.exists_forall_pushOff_ne (γ := fun _ => M.curve)
    (ν := fun _ => circleField ν) (hγ.comp contDiff_snd) (hνc.continuous.comp continuous_snd)
    (fun _ t => M.curve_add_one t) (fun _ t => circleField_add_one ν t) (a := 0) (b := 0)
    (fun _ _ t => M.deriv_curve_ne_zero t) (fun _ _ t t' h => M.exists_int_of_curve_eq h)
    (fun _ _ t r => circleField_ne_smul_deriv_curve hn h0 t r)
  have hne' : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ s t, M.curve s ≠ M.curve t + ε • circleField ν t :=
    fun ε hε s t h => hne 0 ⟨le_rfl, le_rfl⟩ ε hε t s h.symm
  refine ⟨ε₀, hε₀, fun ε hε => ⟨hne' ε hε, ?_⟩⟩
  refine (limPushLinking_eq_of_forall ⟨ε, hε.1, fun ε' hε' => ?_⟩).symm
  refine FramedTangleB.gaussLinking_pushOff_eq_of_forall_ne hγ hνc M.curve_add_one
    (circleField_add_one ν) fun e he s t => hne' e ⟨?_, ?_⟩ s t
  · exact lt_of_lt_of_le (lt_min hε'.1 hε.1) he.1
  · exact he.2.trans ((max_le hε'.2 le_rfl).trans hε.2)

/-- A bound for the Gauss integrand of a knot and its push-off, at two parameters whose points
are at distance at least `ρ`. -/
theorem abs_gaussIntegrand_curve_le (M : ParametrizedKnot) {ν : Circle → EuclideanSpace ℝ (Fin 3)}
    (hν : ContDiff ℝ ∞ fun t => ν (Circle.exp t)) {ε V ρ a b : ℝ}
    (hV : ∀ θ, ‖deriv (fun θ => M.toFun (Circle.exp θ)) θ‖ ≤ V)
    (hν' : ∀ θ, ‖ε • deriv (fun θ => ν (Circle.exp θ)) θ‖ ≤ 1) (hρ : 0 < ρ)
    (hdist : ρ ≤ ‖M.toFun (Circle.exp (2 * π * a)) -
      (M.toFun (Circle.exp (2 * π * b)) + ε • ν (Circle.exp (2 * π * b)))‖) :
    |gaussIntegrand (deriv M.curve a) (deriv (fun t => M.curve t + ε • circleField ν t) b)
      (M.curve a - (M.curve b + ε • circleField ν b))| ≤
      6 * (2 * π * V) * (2 * π * (V + 1)) / ρ ^ 2 := by
  have h2π : ‖(2 * π : ℝ)‖ = 2 * π := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have e1 : ‖deriv M.curve a‖ ≤ 2 * π * V := by
    rw [(M.hasDerivAt_curve a).deriv]
    refine (norm_coords_le _).trans ?_
    rw [norm_smul, h2π]
    exact mul_le_mul_of_nonneg_left (hV _) (by positivity)
  have e2 : ‖deriv (fun t => M.curve t + ε • circleField ν t) b‖ ≤ 2 * π * (V + 1) := by
    have hd : HasDerivAt (fun t => M.curve t + ε • circleField ν t)
        (coords ((2 * π) • deriv (fun s => M.toFun (Circle.exp s)) (2 * π * b)) +
          ε • coords ((2 * π) • deriv (fun s => ν (Circle.exp s)) (2 * π * b))) b :=
      (M.hasDerivAt_curve b).add ((hasDerivAt_circleField hν b).const_smul ε)
    rw [hd.deriv]
    refine (norm_add_le _ _).trans ?_
    have h3 : ‖coords ((2 * π) • deriv (fun s => M.toFun (Circle.exp s)) (2 * π * b))‖ ≤
        2 * π * V := by
      refine (norm_coords_le _).trans ?_
      rw [norm_smul, h2π]
      exact mul_le_mul_of_nonneg_left (hV _) (by positivity)
    have h4 : ‖ε • coords ((2 * π) • deriv (fun s => ν (Circle.exp s)) (2 * π * b))‖ ≤
        2 * π * 1 := by
      rw [← map_smul, smul_comm]
      refine (norm_coords_le _).trans ?_
      rw [norm_smul, h2π]
      exact mul_le_mul_of_nonneg_left (hν' _) (by positivity)
    linarith
  have e3 : ρ ≤ Real.sqrt (dot3 (M.curve a - (M.curve b + ε • circleField ν b))
      (M.curve a - (M.curve b + ε • circleField ν b))) := by
    have h5 : M.curve a - (M.curve b + ε • circleField ν b) =
        coords (M.toFun (Circle.exp (2 * π * a)) -
          (M.toFun (Circle.exp (2 * π * b)) + ε • ν (Circle.exp (2 * π * b)))) := by
      simp only [curve, circleField, map_sub, map_add, map_smul]
    rw [h5, sqrt_dot3_coords]
    exact hdist
  exact abs_gaussIntegrand_le e1 e2 hρ e3

/-- The Gauss integrand of a knot and its push-off along the normal part of a field only depends
on the knot and the field near the two parameters. -/
theorem gaussIntegrand_congr_of_eqOn {M M' : ParametrizedKnot}
    {φ φ' : Circle → EuclideanSpace ℝ (Fin 3)} {O : Set ℝ}
    (hO : IsOpen O) (hM : ∀ θ ∈ O, M'.toFun (Circle.exp θ) = M.toFun (Circle.exp θ))
    (hφ : ∀ θ ∈ O, φ' (Circle.exp θ) = φ (Circle.exp θ)) {a b : ℝ} (ha : 2 * π * a ∈ O)
    (hb : 2 * π * b ∈ O) (ε : ℝ) :
    gaussIntegrand (deriv M'.curve a)
        (deriv (fun t => M'.curve t + ε • circleField (normalPart M'.toFun φ') t) b)
        (M'.curve a - (M'.curve b + ε • circleField (normalPart M'.toFun φ') b)) =
      gaussIntegrand (deriv M.curve a)
        (deriv (fun t => M.curve t + ε • circleField (normalPart M.toFun φ) t) b)
        (M.curve a - (M.curve b + ε • circleField (normalPart M.toFun φ) b)) := by
  have hτ : ∀ θ ∈ O, deriv (fun θ => M'.toFun (Circle.exp θ)) θ =
      deriv (fun θ => M.toFun (Circle.exp θ)) θ := fun θ hθ =>
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (hO.mem_nhds hθ) hM)
  have hν : ∀ θ ∈ O, normalPart M'.toFun φ' (Circle.exp θ) =
      normalPart M.toFun φ (Circle.exp θ) := fun θ hθ => by
    rw [normalPart_exp, normalPart_exp, hτ θ hθ, hφ θ hθ]
  have hO' : IsOpen ((fun t : ℝ => 2 * π * t) ⁻¹' O) :=
    hO.preimage (continuous_const.mul continuous_id)
  have hc : ∀ t ∈ (fun t : ℝ => 2 * π * t) ⁻¹' O, M'.curve t = M.curve t := fun t ht => by
    simp only [curve]
    rw [hM _ ht]
  have hf : ∀ t ∈ (fun t : ℝ => 2 * π * t) ⁻¹' O,
      M'.curve t + ε • circleField (normalPart M'.toFun φ') t =
        M.curve t + ε • circleField (normalPart M.toFun φ) t := fun t ht => by
    rw [hc t ht]
    simp only [circleField]
    rw [hν _ ht]
  have hb' : b ∈ (fun t : ℝ => 2 * π * t) ⁻¹' O := hb
  rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (hO'.mem_nhds ha) hc),
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (hO'.mem_nhds hb') hf), hc a ha, hf b hb']

end SelfLinkingOrder
