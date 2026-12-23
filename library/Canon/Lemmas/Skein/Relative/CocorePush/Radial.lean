/-
Radial pushes of a Euclidean space away from a point.
-/
import Canon.Lemmas.PlaneIsotopy.Radial

/-!
# Radial pushes away from a point

For `0 ≤ τ < 1` the radial map `Skein.CocorePush.shrink τ` of a Euclidean space multiplies the
ball of radius `2` by the factor `1 - τ`, moves every point towards the origin along its ray and
is the identity outside the ball of radius `3`.  It is a diffeomorphism; its inverse
`Skein.CocorePush.grow τ` moves every point away from the origin along its ray and carries the
complement of the ball of radius `2 (1 - τ)` to the complement of the ball of radius `2`.  As
`τ` tends to `1` the maps `grow τ` push more and more of the space out of the ball of radius
`2`; they depend smoothly on `τ` and on the point together.

`Skein.CocorePush.pushPlane w τ` is the map `grow τ` with the origin moved to the point `w`.
When `w` lies in the open unit ball the push keeps the complement of the open unit ball in
itself, since the unit ball is convex, and it carries the complement of the ball of radius
`2 (1 - τ)` about `w` out of the closed unit ball.

## Main definitions and results

* `Skein.CocorePush.shrink`, `Skein.CocorePush.grow`: the radial maps.
* `Skein.CocorePush.contDiff_grow_comp`: smoothness of `grow` in the parameter and the point.
* `Skein.CocorePush.pushPlane`, `Skein.CocorePush.pullPlane`: the push away from `w` and its
  inverse; `one_le_norm_pushPlane`, `one_lt_norm_pushPlane`.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein.CocorePush

/-! ### The factor -/

/-- The factor of the radial shrinking map at the parameter `τ` and the squared radius `u`: it is
`1 - τ` for `u ≤ 4`, it is `1` for `u ≥ 9`, and it is nondecreasing in `u` when `τ ≥ 0`. -/
def shrinkFactor (τ u : ℝ) : ℝ :=
  1 - τ * (1 - Real.smoothTransition ((u - 4) / 5))

/-- The factor is at most `1`. -/
theorem shrinkFactor_le_one {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : shrinkFactor τ u ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((u - 4) / 5)
  unfold shrinkFactor
  nlinarith

/-- The factor is at least `1 - τ`. -/
theorem le_shrinkFactor {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) : 1 - τ ≤ shrinkFactor τ u := by
  have h1 := Real.smoothTransition.nonneg ((u - 4) / 5)
  unfold shrinkFactor
  nlinarith

/-- The factor is nondecreasing in the squared radius. -/
theorem monotone_shrinkFactor {τ : ℝ} (hτ : 0 ≤ τ) : Monotone (shrinkFactor τ) := by
  intro u v huv
  have h1 : (u - 4) / 5 ≤ (v - 4) / 5 := by linarith
  have h2 := Real.smoothTransition.monotone h1
  unfold shrinkFactor
  nlinarith

/-- The factor is continuous in the squared radius. -/
theorem continuous_shrinkFactor (τ : ℝ) : Continuous (shrinkFactor τ) := by
  unfold shrinkFactor
  exact continuous_const.sub (continuous_const.mul (continuous_const.sub
    (Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _))))

/-- At the parameter `0` the factor is `1`. -/
theorem shrinkFactor_zero (u : ℝ) : shrinkFactor 0 u = 1 := by
  simp [shrinkFactor]

/-- For squared radius at most `4` the factor is `1 - τ`. -/
theorem shrinkFactor_of_le (τ : ℝ) {u : ℝ} (hu : u ≤ 4) : shrinkFactor τ u = 1 - τ := by
  have h : (u - 4) / 5 ≤ 0 := by linarith
  rw [shrinkFactor, Real.smoothTransition.zero_of_nonpos h]
  ring

/-- For squared radius at least `9` the factor is `1`. -/
theorem shrinkFactor_of_ge (τ : ℝ) {u : ℝ} (hu : 9 ≤ u) : shrinkFactor τ u = 1 := by
  have h : 1 ≤ (u - 4) / 5 := by linarith
  rw [shrinkFactor, Real.smoothTransition.one_of_one_le h]
  ring

/-! ### The radial maps -/

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The radial shrinking map: the point `x` goes to its multiple by the factor
`shrinkFactor τ (‖x‖ ^ 2)`. -/
def shrink (τ : ℝ) (x : P) : P :=
  shrinkFactor τ (‖x‖ ^ 2) • x

/-- The radial shrinking map is a bijection for `0 ≤ τ < 1`. -/
theorem bijective_shrink {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) : Bijective (shrink τ : P → P) :=
  ⟨PlaneIsotopy.radial_injective (sub_pos.2 hτ.2) (monotone_shrinkFactor hτ.1)
      (le_shrinkFactor hτ.1),
    PlaneIsotopy.radial_surjective (sub_pos.2 hτ.2) (continuous_shrinkFactor τ)
      (le_shrinkFactor hτ.1)⟩

/-- The radial growing map: the inverse of the radial shrinking map. -/
def grow (τ : ℝ) : P → P :=
  invFun (shrink τ)

/-- Growing and then shrinking gives the identity. -/
theorem shrink_grow {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (x : P) : shrink τ (grow τ x) = x :=
  rightInverse_invFun (bijective_shrink hτ).2 x

/-- Shrinking and then growing gives the identity. -/
theorem grow_shrink {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (x : P) : grow τ (shrink τ x) = x :=
  leftInverse_invFun (bijective_shrink hτ).1 x

/-- At the parameter `0` the shrinking map is the identity. -/
theorem shrink_zero (x : P) : shrink 0 x = x := by
  rw [shrink, shrinkFactor_zero, one_smul]

/-- At the parameter `0` the growing map is the identity. -/
theorem grow_zero (x : P) : grow 0 x = x := by
  have h := grow_shrink (P := P) (τ := 0) ⟨le_rfl, zero_lt_one⟩ x
  rwa [shrink_zero] at h

/-- The shrinking map is the identity outside the ball of radius `3`. -/
theorem shrink_of_le_norm (τ : ℝ) {x : P} (hx : 3 ≤ ‖x‖) : shrink τ x = x := by
  have h : (9 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  rw [shrink, shrinkFactor_of_ge τ h, one_smul]

/-- The growing map is the identity outside the ball of radius `3`. -/
theorem grow_of_le_norm {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {x : P} (hx : 3 ≤ ‖x‖) :
    grow τ x = x := by
  have h := grow_shrink hτ x
  rwa [shrink_of_le_norm τ hx] at h

/-- The growing map moves every point away from the origin along its ray. -/
theorem exists_grow_eq_smul {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (x : P) :
    ∃ a : ℝ, 1 ≤ a ∧ grow τ x = a • x := by
  have h := shrink_grow hτ x
  have hpos : 0 < shrinkFactor τ (‖grow τ x‖ ^ 2) :=
    (sub_pos.2 hτ.2).trans_le (le_shrinkFactor hτ.1 _)
  refine ⟨(shrinkFactor τ (‖grow τ x‖ ^ 2))⁻¹,
    (one_le_inv₀ hpos).2 (shrinkFactor_le_one hτ.1 _), ?_⟩
  calc grow τ x = ((shrinkFactor τ (‖grow τ x‖ ^ 2))⁻¹ * shrinkFactor τ (‖grow τ x‖ ^ 2)) •
        grow τ x := by rw [inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (shrinkFactor τ (‖grow τ x‖ ^ 2))⁻¹ • shrink τ (grow τ x) := (smul_smul _ _ _).symm
    _ = (shrinkFactor τ (‖grow τ x‖ ^ 2))⁻¹ • x := by rw [h]

/-- The growing map carries the complement of the ball of radius `2 (1 - τ)` out of the ball of
radius `2`. -/
theorem lt_norm_grow {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {x : P} (hx : 2 * (1 - τ) < ‖x‖) :
    2 < ‖grow τ x‖ := by
  by_contra hcon
  have hle : ‖grow τ x‖ ≤ 2 := not_lt.1 hcon
  have h4 : ‖grow τ x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (grow τ x)]
  have h : (1 - τ) • grow τ x = x := by
    have h0 := shrink_grow hτ x
    rwa [shrink, shrinkFactor_of_le τ h4] at h0
  have h1 : ‖x‖ = (1 - τ) * ‖grow τ x‖ := by
    have h0 := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg (sub_pos.2 hτ.2).le] at h0
    exact h0.symm
  have h2 : (1 - τ) * ‖grow τ x‖ ≤ (1 - τ) * 2 :=
    mul_le_mul_of_nonneg_left hle (sub_pos.2 hτ.2).le
  linarith

/-- The shrinking map is smooth in the parameter and the point together. -/
theorem contDiff_shrink_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : V → ℝ}
    (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ fun p : V × P => shrink (θ p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : V × P => θ p.1 := hθ.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : V × P => ‖p.2‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : V × P => Real.smoothTransition ((‖p.2‖ ^ 2 - 4) / 5) :=
    Real.smoothTransition.contDiff.comp ((h2.sub contDiff_const).div_const _)
  have h4 : ContDiff ℝ ∞ fun p : V × P => shrinkFactor (θ p.1) (‖p.2‖ ^ 2) := by
    unfold shrinkFactor
    exact contDiff_const.sub (h1.mul (contDiff_const.sub h3))
  exact h4.smul contDiff_snd

/-- The derivative of `(v, x) ↦ (v, h v x)` is invertible as soon as the derivative of each
`h v` is. -/
theorem exists_equiv_hasFDerivAt_prodMk_param {V E' : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {h : V → E' → E'}
    (hh : ContDiff ℝ ∞ (fun q : V × E' => h q.1 q.2))
    (hder : ∀ v x, ∃ f' : E' ≃L[ℝ] E', HasFDerivAt (h v) (f' : E' →L[ℝ] E') x) (q : V × E') :
    ∃ F' : (V × E') ≃L[ℝ] (V × E'),
      HasFDerivAt (fun q : V × E' => (q.1, h q.1 q.2)) (F' : V × E' →L[ℝ] V × E') q := by
  obtain ⟨t, x⟩ := q
  obtain ⟨f', hf'⟩ := hder t x
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨D, hD⟩ : ∃ D : V × E' →L[ℝ] E',
      HasFDerivAt (fun q : V × E' => h q.1 q.2) D (t, x) :=
    ⟨_, (hh.differentiable hn (t, x)).hasFDerivAt⟩
  have h1 : HasFDerivAt (fun y : E' => (t, y)) (ContinuousLinearMap.inr ℝ V E') x :=
    hasFDerivAt_prodMk_right t x
  have h2 : HasFDerivAt (h t) (D.comp (ContinuousLinearMap.inr ℝ V E')) x :=
    hD.comp x h1
  have h3 : D.comp (ContinuousLinearMap.inr ℝ V E') = (f' : E' →L[ℝ] E') := h2.unique hf'
  have h4 : ∀ (v : V) (w : E'), D (v, w) = D (v, 0) + f' w := by
    intro v w
    have h5 : D (0, w) = f' w := congrArg (fun φ : E' →L[ℝ] E' => φ w) h3
    have h6 : ((v, w) : V × E') = (v, 0) + (0, w) := by simp
    rw [h6, map_add, h5]
  let g₁ : V × E' →L[ℝ] V × E' := (ContinuousLinearMap.fst ℝ V E').prod D
  let g₂ : V × E' →L[ℝ] V × E' := (ContinuousLinearMap.fst ℝ V E').prod
    ((f'.symm : E' →L[ℝ] E').comp (ContinuousLinearMap.snd ℝ V E' -
      D.comp ((ContinuousLinearMap.fst ℝ V E').prod 0)))
  have hl : Function.LeftInverse g₂ g₁ := by
    rintro ⟨v, w⟩
    change ((v, f'.symm (D (v, w) - D (v, 0))) : V × E') = (v, w)
    rw [h4 v w, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  have hr : Function.RightInverse g₂ g₁ := by
    rintro ⟨v, u⟩
    change ((v, D (v, f'.symm (u - D (v, 0)))) : V × E') = (v, u)
    rw [h4 v, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  refine ⟨ContinuousLinearEquiv.equivOfInverse g₁ g₂ hl hr, ?_⟩
  exact (hasFDerivAt_fst).prodMk hD

/-- The growing map is smooth in the parameter and the point together, for parameters in a
compact part of `[0, 1)`. -/
theorem contDiff_grow_comp [FiniteDimensional ℝ P] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ) {c : ℝ} (hc : c < 1)
    (hθc : ∀ v, θ v ∈ Icc (0 : ℝ) c) : ContDiff ℝ ∞ fun p : V × P => grow (θ p.1) p.2 := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have hτ : ∀ v, θ v ∈ Ico (0 : ℝ) 1 := fun v => ⟨(hθc v).1, (hθc v).2.trans_lt hc⟩
  have hsm : ContDiff ℝ ∞ fun p : V × P => shrink (θ p.1) p.2 := contDiff_shrink_comp hθ
  have hF : ContDiff ℝ ∞ fun p : V × P => (p.1, shrink (θ p.1) p.2) := contDiff_fst.prodMk hsm
  have hbij : Bijective fun p : V × P => (p.1, shrink (θ p.1) p.2) := by
    constructor
    · rintro ⟨v, x⟩ ⟨v', y⟩ hq
      have h1 : v = v' := congrArg Prod.fst hq
      subst h1
      have h2 : shrink (θ v) x = shrink (θ v) y := congrArg Prod.snd hq
      rw [(bijective_shrink (hτ v)).1 h2]
    · rintro ⟨v, y⟩
      exact ⟨(v, grow (θ v) y), by simp [shrink_grow (hτ v)]⟩
  have hder : ∀ v (x : P), ∃ f' : P ≃L[ℝ] P,
      HasFDerivAt (fun y : P => shrink (θ v) y) (f' : P →L[ℝ] P) x := by
    intro v x
    have hs : ContDiff ℝ ∞ fun y : P => shrink (θ v) y :=
      hsm.comp (contDiff_prodMk_right v)
    exact PlaneIsotopy.exists_equiv_hasFDerivAt_of_le (sub_pos.2 (hτ v).2)
      ((hs.differentiable (by simp)) x).hasFDerivAt fun y z =>
        PlaneIsotopy.le_norm_radial_sub (monotone_shrinkFactor (hτ v).1)
          (le_shrinkFactor (hτ v).1) z y
  have hinv := PlaneIsotopy.contDiff_symm_of_bijective hF hbij
    (exists_equiv_hasFDerivAt_prodMk_param (h := fun v (y : P) => shrink (θ v) y) hsm hder)
  have hsnd : ContDiff ℝ ∞ fun p : V × P => ((Equiv.ofBijective _ hbij).symm p).2 :=
    contDiff_snd.comp hinv
  have heq : (fun p : V × P => grow (θ p.1) p.2) =
      fun p : V × P => ((Equiv.ofBijective _ hbij).symm p).2 := by
    funext p
    have h1 : (Equiv.ofBijective _ hbij) (p.1, grow (θ p.1) p.2) = p := by
      change ((p.1, shrink (θ p.1) (grow (θ p.1) p.2)) : V × P) = p
      rw [shrink_grow (hτ p.1)]
    conv_rhs => rw [← h1, Equiv.symm_apply_apply]
  rw [heq]
  exact hsnd

/-! ### The push away from a point -/

/-- The radial shrinking map with the origin moved to the point `w`. -/
def pullPlane (w : P) (τ : ℝ) (v : P) : P :=
  w + shrink τ (v - w)

/-- The radial push away from the point `w`: the radial growing map with the origin moved to
`w`. -/
def pushPlane (w : P) (τ : ℝ) (v : P) : P :=
  w + grow τ (v - w)

/-- Pushing away from `w` and then pulling back gives the identity. -/
theorem pullPlane_pushPlane (w : P) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (v : P) :
    pullPlane w τ (pushPlane w τ v) = v := by
  rw [pullPlane, pushPlane, add_sub_cancel_left, shrink_grow hτ, add_sub_cancel]

/-- Pulling towards `w` and then pushing away gives the identity. -/
theorem pushPlane_pullPlane (w : P) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (v : P) :
    pushPlane w τ (pullPlane w τ v) = v := by
  rw [pullPlane, pushPlane, add_sub_cancel_left, grow_shrink hτ, add_sub_cancel]

/-- At the parameter `0` the push is the identity. -/
theorem pushPlane_zero (w v : P) : pushPlane w 0 v = v := by
  rw [pushPlane, grow_zero, add_sub_cancel]

/-- The push away from `w` is the identity outside the ball of radius `3` about `w`. -/
theorem pushPlane_of_le_norm_sub {w : P} {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {v : P}
    (hv : 3 ≤ ‖v - w‖) : pushPlane w τ v = v := by
  rw [pushPlane, grow_of_le_norm hτ hv, add_sub_cancel]

/-- The pull towards `w` is the identity outside the ball of radius `3` about `w`. -/
theorem pullPlane_of_le_norm_sub {w : P} (τ : ℝ) {v : P} (hv : 3 ≤ ‖v - w‖) :
    pullPlane w τ v = v := by
  rw [pullPlane, shrink_of_le_norm τ hv, add_sub_cancel]

/-- The push away from `w` does not move a point to `w`, except `w` itself. -/
theorem pushPlane_ne {w : P} {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {v : P} (hv : v ≠ w) :
    pushPlane w τ v ≠ w := by
  obtain ⟨a, ha, h⟩ := exists_grow_eq_smul hτ (v - w)
  intro hcon
  rw [pushPlane, h, add_eq_left, smul_eq_zero] at hcon
  rcases hcon with h0 | h0
  · linarith
  · exact hv (sub_eq_zero.1 h0)

/-- The push away from a point `w` of the open unit ball keeps the complement of the open unit
ball in itself: a point moves away from `w` along its ray, and the open unit ball is convex. -/
theorem one_le_norm_pushPlane {w : P} (hw : ‖w‖ < 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {v : P}
    (hv : 1 ≤ ‖v‖) : 1 ≤ ‖pushPlane w τ v‖ := by
  obtain ⟨a, ha, h⟩ := exists_grow_eq_smul hτ (v - w)
  by_contra hcon
  have hz : ‖pushPlane w τ v‖ < 1 := not_le.1 hcon
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have hinv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hv' : v = a⁻¹ • pushPlane w τ v + (1 - a⁻¹) • w := by
    rw [pushPlane, h, smul_add, smul_smul, inv_mul_cancel₀ hapos.ne', one_smul, sub_smul,
      one_smul]
    abel
  have h1 : ‖v‖ ≤ a⁻¹ * ‖pushPlane w τ v‖ + (1 - a⁻¹) * ‖w‖ := by
    conv_lhs => rw [hv']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hapos).le,
      Real.norm_of_nonneg (sub_nonneg.2 hinv)]
  have h2 : a⁻¹ * ‖pushPlane w τ v‖ < a⁻¹ * 1 := mul_lt_mul_of_pos_left hz (inv_pos.2 hapos)
  have h3 : (1 - a⁻¹) * ‖w‖ ≤ (1 - a⁻¹) * 1 :=
    mul_le_mul_of_nonneg_left hw.le (sub_nonneg.2 hinv)
  linarith

/-- The push away from a point `w` of the open unit ball carries the complement of the ball of
radius `2 (1 - τ)` about `w` out of the closed unit ball. -/
theorem one_lt_norm_pushPlane {w : P} (hw : ‖w‖ < 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {v : P}
    (hv : 2 * (1 - τ) < ‖v - w‖) : 1 < ‖pushPlane w τ v‖ := by
  have h1 : 2 < ‖grow τ (v - w)‖ := lt_norm_grow hτ hv
  have h2 : ‖grow τ (v - w)‖ ≤ ‖pushPlane w τ v‖ + ‖w‖ := by
    have h3 : grow τ (v - w) = pushPlane w τ v - w := by rw [pushPlane, add_sub_cancel_left]
    rw [h3]
    exact norm_sub_le _ _
  linarith

/-- The pull towards a moving point is smooth in the parameters and the point together. -/
theorem contDiff_pullPlane_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {γ : V → P} (hγ : ContDiff ℝ ∞ γ) {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun p : V × P => pullPlane (γ p.1) (θ p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : V × P => γ p.1 := hγ.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : V × P => (p.1, p.2 - γ p.1) :=
    contDiff_fst.prodMk (contDiff_snd.sub h1)
  exact h1.add ((contDiff_shrink_comp hθ).comp h2)

/-- The push away from a moving point is smooth in the parameters and the point together, for
parameters in a compact part of `[0, 1)`. -/
theorem contDiff_pushPlane_comp [FiniteDimensional ℝ P] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {γ : V → P} (hγ : ContDiff ℝ ∞ γ) {θ : V → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {c : ℝ} (hc : c < 1) (hθc : ∀ v, θ v ∈ Icc (0 : ℝ) c) :
    ContDiff ℝ ∞ fun p : V × P => pushPlane (γ p.1) (θ p.1) p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : V × P => γ p.1 := hγ.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : V × P => (p.1, p.2 - γ p.1) :=
    contDiff_fst.prodMk (contDiff_snd.sub h1)
  exact h1.add ((contDiff_grow_comp hθ hc hθc).comp h2)

end Skein.CocorePush
