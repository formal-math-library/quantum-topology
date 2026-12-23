/-
The motions of evenly spaced points on a circle.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The motions of evenly spaced points on a circle

The velocities of `n` evenly spaced points on the boundary of a disc, modulo those that come from
automorphisms of the disc, are the tangent space of the cell of a disc with `n` special points.  Its
dimension is `n - 3`, and the turn by one point multiplies orientations by `(-1) ^ (n - 3)`.

## Main definitions

* `Supplements.discVelocities`: the velocities that come from automorphisms of the disc.
* `Supplements.turnVelocities`: the turn by one point.

## Main results

* `Supplements.finrank_quotient_discVelocities`
* `Supplements.det_mapQ_turnVelocities`
-/

open Module Real

namespace Supplements

/-- The values at `n` evenly spaced points of the angular velocities `a + b cos θ + c sin θ`, which
are those of the automorphisms of the disc. -/
noncomputable abbrev discVelocities (n : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {fun _ => 1, fun k : Fin n => cos (2 * π * k / n),
    fun k : Fin n => sin (2 * π * k / n)}

/-- The turn of `n` evenly spaced points. -/
noncomputable def turnVelocities (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
  LinearMap.funLeft ℝ ℝ (finRotate n)

theorem det_turnVelocities (n : ℕ) : LinearMap.det (turnVelocities n) = (-1) ^ (n - 1) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
  have h : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) (turnVelocities n) =
      (finRotate n).permMatrix ℝ := by
    ext i j
    simp [turnVelocities, LinearMap.funLeft_apply, Pi.single_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  rw [h, Matrix.det_permutation, sign_finRotate]
  simp

/-- The angular velocity with given coefficients. -/
noncomputable def velocityMap (n : ℕ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun a k := a 0 + a 1 * cos (2 * π * k / n) + a 2 * sin (2 * π * k / n)
  map_add' a b := by ext k; simp; ring
  map_smul' r a := by ext k; simp; ring

theorem range_velocityMap (n : ℕ) : LinearMap.range (velocityMap n) = discVelocities n := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨a, rfl⟩
    have h : velocityMap n a = a 0 • (fun _ => 1) + a 1 • (fun k : Fin n => cos (2 * π * k / n)) +
        a 2 • fun k : Fin n => sin (2 * π * k / n) := by
      ext k
      simp [velocityMap]
    rw [h]
    refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    all_goals simp
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨![1, 0, 0], by ext k; simp [velocityMap]⟩
    · exact ⟨![0, 1, 0], by ext k; simp [velocityMap]⟩
    · exact ⟨![0, 0, 1], by ext k; simp [velocityMap]⟩

theorem injective_velocityMap {n : ℕ} (hn : 3 ≤ n) : Function.Injective (velocityMap n) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set t : ℝ := 2 * π / (m + 1 : ℕ) with ht
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have h0 := congrFun ha 0
  have h1 := congrFun ha ⟨1, by omega⟩
  have h2 := congrFun ha ⟨m, by omega⟩
  have e1 : 2 * π * ((1 : ℕ) : ℝ) / (m + 1 : ℕ) = t := by rw [ht]; ring
  have e2 : 2 * π * (m : ℝ) / (m + 1 : ℕ) = 2 * π - t := by
    rw [ht]
    push_cast
    field_simp
    ring
  simp only [velocityMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, e1, e2] at h0 h1 h2
  rw [cos_two_pi_sub, sin_two_pi_sub] at h2
  have hs : 0 < sin t := by
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [ht, div_lt_iff₀ hpos]
    push_cast
    have : (3 : ℝ) ≤ m + 1 := by exact_mod_cast hn
    nlinarith [pi_pos]
  have hc : cos t < 1 := by
    rw [← not_le]
    intro h
    have := sin_sq_add_cos_sq t
    nlinarith
  have a2 : a 2 = 0 := by
    have : a 2 * sin t = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  have h0' : a 0 + a 1 = 0 := by simpa using h0
  have a1 : a 1 = 0 := by
    have : a 1 * (1 - cos t) = 0 := by
      rw [a2] at h1
      linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  ext i
  fin_cases i
  · simpa [a1] using h0'
  · exact a1
  · exact a2

/-- The coefficients of the angular velocity `θ ↦ v (θ + t)`, where `v θ = a + b cos θ + c sin θ`
has the coefficients `a`, `b` and `c`. -/
noncomputable def turnCoefficients (t : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  Matrix.toLin' !![1, 0, 0; 0, cos t, sin t; 0, -sin t, cos t]

theorem turn_velocityMap (n : ℕ) (a : Fin 3 → ℝ) :
    turnVelocities n (velocityMap n a) = velocityMap n (turnCoefficients (2 * π / n) a) := by
  obtain _ | m := n
  · exact funext fun k => k.elim0
  have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have key (k : Fin (m + 1)) : ∃ j : ℤ, 2 * π * (finRotate (m + 1) k : ℕ) / (m + 1 : ℕ) =
      2 * π * k / (m + 1 : ℕ) + 2 * π / (m + 1 : ℕ) + j * (2 * π) := by
    by_cases hk : k = Fin.last m
    · refine ⟨-1, ?_⟩
      subst hk
      rw [finRotate_last]
      push_cast
      simp only [Fin.val_zero]
      field_simp
      push_cast
      ring
    · refine ⟨0, ?_⟩
      rw [coe_finRotate_of_ne_last hk]
      push_cast
      ring
  ext k
  obtain ⟨j, hj⟩ := key k
  have hc := congrArg cos hj
  have hs := congrArg sin hj
  rw [cos_add_int_mul_two_pi, cos_add] at hc
  rw [sin_add_int_mul_two_pi, sin_add] at hs
  simp only [turnVelocities, LinearMap.funLeft_apply, velocityMap, LinearMap.coe_mk, AddHom.coe_mk,
    hc, hs, turnCoefficients, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp
  ring

theorem det_turnCoefficients (t : ℝ) : LinearMap.det (turnCoefficients t) = 1 := by
  rw [turnCoefficients, LinearMap.det_toLin', Matrix.det_fin_three]
  simp [← sq, add_comm, cos_sq_add_sin_sq]

theorem discVelocities_le_comap (n : ℕ) :
    discVelocities n ≤ (discVelocities n).comap (turnVelocities n) := by
  rw [← range_velocityMap]
  rintro _ ⟨a, rfl⟩
  exact ⟨_, (turn_velocityMap n a).symm⟩

theorem discVelocities_eq_top {n : ℕ} (hn : n < 3) : discVelocities n = ⊤ := by
  rw [← range_velocityMap, LinearMap.range_eq_top]
  intro v
  interval_cases n
  · exact ⟨0, funext fun k => k.elim0⟩
  · exact ⟨![v 0, 0, 0], funext fun k => by simp [velocityMap, Subsingleton.elim k 0]⟩
  · refine ⟨![(v 0 + v 1) / 2, (v 0 - v 1) / 2, 0], funext fun k => ?_⟩
    fin_cases k
    · simp [velocityMap]
      ring
    · simp [velocityMap]
      ring

/-- The evenly spaced points on the boundary of a disc move in `n - 3` dimensions modulo the
automorphisms. -/
theorem finrank_quotient_discVelocities (n : ℕ) :
    finrank ℝ ((Fin n → ℝ) ⧸ discVelocities n) = n - 3 := by
  have h := (discVelocities n).finrank_quotient_add_finrank
  rw [finrank_fin_fun] at h
  by_cases hn : n < 3
  · rw [discVelocities_eq_top hn, finrank_top, finrank_fin_fun] at h
    rw [discVelocities_eq_top hn]
    omega
  · rw [← range_velocityMap, LinearMap.finrank_range_of_inj (injective_velocityMap (by omega)),
      finrank_fin_fun] at h
    rw [← range_velocityMap]
    omega

/-- A turn by one point acts on the tangent space of the space of positions with the sign of its
orientation. -/
theorem det_mapQ_turnVelocities (n : ℕ) :
    LinearMap.det ((discVelocities n).mapQ _ (turnVelocities n) (discVelocities_le_comap n)) =
      (-1) ^ (n - 3) := by
  by_cases hn : n < 3
  · have : Subsingleton ((Fin n → ℝ) ⧸ discVelocities n) := by
      rw [discVelocities_eq_top hn]
      infer_instance
    rw [LinearMap.det_eq_one_of_subsingleton, Nat.sub_eq_zero_of_le hn.le, pow_zero]
  have h := (turnVelocities n).det_eq_det_mul_det _ (discVelocities_le_comap n)
  have h1 : LinearMap.det ((turnVelocities n).restrict (discVelocities_le_comap n)) = 1 := by
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] discVelocities n :=
      (LinearEquiv.ofInjective _ (injective_velocityMap (by omega))).trans
        (LinearEquiv.ofEq _ _ (range_velocityMap n))
    rw [← det_turnCoefficients (2 * π / n), ← LinearMap.det_conj _ e]
    congr 1
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      e.symm_apply_apply]
    exact Subtype.ext (turn_velocityMap n a)
  rw [h1, one_mul, det_turnVelocities] at h
  rw [← h, show n - 1 = n - 3 + 2 by omega, pow_add]
  norm_num

end Supplements
