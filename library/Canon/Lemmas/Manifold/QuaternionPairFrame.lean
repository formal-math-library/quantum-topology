/-
Positive orthonormal frames of four-space from a pair of quaternions and a unit vector.
-/
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.Manifold.SphereConnected

/-!
# Frames of four-space from quaternions

For a pair `(a, b)` of anticommuting square roots of `-1` in the quaternions and a vector `x` of
`ℝ⁴` of norm one, read as a quaternion, the tuple `(x, a x, b x, a b x)` is a positive
orthonormal frame of `ℝ⁴`.  Every positive orthonormal frame `(q₀, q₁, q₂, q₃)` arises in this
way, from its pair `(q₁ q̄₀, q₂ q̄₀)` and its first vector: a positive orthonormal frame is
determined by its first three vectors.

## Main definitions and results

* `Manifold.ClosedBall.PositiveFrames.pairFrame r x`: the tuple `(x, a x, b x, a b x)` for
  `r = (a, b)`.
* `Manifold.ClosedBall.PositiveFrames.orthonormal_pairFrame`,
  `Manifold.ClosedBall.PositiveFrames.pairFrame_mem`: it is orthonormal of positive determinant.
* `Manifold.ClosedBall.PositiveFrames.quatPair_pairFrame`,
  `Manifold.ClosedBall.PositiveFrames.pairFrame_quatPair`: the two constructions are inverse to
  each other.
-/

open Metric InnerProductSpace
open scoped Quaternion
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

namespace PositiveFrames

/-- Reading as a quaternion the vector of `ℝ⁴` with the coordinates of a quaternion gives the
quaternion back. -/
theorem toQuat_linearIsometryEquivTuple (q : ℍ[ℝ]) :
    toQuat (Quaternion.linearIsometryEquivTuple q) = q := by
  rw [toQuat_eq, LinearIsometryEquiv.symm_apply_apply]

/-- The vector of `ℝ⁴` with the coordinates of the quaternion of a vector is the vector. -/
theorem linearIsometryEquivTuple_toQuat (v : EuclideanSpace ℝ (Fin 4)) :
    Quaternion.linearIsometryEquivTuple (toQuat v) = v := by
  rw [toQuat_eq, LinearIsometryEquiv.apply_symm_apply]

/-- The quaternion of a vector of norm one times its conjugate is `1`. -/
theorem toQuat_mul_star_self {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    toQuat x * star (toQuat x) = 1 := by
  refine Quaternion.mul_star_self_eq_one ?_
  rw [re_toQuat_mul_star, real_inner_self_eq_norm_sq, hx, one_pow]

/-- The tuple `(x, a x, b x, a b x)` of vectors of `ℝ⁴` given by a pair `(a, b)` of quaternions
and a vector `x`, read as a quaternion. -/
def pairFrame (r : ℍ[ℝ] × ℍ[ℝ]) (x : EuclideanSpace ℝ (Fin 4)) :
    Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![x, Quaternion.linearIsometryEquivTuple (r.1 * toQuat x),
    Quaternion.linearIsometryEquivTuple (r.2 * toQuat x),
    Quaternion.linearIsometryEquivTuple (r.1 * r.2 * toQuat x)]

/-- The tuple `(x, a x, b x, a b x)` depends continuously on `(a, b)` and `x`. -/
theorem continuous_pairFrame :
    Continuous fun y : (ℍ[ℝ] × ℍ[ℝ]) × EuclideanSpace ℝ (Fin 4) => pairFrame y.1 y.2 := by
  have hq : Continuous fun y : (ℍ[ℝ] × ℍ[ℝ]) × EuclideanSpace ℝ (Fin 4) => toQuat y.2 :=
    continuous_toQuat.comp continuous_snd
  have h1 : Continuous fun y : (ℍ[ℝ] × ℍ[ℝ]) × EuclideanSpace ℝ (Fin 4) => y.1.1 :=
    continuous_fst.comp continuous_fst
  have h2 : Continuous fun y : (ℍ[ℝ] × ℍ[ℝ]) × EuclideanSpace ℝ (Fin 4) => y.1.2 :=
    continuous_snd.comp continuous_fst
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact continuous_snd
  · exact Quaternion.linearIsometryEquivTuple.continuous.comp (h1.mul hq)
  · exact Quaternion.linearIsometryEquivTuple.continuous.comp (h2.mul hq)
  · exact Quaternion.linearIsometryEquivTuple.continuous.comp ((h1.mul h2).mul hq)

/-- The quaternions of the vectors of the standard basis of `ℝ⁴` are `1`, `i`, `j`, `k`. -/
theorem toQuat_basisFun :
    toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 0) = 1 ∧
      toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 1) = ⟨0, 1, 0, 0⟩ ∧
      toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 2) = ⟨0, 0, 1, 0⟩ ∧
      toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 3) = ⟨0, 0, 0, 1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [toQuat]

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  calc (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ]))
      = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
        rw [star_mul_sphere, mul_one, mul_assoc (p : ℍ[ℝ]) a b]

/-- For a unit quaternion `p` and a vector `x` of norm one, the tuple
`(x, p i p̄ x, p j p̄ x, p k p̄ x)` is the image of the standard basis of `ℝ⁴` under the linear
isometry `q ↦ p q p̄ x`, hence orthonormal. -/
theorem orthonormal_pairFrame_adPair (p : sphere (0 : ℍ[ℝ]) 1) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) : Orthonormal ℝ (pairFrame (Quaternion.adPair p) x) := by
  have hX : ‖toQuat x‖ = 1 := by
    rw [toQuat_eq, LinearIsometryEquiv.norm_map, hx]
  let L : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] :=
    { toLinearMap := (LinearMap.mulLeft ℝ (p : ℍ[ℝ])).comp
        (LinearMap.mulRight ℝ (star (p : ℍ[ℝ]) * toQuat x))
      norm_map' := fun q => by
        have hp : ‖(p : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
        simp [norm_mul, hp, hX] }
  have h := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.comp_linearIsometry
    ((Quaternion.linearIsometryEquivTuple.toLinearIsometry.comp L).comp
      Quaternion.linearIsometryEquivTuple.symm.toLinearIsometry)
  have hL : ∀ k : Fin 4, ((Quaternion.linearIsometryEquivTuple.toLinearIsometry.comp L).comp
      Quaternion.linearIsometryEquivTuple.symm.toLinearIsometry)
      (EuclideanSpace.basisFun (Fin 4) ℝ k) =
      Quaternion.linearIsometryEquivTuple ((p : ℍ[ℝ]) *
        (toQuat (EuclideanSpace.basisFun (Fin 4) ℝ k) * (star (p : ℍ[ℝ]) * toQuat x))) :=
    fun k => rfl
  obtain ⟨e0, e1, e2, e3⟩ := toQuat_basisFun
  obtain ⟨qi, hqi⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨qj, hqj⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  obtain ⟨qk, hqk⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 0, 1⟩ := ⟨_, rfl⟩
  have hij : qi * qj = qk := by
    have hk : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
      ext <;> simp
    rw [hqi, hqj, hqk]
    exact hk
  have ha : (Quaternion.adPair p).1 = (p : ℍ[ℝ]) * qi * star (p : ℍ[ℝ]) := by
    rw [hqi]
    rfl
  have hb : (Quaternion.adPair p).2 = (p : ℍ[ℝ]) * qj * star (p : ℍ[ℝ]) := by
    rw [hqj]
    rfl
  rw [← hqi] at e1
  rw [← hqj] at e2
  rw [← hqk] at e3
  have e : pairFrame (Quaternion.adPair p) x =
      ⇑((Quaternion.linearIsometryEquivTuple.toLinearIsometry.comp L).comp
        Quaternion.linearIsometryEquivTuple.symm.toLinearIsometry) ∘
        ⇑(EuclideanSpace.basisFun (Fin 4) ℝ) := by
    funext k
    rw [Function.comp_apply, hL]
    fin_cases k
    · change x = Quaternion.linearIsometryEquivTuple ((p : ℍ[ℝ]) *
        (toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 0) * (star (p : ℍ[ℝ]) * toQuat x)))
      rw [e0, one_mul, ← mul_assoc, mul_star_sphere, one_mul,
        linearIsometryEquivTuple_toQuat]
    · change Quaternion.linearIsometryEquivTuple ((Quaternion.adPair p).1 * toQuat x) =
        Quaternion.linearIsometryEquivTuple ((p : ℍ[ℝ]) *
          (toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 1) * (star (p : ℍ[ℝ]) * toQuat x)))
      rw [e1, ha]
      simp only [mul_assoc]
    · change Quaternion.linearIsometryEquivTuple ((Quaternion.adPair p).2 * toQuat x) =
        Quaternion.linearIsometryEquivTuple ((p : ℍ[ℝ]) *
          (toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 2) * (star (p : ℍ[ℝ]) * toQuat x)))
      rw [e2, hb]
      simp only [mul_assoc]
    · change Quaternion.linearIsometryEquivTuple
        ((Quaternion.adPair p).1 * (Quaternion.adPair p).2 * toQuat x) =
        Quaternion.linearIsometryEquivTuple ((p : ℍ[ℝ]) *
          (toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 3) * (star (p : ℍ[ℝ]) * toQuat x)))
      rw [e3, ha, hb, conj_mul_conj, hij]
      simp only [mul_assoc]
  rw [e]
  exact h

/-- For a pair `(a, b)` of anticommuting square roots of `-1` and a vector `x` of norm one, the
tuple `(x, a x, b x, a b x)` is orthonormal. -/
theorem orthonormal_pairFrame {r : ℍ[ℝ] × ℍ[ℝ]} (hr : r ∈ Quaternion.ImPairs)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) : Orthonormal ℝ (pairFrame r x) := by
  obtain ⟨p, rfl⟩ := Quaternion.exists_adPair_eq hr
  exact orthonormal_pairFrame_adPair p hx

/-- The determinant in the standard basis of a tuple of vectors of `ℝⁿ` depends continuously on
the tuple. -/
theorem continuous_det_basisFun (n : ℕ) :
    Continuous fun w : Fin n → EuclideanSpace ℝ (Fin n) =>
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w := by
  simp only [Basis.det_apply]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  fun_prop

/-- An orthonormal tuple of `n` vectors of `ℝⁿ` has non-zero determinant. -/
theorem det_ne_zero_of_orthonormal {n : ℕ} {w : Fin n → EuclideanSpace ℝ (Fin n)}
    (hw : Orthonormal ℝ w) : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w ≠ 0 := by
  have hli := hw.linearIndependent
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  exact ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det.1 ⟨hli, hspan⟩).ne_zero

/-- For the unit quaternion `1` and the first vector of the standard basis, the tuple
`(x, p i p̄ x, p j p̄ x, p k p̄ x)` is the standard basis of `ℝ⁴`. -/
theorem pairFrame_adPair_one :
    pairFrame (Quaternion.adPair ⟨1, by simp⟩) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
      ⇑(EuclideanSpace.basisFun (Fin 4) ℝ) := by
  obtain ⟨e0, e1, e2, e3⟩ := toQuat_basisFun
  obtain ⟨qi, hqi⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨qj, hqj⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  obtain ⟨qk, hqk⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 0, 1⟩ := ⟨_, rfl⟩
  have hij : qi * qj = qk := by
    have hk : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
      ext <;> simp
    rw [hqi, hqj, hqk]
    exact hk
  have hone : ∀ c : ℍ[ℝ], (1 : ℍ[ℝ]) * c * star (1 : ℍ[ℝ]) = c := fun c => by
    rw [star_one, one_mul, mul_one]
  have ha : (Quaternion.adPair ⟨1, by simp⟩).1 = qi := by
    rw [hqi]
    exact hone _
  have hb : (Quaternion.adPair ⟨1, by simp⟩).2 = qj := by
    rw [hqj]
    exact hone _
  rw [← hqi] at e1
  rw [← hqj] at e2
  rw [← hqk] at e3
  funext k
  fin_cases k
  · rfl
  · change Quaternion.linearIsometryEquivTuple ((Quaternion.adPair ⟨1, by simp⟩).1 *
      toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 0)) = EuclideanSpace.basisFun (Fin 4) ℝ 1
    rw [ha, e0, mul_one, ← e1, linearIsometryEquivTuple_toQuat]
  · change Quaternion.linearIsometryEquivTuple ((Quaternion.adPair ⟨1, by simp⟩).2 *
      toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 0)) = EuclideanSpace.basisFun (Fin 4) ℝ 2
    rw [hb, e0, mul_one, ← e2, linearIsometryEquivTuple_toQuat]
  · change Quaternion.linearIsometryEquivTuple ((Quaternion.adPair ⟨1, by simp⟩).1 *
      (Quaternion.adPair ⟨1, by simp⟩).2 *
      toQuat (EuclideanSpace.basisFun (Fin 4) ℝ 0)) = EuclideanSpace.basisFun (Fin 4) ℝ 3
    rw [ha, hb, e0, mul_one, hij, ← e3, linearIsometryEquivTuple_toQuat]

/-- For a pair `(a, b)` of anticommuting square roots of `-1` and a vector `x` of norm one, the
tuple `(x, a x, b x, a b x)` has positive determinant: the determinant does not vanish on the
connected space of pairs of a unit quaternion `p` and a unit vector `x`, and it is `1` at the
standard basis. -/
theorem pairFrame_mem {r : ℍ[ℝ] × ℍ[ℝ]} (hr : r ∈ Quaternion.ImPairs)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) : pairFrame r x ∈ PositiveFrames 4 := by
  obtain ⟨p, rfl⟩ := Quaternion.exists_adPair_eq hr
  have := Quaternion.connectedSpace_sphere
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := connectedSpace_sphere 3
  let f : sphere (0 : ℍ[ℝ]) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun y =>
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (pairFrame (Quaternion.adPair y.1) (y.2 : EuclideanSpace ℝ (Fin 4)))
  have hf : Continuous f :=
    (continuous_det_basisFun 4).comp (continuous_pairFrame.comp
      ((Quaternion.continuous_adPair.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have hne : ∀ y, f y ≠ 0 := fun y =>
    det_ne_zero_of_orthonormal
      (orthonormal_pairFrame_adPair y.1 (mem_sphere_zero_iff_norm.1 y.2.2))
  have h1 : f (⟨1, by simp⟩, ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0, by simp⟩) = 1 := by
    change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (pairFrame (Quaternion.adPair ⟨1, by simp⟩) (EuclideanSpace.basisFun (Fin 4) ℝ 0)) = 1
    rw [pairFrame_adPair_one, ← OrthonormalBasis.coe_toBasis, Basis.det_self]
  change 0 < f (p, ⟨x, mem_sphere_zero_iff_norm.2 hx⟩)
  by_contra hneg
  have h0 : (0 : ℝ) ∈ Set.Icc (f (p, ⟨x, mem_sphere_zero_iff_norm.2 hx⟩))
      (f (⟨1, by simp⟩, ⟨EuclideanSpace.basisFun (Fin 4) ℝ 0, by simp⟩)) :=
    ⟨not_lt.1 hneg, by rw [h1]; exact zero_le_one⟩
  obtain ⟨y, hy⟩ := intermediate_value_univ _ _ hf h0
  exact hne y hy

/-- The pair of quaternions of the tuple `(x, a x, b x, a b x)`, for a vector `x` of norm one,
is `(a, b)`. -/
theorem quatPair_pairFrame (r : ℍ[ℝ] × ℍ[ℝ]) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    quatPair (pairFrame r x) = r := by
  have h1 : quatPair (pairFrame r x) =
      (toQuat (Quaternion.linearIsometryEquivTuple (r.1 * toQuat x)) * star (toQuat x),
        toQuat (Quaternion.linearIsometryEquivTuple (r.2 * toQuat x)) * star (toQuat x)) :=
    rfl
  rw [h1, toQuat_linearIsometryEquivTuple, toQuat_linearIsometryEquivTuple, mul_assoc, mul_assoc,
    toQuat_mul_star_self hx, mul_one, mul_one]

/-- Two orthonormal tuples of positive determinant that agree except at one index are equal:
the last vector of a positive orthonormal frame is determined by the others. -/
theorem eq_of_orthonormal_of_eq_off {n : ℕ} {u v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v) (hu' : u ∈ PositiveFrames n)
    (hv' : v ∈ PositiveFrames n) (k : Fin n) (h : ∀ i, i ≠ k → v i = u i) : v = u := by
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hu (linearIndependent_and_span_eq_top hu').2.ge
  have hb : ⇑b = u := OrthonormalBasis.coe_mk _ _
  -- the vector `v k` is a multiple of `u k`
  have hk : v k = inner ℝ (u k) (v k) • u k := by
    have h1 := b.sum_repr' (v k)
    rw [hb] at h1
    have h2 : ∑ i, inner ℝ (u i) (v k) • u i = inner ℝ (u k) (v k) • u k := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) fun hk => absurd (Finset.mem_univ k) hk
      rw [← h i hi, hv.2 hi, zero_smul]
    exact h1.symm.trans h2
  have hvu : v = Function.update u k (inner ℝ (u k) (v k) • u k) := by
    funext i
    by_cases hi : i = k
    · subst hi
      rw [Function.update_self]
      exact hk
    · rw [Function.update_of_ne hi]
      exact h i hi
  have hdet : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v =
      inner ℝ (u k) (v k) * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det u := by
    conv_lhs => rw [hvu]
    rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
  have hpos : 0 < inner ℝ (u k) (v k) := by
    have h1 : 0 < inner ℝ (u k) (v k) * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det u := by
      rw [← hdet]
      exact hv'
    exact (pos_iff_pos_of_mul_pos h1).2 hu'
  have hone : inner ℝ (u k) (v k) = 1 := by
    have h1 : ‖v k‖ = 1 := hv.1 k
    rw [hk, norm_smul, hu.1 k, mul_one, Real.norm_eq_abs, abs_of_pos hpos] at h1
    exact h1
  rw [hvu, hone, one_smul, Function.update_eq_self]

/-- **A positive orthonormal frame of `ℝ⁴` from its first three vectors.**  A positive
orthonormal frame `(q₀, q₁, q₂, q₃)` of `ℝ⁴`, read as quaternions, is the tuple
`(q₀, a q₀, b q₀, a b q₀)` of its pair `(a, b) = (q₁ q̄₀, q₂ q̄₀)` and its first vector. -/
theorem pairFrame_quatPair {u : Fin 4 → EuclideanSpace ℝ (Fin 4)} (hu : Orthonormal ℝ u)
    (hu' : u ∈ PositiveFrames 4) : pairFrame (quatPair u) (u 0) = u := by
  have h0 : ‖u 0‖ = 1 := hu.1 0
  have hs : star (toQuat (u 0)) * toQuat (u 0) = 1 := by
    refine Quaternion.star_mul_self_eq_one ?_
    rw [re_toQuat_mul_star, real_inner_self_eq_norm_sq, h0, one_pow]
  refine eq_of_orthonormal_of_eq_off hu (orthonormal_pairFrame (quatPair_mem_imPairs hu) h0) hu'
    (pairFrame_mem (quatPair_mem_imPairs hu) h0) 3 fun i hi => ?_
  fin_cases i
  · rfl
  · change Quaternion.linearIsometryEquivTuple
      (toQuat (u 1) * star (toQuat (u 0)) * toQuat (u 0)) = u 1
    rw [mul_assoc, hs, mul_one, linearIsometryEquivTuple_toQuat]
  · change Quaternion.linearIsometryEquivTuple
      (toQuat (u 2) * star (toQuat (u 0)) * toQuat (u 0)) = u 2
    rw [mul_assoc, hs, mul_one, linearIsometryEquivTuple_toQuat]
  · exact absurd rfl hi

end PositiveFrames

end ClosedBall

end Manifold
