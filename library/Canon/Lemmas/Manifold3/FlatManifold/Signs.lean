/-
Groups of motions that change the signs of the coordinates.
-/
import Canon.Lemmas.FurtherTheory.SpaceGroup
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Space groups of sign changes

A group `H` of sign changes of the coordinates of three-space, each followed by a translation
`t a`, generates together with the integral translations a discrete cocompact group of motions if
`t` respects products up to integral vectors.

## Main definitions

* `Manifold3.FlatManifold.motion`: a sign change followed by a translation.
* `Manifold3.FlatManifold.motionGroup`: the group of these motions.

## Main results

* `Manifold3.FlatManifold.finite_motionGroup`, `Manifold3.FlatManifold.exists_near_motionGroup`: it
  is discrete and cocompact.
* `Manifold3.FlatManifold.eq_one_of_apply_eq`: when it acts freely.
* `Manifold3.FlatManifold.nonempty_range_rotationPart_mulEquiv`: its rotation parts.
-/

open FurtherTheory

namespace Manifold3.FlatManifold

/-- The linear isometry that multiplies the coordinates by signs. -/
noncomputable def signs (a : Fin 3 → ℤˣ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun j =>
    if a j = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem signs_apply (a : Fin 3 → ℤˣ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    signs a x j = ((a j : ℤ) : ℝ) * x j := by
  rw [signs, LinearIsometryEquiv.piLpCongrRight_apply]
  obtain h | h := Int.units_eq_one_or (a j) <;> simp [h]

theorem det_signs (a : Fin 3 → ℤˣ) :
    LinearMap.det ((signs a).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      ((∏ j, a j : ℤˣ) : ℤ) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        ((signs a).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      Matrix.diagonal fun j => ((a j : ℤ) : ℝ) from ?_, Matrix.det_diagonal]
  · simp
  · ext i j
    rw [LinearMap.toMatrix_apply]
    simp [signs_apply, Matrix.diagonal_apply]

variable {H : Type*} [Group H] (s : H →* (Fin 3 → ℤˣ)) (t : H → Fin 3 → ℝ)

/-- The motion that multiplies the coordinates by signs and adds `t a` and an integral vector. -/
noncomputable def motion (p : H × (Fin 3 → ℤ)) :
    EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
  (signs (s p.1)).toIsometryEquiv.trans
    (IsometryEquiv.addRight (WithLp.toLp 2 fun j => t p.1 j + p.2 j))

theorem motion_apply (p : H × (Fin 3 → ℤ)) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    motion s t p x j = ((s p.1 j : ℤ) : ℝ) * x j + (t p.1 j + p.2 j) :=
  congrArg (· + (t p.1 j + p.2 j)) (signs_apply (s p.1) x j)

variable {t} (ht1 : t 1 = 0)
  (ht : ∀ a b j, ∃ m : ℤ, t a j + ((s a j : ℤ) : ℝ) * t b j = t (a * b) j + m)

include ht in
theorem exists_motion_mul (p q : H × (Fin 3 → ℤ)) :
    ∃ m : Fin 3 → ℤ, ∀ n, motion s t p * motion s t (q.1, n) =
      motion s t (p.1 * q.1, fun j => m j + s p.1 j * n j) := by
  choose m hm using ht p.1 q.1
  refine ⟨fun j => m j + p.2 j, fun n => IsometryEquiv.ext fun x => PiLp.ext fun j => ?_⟩
  rw [IsometryEquiv.mul_apply, motion_apply, motion_apply, motion_apply, map_mul]
  push_cast [Pi.mul_apply]
  linear_combination hm j

/-- The group of the motions. -/
noncomputable def motionGroup :
    Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3)) where
  carrier := Set.range (motion s t)
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    obtain ⟨m, hm⟩ := exists_motion_mul s ht p q
    exact ⟨_, (hm q.2).symm⟩
  one_mem' := ⟨(1, 0), IsometryEquiv.ext fun x => PiLp.ext fun j => by
    rw [motion_apply, map_one, ht1]
    simp⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨m, hm⟩ := exists_motion_mul s ht p (p.1⁻¹, 0)
    refine ⟨(p.1⁻¹, fun j => -(s p.1 j * m j)), eq_inv_of_mul_eq_one_right ?_⟩
    rw [hm]
    refine IsometryEquiv.ext fun x => PiLp.ext fun j => ?_
    rw [motion_apply, mul_inv_cancel, map_one, ht1]
    have h : (s p.1 j : ℤ) * s p.1 j = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have h' : m j + s p.1 j * -(s p.1 j * m j) = 0 := by linear_combination -m j * h
    refine (congrArg (fun k : ℤ => ((1 : ℤˣ) : ℤ) * x j + (0 + (k : ℝ))) h').trans ?_
    simp

/-- The group of the motions is discrete. -/
theorem finite_motionGroup [Finite H] (R : ℝ) :
    {f | f ∈ motionGroup s ht1 ht ∧ dist (f 0) 0 ≤ R}.Finite := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : H × Fin 3 => |t p.1 p.2|).bddAbove
  refine ((Set.finite_univ (α := H)).prod (Set.finite_Icc (fun _ : Fin 3 => -⌈R + C⌉)
    fun _ => ⌈R + C⌉) |>.image (motion s t)).subset ?_
  rintro _ ⟨⟨p, rfl⟩, hp⟩
  have h : ∀ j, |(p.2 j : ℝ)| ≤ R + C := fun j => by
    have h1 := (PiLp.norm_apply_le (motion s t p 0) j).trans ((dist_zero_right _).symm.trans_le hp)
    have h2 : |t p.1 j| ≤ C := hC ⟨(p.1, j), rfl⟩
    rw [motion_apply, PiLp.zero_apply, mul_zero, zero_add, Real.norm_eq_abs] at h1
    calc |(p.2 j : ℝ)| = |t p.1 j + p.2 j - t p.1 j| := by rw [add_sub_cancel_left]
      _ ≤ |t p.1 j + p.2 j| + |t p.1 j| := abs_sub _ _
      _ ≤ R + C := add_le_add h1 h2
  refine ⟨p, ⟨trivial, fun j => ?_, fun j => ?_⟩, rfl⟩
  · have := (abs_le.1 (h j)).1.trans' (neg_le_neg (Int.le_ceil (R + C)))
    exact_mod_cast this
  · exact_mod_cast (abs_le.1 (h j)).2.trans (Int.le_ceil (R + C))

/-- The group of the motions is cocompact. -/
theorem exists_near_motionGroup : ∃ R : ℝ, ∀ x, ∃ f ∈ motionGroup s ht1 ht, dist x (f 0) ≤ R := by
  refine ⟨3, fun x => ⟨_, ⟨(1, fun j => ⌊x j⌋), rfl⟩, ?_⟩⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [motion_apply, ht1, map_one, PiLp.zero_apply, mul_zero, zero_add, Pi.zero_apply,
    Real.dist_eq, Int.self_sub_floor]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h : ∀ j, |Int.fract (x j)| ^ 2 ≤ 1 := fun j => by
    rw [sq_abs]
    exact pow_le_one₀ (Int.fract_nonneg _) (Int.fract_lt_one _).le
  linarith [h 0, h 1, h 2]

/-- The group of the motions acts freely if each motion but the translations is a screw motion. -/
theorem eq_one_of_apply_eq (hfree : ∀ a ≠ 1, ∃ j, s a j = 1 ∧ ∀ m : ℤ, t a j ≠ m) :
    ∀ f ∈ motionGroup s ht1 ht, ∀ x, f x = x → f = 1 := by
  rintro _ ⟨p, rfl⟩ x hx
  have h : ∀ j, ((s p.1 j : ℤ) : ℝ) * x j + (t p.1 j + p.2 j) = x j := fun j => by
    rw [← motion_apply, hx]
  have h1 : p.1 = 1 := by
    by_contra h1
    obtain ⟨j, hj, hj'⟩ := hfree p.1 h1
    refine hj' (-p.2 j) ?_
    have := h j
    rw [hj] at this
    push_cast at this ⊢
    linarith
  refine IsometryEquiv.ext fun y => PiLp.ext fun j => ?_
  have := h j
  rw [h1, map_one, ht1] at this
  rw [motion_apply, h1, map_one, ht1]
  simp at this ⊢
  exact this

/-- The rotation parts of the motions. -/
theorem rotationPart_motion (p : H × (Fin 3 → ℤ)) :
    rotationPart (motionGroup s ht1 ht) ⟨_, p, rfl⟩ = signs (s p.1) :=
  LinearIsometryEquiv.ext fun x => by
    have h := apply_eq_rotationPart (Γ := motionGroup s ht1 ht) ⟨_, p, rfl⟩ x
    rw [← sub_eq_iff_eq_add] at h
    rw [← h]
    ext j
    rw [PiLp.sub_apply, motion_apply, motion_apply, signs_apply, PiLp.zero_apply]
    ring

/-- The rotation parts of the motions form the given group. -/
theorem nonempty_range_rotationPart_mulEquiv (hs : Function.Injective s) :
    Nonempty ((rotationPart (motionGroup s ht1 ht)).range ≃* H) := by
  let φ : H →* (rotationPart (motionGroup s ht1 ht)).range := MonoidHom.mk'
    (fun a => ⟨signs (s a), ⟨_, (a, 0), rfl⟩, rotationPart_motion s ht1 ht (a, 0)⟩) fun a b =>
      Subtype.ext (LinearIsometryEquiv.ext fun x => PiLp.ext fun j => by
        show signs (s (a * b)) x j = signs (s a) (signs (s b) x) j
        rw [signs_apply, signs_apply, signs_apply, map_mul]
        push_cast [Pi.mul_apply]
        ring)
  refine ⟨(MulEquiv.ofBijective φ ⟨fun a b h => hs (funext fun j => ?_), ?_⟩).symm⟩
  · have h1 := congrArg (fun L : (rotationPart (motionGroup s ht1 ht)).range =>
      L.1 (WithLp.toLp 2 fun _ => 1) j) h
    change signs (s a) _ j = signs (s b) _ j at h1
    rw [signs_apply, signs_apply, mul_one, mul_one] at h1
    exact Units.ext (Int.cast_injective (α := ℝ) h1)
  · rintro ⟨_, ⟨_, p, rfl⟩, rfl⟩
    exact ⟨p.1, Subtype.ext (rotationPart_motion s ht1 ht p).symm⟩

/-- The motions preserve the orientation if the signs have product one. -/
theorem det_rotationPart_pos (hs : ∀ a, ∏ j, s a j = 1) (f : motionGroup s ht1 ht) :
    0 < LinearMap.det ((rotationPart (motionGroup s ht1 ht) f).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
  obtain ⟨_, p, rfl⟩ := f
  rw [rotationPart_motion, det_signs, hs]
  simp

end Manifold3.FlatManifold
