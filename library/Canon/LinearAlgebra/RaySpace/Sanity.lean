/-
Tests of the ray space of a real vector space.
-/
import Canon.LinearAlgebra.RaySpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests of the ray space

* The points of `Module.RaySpace V` are the classes of the non-zero vectors, and two non-zero
  vectors give the same point exactly when one is a positive multiple of the other; equivalently
  when they lie in one orbit of the scaling action of the positive reals.
* A vector and its opposite give different points, so the ray space is not the projective space.
* The ray space of the zero space is empty, that of the real line has two points, and that of the
  plane is infinite; in the plane the points of `(1, 0)`, `(0, 1)` and `(-1, 0)` are different,
  and `(2, 0)` gives the point of `(1, 0)`.
* A linear isomorphism induces a bijection of ray spaces, taking the point of `v` to the point of
  its image.
* In a normed space, sending a non-zero vector to its unit vector identifies the ray space with
  the unit sphere.
-/

namespace Module.RaySpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The point of the ray space given by a non-zero vector. -/
def point (v : V) (hv : v ≠ 0) : Module.RaySpace V :=
  rayOfNeZero ℝ v hv

/-- Property. Two non-zero vectors give the same point of the ray space exactly when the second is
the first multiplied by a positive real number. -/
theorem point_eq_iff_exists_pos {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    point v hv = point w hw ↔ ∃ t : ℝ, 0 < t ∧ w = t • v := by
  rw [point, point, ray_eq_iff, ← exists_pos_left_iff_sameRay hv hw]
  exact exists_congr fun t => and_congr_right fun _ => eq_comm

/-- Property. Every point of the ray space is the point of some non-zero vector. -/
theorem exists_point_eq (x : Module.RaySpace V) : ∃ (v : V) (hv : v ≠ 0), point v hv = x := by
  induction x using Module.Ray.ind with
  | h v hv => exact ⟨v, hv, rfl⟩

/-- Property. Two non-zero vectors give the same point of the ray space exactly when they lie in
one orbit of the positive real numbers acting on the vectors by scaling. -/
theorem point_eq_iff_mem_orbit {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    point v hv = point w hw ↔ w ∈ MulAction.orbit (Units.posSubgroup ℝ) v := by
  rw [point_eq_iff_exists_pos]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨Units.mk0 t ht.ne', ht⟩, rfl⟩
  · rintro ⟨⟨u, hu⟩, rfl⟩
    exact ⟨(u : ℝ), hu, rfl⟩

/-- Non-example. A non-zero vector and its opposite give different points: opposite vectors,
which span the same line, are not identified. -/
theorem point_ne_point_neg {v : V} (hv : v ≠ 0) :
    point v hv ≠ point (-v) (neg_ne_zero.2 hv) := by
  rw [Ne, point, point, ray_eq_iff]
  exact fun h => hv (eq_zero_of_sameRay_self_neg h)

/-- Degenerate case. The ray space of a vector space with a single element is empty. -/
theorem isEmpty_of_subsingleton [Subsingleton V] : IsEmpty (Module.RaySpace V) :=
  ⟨fun x => by
    obtain ⟨v, hv, -⟩ := exists_point_eq x
    exact hv (Subsingleton.elim v 0)⟩

/-- Example. The ray space of a vector space with a non-zero vector is not empty. -/
theorem nonempty_of_nontrivial [Nontrivial V] : Nonempty (Module.RaySpace V) :=
  let ⟨v, hv⟩ := exists_ne (0 : V)
  ⟨point v hv⟩

/-- Value. The ray space of the real line has exactly two points. -/
theorem natCard_real : Nat.card (Module.RaySpace ℝ) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨point (1 : ℝ) one_ne_zero, point (-1 : ℝ) (neg_ne_zero.2 one_ne_zero),
    point_ne_point_neg one_ne_zero, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨v, hv, rfl⟩ := exists_point_eq x
  rcases lt_or_gt_of_ne hv with h | h
  · refine Or.inr ((point_eq_iff_exists_pos _ _).2 ⟨-v⁻¹, ?_, ?_⟩)
    · exact neg_pos.2 (inv_lt_zero.2 h)
    · rw [smul_eq_mul, neg_mul, inv_mul_cancel₀ hv]
  · refine Or.inl ((point_eq_iff_exists_pos _ _).2 ⟨v⁻¹, inv_pos.2 h, ?_⟩)
    rw [smul_eq_mul, inv_mul_cancel₀ hv]

/-- Value. Every point of the ray space of the real line is the point of `1` or the point of
`-1`, according to the sign of a vector that gives it. -/
theorem point_real_eq (v : ℝ) (hv : v ≠ 0) :
    point v hv = if 0 < v then point (1 : ℝ) one_ne_zero
      else point (-1 : ℝ) (neg_ne_zero.2 one_ne_zero) := by
  split_ifs with h
  · refine (point_eq_iff_exists_pos _ _).2 ⟨v⁻¹, inv_pos.2 h, ?_⟩
    rw [smul_eq_mul, inv_mul_cancel₀ hv]
  · have h' : v < 0 := lt_of_le_of_ne (not_lt.1 h) hv
    refine (point_eq_iff_exists_pos _ _).2 ⟨-v⁻¹, neg_pos.2 (inv_lt_zero.2 h'), ?_⟩
    rw [smul_eq_mul, neg_mul, inv_mul_cancel₀ hv]

/-- Value. In the plane the vectors `(1, 0)` and `(2, 0)` give the same point of the ray space,
and this point differs from those of `(0, 1)` and of `(-1, 0)`. -/
theorem point_prod_values :
    point ((2, 0) : ℝ × ℝ) (by simp) = point ((1, 0) : ℝ × ℝ) (by simp) ∧
      point ((0, 1) : ℝ × ℝ) (by simp) ≠ point ((1, 0) : ℝ × ℝ) (by simp) ∧
      point ((-1, 0) : ℝ × ℝ) (by simp) ≠ point ((1, 0) : ℝ × ℝ) (by simp) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [point_eq_iff_exists_pos]
    exact ⟨2⁻¹, by norm_num, by simp⟩
  · rw [Ne, point_eq_iff_exists_pos]
    rintro ⟨t, -, h⟩
    simpa using congrArg Prod.fst h
  · rw [Ne, point_eq_iff_exists_pos]
    rintro ⟨t, ht, h⟩
    have h1 := congrArg Prod.fst h
    simp only [Prod.smul_fst, smul_eq_mul, mul_neg, mul_one] at h1
    linarith

/-- Example. The ray space of the plane is infinite: the vectors `(1, n)`, for `n` a natural
number, give pairwise different points. -/
theorem injective_point_prod :
    Function.Injective fun n : ℕ =>
      point ((1, (n : ℝ)) : ℝ × ℝ) (fun h => one_ne_zero (congrArg Prod.fst h)) := by
  intro m n h
  obtain ⟨t, -, ht⟩ := (point_eq_iff_exists_pos _ _).1 h
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.snd ht
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at h1 h2
  rw [← h1, one_mul] at h2
  exact_mod_cast h2.symm

/-- Example. The ray space of the plane is infinite. -/
theorem infinite_prod : Infinite (Module.RaySpace (ℝ × ℝ)) :=
  Infinite.of_injective _ injective_point_prod

/-- Property. A linear isomorphism of real vector spaces induces a bijection of their ray spaces,
which takes the point of a non-zero vector to the point of its image. -/
theorem exists_equiv_of_linearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W] (e : V ≃ₗ[ℝ] W) :
    ∃ f : Module.RaySpace V ≃ Module.RaySpace W, ∀ (v : V) (hv : v ≠ 0),
      f (point v hv) = point (e v) (e.map_ne_zero_iff.2 hv) :=
  ⟨Module.Ray.map e, fun v hv => Module.Ray.map_apply e v hv⟩

/-- Property. In a real normed space, the ray space is in bijection with the unit sphere: the
point of a non-zero vector `v` corresponds to the unit vector `‖v‖⁻¹ • v`. -/
theorem exists_equiv_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ f : Module.RaySpace E ≃ Metric.sphere (0 : E) 1, ∀ (v : E) (hv : v ≠ 0),
      (f (point v hv) : E) = ‖v‖⁻¹ • v := by
  have hunit : ∀ v : E, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := fun v hv => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hsphere : ∀ u : Metric.sphere (0 : E) 1, (u : E) ≠ 0 := fun u =>
    ne_zero_of_mem_unit_sphere u
  refine ⟨
    { toFun := Quotient.lift (fun v : RayVector ℝ E => (⟨‖(v : E)‖⁻¹ • (v : E), hunit v v.2⟩ :
          Metric.sphere (0 : E) 1)) ?_
      invFun := fun u => point (u : E) (hsphere u)
      left_inv := ?_
      right_inv := ?_ }, fun v hv => rfl⟩
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    obtain ⟨t, ht, rfl⟩ := (exists_pos_left_iff_sameRay hv hw).2 h
    apply Subtype.ext
    show ‖v‖⁻¹ • v = ‖t • v‖⁻¹ • t • v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_inv, smul_smul, mul_assoc,
      mul_comm _ t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  · intro x
    obtain ⟨v, hv, rfl⟩ := exists_point_eq x
    refine (point_eq_iff_exists_pos _ _).2 ⟨‖v‖, norm_pos_iff.2 hv, ?_⟩
    show v = ‖v‖ • ‖v‖⁻¹ • v
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  · intro u
    apply Subtype.ext
    show ‖(u : E)‖⁻¹ • (u : E) = u
    rw [norm_eq_of_mem_sphere u, inv_one, one_smul]

end Module.RaySpace
