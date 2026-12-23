import Canon.Tangle.Higher.Tang
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Framed tangles whose planes make a full turn

While the planes of a framed tangle run from the Gauss plane to the base plane, they can be turned
once round in the plane of two coordinates.  The first and the last plane stay, so that this is
another framing of the same manifold.

## Main definitions and results

* `HigherTangle.planeTurn u b t`: the turn by `2 π t` in the plane of two vectors.
* `HigherTangle.planeTurn_quarter`: a quarter of it carries the first vector to the second one.
* `HigherTangle.turnPlane`: the image of a plane under it.
* `HigherTangle.TangSimplex.turn i j σ`: the tangle with the turned planes.
* `HigherTangle.TangSimplex.turn_spatial`, `HigherTangle.TangSimplex.turn_reindex`: turning the
  planes commutes with the structure maps.
-/

open ContinuousLinearMap

namespace HigherTangle

open HigherBord

section Turn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The generator of the rotations in the plane of two vectors. -/
noncomputable def planeGen (u b : E) : E →L[ℝ] E :=
  (innerSL ℝ u).smulRight b - (innerSL ℝ b).smulRight u

/-- The values of the generator. -/
theorem planeGen_apply (u b v : E) :
    planeGen u b v = inner ℝ u v • b - inner ℝ b v • u :=
  rfl

/-- The turn by `2 π t` in the plane of two orthonormal vectors; the identity for equal ones. -/
noncomputable def planeTurn (u b : E) (t : ℝ) : E →L[ℝ] E :=
  1 + Real.sin (2 * Real.pi * t) • planeGen u b +
    (1 - Real.cos (2 * Real.pi * t)) • (planeGen u b * planeGen u b)

/-- The turns are continuous in the angle. -/
theorem continuous_planeTurn (u b : E) : Continuous (planeTurn u b) := by
  unfold planeTurn
  fun_prop

/-- At the ends the turn is the identity. -/
theorem planeTurn_ends (u b : E) {t : ℝ} (ht : t = 0 ∨ t = 1) : planeTurn u b t = 1 := by
  rcases ht with rfl | rfl <;> simp [planeTurn]

variable {u b : E}

/-- A quarter of the turn carries the first vector to the second one. -/
theorem planeTurn_quarter (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (hub : inner ℝ u b = 0) :
    planeTurn u b (1 / 4) u = b := by
  have e : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  change u + Real.sin (2 * Real.pi * (1 / 4)) • planeGen u b u +
    (1 - Real.cos (2 * Real.pi * (1 / 4))) • planeGen u b (planeGen u b u) = b
  simp only [e, Real.sin_pi_div_two, Real.cos_pi_div_two, planeGen_apply, inner_sub_right,
    real_inner_smul_right, real_inner_comm u b, hub, real_inner_self_eq_norm_sq, hu, hb]
  module

/-- The third power of the generator is minus the generator. -/
theorem planeGen_cube (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (hub : inner ℝ u b = 0 ∨ u = b) :
    planeGen u b * planeGen u b * planeGen u b = -planeGen u b := by
  obtain hub | rfl := hub
  swap
  · simp [planeGen]
  ext v
  change planeGen u b (planeGen u b (planeGen u b v)) = -planeGen u b v
  simp only [planeGen_apply, inner_sub_right, real_inner_smul_right, real_inner_comm u b, hub,
    real_inner_self_eq_norm_sq, hu, hb]
  module

/-- A turn and the turn in the other direction are inverse to each other. -/
theorem planeTurn_mul_neg (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (hub : inner ℝ u b = 0 ∨ u = b) (t : ℝ) :
    planeTurn u b t * planeTurn u b (-t) = 1 := by
  have h2 := planeGen_cube hu hb hub
  have h3 : planeGen u b * (planeGen u b * planeGen u b) = -planeGen u b := by
    rw [← mul_assoc, h2]
  have h4 : planeGen u b * planeGen u b * (planeGen u b * planeGen u b) =
      -(planeGen u b * planeGen u b) := by
    rw [← mul_assoc, h2, neg_mul]
  have h : 2 * (1 - Real.cos (2 * Real.pi * t)) - Real.sin (2 * Real.pi * t) ^ 2 -
      (1 - Real.cos (2 * Real.pi * t)) ^ 2 = 0 := by
    linear_combination -Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  calc _ = 1 + (2 * (1 - Real.cos (2 * Real.pi * t)) - Real.sin (2 * Real.pi * t) ^ 2 -
      (1 - Real.cos (2 * Real.pi * t)) ^ 2) • (planeGen u b * planeGen u b) := by
        simp only [planeTurn, mul_neg, Real.sin_neg, Real.cos_neg, neg_smul, mul_add, add_mul,
          one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h2, h3, h4]
        module
    _ = 1 := by rw [h, zero_smul, add_zero]

variable [FiniteDimensional ℝ E]

/-- The generator is skew. -/
theorem star_planeGen : star (planeGen u b) = -planeGen u b := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [planeGen_apply, neg_apply, inner_sub_left, inner_sub_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x b, real_inner_comm x u]
  ring

/-- The adjoint of a turn is the turn in the other direction. -/
theorem star_planeTurn (t : ℝ) : star (planeTurn u b t) = planeTurn u b (-t) := by
  simp [planeTurn, star_planeGen]

/-- The image of a plane under a turn. -/
noncomputable def turnPlane (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (hub : inner ℝ u b = 0 ∨ u = b) (t : ℝ)
    {c : ℕ} (P : RealGrassmannian c E) : RealGrassmannian c E :=
  have hU : star (planeTurn u b t) * planeTurn u b t = 1 := by
    simpa [star_planeTurn] using planeTurn_mul_neg hu hb hub (-t)
  ⟨planeTurn u b t * P.1 * star (planeTurn u b t), by
    refine ⟨?_, P.2.1.2.conjugate _⟩
    calc _ = planeTurn u b t * (P.1 * (star (planeTurn u b t) * planeTurn u b t) * P.1) *
          star (planeTurn u b t) := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, P.2.1.1], by
    have hU' : ∀ x, star (planeTurn u b t) (planeTurn u b t x) = x := fun x =>
      congrArg (fun T : E →L[ℝ] E => T x) hU
    have hr : (planeTurn u b t * P.1 * star (planeTurn u b t)).range =
        P.1.range.map (planeTurn u b t).toLinearMap := by
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨_, ⟨star (planeTurn u b t) v, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨planeTurn u b t v, ?_⟩
        change planeTurn u b t (P.1 (star (planeTurn u b t) (planeTurn u b t v))) = _
        rw [hU']
        rfl
    rw [hr, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (Function.LeftInverse.injective hU') _)]
    exact P.2.2⟩

variable (hu : ‖u‖ = 1) (hb : ‖b‖ = 1) (hub : inner ℝ u b = 0 ∨ u = b)

/-- At the ends the planes stay. -/
theorem turnPlane_ends {t : ℝ} (ht : t = 0 ∨ t = 1) {c : ℕ} (P : RealGrassmannian c E) :
    turnPlane hu hb hub t P = P :=
  Subtype.ext (by simp [turnPlane, planeTurn_ends u b ht])

/-- The image of a plane depends continuously on the plane and on the angle. -/
theorem continuous_turnPlane {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {c : ℕ} {g : X → RealGrassmannian c E} (hg : Continuous g) :
    Continuous fun x => turnPlane hu hb hub (f x) (g x) :=
  Continuous.subtype_mk ((((continuous_planeTurn u b).comp hf).mul
    (continuous_subtype_val.comp hg)).mul
      ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp
        ((continuous_planeTurn u b).comp hf))) _

end Turn

section Tangles

variable {r e n l l' : ℕ} {k k' : Fin (e + n) → ℕ} (i j : Fin (e + n))

/-- The unit vectors of two coordinates are orthogonal or equal. -/
theorem inner_single_eq_zero_or (r : ℕ) :
    inner ℝ (EuclideanSpace.single (Sum.inr i : Fin r ⊕ Fin (e + n)) (1 : ℝ))
        (EuclideanSpace.single (Sum.inr j) 1) = 0 ∨
      EuclideanSpace.single (Sum.inr i : Fin r ⊕ Fin (e + n)) (1 : ℝ) =
        EuclideanSpace.single (Sum.inr j) 1 := by
  rcases eq_or_ne i j with rfl | h
  · exact Or.inr rfl
  · exact Or.inl (by simp [EuclideanSpace.inner_single_left, h])

/-- The unit vector of a coordinate has norm one. -/
theorem norm_single_inr (r : ℕ) :
    ‖EuclideanSpace.single (Sum.inr i : Fin r ⊕ Fin (e + n)) (1 : ℝ)‖ = 1 := by
  simp

/-- The framed tangle whose planes are turned once round, in the plane of two coordinates, while
they run from the Gauss plane to the base plane. -/
noncomputable def TangSimplex.turn (σ : TangSimplex r e n k l) : TangSimplex r e n k l where
  toPBordSimplex := σ.toPBordSimplex
  framing s :=
    { isSubmanifold := (σ.framing s).isSubmanifold
      toFun := fun x t => turnPlane (norm_single_inr i r) (norm_single_inr j r)
        (inner_single_eq_zero_or i j r) t ((σ.framing s).toFun x t)
      continuous_toFun := continuous_turnPlane (norm_single_inr i r) (norm_single_inr j r)
        (inner_single_eq_zero_or i j r) (continuous_subtype_val.comp continuous_snd)
        (σ.framing s).continuous_toFun
      map_zero := fun x => (congrArg RealGrassmannian.toSubmodule (turnPlane_ends
        (norm_single_inr i r) (norm_single_inr j r) (inner_single_eq_zero_or i j r)
        (Or.inl rfl) _)).trans ((σ.framing s).map_zero x)
      map_one := fun x => (congrArg RealGrassmannian.toSubmodule (turnPlane_ends
        (norm_single_inr i r) (norm_single_inr j r) (inner_single_eq_zero_or i j r)
        (Or.inr rfl) _)).trans ((σ.framing s).map_one x) }
  continuous_framing := continuous_turnPlane (norm_single_inr i r) (norm_single_inr j r)
    (inner_single_eq_zero_or i j r) (continuous_subtype_val.comp continuous_snd)
    σ.continuous_framing

/-- Turning the planes commutes with the spatial structure maps. -/
theorem TangSimplex.turn_spatial (f : Fin (l' + 1) → Fin (l + 1)) (σ : TangSimplex r e n k l) :
    (σ.spatial f).turn i j = (σ.turn i j).spatial f :=
  TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl

/-- Turning the planes commutes with the simplicial structure maps. -/
theorem TangSimplex.turn_reindex (g : ∀ i : Fin (e + n), Fin (k' i + 1) →o Fin (k i + 1))
    (σ : TangSimplex r e n k l) : (σ.reindex g).turn i j = (σ.turn i j).reindex g :=
  TangSimplex.ext_framing rfl fun _ _ _ _ _ => rfl

end Tangles

end HigherTangle
