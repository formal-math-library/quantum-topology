/-
Properties of the standard orientation of the unit sphere.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic

/-!
# The standard orientation of the sphere: values and symmetries

Lemmas on `Manifold.sphereOrientation n`, the standard orientation of the unit sphere `Sⁿ` of
`ℝⁿ⁺¹`:

* `Manifold.basis_orientation_eq_sphereOrientation_iff_snoc`: a basis `v₁, …, vₙ` of the tangent
  space at `x` is positive exactly when `(-1)ⁿ det (dι v₁, …, dι vₙ, x) > 0`;
* `Manifold.basis_orientation_eq_sphereOrientation_of_eq_single`: at `e₀` the tangent vectors
  `e₁, …, eₙ` form a positive basis;
* `Manifold.reverses_sphereEquiv_iff`: a linear isometry reverses the orientation exactly when
  its determinant is negative;
* `Manifold.preserves_neg_sphereOrientation_iff`: the antipodal map preserves the orientation
  exactly when `n` is odd;
* `Manifold.fderiv_coe_sphere_comp_apply`: the chain rule for a map of a normed space into the
  sphere, read in the ambient space;
* `Manifold.preservesAt_euclidean_sphereOrientation_iff`: a map `f : ℝⁿ → Sⁿ` differentiable at
  `x` preserves orientation at `x`, for the orientation of the standard basis of `ℝⁿ`, exactly
  when the point `f x` followed by the partial derivatives of `f` at `x` has positive
  determinant.
-/

open scoped Manifold Topology
open Module

namespace Manifold

/-- With the outward normal in the last slot: a basis `v₁, …, vₙ` of the tangent space of the
sphere at `x` is positively oriented for the standard orientation exactly when
`(-1)ⁿ det (dι v₁, …, dι vₙ, x) > 0`.  So the convention that puts the normal last gives the
same orientation on spheres of even dimension and the opposite one in odd dimension. -/
theorem basis_orientation_eq_sphereOrientation_iff_snoc (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (sphereOrientation n).toFun x ↔
      0 < (-1 : ℝ) ^ n * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.snoc (fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j)))
          (x : EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [basis_orientation_eq_sphereOrientation_iff, Basis.det_snoc_eq, ← mul_assoc, ← mul_pow]
  simp

/-- At the point `e₀ = (1, 0, …, 0)` of the sphere `Sⁿ`, a basis of the tangent space whose
image in the ambient space is `e₁, …, eₙ`, in this order, is positively oriented for the
standard orientation. -/
theorem basis_orientation_eq_sphereOrientation_of_eq_single (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = EuclideanSpace.single 0 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
    (hb : ∀ j : Fin n, mvfderiv (𝓡 n) (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) x
        (b (finCongr finrank_euclideanSpace_fin.symm j)) = EuclideanSpace.single j.succ 1) :
    b.orientation = (sphereOrientation n).toFun x := by
  rw [basis_orientation_eq_sphereOrientation_iff]
  have h : (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j))) =
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis : Fin (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hx]
    · rw [Fin.cons_succ, hb]
      simp
  rw [h, Basis.det_self]
  exact one_pos

/-- The restriction to the unit sphere of a linear isometry of `ℝⁿ⁺¹` reverses the standard
orientation of the sphere exactly when the isometry has negative determinant. -/
theorem reverses_sphereEquiv_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereOrientation n).Reverses (sphereOrientation n) (sphereEquiv A) ↔
      LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hdiff : ∀ x, MDifferentiableAt (𝓡 n) (𝓡 n) (sphereEquiv A) x := fun x =>
    ((contMDiff_sphereEquiv (n := n) A) x).mdifferentiableAt (by simp)
  have hlin : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v : TangentSpace (𝓡 n) x),
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) (sphereEquiv A x)
          (mfderiv (𝓡 n) (𝓡 n) (sphereEquiv A) x v) =
        A (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x v) := fun x v =>
    mvfderiv_coe_sphere_mfderiv_of_linear n
      (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (sphereEquiv A) (fun y => rfl) x (hdiff x) v
  have hdet : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  rw [Orientation.Reverses, Orientation.preserves_iff]
  constructor
  · intro h
    let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨A', hA', hmap⟩ := h x₀
    refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hdet
    have h1 := (map_sphereOrientation_eq_iff n x₀ (sphereEquiv A x₀) A' A.toLinearEquiv rfl
      (fun v => by rw [hA']; exact hlin x₀ v)).2 hpos
    rw [h1] at hmap
    exact Module.Ray.ne_neg_self _ hmap
  · intro h x
    have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (sphereEquiv A) x) := by
      intro v w hvw
      have h1 := hlin x v
      rw [hvw, hlin x w] at h1
      exact injective_mvfderiv_subtypeVal_sphere x (A.injective h1.symm)
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) (sphereEquiv A) x
    let A₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofInjectiveEndo (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        hinj
    let A' : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (sphereEquiv A x) := A₀
    refine ⟨A', fun v => rfl, ?_⟩
    have h1 : Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A'
        ((sphereOrientation n).toFun x) ≠ (sphereOrientation n).toFun (sphereEquiv A x) :=
      fun h2 => absurd ((map_sphereOrientation_eq_iff n x (sphereEquiv A x) A' A.toLinearEquiv rfl
        (fun v => hlin x v)).1 h2) (not_lt.2 h.le)
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (sphereEquiv A x)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) =
        finrank ℝ (TangentSpace (𝓡 n) (sphereEquiv A x)) := by
      rw [Fintype.card_fin]
      rfl
    exact (_root_.Orientation.eq_or_eq_neg _ _ hcard).resolve_left h1

/-- The antipodal map of the sphere `Sⁿ` preserves the standard orientation exactly when `n`
is odd. -/
theorem preserves_neg_sphereOrientation_iff (n : ℕ) :
    (sphereOrientation n).Preserves (sphereOrientation n)
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) ↔ Odd n := by
  have h1 : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => -x) =
      sphereEquiv (LinearIsometryEquiv.neg ℝ) := by
    funext x
    exact Subtype.ext (by simp)
  have h2 : LinearMap.det ((LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = (-1) ^ (n + 1) := by
    have h3 : ((LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toLinearEquiv :
          EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [h3, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [h1, preserves_sphereEquiv_iff, h2]
  rcases Nat.even_or_odd n with hn | hn
  · have h4 : (-1 : ℝ) ^ (n + 1) = -1 := Odd.neg_one_pow hn.add_one
    rw [h4]
    constructor
    · intro h
      norm_num at h
    · intro h
      exact absurd hn (Nat.not_even_iff_odd.2 h)
  · have h4 : (-1 : ℝ) ^ (n + 1) = 1 := Even.neg_one_pow hn.add_one
    rw [h4]
    exact ⟨fun _ => hn, fun _ => one_pos⟩

/-- The sphere is orientable. -/
theorem isOrientable_sphere (n : ℕ) :
    IsOrientableB (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨sphereOrientation n⟩

/-- The standard orientation of the sphere differs from its reverse. -/
theorem sphereOrientation_ne_neg (n : ℕ) : sphereOrientation n ≠ -sphereOrientation n := by
  intro h
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : (sphereOrientation n).toFun x₀ = (-sphereOrientation n).toFun x₀ := by rw [← h]
  exact Module.Ray.ne_neg_self _ h1

end Manifold

namespace Manifold

open Metric

/-- The derivative in `ℝⁿ⁺¹` of a map from a normed space into the sphere `Sⁿ` is the differential
of the map followed by the differential of the inclusion of the sphere. -/
theorem fderiv_coe_sphere_comp_apply (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} {x : E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) f x) (v : E) :
    fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x v =
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (f x) (mfderiv 𝓘(ℝ, E) (𝓡 n) f x v) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) (f x) :=
    ((contMDiff_coe_sphere (m := 1)) (f x)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp x hι hf
  have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) ∘ f) x =
      fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x := mfderiv_eq_fderiv
  rw [← h2, h]
  rfl

/-- A map of `ℝⁿ` into the sphere `Sⁿ`, differentiable at `x`, preserves orientation at `x`, for
the standard orientations of `ℝⁿ` and of the sphere, exactly when the position vector of the
image point followed by the partial derivatives of the map at `x`, read in `ℝⁿ⁺¹`, has positive
determinant. -/
theorem preservesAt_euclidean_sphereOrientation_iff (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {x : EuclideanSpace ℝ (Fin n)} (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f x) :
    (Orientation.euclidean n).PreservesAt (sphereOrientation n) f x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x
            (EuclideanSpace.single j (1 : ℝ))) := by
  have hfam : ∀ A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) (f x),
      (∀ v, A v = mfderiv (𝓡 n) (𝓡 n) f x v) →
      (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) (f x) (A (EuclideanSpace.single j (1 : ℝ))) :
            Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
      Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x
          (EuclideanSpace.single j (1 : ℝ)) := by
    intro A hA
    congr 1
    funext j
    rw [fderiv_coe_sphere_comp_apply n hf]
    exact congrArg _ (hA _)
  constructor
  · rintro ⟨A, hA, hor⟩
    rw [← hfam A hA]
    exact (map_basisFun_orientation_eq_sphereOrientation_iff n (f x) A A.finrank_eq).1 hor
  · intro hdet
    have hli : LinearIndependent ℝ (Fin.cons (f x : EuclideanSpace ℝ (Fin (n + 1)))
        fun j : Fin n => fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin (n + 1)))) x
          (EuclideanSpace.single j (1 : ℝ)) : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) := by
      by_contra hcon
      exact hdet.ne' (AlternatingMap.map_linearDependent _ _ hcon)
    have h2 : LinearIndependent ℝ (fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) (f x)
            (mfderiv (𝓡 n) (𝓡 n) f x (EuclideanSpace.single j (1 : ℝ)))) := by
      have h1 := hli.comp Fin.succ (Fin.succ_injective n)
      convert h1 using 1
      funext j
      simp only [Function.comp_apply, Fin.cons_succ]
      exact (fderiv_coe_sphere_comp_apply n hf _).symm
    have h3 : LinearIndependent ℝ ((mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap ∘
        fun j : Fin n => (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) :=
      LinearIndependent.of_comp (mvfderiv (𝓡 n) (Subtype.val :
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          (f x)).toLinearMap h2
    have hspan : Submodule.span ℝ (Set.range fun j : Fin n =>
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))) = ⊤ := by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq
      have h' : ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis : Fin n → EuclideanSpace ℝ (Fin n)) =
          fun j => EuclideanSpace.single j (1 : ℝ) := by
        funext j
        simp
      rwa [h'] at h
    have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap :=
      LinearMap.injective_of_linearIndependent hspan h3
    let A₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofInjectiveEndo (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap hinj
    let A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (f x) := A₀
    have hA : ∀ v, A v = mfderiv (𝓡 n) (𝓡 n) f x v := fun v => rfl
    refine ⟨A, hA, ?_⟩
    rw [← hfam A hA] at hdet
    exact (map_basisFun_orientation_eq_sphereOrientation_iff n (f x) A A.finrank_eq).2 hdet

end Manifold
