import Canon.Lemmas.Tangle.Higher.DerivativeApply
import Canon.Lemmas.Tangle.Higher.StableFramingContinuity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Stable framings of spheres

The unit sphere `S^n` of `ℝ^(n+1)` is stably parallelisable: the differential of the inclusion
identifies its tangent space at `z` with the orthogonal complement of `z`, so that
`(v, s) ↦ d(incl)_z v + s z` is an isomorphism of `T_z S^n × ℝ` with `ℝ^(n+1)`.  This is an
`(n + 1)`-framing of an `n`-dimensional manifold in the sense of `HigherTangle.StableFraming`,
on a manifold that is not an open subset of a vector space (and, for `n = 2`, has no framing
without the stabilising summand).  The circle has a framing with no stabilisation: the
determinant of the position vector and the image of the tangent vector.

## Main definitions

* `HigherTangle.StableFraming.sphere n`: the stable framing of `S^n`.
* `HigherTangle.StableFraming.circle`: the framing of the circle.
-/

open scoped Manifold ContDiff Topology

open Metric Module

namespace HigherTangle

section Sphere

variable {n : ℕ}

/-- The map `(v, s) ↦ d(incl)_z v + s z` from `T_z S^n × ℝ` to `ℝ^(n+1)`: the differential of
the inclusion of the unit sphere on the tangent vectors, and the position vector `z` on the
added line. -/
noncomputable def sphereStableMap (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (TangentSpace (𝓡 n) z × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (mvfderiv (𝓡 n)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
      z).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (z : EuclideanSpace ℝ (Fin (n + 1))))

/-- The value of `HigherTangle.sphereStableMap`. -/
theorem sphereStableMap_apply (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 n) z) (s : ℝ) :
    sphereStableMap z (v, s) =
      mvfderiv (𝓡 n)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          z v +
        s • (z : EuclideanSpace ℝ (Fin (n + 1))) := by
  simp [sphereStableMap]

/-- The differential of the inclusion of the unit sphere at `z` takes values orthogonal to the
position vector `z`. -/
theorem inner_mvfderiv_coe_sphere (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 n) z) :
    inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1)))
      (mvfderiv (𝓡 n)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
        z v) = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h2 := range_mvfderiv_subtypeVal (n := n) z
  have h3 : mvfderiv (𝓡 n)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) z v ∈
      (Submodule.span ℝ {(z : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ := by
    rw [← h2]
    exact LinearMap.mem_range_self _ v
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h3

/-- The map `HigherTangle.sphereStableMap` is injective: the position vector is orthogonal to the
image of the differential of the inclusion, which is injective. -/
theorem sphereStableMap_injective (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Function.Injective (sphereStableMap z) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, s⟩ h
  rw [sphereStableMap_apply] at h
  have hz : ‖(z : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hs : s = 0 := by
    have h1 := congrArg (fun w => inner ℝ (z : EuclideanSpace ℝ (Fin (n + 1))) w) h
    simp only [inner_add_right, inner_mvfderiv_coe_sphere, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, hz] at h1
    simpa using h1
  rw [hs, zero_smul, add_zero] at h
  have hv : v = 0 := injective_mvfderiv_subtypeVal_sphere z (by rw [map_zero]; exact h)
  rw [hv, hs]
  rfl

/-- The map `HigherTangle.sphereStableMap` is onto, the two spaces having the same dimension. -/
theorem sphereStableMap_surjective (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Function.Surjective (sphereStableMap z) := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hfin : finrank ℝ (TangentSpace (𝓡 n) z × ℝ) =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    have h1 : finrank ℝ (TangentSpace (𝓡 n) z) = n := by
      show finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
      simp
    rw [finrank_prod, h1]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (sphereStableMap z).toLinearMap) hfin).1 (sphereStableMap_injective z)

/-- The linear isomorphism `T_z S^n × ℝ ≃ ℝ^(n+1)` given by `HigherTangle.sphereStableMap`. -/
noncomputable def sphereStableEquiv (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (TangentSpace (𝓡 n) z × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 n) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  haveI : T2Space (TangentSpace (𝓡 n) z) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin n)))
  (LinearEquiv.ofBijective (sphereStableMap z).toLinearMap
    ⟨sphereStableMap_injective z, sphereStableMap_surjective z⟩).toContinuousLinearEquiv

/-- The isomorphism `HigherTangle.sphereStableEquiv` is the map
`HigherTangle.sphereStableMap`. -/
theorem sphereStableEquiv_apply (z : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (y : TangentSpace (𝓡 n) z × ℝ) : sphereStableEquiv z y = sphereStableMap z y :=
  rfl

/-- The isomorphisms `HigherTangle.sphereStableEquiv` form a continuous map of the total space of
`TS^n ⊕ ℝ`. -/
theorem continuous_sphereStableEquiv :
    Continuous fun q : TangentBundle (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × ℝ =>
      sphereStableEquiv q.1.proj (q.1.2, q.2) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h1 := continuous_mvfderiv_apply (I := 𝓡 n)
    (X := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (m := ∞) (n := n))
  have h2 : Continuous
      fun q : TangentBundle (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) × ℝ =>
        mvfderiv (𝓡 n)
            ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
            q.1.proj q.1.2 +
          q.2 • ((q.1.proj : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
            EuclideanSpace ℝ (Fin (n + 1))) :=
    (h1.comp continuous_fst).add (continuous_snd.smul (continuous_subtype_val.comp
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) _).comp continuous_fst)))
  refine h2.congr fun q => ?_
  rw [sphereStableEquiv_apply]
  exact (sphereStableMap_apply q.1.proj q.1.2 q.2).symm

/-- The stable framing of the unit sphere `S^n` of `ℝ^(n+1)`: the isomorphism
`T_z S^n × ℝ ≃ ℝ^(n+1)`, `(v, s) ↦ d(incl)_z v + s z`, at every point `z`.  It is an
`(n + 1)`-framing of the `n`-dimensional manifold `S^n`. -/
noncomputable def StableFraming.sphere (n : ℕ) :
    StableFraming (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))) :=
  StableFraming.ofContinuous sphereStableEquiv continuous_sphereStableEquiv

/-- The stable framing of the sphere sends `(v, s)` at `z` to `d(incl)_z v + s z`. -/
theorem StableFraming.sphere_apply (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : TangentSpace (𝓡 n) z) (s : ℝ) :
    (StableFraming.sphere n).1 z (v, s) =
      mvfderiv (𝓡 n)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1)))
          z v +
        s • (z : EuclideanSpace ℝ (Fin (n + 1))) :=
  sphereStableMap_apply z v s

end Sphere

section Circle

/-- The determinant of the position vector `z` and the image `d(incl)_z v` of a tangent vector
of the unit circle at `z`, as a linear map on the tangent space. -/
noncomputable def circleDetMap (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TangentSpace (𝓡 1) z →L[ℝ] ℝ :=
  (z : EuclideanSpace ℝ (Fin 2)) 0 •
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mvfderiv (𝓡 1)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z) -
    (z : EuclideanSpace ℝ (Fin 2)) 1 •
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mvfderiv (𝓡 1)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z)

/-- The value of `HigherTangle.circleDetMap`. -/
theorem circleDetMap_apply (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : TangentSpace (𝓡 1) z) :
    circleDetMap z v =
      (z : EuclideanSpace ℝ (Fin 2)) 0 *
          mvfderiv (𝓡 1)
            ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z v 1 -
        (z : EuclideanSpace ℝ (Fin 2)) 1 *
          mvfderiv (𝓡 1)
            ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z v 0 := by
  simp [circleDetMap]

/-- The determinant map of the circle is injective: a vector orthogonal to a unit vector of the
plane and with zero determinant against it vanishes. -/
theorem circleDetMap_injective (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Function.Injective (circleDetMap z) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  rw [injective_iff_map_eq_zero]
  intro v h
  rw [circleDetMap_apply] at h
  set z0 := (z : EuclideanSpace ℝ (Fin 2)) 0 with hz0
  set z1 := (z : EuclideanSpace ℝ (Fin 2)) 1 with hz1
  set d0 := mvfderiv (𝓡 1)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z v 0 with hd0
  set d1 := mvfderiv (𝓡 1)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z v 1 with hd1
  have hz : z0 ^ 2 + z1 ^ 2 = 1 := by
    have h1 : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    have h3 : inner ℝ (z : EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) = 1 := by
      rw [real_inner_self_eq_norm_sq, h1]
      norm_num
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h3
    simp only [RCLike.inner_apply, conj_trivial] at h3
    rw [hz0, hz1]
    linarith
  have hperp : z0 * d0 + z1 * d1 = 0 := by
    have h4 := inner_mvfderiv_coe_sphere (n := 1) z v
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h4
    simp only [RCLike.inner_apply, conj_trivial] at h4
    rw [hz0, hz1, hd0, hd1]
    linarith
  have h0 : d0 = 0 := by
    have h5 : d0 * (z0 ^ 2 + z1 ^ 2) = 0 := by linear_combination z0 * hperp - z1 * h
    rwa [hz, mul_one] at h5
  have h1 : d1 = 0 := by
    have h5 : d1 * (z0 ^ 2 + z1 ^ 2) = 0 := by linear_combination z1 * hperp + z0 * h
    rwa [hz, mul_one] at h5
  have hd : mvfderiv (𝓡 1)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) z v = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  exact injective_mvfderiv_subtypeVal_sphere z (by rw [map_zero]; exact hd)

/-- The linear map `(v, w) ↦ det (z, d(incl)_z v)` on `T_z S^1 × ℝ^0`. -/
noncomputable def circleFramingMap (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (TangentSpace (𝓡 1) z × (Fin 0 → ℝ)) →L[ℝ] ℝ :=
  (circleDetMap z).comp (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) z) (Fin 0 → ℝ))

/-- The map `HigherTangle.circleFramingMap` is a bijection of `T_z S^1 × ℝ^0` with `ℝ`. -/
theorem circleFramingMap_bijective (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Function.Bijective (circleFramingMap z) := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 1) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  have hinj : Function.Injective (circleFramingMap z) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ h
    have hv : v = v' := circleDetMap_injective z h
    rw [hv, Subsingleton.elim w w']
  refine ⟨hinj, ?_⟩
  have hfin : finrank ℝ (TangentSpace (𝓡 1) z × (Fin 0 → ℝ)) = finrank ℝ ℝ := by
    have h1 : finrank ℝ (TangentSpace (𝓡 1) z) = 1 := by
      show finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
      simp
    rw [finrank_prod, h1]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (circleFramingMap z).toLinearMap) hfin).1 hinj

/-- The linear isomorphism `T_z S^1 × ℝ^0 ≃ ℝ` given by `HigherTangle.circleFramingMap`. -/
noncomputable def circleFramingEquiv (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (TangentSpace (𝓡 1) z × (Fin 0 → ℝ)) ≃L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 1) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  haveI : T2Space (TangentSpace (𝓡 1) z) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))
  (LinearEquiv.ofBijective (circleFramingMap z).toLinearMap
    (circleFramingMap_bijective z)).toContinuousLinearEquiv

/-- The isomorphisms `HigherTangle.circleFramingEquiv` form a continuous map of the total space
of the tangent bundle of the circle. -/
theorem continuous_circleFramingEquiv :
    Continuous fun q : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin 0 → ℝ) => circleFramingEquiv q.1.proj (q.1.2, q.2) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = 1 + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  have h1 := continuous_mvfderiv_apply (I := 𝓡 1)
    (X := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 2)) (m := ∞) (n := 1))
  have hp : Continuous fun q : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =>
      ((q.proj : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 1)) _)
  have e0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have e1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have h2 : Continuous fun q : TangentBundle (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =>
      circleDetMap q.proj q.2 := by
    simp only [circleDetMap_apply]
    exact ((e0.comp hp).mul (e1.comp h1)).sub ((e1.comp hp).mul (e0.comp h1))
  exact h2.comp continuous_fst

/-- The framing of the unit circle of the plane: at every point `z` the isomorphism of the
tangent line with `ℝ` that sends `v` to the determinant of the position vector `z` and
`d(incl)_z v`.  Nothing is added to the tangent bundle (the stabilising space is `ℝ^0`): it is a
`1`-framing of the `1`-dimensional manifold `S^1`. -/
noncomputable def StableFraming.circle :
    StableFraming (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (Fin 0 → ℝ) ℝ :=
  StableFraming.ofContinuous circleFramingEquiv continuous_circleFramingEquiv

/-- The framing of the circle sends a tangent vector `v` at `z` to the determinant of `z` and
`d(incl)_z v`. -/
theorem StableFraming.circle_apply (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : TangentSpace (𝓡 1) z) (w : Fin 0 → ℝ) :
    StableFraming.circle.1 z (v, w) = circleDetMap z v :=
  rfl

end Circle

end HigherTangle
