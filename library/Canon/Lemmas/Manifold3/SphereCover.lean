/-
Orbit spaces of the unit quaternions under finite subgroups, covered by the sphere of Euclidean
four-space.
-/
import Canon.Lemmas.Manifold.SphereChartSimplex
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The sphere of Euclidean four-space over an orbit space of the unit quaternions

For a finite subgroup `G` of the unit quaternions, the orbit space
`Manifold3.SphereQuotient G` of left multiplication by `G` is a closed 3-manifold.  This file
reads its orbit projection on the unit sphere of Euclidean four-space, through the coordinates
of a quaternion, for every finite `G`, as `Manifold3.ProjectiveCover` does for `G = {1, -1}`.

The chart of the orbit space at a point `y` is a local section of the orbit projection followed
by the chart of the unit quaternions at the chosen point over `y`.  Read on the sphere: there are
a point `x` over `y` and a linear automorphism `U` of `ℝ³` such that the inverse of the chart at
`y` is the inverse of the chart at `x` followed by the projection, after `U`; so the projection
is the linear map `U` in these charts, and `U` is its differential at `x`.

## Main definitions and results

* `Manifold.exists_linearMap_extChartAt_sphere_of_fact`: Mathlib's chart of the unit sphere of
  an inner product space, in linear terms.
* `Manifold3.sphereCover G`: the projection of the unit sphere of Euclidean four-space onto the
  orbit space.
* `Manifold3.SphereQuotient.orientation G`: the orientation of the orbit space to which the
  projection carries the orientation of the unit quaternions given by their coordinates.
* `Manifold3.preserves_sphereCover`: the projection preserves the orientations.
* `Manifold3.exists_linearEquiv_extChartAt_sphereCover`: the chart of the orbit space at a
  point, read on the sphere; `Manifold3.exists_linearEquiv_extChartAt_projectiveCover` is the
  case of real projective three-space.
* `Manifold3.SphereQuotient.finite_homology_one`: the first integral homology group of the
  orbit space is finite.
-/

open Metric Set Module CategoryTheory AlgebraicTopology
open scoped Quaternion Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

/-- **The stereographic chart of Mathlib at a point of a unit sphere, in linear terms.**  For an
inner product space `E` of dimension `n + 1`, Mathlib's preferred chart of the unit sphere at `x`
is `y ↦ (2 / (1 + ⟪x, y⟫)) • A y` away from `-x`, with all of `ℝⁿ` as target, for a linear map
`A : E → ℝⁿ` that vanishes on `x` and has a linear inverse `B` from `ℝⁿ` onto `x^⊥`. -/
theorem exists_linearMap_extChartAt_sphere_of_fact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℕ) [Fact (finrank ℝ E = n + 1)] (x : sphere (0 : E) 1) :
    ∃ (A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] E),
      (∀ y, B (A y) = y - ⟪(x : E), y⟫ • (x : E)) ∧
      (∀ w, A (B w) = w) ∧
      (extChartAt (𝓡 n) x).source = {-x}ᶜ ∧
      (extChartAt (𝓡 n) x).target = Set.univ ∧
      (∀ y : sphere (0 : E) 1, y ≠ -x →
        extChartAt (𝓡 n) x y = (2 / (1 + ⟪(x : E), (y : E)⟫)) • A y) := by
  set v : E := ((-x : sphere (0 : E) 1) : E) with hv
  have hvx : v = -(x : E) := rfl
  have hvn : ‖v‖ = 1 := norm_eq_of_mem_sphere (-x)
  set U : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere (-x))).repr with hU
  refine ⟨U.toLinearEquiv.toLinearMap ∘ₗ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto).toLinearMap,
    (ℝ ∙ v)ᗮ.subtype ∘ₗ U.symm.toLinearEquiv.toLinearMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, LinearIsometryEquiv.symm_apply_apply, Submodule.subtype_apply]
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hvn, hvx, inner_neg_left, neg_smul, smul_neg,
      neg_neg]
  · intro w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      LinearIsometryEquiv.apply_symm_apply]
  · rw [extChartAt_source]
    exact stereographic'_source (-x)
  · rw [extChartAt_target]
    simp only [mfld_simps]
    exact stereographic'_target (-x)
  · intro y hy
    have h1 : extChartAt (𝓡 n) x y = U (stereographic hvn y) := rfl
    have h2 : (1 : ℝ) - ⟪v, (y : E)⟫ = 1 + ⟪(x : E), (y : E)⟫ := by
      rw [hvx, inner_neg_left, sub_neg_eq_add]
    rw [h1, stereographic_apply, map_smul, h2]
    rfl

end Manifold

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))

/-- The projection of the unit sphere of Euclidean four-space onto the orbit space of the unit
quaternions under a finite subgroup `G`: a point goes to the class of the quaternion with its
coordinates. -/
def sphereCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : SphereQuotient G :=
  SphereQuotient.mk G (Quaternion.unitSphereHomeomorph.symm x)

theorem sphereCover_def (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereCover G x = SphereQuotient.mk G (Quaternion.unitSphereHomeomorph.symm x) :=
  rfl

/-- The projection onto the orbit space is continuous. -/
theorem continuous_sphereCover : Continuous (sphereCover G) :=
  (SphereQuotient.continuous_mk _).comp Quaternion.unitSphereHomeomorph.symm.continuous

variable [Finite G]

/-- The projection onto the orbit space is analytic. -/
theorem contMDiff_sphereCover : ContMDiff (𝓡 3) (𝓡 3) ω (sphereCover G) :=
  (SphereQuotient.isLocalDiffeomorph_mk G).contMDiff.comp
    Quaternion.contMDiff_unitSphereHomeomorph_symm

/-- The projection onto the orbit space, as a continuous map. -/
def sphereCoverMap : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, SphereQuotient G) :=
  ⟨sphereCover G, continuous_sphereCover G⟩

/-- The orientation of the orbit space to which the orbit projection carries the orientation of
the unit quaternions given by their coordinates. -/
def SphereQuotient.orientation : Manifold.Orientation (𝓡 3) (SphereQuotient G) :=
  (SphereQuotient.existsUnique_preserves_mk G Quaternion.sphereOrientation).exists.choose

theorem SphereQuotient.preserves_mk_orientation :
    Quaternion.sphereOrientation.Preserves (SphereQuotient.orientation G) (SphereQuotient.mk G) :=
  (SphereQuotient.existsUnique_preserves_mk G Quaternion.sphereOrientation).exists.choose_spec

/-- The projection of the unit sphere of Euclidean four-space onto the orbit space carries the
standard orientation of the sphere to `Manifold3.SphereQuotient.orientation G`. -/
theorem preserves_sphereCover :
    (Manifold.sphereOrientation 3).Preserves (SphereQuotient.orientation G) (sphereCover G) := by
  have h1 : Quaternion.sphereOrientation.Preserves (Manifold.sphereOrientation 3)
      unitSphereDiffeomorph :=
    Manifold.Orientation.preserves_comap _ _ _ _
  have h2 := h1.diffeomorph_symm
  intro x
  exact (SphereQuotient.preserves_mk_orientation G _).comp (h2 x)
    (((SphereQuotient.isLocalDiffeomorph_mk G).contMDiff _).mdifferentiableAt (by simp))
    ((Quaternion.contMDiff_unitSphereHomeomorph_symm x).mdifferentiableAt (by simp))

/-- **The chart of an orbit space of the unit quaternions at a point, read on the sphere.**  For
every point `y` there are a point `x` of the unit sphere of Euclidean four-space over `y` and a
linear automorphism `U` of `ℝ³` such that Mathlib's chart at `y` sends `y` to the origin, its
target is a neighbourhood of the origin, its inverse at `U w` is the image of the inverse at `w`
of the chart of the sphere at `x`, and `U` is the differential of the projection at `x`. -/
theorem exists_linearEquiv_extChartAt_sphereCover
    (y : SphereQuotient G) :
    ∃ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (U : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      sphereCover G x = y ∧ extChartAt (𝓡 3) y y = 0 ∧
        (extChartAt (𝓡 3) y).target ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) ∧
        (∀ w : EuclideanSpace ℝ (Fin 3),
          (extChartAt (𝓡 3) y).symm (U w) = sphereCover G ((extChartAt (𝓡 3) x).symm w)) ∧
        ∀ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x v = U v := by
  classical
  -- the chart at `y` is a local section followed by the chart at the chosen point `p` over `y`
  have hf : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel G
      (sphere (0 : ℍ[ℝ]) 1))) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := G) (E := sphere (0 : ℍ[ℝ]) 1)).isCoveringMap.isLocalHomeomorph
  have hg := (Quotient.mk_surjective (s := MulAction.orbitRel G
      (sphere (0 : ℍ[ℝ]) 1))).hasRightInverse.choose_spec
  set g := (Quotient.mk_surjective (s := MulAction.orbitRel G
      (sphere (0 : ℍ[ℝ]) 1))).hasRightInverse.choose with hgdef
  have hchartAt : chartAt (EuclideanSpace ℝ (Fin 3)) y =
      (hf.localInverseAt (g y)).trans (chartAt (EuclideanSpace ℝ (Fin 3)) (g y)) :=
    IsLocalHomeomorph.chartAt_chartedSpaceOfRightInverse hf hg rfl y
  set p : sphere (0 : ℍ[ℝ]) 1 := g y with hp
  have hpy : SphereQuotient.mk G p = y := hg y
  set x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Quaternion.unitSphereHomeomorph p with hx
  have hxy : sphereCover G x = y := by
    rw [sphereCover_def, hx, Homeomorph.symm_apply_apply, hpy]
  -- the two charts in linear terms
  obtain ⟨A, B, hBA, hAB, hsrc, htgt, hchart, -⟩ := Manifold.exists_linearMap_extChartAt_sphere 3 x
  obtain ⟨A', B', hBA', hAB', hsrc', htgt', hchart'⟩ :=
    Manifold.exists_linearMap_extChartAt_sphere_of_fact 3 p
  set Φ := Quaternion.linearIsometryEquivTuple with hΦ
  have hxΦ : (x : EuclideanSpace ℝ (Fin 4)) = Φ (p : ℍ[ℝ]) := rfl
  have hxx : ⟪(x : EuclideanSpace ℝ (Fin 4)), (x : EuclideanSpace ℝ (Fin 4))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hpp : ⟪(p : ℍ[ℝ]), (p : ℍ[ℝ])⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  have hAx : A x = 0 := by
    have h := hBA x
    rw [hxx, one_smul, sub_self] at h
    have h2 := hAB (A x)
    rw [h, map_zero] at h2
    exact h2.symm
  have hAp : A' p = 0 := by
    have h := hBA' p
    rw [hpp, one_smul, sub_self] at h
    have h2 := hAB' (A' p)
    rw [h, map_zero] at h2
    exact h2.symm
  have hinner : ∀ z : ℍ[ℝ], ⟪(x : EuclideanSpace ℝ (Fin 4)), Φ z⟫ = ⟪(p : ℍ[ℝ]), z⟫ := by
    intro z
    rw [hxΦ, LinearIsometryEquiv.inner_map_map]
  have hinner' : ∀ z : EuclideanSpace ℝ (Fin 4),
      ⟪(p : ℍ[ℝ]), Φ.symm z⟫ = ⟪(x : EuclideanSpace ℝ (Fin 4)), z⟫ := by
    intro z
    rw [← hinner, LinearIsometryEquiv.apply_symm_apply]
  -- the linear automorphism
  set U₁ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A' ∘ₗ Φ.symm.toLinearEquiv.toLinearMap ∘ₗ B with hU₁
  set U₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A ∘ₗ Φ.toLinearEquiv.toLinearMap ∘ₗ B' with hU₂
  have hU₁A : ∀ z : EuclideanSpace ℝ (Fin 4), U₁ (A z) = A' (Φ.symm z) := by
    intro z
    simp only [hU₁, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [hBA, map_sub, map_smul, map_sub, map_smul, hxΦ, LinearIsometryEquiv.symm_apply_apply, hAp,
      smul_zero, sub_zero]
  have hU₂A : ∀ z : ℍ[ℝ], U₂ (A' z) = A (Φ z) := by
    intro z
    simp only [hU₂, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    rw [hBA', map_sub, map_smul, map_sub, map_smul, ← hxΦ, hAx, smul_zero, sub_zero]
  have h12 : U₁ ∘ₗ U₂ = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    have h1 : U₂ w = A (Φ (B' w)) := rfl
    rw [LinearMap.comp_apply, h1, hU₁A, LinearIsometryEquiv.symm_apply_apply, hAB']
    rfl
  have h21 : U₂ ∘ₗ U₁ = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    have h1 : U₁ w = A' (Φ.symm (B w)) := rfl
    rw [LinearMap.comp_apply, h1, hU₂A, LinearIsometryEquiv.apply_symm_apply, hAB]
    rfl
  set U : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofLinearMap U₁ U₂ h12 h21 with hU
  have hUapp : ∀ w, U w = U₁ w := fun _ => rfl
  -- the inverse of the chart at `y`
  have hsymm : ∀ v : EuclideanSpace ℝ (Fin 3), (extChartAt (𝓡 3) y).symm v =
      SphereQuotient.mk G
        ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm v) := by
    intro v
    have h0 : (extChartAt (𝓡 3) y).symm v = (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm v := by
      simp only [mfld_simps]
    have h1 : (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm v =
        (hf.localInverseAt p).symm ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm v) := by
      rw [hchartAt]
      rfl
    rw [h0, h1]
    exact congrFun (hf.localInverseAt_symm p) _
  have hself : extChartAt (𝓡 3) y y = 0 := by
    have h0 : extChartAt (𝓡 3) y y = chartAt (EuclideanSpace ℝ (Fin 3)) y y := by
      simp only [mfld_simps]
    have h1 : chartAt (EuclideanSpace ℝ (Fin 3)) y y = chartAt (EuclideanSpace ℝ (Fin 3)) p
        (hf.localInverseAt p y) := by
      rw [hchartAt]
      rfl
    have h2 : hf.localInverseAt p y = p := by
      conv_lhs => rw [← hpy]
      exact hf.localInverseAt_apply_self
    have hne : p ≠ -p := fun h => by
      have h1 : (p : ℍ[ℝ]) = -(p : ℍ[ℝ]) := by
        conv_lhs => rw [h, coe_neg_sphere]
      have h3 : (2 : ℝ) • (p : ℍ[ℝ]) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [h1]
        exact neg_add_cancel _
      exact (ne_zero_of_mem_unit_sphere p) ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
    have h3 : extChartAt (𝓡 3) p p = 0 := by rw [hchart' p hne, hAp, smul_zero]
    rw [h0, h1, h2]
    simpa only [mfld_simps] using h3
  -- the chart at `p` against the chart at `x`
  have hbridge : ∀ w : EuclideanSpace ℝ (Fin 3),
      (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm (U w) =
        Quaternion.unitSphereHomeomorph.symm ((extChartAt (𝓡 3) x).symm w) := by
    intro w
    set z := (extChartAt (𝓡 3) x).symm w with hz
    have hzsrc : z ∈ (extChartAt (𝓡 3) x).source :=
      (extChartAt (𝓡 3) x).map_target (by rw [htgt]; exact mem_univ _)
    have hzne : z ≠ -x := by
      rw [hsrc] at hzsrc
      exact hzsrc
    have hzw : extChartAt (𝓡 3) x z = w :=
      (extChartAt (𝓡 3) x).right_inv (by rw [htgt]; exact mem_univ _)
    set ζ := Quaternion.unitSphereHomeomorph.symm z with hζ
    have hζval : (ζ : ℍ[ℝ]) = Φ.symm (z : EuclideanSpace ℝ (Fin 4)) := rfl
    have hζne : ζ ≠ -p := by
      intro h
      apply hzne
      apply Quaternion.unitSphereHomeomorph.symm.injective
      rw [unitSphereHomeomorph_symm_neg, hx, Homeomorph.symm_apply_apply]
      exact h
    have h1 : extChartAt (𝓡 3) p ζ = U w := by
      rw [hchart' ζ hζne, ← hzw, hchart z hzne, map_smul, hUapp, hU₁A, hζval, hinner']
    have hζsrc : ζ ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source := by
      have : ζ ∈ (extChartAt (𝓡 3) p).source := by
        rw [hsrc']
        exact hζne
      simpa only [mfld_simps] using this
    have h2 : chartAt (EuclideanSpace ℝ (Fin 3)) p ζ = U w := by
      simpa only [mfld_simps] using h1
    rw [← h2]
    exact (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv hζsrc
  have hlift : ∀ w : EuclideanSpace ℝ (Fin 3),
      (extChartAt (𝓡 3) y).symm (U w) = sphereCover G ((extChartAt (𝓡 3) x).symm w) := by
    intro w
    rw [hsymm, hbridge, sphereCover_def]
  have htarget : (extChartAt (𝓡 3) y).target ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    rw [← hself]
    exact extChartAt_target_mem_nhds y
  refine ⟨x, U, hxy, hself, htarget, hlift, ?_⟩
  -- the projection is `U` in the charts
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) (sphereCover G) x :=
    (contMDiff_sphereCover G x).mdifferentiableAt (by simp)
  have hx0 : extChartAt (𝓡 3) x x = 0 := Manifold.extChartAt_sphere_self 3 x
  set Uc : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    U.toContinuousLinearEquiv with hUc
  have hUc' : ∀ w, Uc w = U w := fun _ => rfl
  have hev : writtenInExtChartAt (𝓡 3) (𝓡 3) x (sphereCover G)
      =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 3))] Uc := by
    have h1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
        Uc w ∈ (extChartAt (𝓡 3) y).target := by
      have h2 : Filter.Tendsto Uc (𝓝 (0 : EuclideanSpace ℝ (Fin 3)))
          (𝓝 (0 : EuclideanSpace ℝ (Fin 3))) := by
        have := Uc.continuous.tendsto 0
        rwa [map_zero] at this
      exact h2 htarget
    filter_upwards [h1] with w hw
    have h3 : writtenInExtChartAt (𝓡 3) (𝓡 3) x (sphereCover G) w =
        extChartAt (𝓡 3) (sphereCover G x)
          (sphereCover G ((extChartAt (𝓡 3) x).symm w)) := rfl
    rw [h3, hxy, ← hlift w]
    exact (extChartAt (𝓡 3) y).right_inv hw
  intro v
  rw [hmd.mfderiv, hx0, ModelWithCorners.range_eq_univ, fderivWithin_univ, hev.fderiv_eq,
    Uc.fderiv]
  rfl

/-- **The chart of real projective three-space at a point, read on the sphere**: the case
`G = {1, -1}` of `Manifold3.exists_linearEquiv_extChartAt_sphereCover`, in terms of
`Manifold3.projectiveCover`. -/
theorem exists_linearEquiv_extChartAt_projectiveCover
    (y : SphereQuotient Quaternion.signSubgroup) :
    ∃ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (U : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      projectiveCover x = y ∧ extChartAt (𝓡 3) y y = 0 ∧
        (extChartAt (𝓡 3) y).target ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) ∧
        (∀ w : EuclideanSpace ℝ (Fin 3),
          (extChartAt (𝓡 3) y).symm (U w) = projectiveCover ((extChartAt (𝓡 3) x).symm w)) ∧
        ∀ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) (𝓡 3) projectiveCover x v = U v :=
  exists_linearEquiv_extChartAt_sphereCover Quaternion.signSubgroup y
/-- The first integral homology group of the orbit space of the unit quaternions under a finite
subgroup is finite. -/
theorem SphereQuotient.finite_homology_one :
    Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (SphereQuotient G))) := by
  set P : SphereQuotient G := SphereQuotient.mk _ 1 with hP
  have e := Hurewicz.hurewiczAddEquiv (X := SphereQuotient G)
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv P
  have hfin : Finite (FundamentalGroup (SphereQuotient G) P) :=
    SphereQuotient.finite_fundamentalGroup _ P
  have hfin' : Finite (Abelianization (FundamentalGroup (SphereQuotient G) P)) :=
    Finite.of_surjective _ (QuotientGroup.mk_surjective
      (s := commutator (FundamentalGroup (SphereQuotient G) P)))
  have hfin'' : Finite (Additive (Abelianization (FundamentalGroup (SphereQuotient G) P))) :=
    hfin'
  exact Finite.of_equiv _ e.toEquiv

end Manifold3
