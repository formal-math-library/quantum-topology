/-
A complex structure on the flat torus with the coordinate `ℓ t + 2 π i (s + k β t)`.
-/
import Canon.Lemmas.Bordism.SphereTorus.Collapse
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Potential
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.PoleSphere

/-!
# The torus of the potential

For an integer `k`, the coordinate `ℓ t + 2 π i (s + k β t)`, with `β` the twist, makes the torus
`ℝ² / ℤ²` a Riemann surface, the quotient of the
plane by the lattice of `P` and `2 π i`.

## Main definitions

* `FarTopology.PlumbedTorus.torusStructure`: the complex structure.
-/

open Set Module BordismB BordismB.SphereTorus FarTopology.ConformalBlocks FarTopology.PoleSphere
open Manifold (FlatTorus)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarTopology.PlumbedTorus

open RoundSphere (planeCoordinate)

variable {k : ℤ}

/-- The plane of `(t, s)` rescaled to `(ℓ t, 2 π (s + k β t))`. -/
def rescale (k : ℤ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[potential (z 0), 2 * π * (z 1 + k * twist (z 0))]

/-- The inverse of the potential. -/
def potentialInverse : ℝ ≃ₜ ℝ :=
  (strictMono_potential.orderIsoOfSurjective potential surjective_potential).symm.toHomeomorph

/-- The potential undoes its inverse. -/
theorem potential_potentialInverse (x : ℝ) : potential (potentialInverse x) = x :=
  (strictMono_potential.orderIsoOfSurjective potential surjective_potential).apply_symm_apply x

/-- The inverse undoes the potential. -/
theorem potentialInverse_potential (t : ℝ) : potentialInverse (potential t) = t :=
  strictMono_potential.injective (potential_potentialInverse _)

/-- The complex coordinate of a vector of the plane. -/
theorem planeCoordinate_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeCoordinate v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  simp [planeCoordinate]

/-- The shear and rescaling of the plane is smooth. -/
theorem contDiff_rescale : ContDiff ℝ ∞ (rescale k) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_potential.comp (contDiff_euclidean.1 contDiff_id 0)
  · exact contDiff_const.mul ((contDiff_euclidean.1 contDiff_id 1).add
      (contDiff_const.mul (contDiff_twist.comp (contDiff_euclidean.1 contDiff_id 0))))

/-- The coordinate `ℓ t + 2 π i (s + k β t)` of the plane. -/
def cylinder (k : ℤ) : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ where
  toFun z := planeCoordinate (rescale k z)
  invFun w := !₂[potentialInverse w.re,
    w.im / (2 * π) - k * twist (potentialInverse w.re)]
  left_inv z := by
    ext i
    fin_cases i <;>
      simp [planeCoordinate_apply, rescale, potentialInverse_potential, Real.pi_ne_zero]
  right_inv w := by
    have h : (2 * π) * (w.im / (2 * π)) = w.im := by field_simp
    apply Complex.ext <;>
      simp [planeCoordinate_apply, rescale, potential_potentialInverse, h]
  continuous_toFun := planeCoordinate.continuous.comp (contDiff_rescale (k := k)).continuous
  continuous_invFun := continuous_vecTwo (potentialInverse.continuous.comp Complex.continuous_re)
    ((Complex.continuous_im.div_const _).sub (continuous_const.mul (contDiff_twist.continuous.comp
      (potentialInverse.continuous.comp Complex.continuous_re))))

/-- The real part of the coordinate is the potential, the imaginary part the sheared angle. -/
theorem cylinder_apply (z : EuclideanSpace ℝ (Fin 2)) :
    cylinder k z =
      (potential (z 0) : ℂ) + ((2 * π * (z 1 + k * twist (z 0)) : ℝ) : ℂ) * Complex.I := by
  simp [cylinder, planeCoordinate_apply, rescale]

/-- The coordinate of the cylinder is smooth over the reals. -/
theorem contDiff_cylinder : ContDiff ℝ ∞ (cylinder k) :=
  planeCoordinate.toContinuousLinearEquiv.contDiff.comp contDiff_rescale

/-- The exponential of the coordinate has modulus the exponential of the potential. -/
theorem norm_exp_cylinder (z : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (cylinder k z)‖ = Real.exp (potential (z 0)) := by
  simp [Complex.norm_exp, cylinder_apply]

/-- The coordinate of the cylinder preserves the orientation: its determinant is positive. -/
theorem preservesAt_cylinder (z : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt planeOrientation (cylinder k) z := by
  have hd : HasFDerivAt (rescale k) (fderiv ℝ (rescale k) z) z :=
    (contDiff_rescale.differentiable (by simp) z).hasFDerivAt
  have hi := hasFDerivWithinAt_euclidean.1 (hd.hasFDerivWithinAt (s := univ))
  have p0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have p1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have e0 := (hasFDerivWithinAt_univ.1 (hi 0)).unique
    ((hasDerivAt_potential _).comp_hasFDerivAt z p0)
  have e1 := (hasFDerivWithinAt_univ.1 (hi 1)).unique
    ((p1.add (((hasDerivAt_twist _).comp_hasFDerivAt z p0).const_mul (k : ℝ))).const_mul (2 * π))
  refine (RoundSphere.preservesAt_planeCoordinate (rescale k z)).comp
    (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (f := rescale k)
      (o := Manifold.Orientation.euclidean 2) (o₂ := Manifold.Orientation.euclidean 2) (x := z)
      rfl rfl mfderiv_eq_fderiv ?_)
    (planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt
      (n := ∞) (by simp))
    (contDiff_rescale.contMDiff.mdifferentiableAt (by simp))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have c0 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) e0
  have c1 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) e1
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul] at c0 c1
  simp [LinearMap.toMatrix_apply, c0, c1]
  have := mul_pos (zero_lt_one.trans_le (one_le_density (z 0))) Real.two_pi_pos
  nlinarith

/-- The coordinate `ℓ t + 2 π i (s + k β t)` on the torus near the class of `z`. -/
def torusChart (k : ℤ) (z : EuclideanSpace ℝ (Fin 2)) : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z ≫ₕ (cylinder k).toOpenPartialHomeomorph

/-- A chart of the torus is defined where the branch of the inverse of the projection is. -/
theorem mem_torusChart_source {z : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2} :
    q ∈ (torusChart k z).source ↔
      q ∈ (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z).source := by
  simp [torusChart]

/-- The chart at `z` takes the image of `z` to the coordinate of `z`. -/
theorem torusChart_proj (z : EuclideanSpace ℝ (Fin 2)) :
    torusChart k z (FlatTorus.proj z) = cylinder k z :=
  congrArg (cylinder k) Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt_apply_self

/-- The image of `z` lies in the chart at `z`. -/
theorem proj_mem_torusChart_source (z : EuclideanSpace ℝ (Fin 2)) :
    FlatTorus.proj z ∈ (torusChart k z).source :=
  mem_torusChart_source.2
    Manifold.FlatTorus.isLocalHomeomorph_proj.apply_self_mem_localInverseAt_source

/-- Two branches of the inverse of the projection differ near a common point by an integral
vector. -/
theorem eventually_localInverseAt_eq {z' v : EuclideanSpace ℝ (Fin 2)}
    (hv : FlatTorus.proj v ∈
      (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z').source) :
    ∃ m n : ℤ, ∀ᶠ u in 𝓝 v,
      Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z' (FlatTorus.proj u) =
        u + !₂[(m : ℝ), (n : ℝ)] := by
  set h := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  set v' := h.localInverseAt z' (FlatTorus.proj v)
  have hp : FlatTorus.proj v' = FlatTorus.proj v := h.apply_localInverseAt_of_mem hv
  obtain ⟨m, hm⟩ := FlatTorus.proj_eq_proj_iff.1 hp.symm 0
  obtain ⟨n, hn⟩ := FlatTorus.proj_eq_proj_iff.1 hp.symm 1
  have hd : v' - v = !₂[(m : ℝ), (n : ℝ)] := by
    ext i
    fin_cases i
    exacts [hm, hn]
  refine ⟨m, n, hd ▸ h.localInverseAt_comp_eventuallyEq (x := v) (y := v')
    (φ := fun u => u + (v' - v)) (continuous_id.add continuous_const).continuousAt (by simp)
    (Filter.Eventually.of_forall (FlatTorus.exists_translation hp.symm))
    ((h.localInverseAt z').map_source hv)⟩

/-- Two coordinates differ near a common point by a constant. -/
theorem eventually_torusChart {z' v : EuclideanSpace ℝ (Fin 2)}
    (hv : FlatTorus.proj v ∈ (torusChart k z').source) :
    ∀ᶠ u in 𝓝 v, torusChart k z' (FlatTorus.proj u) =
      cylinder k u + (torusChart k z' (FlatTorus.proj v) - cylinder k v) := by
  obtain ⟨m, n, h⟩ := eventually_localInverseAt_eq (mem_torusChart_source.1 hv)
  have key : ∀ u : EuclideanSpace ℝ (Fin 2), cylinder k (u + !₂[(m : ℝ), (n : ℝ)]) =
      cylinder k u + ((m * period : ℝ) + ((2 * π * (n + k * m) : ℝ) : ℂ) * Complex.I) := fun u => by
    simp [cylinder_apply, potential_add_intCast, twist_add_intCast]
    ring
  filter_upwards [h] with u hu
  change cylinder k
        (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z' (FlatTorus.proj u)) =
    cylinder k u + (cylinder k (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z'
      (FlatTorus.proj v)) - cylinder k v)
  rw [hu, h.self_of_nhds, key, key, add_sub_cancel_left]

/-- The atlas of these coordinates. -/
@[instance_reducible] def chartedSpace (k : ℤ) : ChartedSpace ℂ (FlatTorus 2) where
  atlas := range (torusChart k)
  chartAt q := torusChart k (FlatTorus.lift q)
  mem_chart_source q := by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (FlatTorus.lift q)
  chart_mem_atlas q := mem_range_self _



/-- The charts differ by translations, so they form a complex atlas. -/
theorem isManifold : letI := chartedSpace k; IsManifold 𝓘(ℂ) ω (FlatTorus 2) := by
  let := chartedSpace k
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
  rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  set v := (cylinder k).symm w
  have hsymm : ∀ u, (torusChart k z).symm u = FlatTorus.proj ((cylinder k).symm u) := fun u =>
    congrFun (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt_symm z) _
  have hv : FlatTorus.proj v ∈ (torusChart k z').source := hsymm w ▸ hw.2
  refine ContDiffAt.congr_of_eventuallyEq
    (contDiffAt_id.add (contDiffAt_const (c := torusChart k z'
        (FlatTorus.proj v) - cylinder k v))) ?_
  filter_upwards [(cylinder k).symm.continuous.continuousAt.eventually (eventually_torusChart hv)]
    with u hu
  change torusChart k z' ((torusChart k z).symm u) = _
  rw [hsymm, hu, (cylinder k).apply_symm_apply]
  rfl

/-- The chart at a point lies in the atlas of the torus. -/
theorem mem_maximalAtlas (z : EuclideanSpace ℝ (Fin 2)) :
    letI := chartedSpace k
    torusChart k z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2) :=
  letI := chartedSpace k
  haveI := isManifold (k := k)
  IsManifold.subset_maximalAtlas ⟨z, rfl⟩

/-- A chart is smooth on the flat torus. -/
theorem contMDiffOn_torusChart (z : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (torusChart k z) (torusChart k z).source :=
  contDiff_cylinder.contMDiff.comp_contMDiffOn
    ((Manifold.FlatTorus.isLocalHomeomorph_proj.contMDiffOn_localInverseAt FlatTorus.proj_lift rfl
      (FlatTorus.exists_deck ∞) z).mono fun _ hq => mem_torusChart_source.1 hq)

/-- A chart preserves the orientation of the flat torus. -/
theorem preservesAt_torusChart (z : EuclideanSpace ℝ (Fin 2)) {q : FlatTorus 2}
    (hq : q ∈ (torusChart k z).source) :
    (FlatTorus.orientation 2).PreservesAt planeOrientation (torusChart k z) q := by
  set h := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hs := mem_torusChart_source.1 hq
  obtain ⟨v, hv, rfl⟩ : ∃ v, v ∈ (h.localInverseAt z).target ∧ FlatTorus.proj v = q :=
    ⟨_, (h.localInverseAt z).map_source hs, h.apply_localInverseAt_of_mem hs⟩
  have key := h.localInverseAt_comp_eventuallyEq (x := v) (y := v) (φ := id) continuousAt_id rfl
    (Filter.Eventually.of_forall fun _ => rfl) hv
  refine Manifold.Orientation.PreservesAt.of_comp_right (FlatTorus.preserves_proj 2 v)
    ((preservesAt_cylinder (k := k) v).congr_of_eventuallyEq ?_)
    (((contMDiffOn_torusChart (k := k) z).contMDiffAt ((torusChart k z).open_source.mem_nhds hq))
      |>.mdifferentiableAt (by simp))
    ((FlatTorus.contMDiff_proj 1 v).mdifferentiableAt one_ne_zero)
  filter_upwards [key] with u hu
  exact congrArg (cylinder k) hu.symm

/-- The complex structure on the torus. -/
def torusStructure (k : ℤ) : ComplexStructure flatTorus where
  chartedSpace := chartedSpace k
  isRiemannSurface := @RiemannSurface.mk _ _ (chartedSpace k) isManifold inferInstance
  contMDiffOn_chart := by
    rintro _ ⟨z, rfl⟩
    exact contMDiffOn_torusChart z
  preservesAt_chart := by
    rintro _ ⟨z, rfl⟩ q hq
    exact preservesAt_torusChart z hq

end FarTopology.PlumbedTorus

end
