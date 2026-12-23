/-
The stretched tori: the period `P` of the torus of the potential replaced by any larger one.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Discs

/-!
# Stretched tori

For `a ≥ 0` the real part `x = ℓ t` of the coordinate of the torus is replaced by `x + a β t`,
with `β` the twist.  This changes nothing where `β` vanishes and makes the period `P + a`.

## Main definitions

* `FarTopology.PlumbedTorus.stretch`: the stretch of the line.
* `FarTopology.PlumbedTorus.stretchedStructure`: the complex structure.
-/

open Set Module BordismB BordismB.SphereTorus FarTopology.ConformalBlocks FarTopology.PoleSphere
open Manifold (FlatTorus)
open scoped Manifold ContDiff Topology NNReal Real

noncomputable section

namespace FarTopology.PlumbedTorus

open RoundSphere (planeCoordinate)

variable (a : ℝ≥0)

/-- The twist, the primitive of a nonnegative bump, is monotone. -/
theorem monotone_twist : Monotone twist :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_twist t).differentiableAt) fun t => by
    rw [(hasDerivAt_twist t).deriv]
    exact div_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) bumpMass_pos.le

/-- The inverse of the potential is monotone. -/
theorem monotone_potentialInverse : Monotone potentialInverse :=
  (strictMono_potential.orderIsoOfSurjective potential surjective_potential).symm.monotone

/-- The stretch of the line, `x + a β t` at `x = ℓ t`, as a function. -/
def stretchFun (x : ℝ) : ℝ :=
  x + a * twist (potentialInverse x)

/-- For `a ≥ 0` the stretch of the line is strictly increasing. -/
theorem strictMono_stretchFun : StrictMono (stretchFun a) := fun _ _ h =>
  add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (monotone_twist (monotone_potentialInverse h.le)) a.coe_nonneg)

/-- The stretch of the line is onto: it is continuous and grows at least as fast as the
identity. -/
theorem surjective_stretchFun : Function.Surjective (stretchFun a) := by
  have hmono : Monotone fun x => stretchFun a x - x := fun x y h => by
    simpa [stretchFun] using mul_le_mul_of_nonneg_left
      (monotone_twist (monotone_potentialInverse h)) a.coe_nonneg
  refine (continuous_id.add (continuous_const.mul
    (contDiff_twist.continuous.comp potentialInverse.continuous))).surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_ (Filter.tendsto_atTop_add_const_right _
      (stretchFun a 0) Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    change x + stretchFun a 0 ≤ stretchFun a x
    linarith [hmono hx]
  · refine Filter.tendsto_atBot_mono' _ ?_ (Filter.tendsto_atBot_add_const_right _
      (stretchFun a 0) Filter.tendsto_id)
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    change stretchFun a x ≤ x + stretchFun a 0
    linarith [hmono hx]

/-- The stretch of the line. -/
def stretch : ℝ ≃o ℝ :=
  (strictMono_stretchFun a).orderIsoOfSurjective _ (surjective_stretchFun a)

/-- The stretch adds `a` times the twist read in the potential. -/
theorem stretch_apply (x : ℝ) : stretch a x = x + a * twist (potentialInverse x) :=
  rfl

/-- The stretch of the potential at `t` is the potential plus `a` times the twist at `t`. -/
theorem stretch_potential (t : ℝ) : stretch a (potential t) = potential t + a * twist t := by
  rw [stretch_apply, potentialInverse_potential]

/-- The stretch carries the period `P` to the period `P + a`. -/
theorem stretch_potential_add_intCast (t : ℝ) (n : ℤ) :
    stretch a (potential (t + n)) = stretch a (potential t) + n * (period + a) := by
  rw [stretch_potential, stretch_potential, potential_add_intCast, twist_add_intCast]
  ring

/-- The stretch intertwines the translation by `P` with the translation by `P + a`. -/
theorem stretch_sub_period (x : ℝ) : stretch a (x - period) = stretch a x - (period + a) := by
  have h := stretch_potential_add_intCast a (potentialInverse x) (-1)
  rw [potential_add_intCast, potential_potentialInverse] at h
  push_cast at h
  rw [show x + -1 * period = x - period by ring] at h
  linarith

/-- Where `3/8 ≤ ρ ≤ 8/3` the logarithm of `ρ` is fixed. -/
theorem stretch_log {ρ : ℝ} (h : 3 / 8 ≤ ρ) (h' : ρ ≤ 8 / 3) :
    stretch a (Real.log ρ) = Real.log ρ := by
  have hρ : 0 < ρ := by linarith
  have hr := radius_level hρ
  conv_lhs => rw [← hr, ← potential_eq_log (level_pos hρ) (level_lt_one ρ) (by rwa [hr])
    (by rwa [hr]), stretch_potential]
  rw [twist_eq_zero (level_pos hρ) (level_lt_one ρ) (by rwa [hr]) (by rwa [hr]), mul_zero,
    add_zero, potential_eq_log (level_pos hρ) (level_lt_one ρ) (by rwa [hr]) (by rwa [hr]), hr]

/-- The stretch of the plane along the real axis. -/
def stretchPlane : ℂ ≃ₜ ℂ :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    ((stretch a).toHomeomorph.prodCongr (Homeomorph.refl ℝ))).trans
      Complex.equivRealProdCLM.symm.toHomeomorph

/-- The stretch of the plane changes the real part alone. -/
theorem stretchPlane_apply (ζ : ℂ) :
    stretchPlane a ζ = (stretch a ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := by
  simp [stretchPlane, Complex.ext_iff]

/-- The stretched coordinate of a point of the cylinder. -/
theorem stretchPlane_cylinder (z : EuclideanSpace ℝ (Fin 2)) :
    stretchPlane a (cylinder 0 z) =
      ((potential (z 0) + a * twist (z 0) : ℝ) : ℂ) + ((2 * π * z 1 : ℝ) : ℂ) * Complex.I := by
  simp [stretchPlane_apply, cylinder_apply, stretch_potential]

/-- The stretched coordinate on the torus near the class of `z`. -/
def stretchedChart (z : EuclideanSpace ℝ (Fin 2)) : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  torusChart 0 z ≫ₕ (stretchPlane a).toOpenPartialHomeomorph

/-- A stretched chart is defined where the chart of the torus is. -/
theorem mem_stretchedChart_source {z : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2} :
    q ∈ (stretchedChart a z).source ↔ q ∈ (torusChart 0 z).source := by
  simp [stretchedChart]

/-- The atlas of the stretched coordinates. -/
@[instance_reducible] def stretchedSpace : ChartedSpace ℂ (FlatTorus 2) where
  atlas := range (stretchedChart a)
  chartAt q := stretchedChart a (FlatTorus.lift q)
  mem_chart_source q := (mem_stretchedChart_source a).2 <| by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (k := 0) (FlatTorus.lift q)
  chart_mem_atlas q := mem_range_self _

/-- The stretched charts differ by translations, so they form a complex atlas. -/
theorem isManifold_stretched :
    letI := stretchedSpace a; IsManifold 𝓘(ℂ) ω (FlatTorus 2) := by
  let := stretchedSpace a
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
  rintro _ _ ⟨z, rfl⟩ ⟨z', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ]
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  set v := (cylinder 0).symm ((stretchPlane a).symm w)
  have hsymm : ∀ u, (stretchedChart a z).symm u =
      FlatTorus.proj ((cylinder 0).symm ((stretchPlane a).symm u)) := fun u =>
    congrFun (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt_symm z) _
  have hv : FlatTorus.proj v ∈ (stretchedChart a z').source := hsymm w ▸ hw.2
  obtain ⟨m, n, h⟩ :=
    eventually_localInverseAt_eq (mem_torusChart_source.1 ((mem_stretchedChart_source a).1 hv))
  refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_id.add (contDiffAt_const
    (c := (((m : ℝ) * (period + a) : ℝ) : ℂ) + ((2 * π * n : ℝ) : ℂ) * Complex.I))) ?_
  filter_upwards [((cylinder 0).symm.continuous.comp (stretchPlane a).symm.continuous
    ).continuousAt.eventually h] with u hu
  change stretchedChart a z' ((stretchedChart a z).symm u) = _
  rw [hsymm]
  change stretchPlane a (cylinder 0 (Manifold.FlatTorus.isLocalHomeomorph_proj.localInverseAt z'
    (FlatTorus.proj (((cylinder 0).symm ∘ (stretchPlane a).symm) u)))) = _
  rw [hu]
  simp only [stretchPlane_cylinder, Function.comp_apply, PiLp.add_apply]
  conv_rhs => rw [id, ← (stretchPlane a).apply_symm_apply u,
    ← (cylinder 0).apply_symm_apply ((stretchPlane a).symm u), stretchPlane_cylinder]
  simp [potential_add_intCast, twist_add_intCast]
  ring

/-- The stretched coordinate of the plane is smooth over the reals. -/
theorem contDiff_stretched : ContDiff ℝ ∞ fun z => stretchPlane a (cylinder 0 z) := by
  simp only [stretchPlane_cylinder]
  have h : ∀ i, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_potential.comp (h 0)).add
    (contDiff_const.mul (contDiff_twist.comp (h 0))))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (h 1))).mul contDiff_const)

/-- The stretched chart at a point lies in the atlas of the stretched torus. -/
theorem mem_maximalAtlas_stretched (z : EuclideanSpace ℝ (Fin 2)) :
    letI := stretchedSpace a
    stretchedChart a z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FlatTorus 2) :=
  letI := stretchedSpace a
  haveI := isManifold_stretched a
  IsManifold.subset_maximalAtlas ⟨z, rfl⟩

/-- The stretched coordinate of the plane preserves the orientation: its determinant is
positive. -/
theorem preservesAt_stretched (z : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt planeOrientation
      (fun v => stretchPlane a (cylinder 0 v)) z := by
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => !₂[potential (v 0) + a * twist (v 0), 2 * π * v 1] with hf
  have he : (fun v => stretchPlane a (cylinder 0 v)) = planeCoordinate ∘ f := funext fun v => by
    simp [hf, stretchPlane_cylinder, planeCoordinate_apply]
  have hfd : ContDiff ℝ ∞ f := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (contDiff_potential.comp (contDiff_euclidean.1 contDiff_id 0)).add
        (contDiff_const.mul (contDiff_twist.comp (contDiff_euclidean.1 contDiff_id 0)))
    · exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)
  rw [he]
  refine (RoundSphere.preservesAt_planeCoordinate (f z)).comp
    (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (f := f)
      (o := Manifold.Orientation.euclidean 2) (o₂ := Manifold.Orientation.euclidean 2) (x := z)
      rfl rfl mfderiv_eq_fderiv ?_)
    (planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiableAt
      (n := ∞) (by simp))
    (hfd.contMDiff.mdifferentiableAt (by simp))
  have hi := hasFDerivWithinAt_euclidean.1
    ((hfd.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt (s := univ))
  have p : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have e0 := (hasFDerivWithinAt_univ.1 (hi 0)).unique
    (((hasDerivAt_potential _).add ((hasDerivAt_twist _).const_mul (a : ℝ))).comp_hasFDerivAt z
      (p 0))
  have e1 := (hasFDerivWithinAt_univ.1 (hi 1)).unique ((p 1).const_mul (2 * π))
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have c0 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) e0
  have c1 := fun v => congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) e1
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul] at c0 c1
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, c0, c1,
    PiLp.single_eq_same, mul_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    PiLp.single_eq_of_ne, mul_zero, sub_zero, gt_iff_lt]
  have := mul_nonneg a.coe_nonneg (div_nonneg (sub_nonneg.2
    (Real.smoothTransition.le_one (5 / 2 * Real.sin (π * z 0) ^ 2))) bumpMass_pos.le)
  rw [← bump] at this
  nlinarith [Real.two_pi_pos, one_le_density (z 0)]

/-- A stretched chart is smooth on the flat torus. -/
theorem contMDiffOn_stretchedChart (z : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (stretchedChart a z) (stretchedChart a z).source :=
  (contDiff_stretched a).contMDiff.comp_contMDiffOn
    ((Manifold.FlatTorus.isLocalHomeomorph_proj.contMDiffOn_localInverseAt FlatTorus.proj_lift rfl
      (FlatTorus.exists_deck ∞) z).mono fun _ hq =>
        mem_torusChart_source.1 ((mem_stretchedChart_source a).1 hq))

/-- A stretched chart preserves the orientation of the flat torus. -/
theorem preservesAt_stretchedChart (z : EuclideanSpace ℝ (Fin 2)) {q : FlatTorus 2}
    (hq : q ∈ (stretchedChart a z).source) :
    (FlatTorus.orientation 2).PreservesAt planeOrientation (stretchedChart a z) q := by
  set h := Manifold.FlatTorus.isLocalHomeomorph_proj (d := 2)
  have hs := mem_torusChart_source.1 ((mem_stretchedChart_source a).1 hq)
  obtain ⟨v, hv, rfl⟩ : ∃ v, v ∈ (h.localInverseAt z).target ∧ FlatTorus.proj v = q :=
    ⟨_, (h.localInverseAt z).map_source hs, h.apply_localInverseAt_of_mem hs⟩
  have key := h.localInverseAt_comp_eventuallyEq (x := v) (y := v) (φ := id) continuousAt_id rfl
    (Filter.Eventually.of_forall fun _ => rfl) hv
  refine Manifold.Orientation.PreservesAt.of_comp_right (FlatTorus.preserves_proj 2 v)
    ((preservesAt_stretched a v).congr_of_eventuallyEq ?_)
    (((contMDiffOn_stretchedChart a z).contMDiffAt ((stretchedChart a z).open_source.mem_nhds hq))
      |>.mdifferentiableAt (by simp))
    ((FlatTorus.contMDiff_proj 1 v).mdifferentiableAt one_ne_zero)
  filter_upwards [key] with u hu
  exact congrArg (fun v => stretchPlane a (cylinder 0 v)) hu.symm

/-- The stretched complex structure on the torus. -/
def stretchedStructure : ComplexStructure flatTorus where
  chartedSpace := stretchedSpace a
  isRiemannSurface := @RiemannSurface.mk _ _ (stretchedSpace a) (isManifold_stretched a)
    inferInstance
  contMDiffOn_chart := by
    rintro _ ⟨z, rfl⟩
    exact contMDiffOn_stretchedChart a z
  preservesAt_chart := by
    rintro _ ⟨z, rfl⟩ q hq
    exact preservesAt_stretchedChart a z hq

end FarTopology.PlumbedTorus

end
