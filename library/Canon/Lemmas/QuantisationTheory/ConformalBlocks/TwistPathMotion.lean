/-
The zero field does not move the sphere along a path of twisted complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Speed
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereTwistPath
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A motion must see the change of the complex structure

Along the images of a curve of the round sphere under the twists about the polar axis the
points and coordinates may stay fixed while the complex structure changes.  The zero field is then
no motion: the derivative in time of the twisted stereographic coordinate at the point of
coordinate `u` is `-i θ u`, with `θ` the angle at the height of the point, and this is not
holomorphic, as `θ` is real and not constant.

## Main results

* `QuantisationTheory.ConformalBlocks.not_isMotion_zero_twistPath`.
-/

open BordismB BordismB.MarkedSurface FarTopology FarTopology.ConformalBlocks
  FarTopology.ConformalBlocks.PointedCurve FarTopology.ConformalBlocks.SphereTwistPath
  FarTopology.RoundSphere Filter Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantisationTheory.ConformalBlocks

attribute [local instance] RoundSphere.fact_finrank

/-- The height of the point of stereographic coordinate `u`. -/
theorem polePoint_pos_zero (u : ℂ) :
    polePoint pos u 0 = (1 - Complex.normSq u) / (1 + Complex.normSq u) := by
  simp [polePoint, pos, div_eq_inv_mul]

/-- A twist about the axis rotates the stereographic coordinate. -/
theorem poleCoordinate_axisTwist (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    poleCoordinate pos (Surface.axisTwist θ p) =
      Complex.exp (θ (p 0) * Complex.I) * poleCoordinate pos p := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [poleCoordinate, pos, Surface.axisTwist_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one, one_mul]
  rw [← mul_div_assoc]
  congr 1
  linear_combination (-(Real.sin (θ (p 0)) : ℂ) * (p 2 : ℂ)) * Complex.I_mul_I

/-- The angle of the full twist at the height of a point is not constant off any finite set. -/
theorem not_const_twistAngle {F : Set ℂ} (hF : F.Finite) (a : ℝ) :
    ¬ ∀ u ∉ F, Surface.twistAngle (1 / 2) (polePoint pos u 0) = a := by
  intro h
  have hc : Continuous fun u : ℂ => Surface.twistAngle (1 / 2) (polePoint pos u 0) := by
    simp only [polePoint_pos_zero]
    exact (Surface.contDiff_twistAngle _).continuous.comp
      ((continuous_const.sub Complex.continuous_normSq).div
        (continuous_const.add Complex.continuous_normSq) fun u => (one_add_normSq_pos u).ne')
  have hd : Dense Fᶜ := hF.countable.dense_compl ℝ
  have heq := Continuous.ext_on hd hc continuous_const fun u hu => h u hu
  have h0 := congrFun heq 0
  have h2 := congrFun heq 2
  rw [polePoint_pos_zero, Surface.twistAngle_of_ge (by norm_num) (by norm_num)] at h0
  rw [polePoint_pos_zero, Surface.twistAngle_of_le (by norm_num) (by norm_num)] at h2
  linarith [Real.pi_pos]

/-- Off a finite set no nonconstant real function of the height is holomorphic. -/
theorem not_differentiableAt_twistAngle {F : Set ℂ} (hF : F.Finite) :
    ¬ ∀ u ∉ F, DifferentiableAt ℂ
      (fun v => (Surface.twistAngle (1 / 2) (polePoint pos v 0) : ℂ)) u := by
  intro h
  set g : ℂ → ℂ := fun v => (Surface.twistAngle (1 / 2) (polePoint pos v 0) : ℂ)
  have hderiv : ∀ u ∉ F, deriv g u = 0 := fun u hu => by
    have hg := (h u hu).hasDerivAt.complexToReal_fderiv
    have him : HasFDerivAt (fun v => (g v).im) (Complex.imCLM.comp (deriv g u • (1 : ℂ →L[ℝ] ℂ))) u :=
      Complex.imCLM.hasFDerivAt.comp u hg
    have h0 : HasFDerivAt (fun v => (g v).im) (0 : ℂ →L[ℝ] ℝ) u := by
      simpa only [g, Complex.ofReal_im] using hasFDerivAt_const (0 : ℝ) u
    have h1 := DFunLike.congr_fun (him.unique h0) 1
    have hI := DFunLike.congr_fun (him.unique h0) Complex.I
    simp [smul_eq_mul] at h1 hI
    exact Complex.ext hI h1
  have hconn : IsPreconnected Fᶜ :=
    (hF.countable.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected.isPreconnected
  obtain ⟨a, ha⟩ := IsOpen.exists_is_const_of_deriv_eq_zero hF.isClosed.isOpen_compl hconn
    (fun u hu => (h u hu).differentiableWithinAt) (fun u hu => hderiv u hu)
  refine not_const_twistAngle hF a.re fun u hu => ?_
  have := congrArg Complex.re (ha u hu)
  simpa [g] using this

variable {r : ∀ p : (∅ : Finset (ClosedOrientedManifold.sphere 2).carrier),
  Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))}

/-- The inverse twist turns the stereographic coordinate by the opposite angle. -/
theorem poleCoordinate_twist_symm (τ : ℝ) (u : ℂ) :
    poleCoordinate pos ((twist r τ).1.symm (poleInverse pos u)).1 =
      Complex.exp (-(τ * Surface.twistAngle (1 / 2) (polePoint pos u 0) : ℝ) * Complex.I) * u := by
  refine (poleCoordinate_axisTwist (fun t => -(τ * Surface.twistAngle (1 / 2) t)) _).trans ?_
  rw [poleCoordinate_poleInverse]
  push_cast
  rfl

/-- **The zero field is no motion where the complex structure moves**: for a curve of the round
sphere, at time zero along its images under the twists, whatever the expansions. -/
theorem not_isMotion_zero_twistPath {m : ℕ} (c : PointedCurve (markedSphere ∅ r) m)
    (hc : poleChart pos ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω c.complexStructure.Curve)
    (ℓ : PointIndex (markedSphere ∅ r) m → LaurentSeries ℂ) :
    ¬ IsMotion (fun τ => c.image (twist r τ)) 0 (fun _ => 0) ℓ := by
  intro hV
  set d : ℝ → PointedCurve (markedSphere ∅ r) m := fun τ => c.image (twist r τ)
  set F : Set ℂ := {u | (poleInverse pos u : (markedSphere ∅ r).surface.carrier) ∈
    range (d 0).point} ∪ {0}
  have hinj : Function.Injective (poleInverse pos) := fun u v h => by
    simpa only [poleCoordinate_poleInverse] using
      congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => poleCoordinate pos p) h
  refine not_differentiableAt_twistAngle (F := F)
    (((finite_range (d 0).point).preimage hinj.injOn).union (finite_singleton 0)) fun u hu => ?_
  obtain ⟨hu, hu0⟩ : poleInverse pos u ∉ range (d 0).point ∧ u ≠ 0 := not_or.1 hu
  obtain ⟨z, hz, W, hW, hhol⟩ := hV.1 _ hu
  set U : Set (ℝ × (markedSphere ∅ r).surface.carrier) :=
    (fun q => (twist r q.1).1.symm q.2) ⁻¹' (poleChart pos).source
  have hG := FarTopology.ConformalBlocks.contMDiff_symm_isotopy (F := twist r) contMDiff_twist
  have hy0 : (twist r 0).1.symm (poleInverse pos u) = poleInverse pos u :=
    (congrArg (twist r 0).1.symm (twist_zero_apply _).symm).trans
      ((twist r 0).1.symm_apply_apply _)
  have hU : U ∈ 𝓝 ((0 : ℝ), (poleInverse pos u : (markedSphere ∅ r).surface.carrier)) := by
    refine hG.continuous.continuousAt.preimage_mem_nhds ((poleChart pos).open_source.mem_nhds ?_)
    show (twist r 0).1.symm (poleInverse pos u) ∈ (poleChart pos).source
    rw [hy0]
    exact (poleChart pos).map_target (mem_univ u)
  have hwh : ∀ τ, (d τ).complexStructure.IsHolomorphicOn
      (fun y => poleChart pos ((twist r τ).1.symm y)) {y | (τ, y) ∈ U} := fun τ y hy => by
    refine MDifferentiableAt.comp
      (M := (c.complexStructure.image (twist r τ).1 (twist r τ).2.1).Curve)
      (M' := c.complexStructure.Curve) (f := (twist r τ).1.symm) y ?_
      ((c.complexStructure.imageEquiv (twist r τ).1 (twist r τ).2.1).symm.mdifferentiable
        (by simp) y)
    let := c.complexStructure.chartedSpace
    exact ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
      ((poleChart pos).open_source.mem_nhds
        (show ((twist r τ).1.symm y : c.complexStructure.Curve) ∈ (poleChart pos).source
          from hy))).mdifferentiableAt (by simp)
  have hev := eventually_mdifferentiableAt_flowSpeed hz hW hhol hU
    ((contMDiffOn_poleChart pos).comp hG.contMDiffOn subset_rfl) hwh
  have hback : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := (d 0).complexStructure.Curve)
      (fun v => (twist r 0).1 (poleInverse pos v)) u :=
    MDifferentiableAt.comp (M' := c.complexStructure.Curve) u
      ((c.complexStructure.imageEquiv (twist r 0).1 (twist r 0).2.1).mdifferentiable (by simp) _)
      (((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt
        ((poleChart pos).open_target.mem_nhds (mem_univ u))).mdifferentiableAt (by simp))
  have hsp := MDifferentiableAt.comp u (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (M := (d 0).complexStructure.Curve)
      (flowSpeed (fun τ y => poleChart pos ((twist r τ).1.symm y)) 0 fun _ => 0)
      ((twist r 0).1 (poleInverse pos u)) from (twist_zero_apply _).symm ▸ hev.self_of_nhds) hback
  have hval : ∀ v : ℂ, flowSpeed (fun τ y => poleChart pos ((twist r τ).1.symm y)) 0
      (fun _ => 0) ((twist r 0).1 (poleInverse pos v)) =
      (Surface.twistAngle (1 / 2) (polePoint pos v 0) : ℂ) * (-Complex.I * v) := fun v => by
    rw [show (twist r 0).1 (poleInverse pos v) = poleInverse pos v from twist_zero_apply _]
    set a := Surface.twistAngle (1 / 2) (polePoint pos v 0)
    have hlin : HasDerivAt (fun τ : ℝ => -((τ * a : ℝ) : ℂ) * Complex.I) (-(a : ℂ) * Complex.I) 0 :=
      by simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const a).ofReal_comp).neg.mul_const Complex.I)
    have h := (hlin.cexp.mul_const v)
    have h0 : ∀ (f : (markedSphere ∅ r).surface.carrier → ℂ) (y), (show ℂ from
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f y 0) = 0 := fun f y => map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f y)
    refine (congrArg (fun w : ℂ => deriv _ (0 : ℝ) + w) (h0 _ _)).trans ((add_zero _).trans ?_)
    rw [show (fun τ => poleChart pos ((twist r τ).1.symm (poleInverse pos v))) =
      fun τ => Complex.exp (-((τ * a : ℝ) : ℂ) * Complex.I) * v from
        funext fun τ => poleCoordinate_twist_symm τ v, h.deriv]
    simp
    ring
  have hd := mdifferentiableAt_iff_differentiableAt.1
    (hsp.congr_of_eventuallyEq (.of_forall fun v => (hval v).symm))
  refine (hd.div (differentiableAt_id.const_mul (-Complex.I))
    (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hu0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
  simp only [id_eq, Pi.div_apply]
  rw [mul_div_cancel_right₀ _ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hv)]

end QuantisationTheory.ConformalBlocks

end
