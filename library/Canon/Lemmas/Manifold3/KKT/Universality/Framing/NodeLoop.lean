/-
The loop of a framing along the component of a slot of a node.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.SpineSqueeze
import Canon.Lemmas.Clasper.TreeWinding
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.FrameCoefficient
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.PositiveEndoLoop

/-!
# The loop along the component of a slot

In the chart of a node a framing is homotopic to a constant, the chart domain being star-shaped,
and the standard solid torus turns once about the axis of the chart.  So along the component of a
slot the loop of a framing in the coordinates of the solid torus is not null-homotopic.

## Main results

* `Manifold3.KKT.not_nullhomotopic_nodeLoop`.
-/

open Set Module Function Filter Clasper
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Manifold3.KKT

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

/-- The differential of the standard solid torus, without its turn, on the meridian radius `r`;
`s` scales the oscillation of the height. -/
def tubeShear (r s θ : ℝ) : V₃ →L[ℝ] V₃ :=
  ((-(s * (3 * Real.cos (3 * θ) / 4))) • ContinuousLinearMap.fst ℝ ℝ ℂ -
      (20⁻¹ : ℝ) • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    (Complex.ofRealCLM.comp ((20⁻¹ : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      ((2 + r / 20 : ℝ) : ℂ) •
        Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))

/-- The shear has the determinant of the standard solid torus. -/
theorem det_tubeShear (r s θ : ℝ) : (tubeShear r s θ).det = (2 + r / 20) / 400 := by
  show LinearMap.det (tubeShear r s θ : V₃ →ₗ[ℝ] V₃) = _
  rw [det_eq_det_matrix, Matrix.det_fin_three]
  simp [tubeShear, realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
    realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two]
  ring

/-- The differential of the standard solid torus on the meridian radius `r`. -/
theorem fderiv_stdTube_ofReal (θ r : ℝ) :
    fderiv ℝ stdTube (θ, (r : ℂ)) =
      (axisTurn (Complex.exp (θ * Complex.I))).comp (tubeShear r 1 θ) := by
  have h1 : HasFDerivAt (fun y : V₃ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) (θ, (r : ℂ)) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : V₃ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) (θ, (r : ℂ)) :=
    hasFDerivAt_snd
  have hsin := ((h1.const_mul 3).sin.mul_const (4⁻¹ : ℝ)).neg
  have him := (Complex.imCLM.hasFDerivAt.comp ((θ, (r : ℂ)) : V₃) h2).mul_const (20⁻¹ : ℝ)
  have hre := ((Complex.reCLM.hasFDerivAt.comp ((θ, (r : ℂ)) : V₃) h2).mul_const
    (20⁻¹ : ℝ)).const_add 2
  have hρ := Complex.ofRealCLM.hasFDerivAt.comp ((θ, (r : ℂ)) : V₃) hre
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp ((θ, (r : ℂ)) : V₃) h1).mul_const
    Complex.I).cexp
  have hst : HasFDerivAt stdTube _ ((θ, (r : ℂ)) : V₃) :=
    (hsin.sub him).prodMk ((hρ.mul hexp).const_add 1)
  rw [hst.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [tubeShear, axisTurn_apply]
  refine ⟨by ring, ?_⟩
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficients of a framing in a chart and in a solid torus read in it. -/
theorem frameCoefficient_comp {κ f : V₃ → M} {φ : V₃ → V₃} {D : V₃ →L[ℝ] V₃} {x : V₃}
    (hev : κ =ᶠ[𝓝 x] f ∘ φ) (hf : MDifferentiableAt 𝓘(ℝ, V₃) (𝓡 3) f (φ x))
    (hfb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) f (φ x))) (hφ : HasFDerivAt φ D x)
    (hD : Bijective D) :
    frameCoefficient f τ (φ x) = D.comp (frameCoefficient κ τ x) := by
  have hκd : mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x =
      (mfderiv 𝓘(ℝ, V₃) (𝓡 3) f (φ x)).comp (mfderiv 𝓘(ℝ, V₃) 𝓘(ℝ, V₃) φ x) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp x hf hφ.differentiableAt.mdifferentiableAt
  have hκb : Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) κ x) := by
    rw [hκd, mfderiv_eq_fderiv, hφ.fderiv]
    exact hfb.comp hD
  refine frameCoefficient_eq_of_mfderiv hfb _ fun w => ?_
  have := mfderiv_frameCoefficient (σ := τ) hκb w
  rw [hκd, mfderiv_eq_fderiv, hφ.fderiv, hev.self_of_nhds] at this
  exact this

/-- In a star-shaped chart the loop of a framing along a loop is null-homotopic. -/
theorem exists_chartLoop {f : V₃ → M} {D : Set V₃} (hD : IsOpen D)
    (hstar : StarConvex ℝ (0 : V₃) D) (hf : ContMDiffOn 𝓘(ℝ, V₃) (𝓡 3) ∞ f D)
    (hfp : ∀ q ∈ D,
      (Manifold.Orientation.ofModel 𝓘(ℝ, V₃) stdOrientationRealComplex).PreservesAt o f q)
    {U : Set M} (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (hpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun x)
    (hfU : ∀ q ∈ D, f q ∈ U) {p : Circle → V₃} (hp : Continuous p) (hpD : ∀ z, p z ∈ D) :
    ∃ B : C(Circle, posEndo), (∀ z, (B z : V₃ →L[ℝ] V₃) = frameCoefficient f τ (p z)) ∧
      B.Nullhomotopic := by
  have hb : ∀ q ∈ D, Bijective (mfderiv 𝓘(ℝ, V₃) (𝓡 3) f q) := fun q hq =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hfp q hq)
  have hdet : ∀ q ∈ D, frameCoefficient f τ q ∈ posEndo := fun q hq =>
    mem_posEndo.2 (det_frameCoefficient_pos (hfp q hq) (hpos _ (hfU q hq)))
  have hsp : ∀ (s : unitInterval) z, (unitInterval.symm s : ℝ) • p z ∈ D := fun s z =>
    (starConvex_zero_iff.1 hstar) (hpD z) (unitInterval.symm s).2.1 (unitInterval.symm s).2.2
  have h0 : (0 : V₃) ∈ D := by
    simpa using (starConvex_zero_iff.1 hstar) (hpD 1) le_rfl zero_le_one
  have hc : ∀ {X : Type} [TopologicalSpace X] {g : X → V₃}, Continuous g → (∀ x, g x ∈ D) →
      Continuous fun x => frameCoefficient f τ (g x) := fun hg hgD =>
    continuous_iff_continuousAt.2 fun x => (contDiffAt_frameCoefficient hU hτ (hfU _ (hgD x))
      (hf.contMDiffAt (hD.mem_nhds (hgD x))) (hb _ (hgD x))).continuousAt.comp hg.continuousAt
  refine ⟨⟨fun z => ⟨_, hdet _ (hpD z)⟩, (hc hp hpD).subtype_mk _⟩, fun z => rfl,
    ⟨⟨frameCoefficient f τ 0, hdet 0 h0⟩, ⟨{
      toFun := fun x => ⟨_, hdet _ (hsp x.1 x.2)⟩
      continuous_toFun := (hc (((continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst))).smul (hp.comp continuous_snd))
          fun x => hsp x.1 x.2).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp)
      map_one_left := fun z => Subtype.ext (by simp) }⟩⟩⟩

/-- The loop of shears, which is null-homotopic. -/
theorem exists_shearLoop {r : ℝ} (hr : 0 < r) :
    ∃ C : C(Circle, posEndo), (∀ z : Circle, (C z : V₃ →L[ℝ] V₃) = tubeShear r 1 (z : ℂ).arg) ∧
      C.Nullhomotopic := by
  have hmem : ∀ s θ : ℝ, tubeShear r s θ ∈ posEndo := fun s θ => by
    rw [mem_posEndo, det_tubeShear]
    positivity
  have hcos : Continuous fun z : Circle => Real.cos (3 * (z : ℂ).arg) := by
    refine (Complex.continuous_re.comp ((continuous_subtype_val).pow 3)).congr fun z => ?_
    show ((z : ℂ) ^ 3).re = _
    conv_lhs => rw [← Circle.exp_arg z, Circle.coe_exp, ← Complex.exp_nat_mul]
    rw [show ((3 : ℕ) : ℂ) * (((z : ℂ).arg : ℝ) * Complex.I) =
      ((3 * (z : ℂ).arg : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hc : ∀ {X : Type} [TopologicalSpace X] {s : X → ℝ} {g : X → Circle}, Continuous s →
      Continuous g → Continuous fun x => tubeShear r (s x) (g x : ℂ).arg := fun hs hg => by
    unfold tubeShear
    refine continuous_clm_apply.2 fun u => ?_
    have := hcos.comp hg
    simp
    refine ⟨?_, continuous_const⟩
    fun_prop
  exact ⟨⟨fun z => ⟨_, hmem 1 (z : ℂ).arg⟩, (hc continuous_const continuous_id).subtype_mk _⟩,
    fun z => rfl, ⟨tubeShear r 0 0, hmem 0 0⟩, ⟨{
      toFun := fun x => ⟨_, hmem (unitInterval.symm x.1 : unitInterval) (x.2 : ℂ).arg⟩
      continuous_toFun := (hc (continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst)) continuous_snd).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp)
      map_one_left := fun z => Subtype.ext (by simp [tubeShear]) }⟩⟩

/-- **Along the component of a slot the loop of a framing is not null-homotopic.** -/
theorem not_nullhomotopic_nodeLoop (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (k : Fin 3) {U : Set M} (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (hpos : ∀ x ∈ U, _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ x)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun x)
    (hχU : ∀ p ∈ nodeDomain, χ (Sum.inr (Sum.inr v)) p ∈ U)
    {κ : V₃ → M}
    (hκ : ∀ t : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 →
      κ (t, w) = χ (Sum.inr (Sum.inr v)) (slotRot k (stdTube (t, w))))
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (A : C(Circle, posEndo))
    (hA : ∀ z : Circle, (A z : V₃ →L[ℝ] V₃) = frameCoefficient κ τ ((z : ℂ).arg, (r : ℂ))) :
    ¬ A.Nullhomotopic := by
  set f := χ (Sum.inr (Sum.inr v))
  have hrn : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hpD : ∀ z : Circle, slotRot k (stdTube ((z : ℂ).arg, (r : ℂ))) ∈ nodeDomain := fun z =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
      (Sum.inr (Sum.inr (v, k))) _ (hrn.le.trans one_le_two)
  have hD := isOpen_chartDomain (nl := nl) (nd := nd) (Sum.inr (Sum.inr v))
  obtain ⟨B, hBz, hB⟩ := exists_chartLoop hD starConvex_nodeDomain
    (h.1 (Sum.inr (Sum.inr v))) (fun q hq => (h.2.1 (Sum.inr (Sum.inr v)) q hq).2) hU hτ hpos hχU
    ((contDiff_slotRot k).continuous.comp (continuous_stdTube_arg continuous_id continuous_const))
    hpD
  obtain ⟨C, hCz, hC⟩ := exists_shearLoop hr
  have hCA : (C * A).Homotopic A := by
    have := homotopic_mul (homotopic_one_of_nullhomotopic hC) (ContinuousMap.Homotopic.refl A)
    rwa [loop_one_mul] at this
  have hs : ‖slotDir k‖ = 1 := by simp [slotDir, Complex.norm_exp]
  let u : C(Circle, Circle) :=
    (ContinuousMap.const Circle (Circle.exp (slotDir k).arg) :
      C(Circle, Circle)) *
      ContinuousMap.id Circle
  have hu : Circle.degree u = 1 := by
    simp only [u]
    rw [degree_mul_eq, Circle.degree_const, Circle.degree_id, zero_add]
  have hBeq : B = turnMap u * (C * A) * turnMap 1 := by
    rw [turnMap_one, loop_mul_one]
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    set x : V₃ := ((z : ℂ).arg, (r : ℂ))
    have hd : HasFDerivAt (fun y => slotRot k (stdTube y))
        ((axisTurn (slotDir k)).comp (fderiv ℝ stdTube x)) x :=
      (axisTurn (slotDir k)).hasFDerivAt.comp x
        (contDiff_stdTube.differentiable (by simp) x).hasFDerivAt
    have hDb : Bijective ((axisTurn (slotDir k)).comp (fderiv ℝ stdTube x)) := by
      refine (LinearMap.equivOfDetNeZero
        ((axisTurn (slotDir k)).comp (fderiv ℝ stdTube x)).toLinearMap ?_).bijective
      show LinearMap.det
        ((axisTurn (slotDir k)).toLinearMap ∘ₗ (fderiv ℝ stdTube x).toLinearMap) ≠ 0
      rw [LinearMap.det_comp]
      show (axisTurn (slotDir k)).det * (fderiv ℝ stdTube x).det ≠ 0
      rw [det_axisTurn, det_fderiv_stdTube, hs]
      have : (0 : ℝ) < (2 + r / 20) / 400 := by positivity
      simpa [x] using this.ne'
    have hev : κ =ᶠ[𝓝 x] f ∘ fun y => slotRot k (stdTube y) := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hrn] with y hy
      exact hκ y.1 y.2 (le_of_lt hy)
    have e := frameCoefficient_comp (τ := τ) hev
      (((h.1 (Sum.inr (Sum.inr v))).contMDiffAt (hD.mem_nhds (hpD z))).mdifferentiableAt
        (by simp)) (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
          (h.2.1 (Sum.inr (Sum.inr v)) _ (hpD z)).2) hd hDb
    have hk : (Circle.exp (slotDir k).arg : ℂ) = slotDir k := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (slotDir k)
      rw [hs, Complex.ofReal_one, one_mul] at h1
      rw [Circle.coe_exp, h1]
    show (B z : V₃ →L[ℝ] V₃) =
      axisTurn ((Circle.exp (slotDir k).arg : ℂ) * (z : ℂ)) * ((C z : V₃ →L[ℝ] V₃) * (A z : V₃ →L[ℝ] V₃))
    rw [hBz z, hA z, hCz z, hk, axisTurn_mul]
    refine e.trans ?_
    rw [fderiv_stdTube_ofReal,
      show Complex.exp ((((z : ℂ).arg : ℝ) : ℂ) * Complex.I) = (z : ℂ) by
        rw [← Circle.coe_exp, Circle.exp_arg]]
    rfl
  intro hAn
  rw [hBeq, nullhomotopic_turn_mul_turn_iff, nullhomotopic_congr hCA, hu,
    show (1 : C(Circle, Circle)) = ContinuousMap.const Circle 1 from rfl, Circle.degree_const] at hB
  simp [hAn] at hB

end Manifold3.KKT

end
