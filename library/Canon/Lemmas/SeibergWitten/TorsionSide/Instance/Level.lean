/-
The energy of the monopoles of a datum against their degree.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Level
import Canon.Lemmas.SeibergWitten.Cylinder.EndLevel.Energy
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The energy of a monopole of a datum is bounded by its degree

The form of the real class of a datum is closed and on the ends it is the direction of the
field, so the level of a field against it is `4 π` times the pairing of the class with the
degrees.  On the ends the constant real spinor of the reference solves the Dirac equation only
with zero gauge field, so there the perturbation is the strength times the direction.  With ends
all fields have one perturbation, and the energy of a monopole is bounded by an affine function of
that pairing.

## Main results

* `SeibergWitten.Cylinder.IsTurningRegion.gauge_eq_zero_of_dirac`: the gauge field of a constant
  real spinor.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.integral_areaComponent_mul_classForm`: the level.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.energy_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

namespace Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- On a turning region a constant real spinor solves the Dirac equation only with zero gauge
field. -/
theorem IsTurningRegion.gauge_eq_zero_of_dirac (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hx : x ∈ U) {c : ℝ} (hc : c ≠ 0) {a : Fin 3 → ℝ}
    (h : dirac he u x a (c : ℍ[ℝ]) 0 = 0) : a = 0 := by
  have h0 : ∀ i, spinorDeriv he u x 0 (c : ℍ[ℝ]) 0 i = 0 := fun i => by
    have hb := hU.baseConnection_eq hdir (hU.dot_frameDeriv_direction hdir hn hx) hx i
    rw [spinorDeriv_eq_covariantJet]
    simp [covariantJet, hU.spinCoeff_eq hx i, hb, Quaternion.coe_mul_eq_smul,
      Quaternion.mul_coe_eq_smul, smul_smul, mul_comm]
    module
  rw [dirac_eq_add, spinorSMul_I] at h
  have hN : imQ (direction he u x) ≠ 0 := fun hz => by
    have h1 := hn x
    rw [show direction he u x 0 = 0 from congrArg QuaternionAlgebra.imI hz,
      show direction he u x 1 = 0 from congrArg QuaternionAlgebra.imJ hz,
      show direction he u x 2 = 0 from congrArg QuaternionAlgebra.imK hz] at h1
    norm_num at h1
  have ha : imQ a = 0 := by
    have hd0 : dirac he u x 0 (c : ℍ[ℝ]) 0 = 0 := by simp [dirac, h0, clifford]
    simp only [hd0, zero_add, smul_eq_zero, neg_eq_zero, mul_eq_zero, clifford, hN, or_false,
      one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
    exact h.resolve_right fun hz =>
      hc (Quaternion.coe_injective (hz.trans Quaternion.coe_zero.symm))
  ext i
  fin_cases i
  exacts [congrArg QuaternionAlgebra.imI ha, congrArg QuaternionAlgebra.imJ ha,
    congrArg QuaternionAlgebra.imK ha]

/-- **The perturbation of a constant solution.**  Where a smooth solution has the constant
spinor `2 √r` on a turning region, its gauge field vanishes and the perturbation is `r` times the
direction. -/
theorem IsTurningRegion.eq_mul_direction_of_constant [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {R : M → ℍ[ℝ] × (Fin 3 → ℝ)} {r : ℝ}
    (hr : 0 < r) (hR : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ R)
    (hR1 : ∀ x ∈ U, (R x).1 = ((2 * Real.sqrt r : ℝ) : ℍ[ℝ]))
    (heq : ∀ x ∈ U, seibergWittenAt he u η x (R x, fun i => frameDeriv e i R x) = 0)
    {x : M} (hx : x ∈ U) :
    (R x).2 = 0 ∧ ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k := by
  have hR0 : ∀ y ∈ U, (R y).2 = 0 ∧ ∀ i, (frameDeriv e i R y).1 = 0 := fun y hy => by
    have hd : ∀ i, (frameDeriv e i R y).1 = 0 := fun i => by
      refine (frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (hR.mdifferentiableAt (by simp))).symm.trans ?_
      unfold frameDeriv
      rw [(show (fun z => (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) (R z)) =ᶠ[𝓝 y]
          fun _ => ((2 * Real.sqrt r : ℝ) : ℍ[ℝ]) from
        eventually_of_mem (hU.isOpen.mem_nhds hy) hR1).mfderiv_eq, mfderiv_const]
      rfl
    refine ⟨hU.gauge_eq_zero_of_dirac hdir hn hy (c := 2 * Real.sqrt r)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 hr).ne') ?_, hd⟩
    have h := congrArg Prod.fst (heq y hy)
    simp only [seibergWittenAt, Prod.fst_zero, hR1 y hy, hd] at h
    exact h
  refine ⟨(hR0 x hx).1, fun k => ?_⟩
  have hda : ∀ i, (frameDeriv e i R x).2 = 0 := fun i => by
    refine (frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hR.mdifferentiableAt (by simp))).symm.trans ?_
    unfold frameDeriv
    rw [(show (fun z => (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) (R z)) =ᶠ[𝓝 x]
        fun _ => (0 : Fin 3 → ℝ) from
      eventually_of_mem (hU.isOpen.mem_nhds hx) fun z hz => (hR0 z hz).1).mfderiv_eq, mfderiv_const]
    rfl
  have h := congrFun (congrArg Prod.snd (heq x hx)) k
  have harea := hU.areaComponent_direction_eq_zero hdir (k + 1) (k + 2) hx
  simp only [areaComponent] at harea
  simp only [seibergWittenAt, Prod.snd_zero, Pi.zero_apply, im_quadratic_eq_cliffordCLM,
    curvature, hda, (hR0 x hx).1, hR1 x hx, harea, mul_zero, Finset.sum_const_zero,
    cliffordCLM_apply, Quaternion.coe_mul_eq_smul, Quaternion.inner_def, sub_self] at h
  have hs := Real.mul_self_sqrt hr.le
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h ⊢ <;>
    linear_combination (-1 : ℝ) * h + direction he u x _ * hs

end Cylinder

namespace TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- The components of the closed form of the real class. -/
def classForm (x : P.carrier) (k : Fin 3) : ℝ :=
  ∑ j, d.periods j * angularForm (𝓡 3) (d.circleMap j) x (fun _ => d.frame k x)

theorem contMDiff_classForm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d.classForm :=
  contMDiff_pi_space.2 fun k => contMDiff_finsetSum fun j _ =>
    contMDiff_const.mul (contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) k)

/-- It is closed. -/
theorem frameCurl_classForm (k : Fin 3) (x : P.carrier) :
    frameCurl d.isFrame (fun i y => d.classForm y i) k x = 0 :=
  frameCurl_sum_angularForm d.isFrame d.contMDiff_circleMap
    (fun j => (d.isWindingHom_circleMap j).2.1) d.periods k x

/-- On the ends it is the direction of the field. -/
theorem classForm_eq_direction {x : P.carrier} (hx : 0 < d.exhaustion x) :
    d.classForm x = direction d.isFrame d.endField x :=
  funext (d.angularForm_eq x hx)

/-- **The level** of a field is `4 π` times the pairing of the class with its degrees. -/
theorem integral_areaComponent_mul_classForm {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) :
    ∫ x, ∑ k : Fin 3, areaComponent d.frame (direction d.isFrame u) (k + 1) (k + 2) x *
      d.classForm x k ∂frameVolume d.frame =
        4 * Real.pi * ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u := by
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  have hK' := hK.union (d.isCompact_le 0)
  have h2 : ∀ x ∉ K ∪ {x | d.exhaustion x ≤ 0}, direction d.isFrame u x 2 = 0 := fun x hx => by
    simp only [mem_union, not_or, mem_ofPred_eq, not_le] at hx
    rw [hKu x hx.1, d.direction_two x hx.2]
  exact integral_areaComponent_mul_sum_angularForm P.orientation d.isFrame d.orientation_eq
    d.contMDiff_circleMap d.periods hu.contMDiff hu.ne_zero hK' h2

/-- **The energy of a monopole of the datum** of a piece with ends is at most `8 π r` times the
pairing of the class with the degrees of its field, up to a constant in bounds of the datum on its
compact part, which is independent of the field. -/
theorem energy_le (hE : P.numEnds ≠ 0) {K T : ℝ} (hK : 0 ≤ K)
    (hrem : ∀ x, d.exhaustion x ≤ 0 → ∀ k, ‖spinorRemainder d.isFrame d.endField k x‖ ≤ K)
    (hT : ∀ x, d.exhaustion x ≤ 0 → ∀ k, |d.classForm x k| ≤ T) :
    ∀ u f, IsEndField d.isFrame d.endField u →
      IsEndMonopole d.isFrame u (d.form u) d.reference f →
      IntegrableOn (fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
        + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
        + d.strength * (‖(f x).1‖ ^ 2 + ∑ k, d.classForm x k *
          cliffordCLM k (f x).1 ((f x).1 * imQ (direction d.isFrame u x))))
        {x | 0 < d.exhaustion x} (frameVolume d.frame) ∧
      IntegrableOn (fun x => (1 / 2) * ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4 / 16)
        {x | d.exhaustion x ≤ 0} (frameVolume d.frame) ∧
      (∫ x in {x | 0 < d.exhaustion x}, (∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
            (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
          + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + d.strength * (‖(f x).1‖ ^ 2 + ∑ k, d.classForm x k *
            cliffordCLM k (f x).1 ((f x).1 * imQ (direction d.isFrame u x))))
          ∂frameVolume d.frame)
        + ∫ x in {x | d.exhaustion x ≤ 0}, ((1 / 2) * ∑ i, ‖spinorDeriv d.isFrame u x (f x).2
            (f x).1 (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4 / 16)
          ∂frameVolume d.frame ≤
      8 * Real.pi * d.strength * (∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u) +
        ((8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * T ^ 2) *
          (frameVolume d.frame).real {x | d.exhaustion x ≤ 0} * (1 + d.strength ^ 2) +
        3 * ∫ x in {x | d.exhaustion x ≤ 0},
          ∑ k, d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x] ^ 2
            ∂frameVolume d.frame) := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hdir := contMDiff_direction d.isFrame d.endField d.isEndField.contMDiff d.isEndField.ne_zero
  have hsq : ∀ {u : P.Field}, (∀ x, u x ≠ 0) → ∀ x, direction d.isFrame u x 0 ^ 2 +
      direction d.isFrame u x 1 ^ 2 + direction d.isFrame u x 2 ^ 2 = 1 := fun hu x => by
    rw [← Fin.sum_univ_three fun i => direction d.isFrame _ x i ^ 2]
    exact sum_sq_direction d.isFrame _ (hu x)
  have hn := hsq d.isEndField.ne_zero
  have hU := d.isRotatedFlatRegion.isTurningRegion hdir
  have hV := hU.isVolumeEnd d.contMDiff_exhaustion d.isCompact_le d.abs_frameDeriv_eq
  have href := fun {x : P.carrier} (hx : 0 < d.exhaustion x) =>
    hU.eq_mul_direction_of_constant hdir hn (η := d.form d.endField) d.strength_pos
      d.contMDiff_reference d.reference_spinor d.reference_equation (x := x) hx
  have hC₀ := hV.energy_le hU hdir hn d.contMDiff_classForm d.frameCurl_classForm
    (fun x hx => d.classForm_eq_direction hx) hK hrem hT
  intro u f hu hf
  obtain ⟨Ku, hKc, hKu⟩ := hu.exists_compact
  rw [d.form_eq hE u] at hf
  set ψ₀ : ℍ[ℝ] := ((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ])
  have hRd : ∀ i, Continuous fun x => (frameDeriv d.frame i d.reference x).1 := fun i =>
    continuous_fst.comp (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i) d.contMDiff_reference).continuous
  have hRd0 : ∀ i x, 0 < d.exhaustion x → (frameDeriv d.frame i d.reference x).1 = 0 :=
    fun i x hx => by
      refine (frameDeriv_clm_apply d.frame i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (d.contMDiff_reference.mdifferentiableAt (by simp))).symm.trans ?_
      unfold frameDeriv
      rw [(show (fun z => (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) (d.reference z)) =ᶠ[𝓝 x]
          fun _ => ψ₀ from eventually_of_mem (hU.isOpen.mem_nhds hx) d.reference_spinor).mfderiv_eq,
        mfderiv_const]
      rfl
  have hsupp : ∀ {V : Type} [NormedAddCommGroup V] {g : P.carrier → V}, Continuous g →
      (∀ x, 0 < d.exhaustion x → g x = 0) → MemLp g 2 (frameVolume d.frame) := fun hg h0 =>
    hg.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (d.isCompact_le 0) fun x hx => h0 x (not_le.1 hx))
  have hRc := d.contMDiff_reference.continuous
  obtain ⟨h1, h2, h3⟩ := hC₀ d.strength (d.form d.endField) u f ψ₀ Ku d.strength_pos.le
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero) (hsq hu.ne_zero) hKc hKu
    (fun x hx => (href hx).2)
    ((continuous_finsetSum _ fun k _ =>
      ((IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form _)
        (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (k + 1))
        (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (k + 2))).continuous.pow 2))
      |>.continuousOn.integrableOn_compact (d.isCompact_le 0))
    hf.contMDiff hf.equation
    ((hf.memLp_sub.fst.add (hsupp ((continuous_fst.comp hRc).sub (continuous_const (y := ψ₀)))
      fun x hx => by simp [d.reference_spinor x hx, ψ₀])).ae_eq (ae_of_all _ fun x => by simp))
    ((hf.memLp_sub.snd.add (hsupp (continuous_snd.comp hRc) fun x hx => (href hx).1)).ae_eq
      (ae_of_all _ fun x => by simp))
    fun i => ((hf.memLp_frameDeriv_sub i).fst.add (hsupp (hRd i) (hRd0 i))).ae_eq
      (ae_of_all _ fun x => by simp)
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [d.integral_areaComponent_mul_classForm hu]
  exact le_of_eq (by ring)

end TorsionSide.TorusManifold.PreData

end SeibergWitten

end
