/-
Harmonic one-forms in the components of a frame and the decomposition they give.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range

/-!
# Harmonic one-forms of a frame

On a closed three-manifold with a frame the kernel of the signature operator consists of the
pairs of a locally constant function and a harmonic one-form.  A square integrable pair is the
image of a pair of class `L²_1` plus one in the kernel, and a smooth one is so with smooth pairs.

## Main definitions

* `Manifold.FrameHodge.harmonicForms he`: the smooth closed and coclosed one-forms, by their
  components in the frame.

## Main results

* `Manifold.FrameHodge.integral_inner_signatureAt`: symmetry against smooth functions.
* `Manifold.FrameHodge.exists_signature_decomposition`: the range.
* `Manifold.FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero`: the kernel.
* `Manifold.FrameHodge.finiteDimensional_harmonicForms`: harmonic forms have finite dimension.
* `Manifold.FrameHodge.exists_harmonic_add_frameDeriv`: a closed form is harmonic plus exact.
* `Manifold.FrameHodge.exists_mem_harmonicForms_ae_eq`: a weakly harmonic form is harmonic.
-/

open Set Filter Topology MeasureTheory Quaternion Module
open SeibergWitten (imQCLM)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

/-- The imaginary coordinates of a quaternion, as a linear map. -/
def imCoords : ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi imCoord

/-- The value of the imaginary coordinates. -/
@[simp] theorem imCoords_apply (q : ℍ[ℝ]) (i : Fin 3) : imCoords q i = imCoord i q := rfl

/-- An imaginary quaternion is given by its coordinates. -/
theorem imQCLM_eq_mk (b : Fin 3 → ℝ) : imQCLM b = mk 0 b := by
  simp [mk, SeibergWitten.imQCLM_apply]

/-- An imaginary quaternion has no real coordinate. -/
@[simp] theorem reCoord_imQCLM (b : Fin 3 → ℝ) : reCoord (imQCLM b) = 0 := by
  rw [imQCLM_eq_mk, reCoord_mk]

/-- The imaginary coordinates of an imaginary quaternion. -/
@[simp] theorem imCoord_imQCLM (b : Fin 3 → ℝ) (i : Fin 3) : imCoord i (imQCLM b) = b i := by
  rw [imQCLM_eq_mk, imCoord_mk]

/-- The scalar product of quaternions given by coordinates. -/
theorem inner_mk (g g' : ℝ) (b b' : Fin 3 → ℝ) :
    ⟪mk g b, mk g' b'⟫ = g * g' + ∑ i, b i * b' i := by
  simp [inner_eq_coord]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- A smooth one-form as a smooth quaternion valued function. -/
theorem contMDiff_imQCLM {b : M → Fin 3 → ℝ} (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQCLM (b y) :=
  imQCLM.contMDiff.comp hb

omit [IsManifold I ∞ M] in
/-- A smooth function as a smooth quaternion valued function. -/
theorem contMDiff_mk_zero {n : WithTop ℕ∞} {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) n g) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) n fun y => mk (g y) 0 := by
  refine (((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])).contMDiff.comp hg).congr fun y => ?_
  ext <;> simp [mk, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
    SeibergWitten.imQ_imK]

omit [IsManifold I ∞ M] in
/-- A constant function has no derivative along the frame. -/
theorem frameDeriv_constant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V)
    (i : Fin 3) (x : M) : frameDeriv e i (fun _ => c) x = 0 := by
  simp [frameDeriv]
  rfl

/-- The operator on a differentiable function in coordinates: `(d* b, dg + ∗db)`. -/
theorem signature_eq_mk (he : IsLocalFrameOn I E ∞ e univ) {q : M → ℍ[ℝ]} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) :
    signature he q x = mk (codifferential he (fun i y => imCoord i (q y)) x)
      (fun k => frameDeriv e k (fun y => reCoord (q y)) x +
        frameCurl he (fun i y => imCoord i (q y)) k x) := by
  rw [← mk_coord (signature he q x), reCoord_signature he hq]
  simp only [imCoord_signature he hq]

/-- The operator on a one-form: `(d* b, ∗db)`. -/
theorem signature_imQCLM (he : IsLocalFrameOn I E ∞ e univ) {b : M → Fin 3 → ℝ} {x : M}
    (hb : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) b x) :
    signature he (fun y => imQCLM (b y)) x =
      mk (codifferential he (fun i y => b y i) x) fun k => frameCurl he (fun i y => b y i) k x := by
  have h : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQCLM (b y)) x :=
    imQCLM.contMDiff.mdifferentiableAt (n := 1) (by simp) |>.comp x hb
  rw [signature_eq_mk he h]
  simp only [reCoord_imQCLM, imCoord_imQCLM, frameDeriv_constant, zero_add]

/-- The operator on a function: `(0, dg)`. -/
theorem signature_mk_zero (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℝ} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    signature he (fun y => mk (g y) 0) x = mk 0 fun k => frameDeriv e k g x := by
  have h : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => mk (g y) 0) x := by
    have h1 := ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])).contMDiff.mdifferentiableAt
      (n := 1) (by simp) |>.comp x hg
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    ext <;> simp [mk, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
  rw [signature_eq_mk he h]
  simp [codifferential, frameCurl, frameDeriv_constant]

/-- The operator is additive. -/
theorem signature_add (he : IsLocalFrameOn I E ∞ e univ) {p q : M → ℍ[ℝ]} {x : M}
    (hp : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) p x) (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) :
    signature he (p + q) x = signature he p x + signature he q x := by
  have h : ∀ i, frameDeriv e i (p + q) x = frameDeriv e i p x + frameDeriv e i q x := fun i =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x))
      (hp.hasMFDerivAt.add hq.hasMFDerivAt).mfderiv
  simp only [signature, ← map_add, Prod.mk_add_mk]
  congr 2
  exact funext h

/-- The operator is homogeneous. -/
theorem signature_smul (he : IsLocalFrameOn I E ∞ e univ) (c : ℝ) {q : M → ℍ[ℝ]} {x : M}
    (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) :
    signature he (c • q) x = c • signature he q x := by
  have h : ∀ i, frameDeriv e i (c • q) x = c • frameDeriv e i q x := fun i =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) (const_smul_mfderiv hq c)
  simp only [signature, ← map_smul, Prod.smul_mk]
  congr 2
  exact funext h

/-- The smooth closed and coclosed one-forms, given by their components in the frame. -/
def harmonicForms (he : IsLocalFrameOn I E ∞ e univ) : Submodule ℝ (M → Fin 3 → ℝ) where
  carrier := {b | ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧
    ∀ x, signature he (fun y => imQCLM (b y)) x = 0}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun x => by
    have h : (fun y => imQCLM ((a + b) y)) = (fun y => imQCLM (a y)) + fun y => imQCLM (b y) :=
      funext fun y => map_add imQCLM (a y) (b y)
    rw [h, signature_add he ((contMDiff_imQCLM ha.1).mdifferentiableAt (by simp))
      ((contMDiff_imQCLM hb.1).mdifferentiableAt (by simp)), ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨contMDiff_const, fun x => by
    change signature he (fun y => imQCLM ((fun _ : M => (0 : Fin 3 → ℝ)) y)) x = 0
    rw [signature_imQCLM he mdifferentiableAt_const, ← mk_coord 0]
    simp [codifferential, frameCurl, frameDeriv_constant]⟩
  smul_mem' := fun c b hb => ⟨(contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => c).smul hb.1, fun x => by
    have h : (fun y => imQCLM ((c • b) y)) = c • fun y => imQCLM (b y) :=
      funext fun y => map_smul imQCLM c (b y)
    rw [h, signature_smul he c ((contMDiff_imQCLM hb.1).mdifferentiableAt (by simp)), hb.2,
      smul_zero]⟩

/-- A form is harmonic when it is smooth, closed and coclosed. -/
theorem mem_harmonicForms (he : IsLocalFrameOn I E ∞ e univ) {b : M → Fin 3 → ℝ} :
    b ∈ harmonicForms he ↔ ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧
      (∀ k x, frameCurl he (fun i y => b y i) k x = 0) ∧
        ∀ x, codifferential he (fun i y => b y i) x = 0 := by
  change (_ ∧ _) ↔ _
  refine and_congr_right fun hb => ⟨fun h => ⟨fun k x => ?_, fun x => ?_⟩, fun h x => ?_⟩
  · have := congrArg (imCoord k) (h x)
    rwa [signature_imQCLM he (hb.mdifferentiableAt (by simp)), imCoord_mk, map_zero] at this
  · have := congrArg reCoord (h x)
    rwa [signature_imQCLM he (hb.mdifferentiableAt (by simp)), reCoord_mk, map_zero] at this
  · rw [signature_imQCLM he (hb.mdifferentiableAt (by simp)), ← mk_coord 0]
    simp [h.1, h.2]

/-- A harmonic form is smooth and in the kernel of the operator. -/
theorem contMDiff_and_signature_eq_zero {he : IsLocalFrameOn I E ∞ e univ}
    {b : M → Fin 3 → ℝ} (hb : b ∈ harmonicForms he) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧ ∀ x, signature he (fun y => imQCLM (b y)) x = 0 :=
  hb

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [BoundarylessManifold I M] [T2Space M] in
/-- The scalar product of continuous functions is integrable. -/
theorem integrable_inner_of_continuous (he : IsLocalFrameOn I E ∞ e univ) {a b : M → ℍ[ℝ]}
    (ha : Continuous a) (hb : Continuous b) :
    Integrable (fun x => ⟪a x, b x⟫) (frameVolume e) :=
  have := isLocallyFiniteMeasure_frameVolume he
  (ha.inner hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space M] in
/-- A continuous function of vanishing square integral vanishes. -/
theorem eq_zero_of_integral_inner_self (he : IsLocalFrameOn I E ∞ e univ) {d : M → ℍ[ℝ]}
    (hd : Continuous d) (h : ∫ x, ⟪d x, d x⟫ ∂frameVolume e = 0) (x : M) : d x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have h1 : (fun x => ⟪d x, d x⟫) =ᵐ[frameVolume e] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
      (integrable_inner_of_continuous he hd hd)).1 h
  exact inner_self_eq_zero.1 (congrFun ((hd.inner hd).ae_eq_iff_eq _ continuous_const |>.1 h1) x)

/-- **Symmetry against smooth functions**, in integrals. -/
theorem integral_inner_signatureAt (he : IsLocalFrameOn I E ∞ e univ)
    (a : ↥(frameSobolevJets ℍ[ℝ] he)) {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ∫ x, ⟪signatureAt he x (a.1 x), q x⟫ ∂frameVolume e =
      ∫ x, ⟪(a.1 x).1, signature he q x⟫ ∂frameVolume e := by
  have h := inner_signatureLp he a (smoothJet he hq)
  rw [L2.inner_def, L2.inner_def] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [coeFn_signatureLp he a, SeibergWitten.coeFn_jetValue he (smoothJet he hq),
      coeFn_smoothJet he hq] with x h1 h2 h3
    rw [h1, h2, h3]
  · filter_upwards [SeibergWitten.coeFn_jetValue he a, signatureLp_smoothJet he hq] with x h1 h2
    rw [h1, h2]

/-- **The range of the signature operator**: a square integrable function is the image of one of
class `L²_1` plus a smooth element of the kernel. -/
theorem exists_signature_decomposition (he : IsLocalFrameOn I E ∞ e univ) {y : M → ℍ[ℝ]}
    (hy : MemLp y 2 (frameVolume e)) :
    ∃ (v : ↥(frameSobolevJets ℍ[ℝ] he)) (q : M → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧
      (∀ x, signature he q x = 0) ∧
      ∀ᵐ x ∂frameVolume e, signatureAt he x (v.1 x) + q x = y x := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  have hT := compactResolvent_signatureLp he
  set j := SeibergWitten.jetValue he ℍ[ℝ]
  set T := signatureLp he
  set W := (LinearMap.ker T.toLinearMap).map j.toLinearMap
  have := hT.finiteDimensional_map_ker
  set y' := hy.toLp y
  obtain ⟨k, hk, hjk⟩ := W.starProjection_apply_mem y'
  have hjk' : j k = W.starProjection y' := hjk
  obtain ⟨v, hv, -⟩ := hT.exists_apply_eq (y := y' - W.starProjection y') fun v hv => by
    rw [real_inner_comm]
    exact W.starProjection_inner_eq_zero y' (j v) ⟨v, hv, rfl⟩
  obtain ⟨q, hq, hkq, hSq⟩ := exists_contMDiff_ae_eq_of_weak he (h := fun x => (k.1 x).1)
    (k := fun _ => (0 : ℍ[ℝ])) ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp'
      (Lp.memLp k.1)) contMDiff_const fun φ hφ => by
    rw [← integral_inner_signatureAt he k hφ]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_signatureLp he k, Lp.coeFn_zero ℍ[ℝ] 2 (frameVolume e)] with x h1 h2
    rw [← h1, show T k = 0 from hk, h2, Pi.zero_apply]
  refine ⟨v, q, hq, hSq, ?_⟩
  filter_upwards [coeFn_signatureLp he v, SeibergWitten.coeFn_jetValue he k, hkq, hy.coeFn_toLp,
    Lp.coeFn_sub y' (j k)] with x h1 h2 h3 h4 h5
  rw [← h1, hv, ← hjk', h5, Pi.sub_apply, h2, h4, h3, sub_add_cancel]

/-- **The range on smooth functions.** -/
theorem exists_signature_decomposition_smooth (he : IsLocalFrameOn I E ∞ e univ) {y : M → ℍ[ℝ]}
    (hy : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ y) :
    ∃ p q : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p ∧ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q ∧
      (∀ x, signature he q x = 0) ∧ ∀ x, signature he p x + q x = y x := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨v, q, hq, hSq, hv⟩ := exists_signature_decomposition he
    (hy.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨p, hp, -, hSp⟩ := exists_contMDiff_ae_eq_of_weak he (h := fun x => (v.1 x).1)
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp v.1)) (hy.sub hq)
    fun φ hφ => by
      rw [← integral_inner_signatureAt he v hφ]
      exact integral_congr_ae (hv.mono fun x hx => by
        simp only [← hx, add_sub_cancel_right])
  exact ⟨p, q, hp, hq, hSq, fun x => by rw [hSp x, sub_add_cancel]⟩

/-- The curl of a form is orthogonal to the closed forms. -/
theorem integral_sum_frameCurl_mul_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {c b : M → Fin 3 → ℝ} (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ k x, frameCurl he (fun i y => b y i) k x = 0) :
    ∫ x, ∑ k, frameCurl he (fun i y => c y i) k x * b x k ∂frameVolume e = 0 := by
  have h := integral_inner_signature he (p := fun x => imQCLM (c x)) (q := fun x => imQCLM (b x))
    (contMDiff_imQCLM hc) (contMDiff_imQCLM hb)
  simp only [signature_imQCLM he (hc.mdifferentiableAt (by simp)),
    signature_imQCLM he (hb.mdifferentiableAt (by simp)), inner_eq_coord, reCoord_mk, imCoord_mk,
    reCoord_imQCLM, imCoord_imQCLM, hcl, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, integral_zero] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The components of the differential of a smooth function are smooth. -/
theorem contMDiff_frameDeriv_pi (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x k => frameDeriv e k g x :=
  contMDiff_pi_space.2 fun k => contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k)) hg

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] in
/-- The components of the exterior derivative of a smooth one-form are smooth. -/
theorem contMDiff_frameCurl_pi (he : IsLocalFrameOn I E ∞ e univ) {c : M → Fin 3 → ℝ}
    (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x k => frameCurl he (fun i y => c y i) k x := by
  refine (imCoords.contMDiff.comp (contMDiff_signature he (q := fun x => imQCLM (c x))
    (contMDiff_imQCLM hc))).congr fun x => funext fun k => ?_
  simp only [Function.comp_apply, imCoords_apply,
    signature_imQCLM he (hc.mdifferentiableAt (by simp)), imCoord_mk]

/-- **The exterior derivative of a one-form is closed.** -/
theorem codifferential_frameCurl (he : IsLocalFrameOn I E ∞ e univ) {c : M → Fin 3 → ℝ}
    (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c) (x : M) :
    codifferential he (fun k y => frameCurl he (fun i y => c y i) k y) x = 0 := by
  have hb := contMDiff_frameCurl_pi he hc
  set f := fun y => codifferential he (fun k y => frameCurl he (fun i y => c y i) k y) y
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := by
    refine (reCoord.contMDiff.comp (contMDiff_signature he
      (contMDiff_imQCLM hb))).congr fun y => ?_
    simp only [Function.comp_apply, f]
    rw [signature_imQCLM he (hb.mdifferentiableAt (by simp)), reCoord_mk]
  have hd : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => mk (f y) 0 := contMDiff_mk_zero hf
  have h := integral_inner_signature he hd (contMDiff_imQCLM hb)
  have h2 := integral_sum_frameCurl_mul_eq_zero he hc (contMDiff_frameDeriv_pi he hf)
    fun k y => frameCurl_frameDeriv he hf k y
  have h0 : ∫ y, ⟪mk (f y) 0, mk (f y) 0⟫ ∂frameVolume e = 0 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      (h.trans (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h2))
    · simp only [inner_eq_coord,
        signature_imQCLM he (hb.mdifferentiableAt (by simp)), reCoord_mk, imCoord_mk]
      simp [f]
    · simp only [inner_eq_coord,
        signature_mk_zero he (hf.mdifferentiableAt (by simp)), reCoord_mk, imCoord_mk,
        reCoord_imQCLM, imCoord_imQCLM]
      simp [mul_comm]
  simpa using congrArg reCoord (eq_zero_of_integral_inner_self he hd.continuous h0 x)

/-- **The kernel.**  A pair in the kernel is a locally constant function and a harmonic form. -/
theorem frameDeriv_reCoord_eq_zero_of_signature_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) (h : ∀ x, signature he q x = 0) :
    (∀ k x, frameDeriv e k (fun y => reCoord (q y)) x = 0) ∧
      (fun x => imCoords (q x)) ∈ harmonicForms he := by
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (q y) := reCoord.contMDiff.comp hq
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => imCoords (q x) := imCoords.contMDiff.comp hq
  have hk : ∀ k x, frameDeriv e k (fun y => reCoord (q y)) x =
      -frameCurl he (fun i y => imCoords (q y) i) k x := fun k x => by
    have h1 := congrArg (imCoord k) (h x)
    rw [imCoord_signature he (hq.mdifferentiableAt (by simp)), map_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have h2 := integral_sum_frameCurl_mul_eq_zero he hc (contMDiff_frameDeriv_pi he hg)
    fun k y => frameCurl_frameDeriv he hg k y
  have h0 : ∀ x, imQCLM (fun k => frameDeriv e k (fun y => reCoord (q y)) x) = 0 :=
    eq_zero_of_integral_inner_self he
      (imQCLM.continuous.comp (contMDiff_frameDeriv_pi he hg).continuous) (by
        refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
          ((integral_neg _).trans (neg_eq_zero.2 h2))
        simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, ← Finset.sum_neg_distrib,
          mul_zero, zero_add]
        exact Finset.sum_congr rfl fun k _ => by rw [hk k x]; exact neg_mul _ _)
  have hd : ∀ k x, frameDeriv e k (fun y => reCoord (q y)) x = 0 := fun k x => by
    simpa using congrArg (imCoord k) (h0 x)
  refine ⟨hd, (mem_harmonicForms he).2 ⟨hc, fun k x => ?_, fun x => ?_⟩⟩
  · exact neg_eq_zero.1 ((hk k x).symm.trans (hd k x))
  · have h1 := congrArg reCoord (h x)
    rwa [reCoord_signature he (hq.mdifferentiableAt (by simp)), map_zero] at h1

/-- **A closed form is a harmonic one plus an exact one.** -/
theorem exists_harmonic_add_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {b : M → Fin 3 → ℝ}
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ k x, frameCurl he (fun i y => b y i) k x = 0) :
    ∃ (h : M → Fin 3 → ℝ) (f : M → ℝ), h ∈ harmonicForms he ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x k, b x k = h x k + frameDeriv e k f x := by
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ :=
    exists_signature_decomposition_smooth he (y := fun x => imQCLM (b x))
      (contMDiff_imQCLM hb)
  obtain ⟨-, hh⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (p y) := reCoord.contMDiff.comp hp
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => imCoords (p x) := imCoords.contMDiff.comp hp
  set z : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => imCoords (p y) i) k x
  have hz : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ z := contMDiff_frameCurl_pi he hc
  have hsum : ∀ x k, frameDeriv e k (fun y => reCoord (p y)) x + z x k + imCoords (q x) k =
      b x k := fun x k => by
    have h1 := congrArg (imCoord k) (hpq x)
    rwa [map_add, imCoord_signature he (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h1
  have hdf := contMDiff_frameDeriv_pi he hf
  have h1 := integral_sum_frameCurl_mul_eq_zero he hc hb hcl
  have h2 := integral_sum_frameCurl_mul_eq_zero he hc hdf
    fun k y => frameCurl_frameDeriv he hf k y
  have h3 := integral_sum_frameCurl_mul_eq_zero he hc (contMDiff_and_signature_eq_zero hh).1 ((mem_harmonicForms he).1 hh).2.1
  have hint : ∀ {u w : M → Fin 3 → ℝ}, Continuous u → Continuous w →
      Integrable (fun x => ∑ k, u x k * w x k) (frameVolume e) := fun hu hw =>
    have := isLocallyFiniteMeasure_frameVolume he
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hu).mul
      ((continuous_apply k).comp hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ x, imQCLM (z x) = 0 := eq_zero_of_integral_inner_self he
    (imQCLM.continuous.comp hz.continuous) (by
      have e1 : (fun x => ⟪imQCLM (z x), imQCLM (z x)⟫) = fun x => ∑ k, z x k * b x k -
          ∑ k, z x k * frameDeriv e k (fun y => reCoord (p y)) x -
            ∑ k, z x k * imCoords (q x) k := by
        funext x
        simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [← hsum x k]; ring
      have i3 : Integrable (fun x => ∑ k, z x k * imCoords (q x) k) (frameVolume e) :=
        hint hz.continuous (imCoords.continuous.comp hq.continuous)
      have i12 : Integrable (fun x => ∑ k, z x k * b x k -
          ∑ k, z x k * frameDeriv e k (fun y => reCoord (p y)) x) (frameVolume e) :=
        (hint hz.continuous hb.continuous).sub (hint hz.continuous hdf.continuous)
      rw [e1, integral_sub i12 i3,
        integral_sub (hint hz.continuous hb.continuous) (hint hz.continuous hdf.continuous),
        h1, h2, h3, sub_zero, sub_zero])
  refine ⟨_, _, hh, hf, fun x k => ?_⟩
  have hzk : z x k = 0 := by simpa using congrArg (imCoord k) (h0 x)
  rw [← hsum x k, hzk, add_zero, add_comm]

/-- **An exact harmonic form vanishes.** -/
theorem eq_zero_of_mem_harmonicForms (he : IsLocalFrameOn I E ∞ e univ) {h : M → Fin 3 → ℝ}
    (hh : h ∈ harmonicForms he) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (heq : ∀ x k, h x k = frameDeriv e k f x) : h = 0 := by
  have hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => mk (f y) 0 := contMDiff_mk_zero hf
  have h1 := integral_inner_signature he hs (contMDiff_imQCLM (contMDiff_and_signature_eq_zero hh).1)
  have h0 := eq_zero_of_integral_inner_self he (d := fun x => imQCLM (h x))
    (imQCLM.continuous.comp (contMDiff_and_signature_eq_zero hh).1.continuous) (by
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h1.symm.trans ?_)
      · simp only [signature_mk_zero he (hf.mdifferentiableAt (by simp))]
        rw [inner_eq_coord, inner_eq_coord]
        simp [heq]
      · simp [(contMDiff_and_signature_eq_zero hh).2])
  exact funext fun x => funext fun k => by simpa using congrArg (imCoord k) (h0 x)

/-- **A weakly closed and coclosed form is harmonic.** -/
theorem exists_mem_harmonicForms_ae_eq (he : IsLocalFrameOn I E ∞ e univ) {h : M → Fin 3 → ℝ}
    (hh : MemLp h 2 (frameVolume e))
    (hweak : ∀ φ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      ∫ x, ⟪imQCLM (h x), signature he φ x⟫ ∂frameVolume e = 0) :
    ∃ b ∈ harmonicForms he, h =ᵐ[frameVolume e] b := by
  obtain ⟨q, hq, hhq, hSq⟩ := exists_contMDiff_ae_eq_of_weak he (h := fun x => imQCLM (h x))
    (k := fun _ => (0 : ℍ[ℝ])) (imQCLM.comp_memLp' hh) contMDiff_const fun φ hφ => by
      rw [hweak φ hφ]
      simp
  refine ⟨_, (frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq).2, ?_⟩
  filter_upwards [hhq] with x hx
  funext k
  rw [imCoords_apply, ← hx, imCoord_imQCLM]

/-- The jet of a harmonic form, as a linear map. -/
theorem exists_linearMap_harmonicForms (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ Φ : harmonicForms he →ₗ[ℝ] Lp ℍ[ℝ] 2 (frameVolume e), Function.Injective Φ ∧
      (∀ h, ⇑(Φ h) =ᵐ[frameVolume e] fun x => imQCLM (h.1 x)) ∧
      ∀ h, Φ h ∈ (LinearMap.ker (signatureLp he).toLinearMap).map
          (SeibergWitten.jetValue he ℍ[ℝ]).toLinearMap := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hs : ∀ h : harmonicForms he, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQCLM (h.1 x) :=
    fun h => contMDiff_imQCLM (contMDiff_and_signature_eq_zero h.2).1
  let val : harmonicForms he → Lp ℍ[ℝ] 2 (frameVolume e) := fun h =>
    ((hs h).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp _
  have hval : ∀ h, ⇑(val h) =ᵐ[frameVolume e] fun x => imQCLM (h.1 x) := fun h =>
    MemLp.coeFn_toLp _
  refine ⟨{ toFun := val, map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, ?_, hval, ?_⟩
  · refine Lp.ext ?_
    filter_upwards [hval (a + b), hval a, hval b, Lp.coeFn_add (val a) (val b)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, ← map_add]
    rfl
  · refine Lp.ext ?_
    filter_upwards [hval (c • a), hval a, Lp.coeFn_smul c (val a)] with x h1 h2 h3
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, ← map_smul]
    rfl
  · intro a b hab
    have := isOpenPosMeasure_frameVolume he
    have h1 : (fun x => imQCLM (a.1 x)) =ᵐ[frameVolume e] fun x => imQCLM (b.1 x) :=
      (hval a).symm.trans (Filter.EventuallyEq.trans (EventuallyEq.of_eq
        (congrArg (fun f : Lp ℍ[ℝ] 2 (frameVolume e) => ⇑f) hab)) (hval b))
    have h2 := (hs a).continuous.ae_eq_iff_eq _ (hs b).continuous |>.1 h1
    exact Subtype.ext (funext fun x => funext fun k => by
      simpa using congrArg (imCoord k) (congrFun h2 x))
  · refine fun h => ⟨smoothJet he (hs h), Lp.ext ?_, Lp.ext ?_⟩
    · filter_upwards [signatureLp_smoothJet he (hs h), Lp.coeFn_zero ℍ[ℝ] 2 (frameVolume e)]
        with x h1 h2
      exact h1.trans (((contMDiff_and_signature_eq_zero h.2).2 x).trans h2.symm)
    · filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he (hs h)),
        coeFn_smoothJet he (hs h), hval h] with x h1 h2 h3
      exact (h1.trans (congrArg Prod.fst h2)).trans h3.symm

/-- **The harmonic forms have finite dimension.** -/
theorem finiteDimensional_harmonicForms (he : IsLocalFrameOn I E ∞ e univ) :
    FiniteDimensional ℝ (harmonicForms he) := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  have := (compactResolvent_signatureLp he).finiteDimensional_map_ker
  obtain ⟨Φ, hinj, -, hmem⟩ := exists_linearMap_harmonicForms he
  exact Module.Finite.of_injective (Φ.codRestrict _ hmem) fun a b h =>
    hinj (congrArg Subtype.val h)

end Manifold.FrameHodge

end
