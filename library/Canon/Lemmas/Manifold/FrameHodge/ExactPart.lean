/-
The exact part of a one-form of class `L²_1` and orthonormal bases of the harmonic forms.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The exact part of a one-form

On a closed three-manifold with a frame every one-form `a` of class `L²_1` has a function `f` of
class `L²_2` whose differential has the same codifferential as `a`: this is the part that a
gauge transformation `exp (i f)` removes.  The harmonic forms have an orthonormal basis for the
scalar product of `L²`.

## Main results

* `Manifold.FrameHodge.exists_exactPart`: the exact part.
* `Manifold.FrameHodge.exists_harmonic_basis`: the basis.
-/

open Set Filter Topology MeasureTheory Quaternion Module
open Manifold.SobolevEmbedding
open SeibergWitten (imQCLM)
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold.FrameHodge

/-- The real part of a quaternion, as a linear map. -/
def rePart : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := reCoord.smulRight (1 : ℍ[ℝ])

/-- The real part by coordinates. -/
theorem rePart_apply (q : ℍ[ℝ]) : rePart q = mk (reCoord q) 0 := by
  ext <;> simp [rePart, mk, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
    SeibergWitten.imQ_imK]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The operator on the jet of the real part: `(0, dg)`. -/
theorem signatureAt_rePart (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    signatureAt he x (rePart J.1, fun i => rePart (J.2 i)) =
      imQCLM fun k => reCoord (J.2 k) := by
  rw [← mk_coord (signatureAt he x _), imQCLM_eq_mk, reCoord_signatureAt]
  simp [imCoord_signatureAt, rePart_apply]

/-- The operator is the sum of its values on the jets of the real and the imaginary part. -/
theorem signatureAt_eq_add (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) :
    signatureAt he x J = signatureAt he x (rePart J.1, fun i => rePart (J.2 i)) +
      signatureAt he x ((imQCLM ∘L imCoords) J.1, fun i => (imQCLM ∘L imCoords) (J.2 i)) := by
  have h : ∀ q, rePart q + (imQCLM ∘L imCoords) q = q := fun q => by
    conv_rhs => rw [← mk_coord q]
    rw [ContinuousLinearMap.comp_apply, imQCLM_eq_mk, rePart_apply]
    ext <;> simp [mk, SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
  rw [← map_add, Prod.mk_add_mk]
  congr
  exact Prod.ext (h J.1).symm (funext fun i => (h (J.2 i)).symm)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- The operator on a jet of class `L²_1` is square integrable. -/
theorem memLp_signatureAt (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(frameSobolevJets ℍ[ℝ] he)) :
    MemLp (fun x => signatureAt he x (J.1 x)) 2 (frameVolume e) :=
  (memLp_congr_ae (coeFn_signatureLp he J)).1 (Lp.memLp _)

/-- The differential of the real part of a jet is orthogonal to the exterior derivatives of
smooth one-forms. -/
theorem integral_inner_realDeriv_frameCurl (he : IsLocalFrameOn I E ∞ e univ)
    (v : ↥(frameSobolevJets ℍ[ℝ] he)) {c : M → Fin 3 → ℝ}
    (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c) :
    ∫ x, ⟪imQCLM fun l => reCoord ((v.1 x).2 l),
      imQCLM fun l => frameCurl he (fun i y => c y i) l x⟫ ∂frameVolume e = 0 := by
  obtain ⟨R', hR'⟩ := exists_jetComp he rePart
  have hz := contMDiff_frameCurl_pi he hc
  have h : ∀ᵐ x ∂frameVolume e,
      (imQCLM fun l => reCoord ((v.1 x).2 l)) = signatureAt he x ((R' v).1 x) := by
    filter_upwards [hR' v] with x hx
    rw [hx, signatureAt_rePart]
  rw [integral_congr_ae (h.mono fun x hx => congrArg (fun p => ⟪p, imQCLM fun l =>
      frameCurl he (fun i y => c y i) l x⟫) hx),
    integral_inner_signatureAt he (R' v) (contMDiff_imQCLM hz)]
  refine integral_eq_zero_of_ae ((hR' v).mono fun x hx => ?_)
  dsimp only
  rw [hx, signature_imQCLM he (hz.mdifferentiableAt (by simp)), rePart_apply, inner_mk,
    Pi.zero_apply]
  simp [codifferential_frameCurl he hc x]

/-- Against the differentials of smooth functions the differential of the real part of a jet is
the operator on it. -/
theorem integral_inner_realDeriv_frameDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (v : ↥(frameSobolevJets ℍ[ℝ] he)) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ∫ x, ⟪imQCLM fun l => reCoord ((v.1 x).2 l), imQCLM fun l => frameDeriv e l g x⟫
      ∂frameVolume e =
      ∫ x, ⟪signatureAt he x (v.1 x), imQCLM fun l => frameDeriv e l g x⟫ ∂frameVolume e := by
  obtain ⟨I', hI'⟩ := exists_jetComp he (imQCLM ∘L imCoords)
  have hdg := contMDiff_frameDeriv_pi he hg
  have hdgc := (contMDiff_imQCLM hdg).continuous
  have hsplit : ∀ᵐ x ∂frameVolume e, (imQCLM fun l => reCoord ((v.1 x).2 l)) =
      signatureAt he x (v.1 x) - signatureAt he x ((I' v).1 x) := by
    filter_upwards [hI' v] with x hx
    rw [hx, signatureAt_eq_add he x (v.1 x), signatureAt_rePart, add_sub_cancel_right]
  have iI : ∫ x, ⟪signatureAt he x ((I' v).1 x), imQCLM fun l => frameDeriv e l g x⟫
      ∂frameVolume e = 0 := by
    rw [integral_inner_signatureAt he (I' v) (contMDiff_imQCLM hdg)]
    refine integral_eq_zero_of_ae ((hI' v).mono fun x hx => ?_)
    dsimp only
    rw [hx, ContinuousLinearMap.comp_apply, signature_imQCLM he (hdg.mdifferentiableAt (by simp)),
      imQCLM_eq_mk, inner_mk, Pi.zero_apply]
    simp [frameCurl_frameDeriv he hg]
  rw [integral_congr_ae (g := fun x =>
      ⟪signatureAt he x (v.1 x), imQCLM fun l => frameDeriv e l g x⟫ -
        ⟪signatureAt he x ((I' v).1 x), imQCLM fun l => frameDeriv e l g x⟫)
      (hsplit.mono fun x hx => by simp only [hx, inner_sub_left]),
    integral_sub (integrable_inner_continuous he (memLp_signatureAt he v) hdgc)
      (integrable_inner_continuous he (memLp_signatureAt he (I' v)) hdgc), iI, sub_zero]

/-- If the operator on `v` differs from the one-form `A` by an element of the kernel, the
differential of the real part of `v` weakly solves the equation with right hand side the
divergence of `A`. -/
theorem integral_inner_realDeriv_signature (he : IsLocalFrameOn I E ∞ e univ)
    (A v : ↥(frameSobolevJets ℍ[ℝ] he)) {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hSq : ∀ x, signature he q x = 0)
    (hv : ∀ᵐ x ∂frameVolume e, signatureAt he x (v.1 x) + q x = (A.1 x).1)
    (hwm : MemLp (fun x => imQCLM fun l => reCoord ((v.1 x).2 l)) 2 (frameVolume e))
    {φ : M → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∫ x, ⟪imQCLM fun l => reCoord ((v.1 x).2 l), signature he φ x⟫ ∂frameVolume e =
      ∫ x, ⟪rePart (signatureAt he x (A.1 x)), φ x⟫ ∂frameVolume e := by
  set g : M → ℝ := fun x => reCoord (φ x)
  set c : M → Fin 3 → ℝ := fun x => imCoords (φ x)
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := reCoord.contMDiff.comp hφ
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c := imCoords.contMDiff.comp hφ
  have hdgc := (contMDiff_imQCLM (contMDiff_frameDeriv_pi he hg)).continuous
  have hzc := (contMDiff_imQCLM (contMDiff_frameCurl_pi he hc)).continuous
  have hgs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => mk (g x) 0 := contMDiff_mk_zero hg
  have hsig : ∀ x, ⟪imQCLM fun l => reCoord ((v.1 x).2 l), signature he φ x⟫ =
      ⟪imQCLM fun l => reCoord ((v.1 x).2 l),
          imQCLM fun l => frameCurl he (fun i y => c y i) l x⟫ +
        ⟪imQCLM fun l => reCoord ((v.1 x).2 l), imQCLM fun l => frameDeriv e l g x⟫ := fun x => by
    rw [signature_eq_mk he (hφ.mdifferentiableAt (by simp)), inner_eq_coord, inner_eq_coord,
      inner_eq_coord]
    simp only [reCoord_mk, imCoord_mk, reCoord_imQCLM, imCoord_imQCLM, zero_mul, zero_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [g, c, imCoords_apply]; ring
  rw [integral_congr_ae (ae_of_all _ hsig), integral_add (integrable_inner_continuous he hwm hzc)
    (integrable_inner_continuous he hwm hdgc), integral_inner_realDeriv_frameCurl he v hc,
    integral_inner_realDeriv_frameDeriv he v hg, zero_add]
  have iq : ∫ x, ⟪q x, imQCLM fun l => frameDeriv e l g x⟫ ∂frameVolume e = 0 := by
    have h := integral_inner_signature he hq hgs
    simp only [hSq, inner_zero_left, integral_zero,
      signature_mk_zero he (hg.mdifferentiableAt (by simp)), ← imQCLM_eq_mk] at h
    exact h
  have h := integral_inner_signatureAt he A hgs
  simp only [signature_mk_zero he (hg.mdifferentiableAt (by simp)), ← imQCLM_eq_mk] at h
  have hA : MemLp (fun x => (A.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp A.1)
  rw [integral_congr_ae (g := fun x => ⟪(A.1 x).1, imQCLM fun l => frameDeriv e l g x⟫ -
      ⟪q x, imQCLM fun l => frameDeriv e l g x⟫)
      (hv.mono fun x hx => by simp only [← hx, inner_add_left, add_sub_cancel_right]),
    integral_sub (integrable_inner_continuous he hA hdgc)
      (integrable_inner_of_continuous he hq.continuous hdgc), iq, sub_zero, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [g, inner_eq_coord, rePart_apply, reCoord_mk, imCoord_mk]
  simp

/-- **The exact part of a one-form of class `L²_1`.**  There is a function of class `L²_2` whose
differential `df` is of class `L²_1` and has the divergence of the given form. -/
theorem exists_exactPart (he : IsLocalFrameOn I E ∞ e univ)
    (a : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    ∃ (f : M → ℝ) (df : ↥(frameSobolevJets (Fin 3 → ℝ) he)), MemFrameL2Sobolev he 2 f ∧
      (∀ i, IsWeakFrameDeriv he i f fun x => (df.1 x).1 i) ∧
      ∀ᵐ x ∂frameVolume e,
        ∑ i, ((df.1 x).2 i i + frameDivergence he i x * (df.1 x).1 i) =
          ∑ i, ((a.1 x).2 i i + frameDivergence he i x * (a.1 x).1 i) := by
  obtain ⟨R', hR'⟩ := exists_jetComp he rePart
  obtain ⟨Q', hQ'⟩ := exists_jetComp he imQCLM
  obtain ⟨P', hP'⟩ := exists_jetComp he imCoords
  set A := Q' a
  obtain ⟨v, q, hq, hSq, hv⟩ := exists_signature_decomposition he (y := fun x => (A.1 x).1)
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp A.1))
  have hwm : MemLp (fun x => imQCLM fun l => reCoord ((v.1 x).2 l)) 2 (frameVolume e) :=
    (memLp_congr_ae ((hR' v).mono fun x hx => by rw [hx, signatureAt_rePart])).1
      (memLp_signatureAt he (R' v))
  have hweak := fun φ hφ => integral_inner_realDeriv_signature he A v hq hSq hv hwm (φ := φ) hφ
  obtain ⟨D, hD, hSD⟩ := exists_jet_of_weak he hwm
    (rePart.comp_memLp' (memLp_signatureAt he A)) hweak
  set df := P' D
  have hdf : ∀ᵐ x ∂frameVolume e, (df.1 x).1 = fun i => reCoord ((v.1 x).2 i) := by
    filter_upwards [hP' D, hD] with x h1 h2
    rw [h1, h2]
    exact funext fun i => by simp
  have hder : ∀ i, IsWeakFrameDeriv he i (fun x => reCoord (v.1 x).1) fun x => (df.1 x).1 i :=
    fun i => ((v.2 i).clm_comp reCoord).congr (ae_eq_refl _) (hdf.mono fun x hx => by simp [hx])
  have hfst : ∀ i, MemLp (fun x => (df.1 x).1 i) 2 (frameVolume e) := fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 3 → Fin 3 → ℝ))).comp_memLp' (Lp.memLp df.1)
  refine ⟨fun x => reCoord (v.1 x).1, df,
    ⟨(reCoord.comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ]))).comp_memLp' (Lp.memLp v.1),
      fun i x => (df.1 x).1 i, fun i => ⟨hder i, hfst i, fun j x => (df.1 x).2 j i, fun j =>
        ⟨(df.2 j).clm_comp (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ),
          ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
              (Fin 3 → Fin 3 → ℝ)))).comp_memLp' (Lp.memLp df.1)⟩⟩⟩, hder, ?_⟩
  filter_upwards [hP' D, hQ' a, (coeFn_signatureLp he D).symm.trans hSD] with x h1 h2 h3
  have h4 := congrArg reCoord h3
  simp only [Function.comp_apply, rePart_apply, reCoord_mk, reCoord_signatureAt] at h4
  rw [show A.1 x = _ from h2] at h4
  simp only [imCoord_imQCLM, neg_inj] at h4
  rw [show df.1 x = _ from h1]
  simpa using h4

/-- **An orthonormal basis of the harmonic forms**, for the scalar product of `L²`. -/
theorem exists_harmonic_basis (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ (n : ℕ) (h : Fin n → M → Fin 3 → ℝ), (∀ k, h k ∈ harmonicForms he) ∧
      (∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0) ∧
      ∀ b ∈ harmonicForms he,
        b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k := by
  obtain ⟨Φ, hinj, hval, -⟩ := exists_linearMap_harmonicForms he
  have := finiteDimensional_harmonicForms he
  set W := LinearMap.range Φ
  set B := stdOrthonormalBasis ℝ W
  choose b hb using fun k => LinearMap.mem_range.1 (B k).2
  have hinner : ∀ a c : harmonicForms he,
      ⟪Φ a, Φ c⟫ = ∫ x, ∑ i, a.1 x i * c.1 x i ∂frameVolume e := fun a c => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hval a, hval c] with x h1 h2
    simp [h1, h2, inner_eq_coord]
  refine ⟨_, fun k => (b k).1, fun k => (b k).2, fun k l => ?_, fun c hc => ?_⟩
  · rw [← hinner, hb, hb]
    exact orthonormal_iff_ite.1 B.orthonormal k l
  · have h1 : Φ ⟨c, hc⟩ = Φ (∑ k, ⟪Φ ⟨c, hc⟩, Φ (b k)⟫ • b k) := by
      have h := congrArg Subtype.val (B.sum_repr' ⟨Φ ⟨c, hc⟩, ⟨_, rfl⟩⟩)
      simp only [map_sum, map_smul, hb]
      rw [Submodule.coe_sum] at h
      refine h.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [Submodule.coe_smul, Submodule.coe_inner, real_inner_comm]
    have h2 := congrArg Subtype.val (hinj h1)
    rw [Submodule.coe_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, hinner]

end Manifold.FrameHodge

end
