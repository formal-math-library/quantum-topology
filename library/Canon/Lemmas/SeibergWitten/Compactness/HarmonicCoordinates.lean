/-
The coordinates of a one-form of class `L²_1` in a basis of the harmonic forms.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.CubeLinearization

/-!
# Harmonic coordinates of a one-form

The pairings with a basis of the harmonic forms are continuous linear coordinates on one-forms of
class `L²_1`, and they vanish on no closed and co-closed such form but `0`.

## Main results

* `SeibergWitten.exists_harmonicCoordinates`: the coordinates.
* `SeibergWitten.exists_mem_harmonicForms_of_closed_coclosed_jet`: regularity of harmonic forms.
* `SeibergWitten.eq_zero_of_harmonicCoordinates_eq_zero`: separation.
* `SeibergWitten.harmonicCoordinates_add_sum`: adding a combination of the basis translates them.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module Filter
open Manifold.FrameHodge

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {n : ℕ} {h : Fin n → M → Fin 3 → ℝ}

omit [T2Space M] in
/-- **The coordinates**: the pairings with smooth harmonic forms. -/
theorem exists_harmonicCoordinates (hh : ∀ k, h k ∈ harmonicForms he) :
    ∃ π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ),
      ∀ J k, π J k = ∫ x, ∑ i, (J.1 x).1 i * h k x i ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hc : ∀ k, Continuous (h k) := fun k =>
    (contMDiff_and_signature_eq_zero (hh k)).1.continuous
  choose T hT using fun k =>
    Manifold.SobolevEmbedding.exists_coefficientLp (ν := frameVolume e)
      (A := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun J : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) => ∑ i, J.1 i * h k x i
          map_add' := fun J K => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun r J => by simp [Finset.mul_sum, mul_assoc] })
      (Manifold.SobolevEmbedding.continuous_toContinuousLinearMap fun J => by
        have := hc k
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
        fun_prop)
  set one : Lp ℝ 2 (frameVolume e) := (memLp_const (1 : ℝ)).toLp fun _ => (1 : ℝ)
  refine ⟨ContinuousLinearMap.pi fun k => (innerSL ℝ one).comp
    ((T k).comp (frameSobolevJets (Fin 3 → ℝ) he).subtypeL), fun J k => ?_⟩
  change ⟪one, T k J.1⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hT k J.1, (memLp_const (1 : ℝ)).coeFn_toLp (μ := frameVolume e)] with x h1 h2
  rw [h1, h2]
  simp

/-- **A closed and co-closed one-form of class `L²_1` is harmonic**, up to a null set. -/
theorem exists_mem_harmonicForms_of_closed_coclosed_jet
    {J : ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0)
    (hcurl : ∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2)
      - (J.1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0) :
    ∃ b ∈ harmonicForms he, ∀ᵐ x ∂frameVolume e, (J.1 x).1 = b x := by
  obtain ⟨Q, hQ⟩ := Manifold.SobolevEmbedding.exists_jetComp he imQCLM
  have hm : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).comp_memLp' (Lp.memLp J.1)
  refine exists_mem_harmonicForms_ae_eq he hm fun φ hφ => ?_
  have hsym := integral_inner_signatureAt he (Q J) hφ
  have hv : ∫ x, ⟪signatureAt he x ((Q J).1 x), φ x⟫ ∂frameVolume e = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hQ J, hdiv, hcurl] with x hx hd hk
    have hz : signatureAt he x ((Q J).1 x) = 0 := by
      rw [hx, ← mk_coord (signatureAt he x _), ← mk_coord 0]
      congr 1
      · rw [reCoord_signatureAt, map_zero]
        simp only [imCoord_imQCLM, hd, neg_zero]
      · funext k
        rw [imCoord_signatureAt, map_zero]
        simpa only [imCoord_imQCLM, reCoord_imQCLM, zero_add] using hk k
    rw [hz, inner_zero_left, Pi.zero_apply]
  rw [hv] at hsym
  refine (integral_congr_ae ?_).trans hsym.symm
  filter_upwards [hQ J] with x hx
  rw [hx]

/-- **Separation.**  A closed and co-closed one-form of class `L²_1` with vanishing coordinates in
an expanding family of harmonic forms is `0`. -/
theorem eq_zero_of_harmonicCoordinates_eq_zero
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)
    {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}
    (hπ : ∀ J k, π J k = ∫ x, ∑ i, (J.1 x).1 i * h k x i ∂frameVolume e)
    {J : ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0)
    (hcurl : ∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2)
      - (J.1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0)
    (h0 : π J = 0) : J = 0 := by
  obtain ⟨b, hb, hJb⟩ := exists_mem_harmonicForms_of_closed_coclosed_jet hdiv hcurl
  have hb0 : b = 0 := by
    rw [hexp b hb]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : ∫ x, ∑ i, b x i * h k x i ∂frameVolume e = π J k := by
      rw [hπ]
      refine integral_congr_ae ?_
      filter_upwards [hJb] with x hx
      rw [hx]
    rw [hk, h0, Pi.zero_apply, zero_smul]
  exact frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J
    (hJb.mono fun x hx => by simpa [hb0] using hx)

omit [T2Space M] [CompactSpace M] in
/-- The value and derivatives of a sum of a jet and a multiple of another. -/
theorem coeFn_jet_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (J K : ↥(frameSobolevJets V he)) (r : ℝ) :
    ∀ᵐ x ∂frameVolume e, (J + r • K).1 x = J.1 x + r • K.1 x := by
  filter_upwards [Lp.coeFn_add J.1 (r • K.1), Lp.coeFn_smul r K.1] with x h1 h2
  rw [Submodule.coe_add, Submodule.coe_smul, h1, Pi.add_apply, h2, Pi.smul_apply]

/-- Jets with equal values are equal. -/
theorem eq_of_fst_ae_eq {J K : ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hJK : ∀ᵐ x ∂frameVolume e, (J.1 x).1 = (K.1 x).1) : J = K := by
  refine sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_)
  filter_upwards [Lp.coeFn_sub J.1 K.1, hJK] with x h1 h2
  rw [Submodule.coe_sub, h1, Pi.sub_apply, Prod.fst_sub, h2, sub_self]

/-- **Adding a combination of the basis** to a one-form keeps it co-closed and translates its
coordinates. -/
theorem harmonicCoordinates_add_sum (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] (Fin n → ℝ)}
    (hπ : ∀ J k, π J k = ∫ x, ∑ i, (J.1 x).1 i * h k x i ∂frameVolume e)
    (r : ℝ) (l : Fin n → ℝ) {J K : ↥(frameSobolevJets (Fin 3 → ℝ) he)}
    (hK : ∀ᵐ x ∂frameVolume e, (K.1 x).1 = (J.1 x).1 + r • fun i => ∑ k, l k * h k x i) :
    π K = π J + r • l ∧
      ((∀ᵐ x ∂frameVolume e,
          ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
        ∀ᵐ x ∂frameVolume e,
          ∑ i, ((K.1 x).2 i i + frameDivergence he i x * (K.1 x).1 i) = 0) := by
  set b : M → Fin 3 → ℝ := fun x i => ∑ k, l k * h k x i with hbdef
  have hb : b ∈ harmonicForms he := by
    have heq : b = ∑ k, l k • h k := by
      funext x i
      simp [hbdef, Finset.sum_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hh k)
  obtain ⟨hbs, -, hbd⟩ := (mem_harmonicForms he).1 hb
  set S := smoothJet he hbs with hSdef
  have hS : ∀ᵐ x ∂frameVolume e, S.1 x = (b x, fun i => frameDeriv e i b x) :=
    coeFn_smoothJet he hbs
  have hKJ : K = J + r • S := eq_of_fst_ae_eq (by
    filter_upwards [hK, coeFn_jet_add_smul J S r, hS] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl)
  refine ⟨?_, fun hJ => ?_⟩
  · have hSk : π S = l := funext fun k => by
      have := isLocallyFiniteMeasure_frameVolume he
      have hint : ∀ m, Integrable (fun x => ∑ i, h m x i * h k x i) (frameVolume e) := fun m =>
        (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp (contMDiff_and_signature_eq_zero (hh m)).1.continuous).mul
            ((continuous_apply i).comp
              (contMDiff_and_signature_eq_zero (hh k)).1.continuous)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [hπ, integral_congr_ae (g := fun x => ∑ m, l m * ∑ i, h m x i * h k x i)
        (hS.mono fun x hx => by
          simp only [hx, hbdef, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp only [mul_assoc]),
        integral_finsetSum _ fun m _ => (hint m).const_mul (l m)]
      simp [integral_const_mul, horth]
    rw [hKJ, map_add, map_smul, hSk]
  · filter_upwards [hJ, coeFn_jet_add_smul J S r, hS] with x h1 h2 h3
    have h4 : ∑ i, (frameDeriv e i b x i + frameDivergence he i x * b x i) = 0 := by
      have h5 := hbd x
      simp only [codifferential, neg_eq_zero] at h5
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h5
      exact congrArg (· + frameDivergence he i x * b x i)
        (frameDeriv_clm_apply e i (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)
          ((hbs x).mdifferentiableAt (by simp))).symm
    rw [hKJ, h2, h3]
    have hsplit : ∑ i, (((J.1 x) + r • (b x, fun i => frameDeriv e i b x)).2 i i
        + frameDivergence he i x * ((J.1 x) + r • (b x, fun i => frameDeriv e i b x)).1 i) =
        (∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i))
          + r * ∑ i, (frameDeriv e i b x i + frameDivergence he i x * b x i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, h1, h4, mul_zero, add_zero]

end SeibergWitten

end
