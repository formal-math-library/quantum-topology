/-
The parity of the flow of operators on triples which are complex linear up to the scaling of the
function.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.Lemmas.SpectralFlow.SpectralGap.Congruence

/-!
# Even flow of operators on triples

The scaling `D_c (φ, b, f) = (φ, b, c f)` is self-adjoint and invertible for `c ≠ 0`, so along
`c ∈ [1/2, 1]` it gives a path of congruences between a self-adjoint operator on triples `T` and
`D T D` for `D = D_{1/2}`.  If the pointwise formula of `D T D` commutes with a field of complex
structures of the triples at almost every point, as for the linearised monopole operators of the
twisted solid torus at configurations without part `β`, the flow is even: the sign of such a path
is one, whatever the degrees of its ends.

## Main results

* `SeibergWitten.Cylinder.even_segmentFlow_of_halved`: the flow is even.
* `SeibergWitten.Cylinder.even_segmentFlow_of_halved_const`: the case of one complex structure.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory ContinuousLinearMap

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- The scaling of the function on Euclidean triples. -/
def tripleScale (c : ℝ) : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction c ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

@[simp] theorem tripleScale_tripleEquiv (c : ℝ) (v : V₈) :
    tripleScale c (tripleEquiv v) = tripleEquiv (scaleFunction c v) := by
  simp [tripleScale]

/-- The scaling is symmetric. -/
theorem inner_tripleScale (c : ℝ) (p q : TripleSpace) :
    ⟪tripleScale c p, q⟫ = ⟪p, tripleScale c q⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective q
  simp [inner_tripleEquiv 0, mul_comm, mul_left_comm]

/-- Down to the factor one half the scaling loses at most a factor two. -/
theorem norm_le_two_mul_norm_tripleScale {c : ℝ} (hc : 2⁻¹ ≤ c) (p : TripleSpace) :
    ‖p‖ ≤ 2 * ‖tripleScale c p‖ := by
  obtain ⟨⟨φ, b, f⟩, rfl⟩ := tripleEquiv.surjective p
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, tripleScale_tripleEquiv, inner_tripleEquiv 0, inner_tripleEquiv 0]
  simp only [scaleFunction_apply, spinorInner, dotProduct, Fin.sum_univ_three]
  have hf := mul_le_mul_of_nonneg_right (show 1 ≤ 4 * (c * c) by nlinarith) (mul_self_nonneg f)
  have h1 : 0 ≤ φ.re * φ.re + φ.imI * φ.imI + φ.imJ * φ.imJ + φ.imK * φ.imK := by
    nlinarith [sq_nonneg φ.re, sq_nonneg φ.imI, sq_nonneg φ.imJ, sq_nonneg φ.imK]
  simp
  nlinarith [mul_self_nonneg (b 0), mul_self_nonneg (b 1), mul_self_nonneg (b 2)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The map of jets induced by a continuous linear map `L` of the values: it applies `L` to the
function and to its weak derivatives. -/
private def frameSobolevJetsMap (he : IsLocalFrameOn I E ∞ e univ) (L : V₈ →L[ℝ] V₈) :
    ↥(frameSobolevJets V₈ he) →ₗ[ℝ] ↥(frameSobolevJets V₈ he) :=
  LinearMap.codRestrict (frameSobolevJets V₈ he)
    ((ContinuousLinearMap.compLpₗ 2 (frameVolume e)
      (L.prodMap (ContinuousLinearMap.pi fun i : Fin 3 => L ∘L ContinuousLinearMap.proj i))).comp
        (frameSobolevJets V₈ he).subtype)
    (fun J i => by
      have h := ContinuousLinearMap.coeFn_compLp
        (L.prodMap (ContinuousLinearMap.pi fun i : Fin 3 => L ∘L ContinuousLinearMap.proj i)) J.1
      refine ((J.2 i).clm_comp L).congr ?_ ?_
      · filter_upwards [h] with x hx
        exact (congrArg Prod.fst hx).symm
      · filter_upwards [h] with x hx
        exact (congrFun (congrArg Prod.snd hx) i).symm)

/-- The values of the image of a jet under `frameSobolevJetsMap`. -/
private theorem frameSobolevJetsMap_ae (he : IsLocalFrameOn I E ∞ e univ) (L : V₈ →L[ℝ] V₈)
    (J : ↥(frameSobolevJets V₈ he)) :
    ∀ᵐ x ∂frameVolume e,
      (frameSobolevJetsMap he L J).1 x = (L (J.1 x).1, fun i => L ((J.1 x).2 i)) :=
  ContinuousLinearMap.coeFn_compLp
    (L.prodMap (ContinuousLinearMap.pi fun i : Fin 3 => L ∘L ContinuousLinearMap.proj i)) J.1

/-- A map of the values as a bounded map of the jets. -/
def jetsMapL (he : IsLocalFrameOn I E ∞ e univ) (L : V₈ →L[ℝ] V₈) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) :=
  ⟨frameSobolevJetsMap he L, Continuous.subtype_mk
    (((L.prodMap (ContinuousLinearMap.pi fun i : Fin 3 => L ∘L ContinuousLinearMap.proj i)).compLpL
      2 (frameVolume e)).continuous.comp continuous_subtype_val) _⟩

/-- The scaling of the function on jets, affine in the factor. -/
def jetScale (he : IsLocalFrameOn I E ∞ e univ) (c : ℝ) :
    ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) :=
  jetsMapL he (scaleFunction 0) +
    c • (ContinuousLinearMap.id ℝ _ - jetsMapL he (scaleFunction 0))

/-- The scaling of the function on square integrable triples, affine in the factor. -/
def lpScale (μ : Measure M) (c : ℝ) : Lp TripleSpace 2 μ →L[ℝ] Lp TripleSpace 2 μ :=
  (tripleScale 0).compLpL 2 μ + c • (ContinuousLinearMap.id ℝ _ - (tripleScale 0).compLpL 2 μ)

variable {he : IsLocalFrameOn I E ∞ e univ}

/-- The scaling on jets is pointwise. -/
theorem coeFn_jetScale (c : ℝ) (J : ↥(frameSobolevJets V₈ he)) :
    ∀ᵐ x ∂frameVolume e, (jetScale he c J).1 x =
      (scaleFunction c (J.1 x).1, fun i => scaleFunction c ((J.1 x).2 i)) := by
  set P := jetsMapL he (scaleFunction 0)
  have hd : (jetScale he c J).1 = (P J).1 + c • (J.1 - (P J).1) := rfl
  filter_upwards [frameSobolevJetsMap_ae he (scaleFunction 0) J,
    Lp.coeFn_add (P J).1 (c • (J.1 - (P J).1)), Lp.coeFn_smul c (J.1 - (P J).1),
    Lp.coeFn_sub J.1 (P J).1] with x h1 h2 h3 h4
  have h1' : (P J).1 x = _ := h1
  rw [hd, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.sub_apply, h1']
  refine Prod.ext ?_ (funext fun i => ?_) <;>
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

omit [TopologicalSpace M] [BorelSpace M] in
/-- The scaling on square integrable triples is pointwise. -/
theorem coeFn_lpScale {μ : Measure M} (c : ℝ) (v : Lp TripleSpace 2 μ) :
    ∀ᵐ x ∂μ, lpScale μ c v x = tripleScale c (v x) := by
  set Q := (tripleScale 0).compLpL 2 μ
  have hd : lpScale μ c v = Q v + c • (v - Q v) := rfl
  filter_upwards [(tripleScale 0).coeFn_compLp v, Lp.coeFn_add (Q v) (c • (v - Q v)),
    Lp.coeFn_smul c (v - Q v), Lp.coeFn_sub v (Q v)] with x h1 h2 h3 h4
  have h1' : Q v x = _ := h1
  rw [hd, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.sub_apply, h1']
  obtain ⟨w, hw⟩ := tripleEquiv.surjective (v x)
  rw [← hw, tripleScale_tripleEquiv, tripleScale_tripleEquiv, ← map_sub, ← map_smul, ← map_add]
  exact congrArg _ (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

omit [TopologicalSpace M] [BorelSpace M] in
/-- The scaling on square integrable triples is self-adjoint. -/
theorem adjoint_lpScale (μ : Measure M) (c : ℝ) : adjoint (lpScale μ c) = lpScale μ c := by
  refine ((eq_adjoint_iff _ _).2 fun v w => ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpScale c v, coeFn_lpScale c w] with x h1 h2
  rw [h1, h2, inner_tripleScale]

omit [TopologicalSpace M] [BorelSpace M] in
/-- Scalings on square integrable triples compose. -/
theorem lpScale_lpScale {μ : Measure M} {a c : ℝ} (h : a * c = 1) (v : Lp TripleSpace 2 μ) :
    lpScale μ a (lpScale μ c v) = v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpScale a (lpScale μ c v), coeFn_lpScale c v] with x h1 h2
  obtain ⟨w, hw⟩ := tripleEquiv.surjective (v x)
  rw [h1, h2, ← hw, tripleScale_tripleEquiv, tripleScale_tripleEquiv]
  simp [← mul_assoc, h]

/-- Scalings on jets compose. -/
theorem jetScale_jetScale {a c : ℝ} (h : a * c = 1) (J : ↥(frameSobolevJets V₈ he)) :
    jetScale he a (jetScale he c J) = J := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_jetScale a (jetScale he c J), coeFn_jetScale c J] with x h1 h2
  rw [h1, h2]
  refine Prod.ext ?_ (funext fun i => ?_) <;> simp [← mul_assoc, h]

/-- The inclusion commutes with the scalings. -/
theorem tripleIncl_jetScale (c : ℝ) (J : ↥(frameSobolevJets V₈ he)) :
    tripleIncl he (jetScale he c J) = lpScale (frameVolume e) c (tripleIncl he J) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleIncl he (jetScale he c J), coeFn_tripleIncl he J,
    coeFn_jetScale c J, coeFn_lpScale c (tripleIncl he J)] with x h1 h2 h3 h4
  rw [h1, h3, h4, h2, tripleScale_tripleEquiv]

/-- The operator congruent by the halving, pointwise. -/
theorem coeFn_congruence_halved
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {σ : M → V₈ × (Fin 3 → V₈) → V₈}
    (hσ : ∀ J, T J =ᵐ[frameVolume e] fun x => tripleEquiv (σ x (J.1 x)))
    (a : ↥(frameSobolevJets V₈ he)) :
    SpectralFlow.CompactResolvent.congruence T (lpScale (frameVolume e) (1 - 1 / 2))
        (jetScale he (1 - 1 / 2)) a =ᵐ[frameVolume e] fun z => tripleEquiv (scaleFunction 2⁻¹
      (σ z (scaleFunction 2⁻¹ (a.1 z).1, fun i => scaleFunction 2⁻¹ ((a.1 z).2 i)))) := by
  have h : SpectralFlow.CompactResolvent.congruence T (lpScale (frameVolume e) (1 - 1 / 2))
      (jetScale he (1 - 1 / 2)) a = lpScale (frameVolume e) 2⁻¹ (T (jetScale he 2⁻¹ a)) := by
    rw [SpectralFlow.CompactResolvent.congruence, adjoint_lpScale,
      show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num]
    rfl
  rw [h]
  filter_upwards [coeFn_lpScale 2⁻¹ (T (jetScale he 2⁻¹ a)), hσ (jetScale he 2⁻¹ a),
    coeFn_jetScale 2⁻¹ a] with z h1 h2 h3
  rw [h1, h2, tripleScale_tripleEquiv, h3]

/-- A field of maps which commutes with the halved formula commutes with the congruent
operator. -/
theorem congruence_halved_comm
    {T : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {σ : M → V₈ × (Fin 3 → V₈) → V₈}
    (hσ : ∀ J, T J =ᵐ[frameVolume e] fun x => tripleEquiv (σ x (J.1 x)))
    {K : M → V₈ →L[ℝ] V₈} (KX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he))
    {κ : M → V₈ × (Fin 3 → V₈) → V₈ × (Fin 3 → V₈)}
    (hKX : ∀ a, ∀ᵐ x ∂frameVolume e, (KX a).1 x = κ x (a.1 x))
    (KL : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
    (hKL : ∀ v, KL v =ᵐ[frameVolume e] fun x => tripleEquiv (K x (tripleEquiv.symm (v x))))
    (hcomm : ∀ᵐ x ∂frameVolume e, ∀ J : V₈ × (Fin 3 → V₈),
      scaleFunction 2⁻¹
          (σ x (scaleFunction 2⁻¹ (κ x J).1, fun i => scaleFunction 2⁻¹ ((κ x J).2 i))) =
        K x (scaleFunction 2⁻¹
          (σ x (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i)))))
    (a : ↥(frameSobolevJets V₈ he)) :
    SpectralFlow.CompactResolvent.congruence T (lpScale (frameVolume e) (1 - 1 / 2))
        (jetScale he (1 - 1 / 2)) (KX a) =
      KL (SpectralFlow.CompactResolvent.congruence T (lpScale (frameVolume e) (1 - 1 / 2))
          (jetScale he (1 - 1 / 2)) a) := by
  set D := SpectralFlow.CompactResolvent.congruence T (lpScale (frameVolume e) (1 - 1 / 2))
    (jetScale he (1 - 1 / 2))
  refine Lp.ext ?_
  filter_upwards [coeFn_congruence_halved hσ (KX a), coeFn_congruence_halved hσ a, hKX a, hcomm,
    hKL (D a)] with z h1 h2 h3 h4 h5
  rw [h1, h5, h2, h3, h4 (a.1 z), tripleEquiv.symm_apply_apply]

variable [CompleteSpace ↥(frameSobolevJets V₈ he)] {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {S : Y → ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {C : Set Y} (hC : Convex ℝ C) (hS : ContinuousOn S C) {g : ℝ} (hg : 0 < g)
  (hgap : ∀ p ∈ C, SpectralFlow.GapResolvent (tripleIncl he) (S p) g)
  {σ : Y → M → V₈ × (Fin 3 → V₈) → V₈}
  (hσ : ∀ p ∈ C, ∀ J, S p J =ᵐ[frameVolume e] fun x => tripleEquiv (σ p x (J.1 x)))

include hC hS hg hgap hσ

/-- **Even flow.**  A family of operators on triples with gap, given by pointwise formulas whose
halved versions commute at almost every point with a field `K` of complex structures of the
triples, which acts on `L²` by `KL` and on the jets by `KX` with the pointwise formula `κ`. -/
theorem even_segmentFlow_of_halved (K : M → V₈ →L[ℝ] V₈)
    (hK : ∀ᵐ x ∂frameVolume e, ∀ v, K x (K x v) = -v)
    (KL : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
    (hKL : ∀ v, KL v =ᵐ[frameVolume e] fun x => tripleEquiv (K x (tripleEquiv.symm (v x))))
    (KX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he))
    {κ : M → V₈ × (Fin 3 → V₈) → V₈ × (Fin 3 → V₈)}
    (hKX : ∀ a, ∀ᵐ x ∂frameVolume e, (KX a).1 x = κ x (a.1 x))
    (hκ : ∀ᵐ x ∂frameVolume e, ∀ J, (κ x J).1 = K x J.1)
    (hcomm : ∀ p ∈ C, ∀ᵐ x ∂frameVolume e, ∀ J : V₈ × (Fin 3 → V₈),
      scaleFunction 2⁻¹
          (σ p x (scaleFunction 2⁻¹ (κ x J).1, fun i => scaleFunction 2⁻¹ ((κ x J).2 i))) =
        K x (scaleFunction 2⁻¹
          (σ p x (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i)))))
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    Even (SpectralFlow.segmentFlow (tripleIncl he) S x y) := by
  have hpos : ∀ θ ∈ Icc (0 : ℝ) 1, 2⁻¹ ≤ 1 - θ / 2 := fun θ hθ => by linarith [hθ.2]
  refine SpectralFlow.GapResolvent.even_segmentFlow_of_congruence hC hS hg hgap
    (fun θ => lpScale (frameVolume e) (1 - θ / 2)) (fun θ => jetScale he (1 - θ / 2))
    (continuousOn_const.add
      ((continuousOn_const.sub (continuousOn_id.div_const 2)).smul continuousOn_const))
    (continuousOn_const.add
      ((continuousOn_const.sub (continuousOn_id.div_const 2)).smul continuousOn_const))
    (by simp [lpScale]) (by simp [jetScale])
    (fun θ hθ => ?_) (fun θ _ a => tripleIncl_jetScale _ a) two_pos (fun θ hθ v => ?_) hx hy
    KL (fun v => ?_) KX (fun a => ?_) fun t ht a => ?_
  · have h0 : (1 - θ / 2) ≠ 0 := by linarith [hpos θ hθ]
    exact ⟨Function.bijective_iff_has_inverse.2 ⟨lpScale _ (1 - θ / 2)⁻¹,
        lpScale_lpScale (inv_mul_cancel₀ h0), lpScale_lpScale (mul_inv_cancel₀ h0)⟩,
      Function.bijective_iff_has_inverse.2 ⟨jetScale he (1 - θ / 2)⁻¹,
        jetScale_jetScale (inv_mul_cancel₀ h0), jetScale_jetScale (mul_inv_cancel₀ h0)⟩⟩
  · refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_lpScale (1 - θ / 2) v] with z hz
    rw [hz]
    exact norm_le_two_mul_norm_tripleScale (hpos θ hθ) _
  · refine Lp.ext ?_
    filter_upwards [hKL (KL v), hKL v, Lp.coeFn_neg v, hK] with z h1 h2 h3 h4
    rw [h1, h2, h3, Pi.neg_apply, tripleEquiv.symm_apply_apply, h4, map_neg,
      tripleEquiv.apply_symm_apply]
  · refine Lp.ext ?_
    filter_upwards [coeFn_tripleIncl he (KX a), coeFn_tripleIncl he a, hKX a, hκ,
      hKL (tripleIncl he a)] with z h1 h2 h3 h4 h5
    rw [h1, h3, h4, h5, h2, tripleEquiv.symm_apply_apply]
  · exact congruence_halved_comm (hσ _ (hC.lineMap_mem hx hy ht)) KX hKX KL hKL
      (hcomm _ (hC.lineMap_mem hx hy ht)) a

/-- Even flow for one complex structure of the triples. -/
theorem even_segmentFlow_of_halved_const (K : V₈ →L[ℝ] V₈) (hK : ∀ v, K (K v) = -v)
    (hcomm : ∀ p ∈ C, ∀ᵐ x ∂frameVolume e, ∀ J : V₈ × (Fin 3 → V₈),
      scaleFunction 2⁻¹
          (σ p x (scaleFunction 2⁻¹ (K J.1), fun i => scaleFunction 2⁻¹ (K (J.2 i)))) =
        K (scaleFunction 2⁻¹
          (σ p x (scaleFunction 2⁻¹ J.1, fun i => scaleFunction 2⁻¹ (J.2 i)))))
    {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    Even (SpectralFlow.segmentFlow (tripleIncl he) S x y) := by
  set K' : TripleSpace →L[ℝ] TripleSpace :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L K ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
    with hK'def
  refine even_segmentFlow_of_halved hC hS hg hgap hσ (fun _ => K) ?_
    (K'.compLpL 2 (frameVolume e) : _ →L[ℝ] _).toLinearMap (fun v => ?_)
    (frameSobolevJetsMap he K)
    (κ := fun _ J => (K J.1, fun i => K (J.2 i))) (fun a => ?_) ?_ hcomm hx hy
  · exact ae_of_all _ fun _ => hK
  · filter_upwards [K'.coeFn_compLpL v] with z hz
    rw [ContinuousLinearMap.coe_coe, hz]
    rfl
  · exact frameSobolevJetsMap_ae he K a
  · exact ae_of_all _ fun _ _ => rfl

end SeibergWitten.Cylinder

end
