/-
The operators with turn defect on two manifolds with a common piece.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Cylinder.EndFredholm
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.MonopoleMap.Operator
import Canon.Lemmas.SeibergWitten.TurnDefect.Identification
import Canon.Lemmas.SeibergWitten.TurnDefect.SwapMap

/-!
# Commutators with the exchange of triples

Where two framed manifolds have a common piece and the fields correspond there, the operators with
turn defect at configurations vanishing on the piece commute with multiplications by functions and with the transport of cut off
triples up to terms which factor through square integrable triples.  The transport leaves, beside
the derivative of the cut-off, the shift of the connection by the rotation between the frames.

## Main results

* `SeibergWitten.scaledSymbol_cut`: a product with a function.
* `SeibergWitten.IsFrameOverlap.turnDefect_eq`: the defects.
* `SeibergWitten.exists_commutator_scalingMap`: multiplications.
* `SeibergWitten.IsFrameOverlap.exists_commutator_overlapMap`: the transport.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory Module SeibergWitten.Cylinder
  Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- The principal part of the scaled operator. -/
private theorem scaledSymbol_zero_single (u : (x : M) → TangentSpace I x) (x : M) (i : Fin 3)
    (v : V₈) : scaledSymbol he u x 0 (0, Pi.single i v) = tripleClifford i v := by
  have hs : (fun k => scaleFunction 2⁻¹ ((Pi.single i v : Fin 3 → V₈) k)) =
      Pi.single i (scaleFunction 2⁻¹ v) := funext fun k =>
    Pi.apply_single (fun _ => scaleFunction 2⁻¹) (fun _ => map_zero _) i v k
  have h := linearizationSymbol_principal he u x 0 0 i (scaleFunction 2⁻¹ v)
  unfold scaledSymbol
  simp only [map_zero]
  rw [hs]
  refine (congrArg (scaleFunction 2⁻¹)
    ((ContinuousLinearEquiv.symm_apply_apply tripleEquiv _).symm.trans
      (congrArg tripleEquiv.symm h))).trans ?_
  simp [doubleFunction, frameClifford]

/-- **The operator on a product with a function** is the product and a term of order zero. -/
theorem scaledSymbol_cut (u : (x : M) → TangentSpace I x) (x : M) (c : ℝ) (d : Fin 3 → ℝ)
    (J : V₈ × (Fin 3 → V₈)) :
    scaledSymbol he u x 0 (c • J.1, fun i => c • J.2 i + d i • J.1) =
      c • scaledSymbol he u x 0 J + ∑ i, d i • tripleClifford i J.1 := by
  have hadd : ∀ K K', scaledSymbol he u x 0 (K + K') =
      scaledSymbol he u x 0 K + scaledSymbol he u x 0 K' := fun K K' => by
    unfold scaledSymbol
    rw [← map_add, ← linearizationSymbol_add]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
    rfl
  have hsmul : ∀ (a : ℝ) K, scaledSymbol he u x 0 (a • K) = a • scaledSymbol he u x 0 K :=
    fun a K => by
      unfold scaledSymbol
      rw [← map_smul, ← linearizationSymbol_smul]
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul]
      rfl
  have hJ : ((c • J.1, fun i => c • J.2 i + d i • J.1) : V₈ × (Fin 3 → V₈)) =
      c • J + ((d 0 • (0, Pi.single 0 J.1)) + d 1 • (0, Pi.single 1 J.1) +
        d 2 • (0, Pi.single 2 J.1)) := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    fin_cases i <;> simp
  rw [hJ, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul]
  simp only [scaledSymbol_zero_single, Fin.sum_univ_three]

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [MeasurableSpace S]
  [BorelSpace S] [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S]
  {e : Fin 3 → (y : M) → TangentSpace I y} {e' : Fin 3 → (y : N) → TangentSpace I y}
  {f f' : Fin 3 → (x : S) → TangentSpace I x}
  {j : OpenPartialHomeomorph S M} {j' : OpenPartialHomeomorph S N}
  {hf' : IsLocalFrameOn I E ∞ f' univ}
  {u : (y : M) → TangentSpace I y} {u' : (y : N) → TangentSpace I y}
  {q : M → Fin 3 → ℝ} {q' : N → Fin 3 → ℝ}

omit [MeasurableSpace N] [BorelSpace N] [SigmaCompactSpace N] [MeasurableSpace S] [BorelSpace S]
  [T2Space S] [SigmaCompactSpace S] in
/-- A function of compact support on an open piece, extended by zero, is continuous. -/
private theorem continuous_indicator_comp_symm {W : Type*} [NormedAddCommGroup W] {g : S → W}
    (hg : Continuous g) (hc : HasCompactSupport g) (k : OpenPartialHomeomorph S N)
    (hs : k.source = univ) : Continuous (k.target.indicator fun y => g (k.symm y)) := by
  have hK : IsCompact (k '' tsupport g) :=
    hc.image_of_continuousOn (k.continuousOn.mono (hs ▸ subset_univ _))
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ k.target
  · refine ((hg.continuousAt.comp
      (k.continuousOn_symm.continuousAt (k.open_target.mem_nhds hy)))).congr ?_
    filter_upwards [k.open_target.mem_nhds hy] with z hz
    exact (indicator_of_mem hz _).symm
  · refine (continuousAt_const (y := (0 : W))).congr ?_
    have hy' : y ∉ k '' tsupport g := fun ⟨x, _, hx⟩ => hy (hx ▸ k.map_source (hs ▸ mem_univ x))
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy'] with z hz
    by_cases hzt : z ∈ k.target
    · rw [indicator_of_mem hzt]
      exact (image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, k.right_inv hzt⟩).symm
    · exact (indicator_of_notMem hzt _).symm

/-- A continuous field of maps which vanishes off a compact set acts on square integrable
functions. -/
private theorem exists_fieldLp_of_eq_zero {X V W : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] (ν : Measure X) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {A : X → V →L[ℝ] W}
    (hA : Continuous A) {K : Set X} [T2Space X] (hK : IsCompact K) (h0 : ∀ y ∉ K, A y = 0) :
    ∃ T : Lp V 2 ν →L[ℝ] Lp W 2 ν, ∀ w, T w =ᵐ[ν] fun y => A y (w y) := by
  obtain ⟨c, hc⟩ := (HasCompactSupport.intro hK h0).exists_bound_of_continuous hA
  exact exists_transportLp_of_norm_le (C := 1) (by rw [one_smul]) hA hc

/-- Such a field is compact on jets. -/
private theorem exists_compactCoefficient (he' : IsLocalFrameOn I E ∞ e' univ)
    {A : N → TripleSpace →L[ℝ] TripleSpace}
    (hA : Continuous A) {K : Set N} (hK : IsCompact K) (h0 : ∀ y ∉ K, A y = 0) :
    ∃ T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e'),
      (∀ w, T w =ᵐ[frameVolume e'] fun y => A y (w y)) ∧
        IsCompactOperator (T ∘L tripleIncl he') := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact H N
  obtain ⟨C, hC, hKC, -⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    hK.isClosed hKC
  have hθc : HasCompactSupport θ := HasCompactSupport.intro hC hθ0
  have hθb : IsBoundedCutoff e' θ :=
    isBoundedCutoff_of_hasCompactSupport (he := he') θ.contMDiff hθc
  obtain ⟨T, hT⟩ := exists_fieldLp_of_eq_zero (V := TripleSpace) (W := TripleSpace)
    (frameVolume e') hA hK h0
  refine ⟨T, hT, ?_⟩
  have heq : T ∘L tripleIncl he' = T ∘L (tripleIncl he' ∘L jetSmul he' hθb) := by
    refine ContinuousLinearMap.ext fun J => Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [hT (tripleIncl he' J), hT (tripleIncl he' (jetSmul he' hθb J)),
      coeFn_tripleIncl he' J, coeFn_tripleIncl he' (jetSmul he' hθb J),
      coeFn_jetSmul he' hθb J] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    by_cases hx : x ∈ K
    · rw [hθ1.self_of_nhdsSet x hx, one_smul]
    · rw [h0 x hx, _root_.zero_apply, _root_.zero_apply]
  rw [heq]
  exact (isCompactOperator_tripleIncl_jetSmul (he := he') hθb hθc).clm_comp T

/-- A combination with continuous coefficients of fixed vectors is continuous. -/
private theorem continuous_sum_smul {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {d : Fin 3 → X → ℝ} (hd : ∀ i, Continuous (d i)) (F : Fin 3 → W) :
    Continuous fun y => ∑ i, d i y • F i :=
  continuous_finsetSum _ fun i _ => (hd i).smul continuous_const

/-- Without coefficients there is no term. -/
private theorem sum_smul_frameClifford_eq_zero {d : Fin 3 → ℝ} (h : ∀ i, d i = 0) :
    (∑ i, d i • frameClifford i) = (0 : TripleSpace →L[ℝ] TripleSpace) :=
  ContinuousLinearMap.ext fun v => by simp [h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [IsManifold I ∞ S] [MeasurableSpace S]
  [BorelSpace S] [BoundarylessManifold I S] [SigmaCompactSpace S] [IsManifold I ∞ M] [T2Space S] in
/-- The support of the extended cut-off is the image of that of the cut-off. -/
private theorem tsupport_subset_image {χ : S → ℝ} {δ : ℝ} {χM : M → ℝ}
    (hM : IsSharedCutoff e j δ χ χM) (hs : j.source = univ) (hc : HasCompactSupport χ) :
    tsupport χM ⊆ j '' tsupport χ :=
  closure_minimal (fun y hy => by
      have hyt : y ∈ j.target := hM.tsupport_subset' (subset_tsupport _ hy)
      exact ⟨_, subset_tsupport χ fun h0 => hy (by rw [← hM.apply_symm hyt]; exact h0),
        j.right_inv hyt⟩)
    (hc.image_of_continuousOn (j.continuousOn.mono (hs ▸ subset_univ _))).isClosed

namespace IsFrameOverlap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace S]
  [BorelSpace S] [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S] in
/-- The field of the piece with the components of the direction. -/
private theorem exists_pieceField (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
    (hdir : ∀ x, direction he u (j x) = frameMatrix hf' f x *ᵥ direction he' u' (j' x)) :
    ∃ w : (x : S) → TangentSpace I x,
      (ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I S)) ∧ ∀ x, w x ≠ 0) ∧
      (∀ x, direction hf' w x = direction he' u' (j' x)) ∧
      ∀ x, direction hf w x = direction he u (j x) := by
  set n := fun x => direction he' u' (j' x) with hn
  have hns : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n :=
    (contMDiff_direction he' u' hu'.1 hu'.2).comp
      (contMDiffOn_univ.1 (h.source_eq' ▸ h.identification'.contMDiffOn))
  have hn1 : ∀ x, n x ⬝ᵥ n x = 1 := fun x => dotProduct_direction_self he' u' (hu'.2 _)
  set w : (x : S) → TangentSpace I x := fun x => ∑ k, n x k • f' k x with hw
  have hc : ∀ x i, hf'.coeff i x (w x) = n x i := fun x i => by
    simp [hw, map_sum, hf'.coeff_self (mem_univ x)]
  have h' : ∀ x, direction hf' w x = n x := fun x => by
    unfold direction
    simp only [hc]
    rw [show ∑ k, n x k ^ 2 = 1 by rw [← hn1 x]; simp [dotProduct, sq], Real.sqrt_one, inv_one,
      one_smul]
  refine ⟨w, ⟨ContMDiff.sum_section fun k _ => (contMDiff_pi_space.1 hns k).smul_section
    (contMDiff_totalSpace_of_isLocalFrameOn hf' k), fun x hx => ?_⟩, h', fun x => ?_⟩
  · have h0 : ∀ i, n x i = 0 := fun i => by rw [← hc x i, hx, map_zero]
    have := hn1 x
    simp [dotProduct, h0] at this
  · rw [direction_eq_mulVec hf' hf (h.orthogonal x), h', hdir x]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- **The defects correspond through the rotation.** -/
theorem turnDefect_eq (h : IsFrameOverlap hf' f e e' j j') (hf : IsLocalFrameOn I E ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q')
    (hq1 : ∀ y, q' y ⬝ᵥ q' y = 1) (hqq : ∀ x, q (j x) = frameMatrix hf' f x *ᵥ q' (j' x))
    (x : S) (v : V₈) :
    turnDefect he q (j x) (tripleRotation (frameMatrix hf' f x) v) =
      tripleRotation (frameMatrix hf' f x) (turnDefect he' q' (j' x) v) := by
  have hs : ∀ y, y ∈ j.source := fun y => h.source_eq ▸ mem_univ y
  have hs' : ∀ y, y ∈ j'.source := fun y => h.source_eq' ▸ mem_univ y
  rw [← turnDefect_of_identification (he' := hf) h.identification (hs x)
      (q' := fun y => frameMatrix hf' f y *ᵥ q' (j' y)) (hq.mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => (hqq y).symm),
    turnDefect_tripleRotation hf' hf h.orthogonal h.det_eq_one (q := fun y => q' (j' y))
      (hq'.comp (contMDiffOn_univ.1 (h.source_eq' ▸ h.identification'.contMDiffOn))) (hq1 _),
    turnDefect_of_identification (he := he') h.identification' (hs' x)
      (q' := fun y => q' (j' y)) (hq'.mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => rfl)]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- The operators with defect correspond through the rotation, up to the shift of the
connection. -/
private theorem operator_eq (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle I M)) ∧ ∀ y, u y ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
    (hdir : ∀ x, direction he u (j x) = frameMatrix hf' f x *ᵥ direction he' u' (j' x))
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q')
    (hq1 : ∀ y, q' y ⬝ᵥ q' y = 1) (hqq : ∀ x, q (j x) = frameMatrix hf' f x *ᵥ q' (j' x)) :
    ∃ β : S → Fin 3 → ℝ, Continuous β ∧ ∀ x J,
      scaledSymbol he u (j x) 0
          (jetTransportAt hf' f (fun z => tripleRotation (frameMatrix hf' f z)) x J) +
          turnDefect he q (j x) (tripleRotation (frameMatrix hf' f x) J.1) =
        tripleRotation (frameMatrix hf' f x)
          (scaledSymbol he' u' (j' x) 0 J + turnDefect he' q' (j' x) J.1 +
            scaleFunction 2⁻¹ (linearizationCross (direction he' u' (j' x))
              ((0 : ℍ[ℝ]), β x) (scaleFunction 2⁻¹ J.1))) := by
  obtain ⟨w, hw, hw', hwd⟩ := h.exists_pieceField hf he he' hu' hdir
  refine ⟨fun x n => frameRotationForm hf' f w n x, continuous_pi fun n =>
    (contMDiff_frameRotationForm hf' hf hw.1 hw.2 n).continuous, fun x J => ?_⟩
  have hs : x ∈ j.source := h.source_eq ▸ mem_univ x
  have hs' : x ∈ j'.source := h.source_eq' ▸ mem_univ x
  have e1 : ∀ K, scaledSymbol he u (j x) 0 K = scaledSymbol hf w x 0 K := fun K => by
    unfold scaledSymbol
    rw [linearizationSymbol_of_identification h.identification hu (fun z _ => hwd z) hs]
  have e2 : scaledSymbol he' u' (j' x) 0 J = scaledSymbol hf' w x 0 J := by
    unfold scaledSymbol
    rw [linearizationSymbol_of_identification h.identification' hu' (fun z _ => hw' z) hs']
  rw [e1, scaledSymbol_tripleRotation hf' hf h.orthogonal h.det_eq_one hw,
    h.turnDefect_eq hf he he' hq hq' hq1 hqq, ← map_add, e2, scaledSymbol_eq_add hf' w, hw']
  congr 1
  abel

end IsFrameOverlap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The operator with defect on a product with a function. -/
private theorem operator_cut (he : IsLocalFrameOn I E ∞ e univ) (y : M) (a : C₇) (c : ℝ)
    (d : Fin 3 → ℝ) (J : V₈ × (Fin 3 → V₈)) :
    tripleEquiv (scaledSymbol he u y a (c • J.1, fun i => c • J.2 i + d i • J.1) +
        turnDefect he q y (c • J.1)) =
      c • tripleEquiv (scaledSymbol he u y a J + turnDefect he q y J.1) +
        (∑ i, d i • frameClifford i) (tripleEquiv J.1) := by
  rw [scaledSymbol_eq_add he u a, scaledSymbol_eq_add he u a J, scaledSymbol_cut]
  simp only [map_add, map_sum, map_smul, smul_add, sum_apply, smul_apply, frameClifford,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, LinearMap.coe_toContinuousLinearMap']
  abel

/-- **A multiplication commutes with the operator** up to a term of order zero, compact on jets
where the function is constant outside a compact set. -/
theorem exists_commutator_scalingMap (he : IsLocalFrameOn I E ∞ e univ) {ρ : M → C₇} {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport fun y => ψ y - 1)
    {A : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hA : ∀ b, A b =ᵐ[frameVolume e] fun y =>
      tripleEquiv (scaledSymbol he u y (ρ y) (b.1 y) + turnDefect he q y (b.1 y).1))
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => ψ y • w y)
    (hPX : ∀ J, ∀ᵐ y ∂frameVolume e, (PX J).1 y =
      (ψ y • (J.1 y).1, fun i => ψ y • (J.1 y).2 i + frameDeriv e i ψ y • (J.1 y).1)) :
    ∃ K : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      IsCompactOperator (K ∘L tripleIncl he) ∧
        ∀ b, A (PX b) = P (A b) + K (tripleIncl he b) := by
  have hd : ∀ i, Continuous (frameDeriv e i ψ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hψ
      (m := ∞) (by exact_mod_cast le_top)
  obtain ⟨K, hK, hKc⟩ := exists_compactCoefficient he
    (A := fun y => ∑ i, frameDeriv e i ψ y • frameClifford i)
    (continuous_sum_smul (W := TripleSpace →L[ℝ] TripleSpace) hd _) hψc fun y hy => by
      have h1 : ψ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := (notMem_tsupport_iff_eventuallyEq.1 hy).mono
        fun z hz => sub_eq_zero.1 hz
      have h0 : ∀ i, frameDeriv e i ψ y = 0 := fun i => by
        unfold frameDeriv
        rw [h1.mfderiv_eq, mfderiv_const]
        rfl
      exact sum_smul_frameClifford_eq_zero h0
  refine ⟨K, hKc, fun b => Lp.ext ?_⟩
  filter_upwards [hA (PX b), hPX b, Lp.coeFn_add (P (A b)) (K (tripleIncl he b)), hP (A b), hA b,
    hK (tripleIncl he b), coeFn_tripleIncl he b] with y a1 a2 a3 a4 a5 a6 a7
  rw [a1, a2, a3, Pi.add_apply, a4, a5, a6, a7, operator_cut]

namespace IsFrameOverlap

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I S] [MeasurableSpace S]
  [BorelSpace S] [T2Space S] [SigmaCompactSpace S] in
/-- The shift of the connection, cut off, as a field of maps of triples on the manifold. -/
private theorem exists_shiftField (h : IsFrameOverlap hf' f e e' j j')
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
    {φ : S → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) {β : S → Fin 3 → ℝ}
    (hβ : Continuous β) :
    ∃ (G : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (b : N → C₇),
      (∀ w, G w =ᵐ[frameVolume e'] fun y => tripleEquiv (scaleFunction 2⁻¹
        (linearizationCross (direction he' u' y) (b y)
          (scaleFunction 2⁻¹ (tripleEquiv.symm (w y)))))) ∧
      IsCompactOperator (G ∘L tripleIncl he') ∧ ∀ x, φ x = 1 → b (j' x) = ((0 : ℍ[ℝ]), β x) := by
  set b : N → C₇ := j'.target.indicator fun y => (fun x => φ x • ((0 : ℍ[ℝ]), β x)) (j'.symm y)
  have hb : Continuous b := continuous_indicator_comp_symm
    (g := fun x => φ x • ((0 : ℍ[ℝ]), β x)) (hφ.smul (continuous_const.prodMk hβ))
    hc.smul_right j' h.source_eq'
  have hK : IsCompact (j' '' tsupport φ) :=
    hc.image_of_continuousOn (j'.continuousOn.mono (h.source_eq' ▸ subset_univ _))
  have hb0 : ∀ y ∉ j' '' tsupport φ, b y = 0 := fun y hy => by
    by_cases hyt : y ∈ j'.target
    · have h0 : φ (j'.symm y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h' => hy ⟨_, h', j'.right_inv hyt⟩
      simp [b, indicator_of_mem hyt, h0]
    · exact indicator_of_notMem hyt _
  obtain ⟨G, hG, hGc⟩ := exists_compactCoefficient he'
    (A := fun y => (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L scaleFunction 2⁻¹ ∘L
      linearizationCross (direction he' u' y) (b y) ∘L scaleFunction 2⁻¹ ∘L
        (tripleEquiv.symm : TripleSpace →L[ℝ] V₈))
    (continuous_const.clm_comp (continuous_const.clm_comp
      (((continuous_linearizationCross_direction he' hu'.1 hu'.2).clm_apply hb).clm_comp
        continuous_const))) hK fun y hy => by simp [hb0 y hy]
  refine ⟨G, b, fun w => ?_, hGc, fun x hx => ?_⟩
  · filter_upwards [hG w] with y hy
    rw [hy]
    rfl
  · have hs : x ∈ j'.source := h.source_eq' ▸ mem_univ x
    simp only [b, indicator_of_mem (j'.map_source hs), j'.left_inv hs, hx, one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Where a function is constant, its derivative does not see a factor which is one there. -/
private theorem sum_deriv_smul_of_one (χM : M → ℝ) {φM : M → ℝ} (y : M)
    (h : y ∈ tsupport χM → φM y = 1) (v : TripleSpace) :
    (∑ i, frameDeriv e i χM y • frameClifford i) v =
      (∑ i, frameDeriv e i χM y • frameClifford i) (φM y • v) := by
  by_cases hy : y ∈ tsupport χM
  · rw [h hy, one_smul]
  · simp [frameDeriv_eq_zero_of_notMem_tsupport e _ hy]

/-- A rotated sum, cut off. -/
private theorem smul_tripleConj_add (c : ℝ) (R : V₈ →L[ℝ] V₈) (a r : V₈) (g : TripleSpace)
    (hg : c ≠ 0 → g = tripleEquiv r) :
    c • tripleEquiv (R (a + r)) = c • tripleConj R (tripleEquiv a) + c • tripleConj R g := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [hg hc]
    simp only [tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply, map_add, smul_add]

omit [T2Space M] [T2Space N] [SigmaCompactSpace N] [T2Space S] in
/-- The commutator with the transport, when the cut-off is one near the support. -/
private theorem commutator_ae (h : IsFrameOverlap hf' f e e' j j')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {χ φ : S → ℝ} {δ δ₁ : ℝ} {χM φM : M → ℝ} (hM : IsSharedCutoff e j δ χ χM)
    {ρ : M → C₇} {ρ' : N → C₇} (hρ : ∀ x ∈ tsupport χ, ρ (j x) = 0 ∧ ρ' (j' x) = 0)
    (hφM : IsSharedCutoff e j δ₁ φ φM) (hφ1 : ∀ x ∈ tsupport χ, φ x = 1)
    {β : S → Fin 3 → ℝ} (hβ : ∀ x J, scaledSymbol he u (j x) 0
        (jetTransportAt hf' f (fun z => tripleRotation (frameMatrix hf' f z)) x J) +
        turnDefect he q (j x) (tripleRotation (frameMatrix hf' f x) J.1) =
      tripleRotation (frameMatrix hf' f x)
        (scaledSymbol he' u' (j' x) 0 J + turnDefect he' q' (j' x) J.1 +
          scaleFunction 2⁻¹ (linearizationCross (direction he' u' (j' x))
            ((0 : ℍ[ℝ]), β x) (scaleFunction 2⁻¹ J.1))))
    {A : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {A' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hA : ∀ b, A b =ᵐ[frameVolume e] fun y =>
      tripleEquiv (scaledSymbol he u y (ρ y) (b.1 y) + turnDefect he q y (b.1 y).1))
    (hA' : ∀ b, A' b =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (scaledSymbol he' u' y (ρ' y) (b.1 y) + turnDefect he' q' y (b.1 y).1))
    {T T₁ : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {D : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {G : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hTX : ∀ J, ∀ᵐ y ∂frameVolume e, (TX J).1 y =
      (χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
          (J.1 (j' (j.symm y)))).1,
        fun i => χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x))
            (j.symm y) (J.1 (j' (j.symm y)))).2 i +
          frameDeriv e i χM y • (jetTransportAt hf' f
            (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
            (J.1 (j' (j.symm y)))).1))
    (hT₁ : ∀ w, T₁ w =ᵐ[frameVolume e] fun y => φM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hD : ∀ v, D v =ᵐ[frameVolume e] fun y =>
      (∑ i, frameDeriv e i χM y • frameClifford i) (v y))
    {bN : N → C₇} (hG : ∀ w, G w =ᵐ[frameVolume e'] fun y => tripleEquiv (scaleFunction 2⁻¹
      (linearizationCross (direction he' u' y) (bN y)
        (scaleFunction 2⁻¹ (tripleEquiv.symm (w y))))))
    (hbN : ∀ x, φ x = 1 → bN (j' x) = ((0 : ℍ[ℝ]), β x)) (b : ↥(frameSobolevJets V₈ he')) :
    A (TX b) = T (A' b) + (D (T₁ (tripleIncl he' b)) + T (G (tripleIncl he' b))) := by
  refine Lp.ext ?_
  have hpull : ∀ {F F' : N → TripleSpace}, F =ᵐ[frameVolume e'] F' →
      ∀ᵐ y ∂frameVolume e, y ∈ j.target → F (j' (j.symm y)) = F' (j' (j.symm y)) :=
    fun hF => h.ae_eq_comp_symm hF
  filter_upwards [hA (TX b), hTX b, Lp.coeFn_add (T (A' b)) (D (T₁ (tripleIncl he' b)) +
      T (G (tripleIncl he' b))),
    Lp.coeFn_add (D (T₁ (tripleIncl he' b))) (T (G (tripleIncl he' b))), hT (A' b),
    hpull (hA' b), hD (T₁ (tripleIncl he' b)), hT₁ (tripleIncl he' b),
    hpull (coeFn_tripleIncl he' b), hT (G (tripleIncl he' b)),
    hpull (hG (tripleIncl he' b))] with y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  rw [a1, a2, a3, Pi.add_apply, a4, Pi.add_apply, a5, a7, a8, a10, operator_cut]
  by_cases hys : y ∈ tsupport χM
  · have hyt : y ∈ j.target := hM.tsupport_subset' hys
    have hxs : j.symm y ∈ tsupport χ := by
      refine closure_mono ?_ (((j.continuousOn_symm.continuousAt
        (j.open_target.mem_nhds hyt)).continuousWithinAt).mem_closure_image hys)
      rintro _ ⟨z, hz', rfl⟩ h0
      exact hz' (by rw [← hM.apply_symm (hM.tsupport_subset' (subset_tsupport _ hz'))]; exact h0)
    have hβy := hβ (j.symm y) (b.1 (j' (j.symm y)))
    rw [j.right_inv hyt] at hβy
    have hρy : ρ y = 0 := by simpa [j.right_inv hyt] using (hρ _ hxs).1
    rw [a6 hyt, a9 hyt, hρy, (hρ _ hxs).2,
      show (jetTransportAt hf' f (fun z => tripleRotation (frameMatrix hf' f z))
      (j.symm y) (b.1 (j' (j.symm y)))).1 = tripleRotation (frameMatrix hf' f (j.symm y))
        (b.1 (j' (j.symm y))).1 from rfl, hβy,
      sum_deriv_smul_of_one χM y (φM := φM) (fun _ => by
        rw [← hφM.apply_symm hyt]; exact hφ1 _ hxs),
      smul_tripleConj_add (χM y) _ _ _ (G (tripleIncl he' b) (j' (j.symm y))) fun _ => by
        rw [a11 hyt, a9 hyt, hbN _ (hφ1 _ hxs), ContinuousLinearEquiv.symm_apply_apply]]
    simp only [tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply]
    abel
  · have h0 : ∀ i, frameDeriv e i χM y = 0 := fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e i hys
    simp [h0, image_eq_zero_of_notMem_tsupport hys]

/-- **The transport commutes with the operators** up to a term of order zero. -/
theorem exists_commutator_overlapMap (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle I M)) ∧ ∀ y, u y ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
    (hdir : ∀ x, direction he u (j x) = frameMatrix hf' f x *ᵥ direction he' u' (j' x))
    (hq : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hq' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q')
    (hq1 : ∀ y, q' y ⬝ᵥ q' y = 1) (hqq : ∀ x, q (j x) = frameMatrix hf' f x *ᵥ q' (j' x))
    {χ : S → ℝ} {δ : ℝ} {χM : M → ℝ} (hc : HasCompactSupport χ)
    (hM : IsSharedCutoff e j δ χ χM) {ρ : M → C₇} {ρ' : N → C₇}
    (hρ : ∀ x ∈ tsupport χ, ρ (j x) = 0 ∧ ρ' (j' x) = 0)
    {A : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {A' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hA : ∀ b, A b =ᵐ[frameVolume e] fun y =>
      tripleEquiv (scaledSymbol he u y (ρ y) (b.1 y) + turnDefect he q y (b.1 y).1))
    (hA' : ∀ b, A' b =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (scaledSymbol he' u' y (ρ' y) (b.1 y) + turnDefect he' q' y (b.1 y).1))
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hTX : ∀ J, ∀ᵐ y ∂frameVolume e, (TX J).1 y =
      (χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
          (J.1 (j' (j.symm y)))).1,
        fun i => χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x))
            (j.symm y) (J.1 (j' (j.symm y)))).2 i +
          frameDeriv e i χM y • (jetTransportAt hf' f
            (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
            (J.1 (j' (j.symm y)))).1)) :
    ∃ K : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      IsCompactOperator (K ∘L tripleIncl he') ∧
        ∀ b, A (TX b) = T (A' b) + K (tripleIncl he' b) := by
  -- a cut-off which is one near the support
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact H S
  obtain ⟨C, hC, hKC, -⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  obtain ⟨φ, hφ1, hφ0, hφb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    (isClosed_tsupport χ) hKC
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hC hφ0
  have hφb' : ∀ x, |φ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hφb x).1], (hφb x).2⟩
  obtain ⟨δ₁, φM, hφM⟩ := h.exists_cutoff he (χ := φ) φ.contMDiff hφc hφb'
  obtain ⟨δ₂, φN, hφN⟩ := (h.symm hf).exists_cutoff he' (χ := φ) φ.contMDiff hφc hφb'
  obtain ⟨T₁, TX₁, hT₁, -, hT₁j⟩ := h.exists_overlapMap hf he he' hφc hφM hφN
  obtain ⟨β, hβc, hβ⟩ := h.operator_eq hf he he' hu hu' hdir hq hq' hq1 hqq
  obtain ⟨G, bN, hG, hGc, hbN⟩ := h.exists_shiftField he' hu' φ.contMDiff.continuous hφc hβc
  have hd : ∀ i, Continuous (frameDeriv e i χM) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hM.contMDiff'
      (m := ∞) (by exact_mod_cast le_top)
  obtain ⟨D, hD, hDc⟩ := exists_compactCoefficient he
    (A := fun y => ∑ i, frameDeriv e i χM y • frameClifford i)
    (continuous_sum_smul (W := TripleSpace →L[ℝ] TripleSpace) hd _)
    (hc.image_of_continuousOn (j.continuousOn.mono (h.source_eq ▸ subset_univ _))) fun y hy => by
      have h0 : ∀ i, frameDeriv e i χM y = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hy (tsupport_subset_image hM h.source_eq hc h')
      exact sum_smul_frameClifford_eq_zero h0
  have hcomp : ((D ∘L T₁ + T ∘L G) ∘L tripleIncl he') =
      (D ∘L tripleIncl he) ∘L TX₁ + T ∘L (G ∘L tripleIncl he') :=
    ContinuousLinearMap.ext fun b => by simp [hT₁j]
  exact ⟨D ∘L T₁ + T ∘L G, hcomp ▸ (hDc.comp_clm TX₁).add (hGc.clm_comp T),
    fun b => h.commutator_ae he he' hM hρ hφM
      (fun x hx => hφ1.self_of_nhdsSet x hx) hβ hA hA' hT hTX hT₁ hD hG hbN b⟩

end IsFrameOverlap

end SeibergWitten

end
