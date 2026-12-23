/-
Operators on triples compressed to the slice and the constants.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.PairBordered
import Canon.Lemmas.SeibergWitten.Invariance.Family
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks

/-!
# Compression of operators on triples

An operator on triples of class `L²_1` whose pairs part on pairs is `D` and whose function column
has no function component compresses on the slice and the constants to the projection of `D`
bordered by the projected column of the constant.

## Main results

* `SeibergWitten.compression_eq_pairBordered`: the compression.
* `SeibergWitten.inner_eq_inner_column`: pairings with directions orthogonal to `D` see only the
  function.
* `SeibergWitten.eq_zero_of_forall_inner_pairs`: an operator whose value is orthogonal to all
  pairs has pairs part zero.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

section Abstract

variable {X D H K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- An operator with the pairings of a bordered operator on two summands compresses to it. -/
theorem compression_eq_pairBordered_of_inner {j A : D →L[ℝ] H}
    (hcr : SpectralFlow.CompactResolvent j A) (ι : WithLp 2 (H × ℝ) →ₗᵢ[ℝ] K) (T jX : X →L[ℝ] K)
    (ιX : D × ℝ →L[ℝ] X) (v : H) (N : D →L[ℝ] X) (f : X)
    (hincl : ∀ σ : D × ℝ, jX (ιX σ) = ι (WithLp.toLp 2 (j σ.1, σ.2)))
    (hsplit : ∀ σ, ιX σ = N σ.1 + σ.2 • f)
    (hsymm : ∀ a b, ⟪T a, jX b⟫ = ⟪jX a, T b⟫)
    (hNN : ∀ a b, ⟪T (N a), jX (N b)⟫ = ⟪A a, j b⟫)
    (hfN : ∀ b, ⟪T f, jX (N b)⟫ = ⟪v, j b⟫) (hff : ⟪T f, jX f⟫ = 0) :
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L T ∘L ιX = pairBordered j A v := by
  refine ContinuousLinearMap.ext fun σ => sub_eq_zero.1 ?_
  refine (compactResolvent_pairBordered hcr v).eq_zero_of_forall_inner_incl fun τ => ?_
  rw [inner_sub_left, sub_eq_zero, pairBordered_apply, pairIncl_apply, inner_toPairSum,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  show ⟪T (ιX σ), ι (WithLp.toLp 2 (j τ.1, τ.2))⟫ = _
  have hNf : ∀ b, ⟪T (N b), jX f⟫ = ⟪v, j b⟫ := fun b => by
    rw [hsymm, real_inner_comm, hfN]
  rw [← hincl, hsplit, hsplit]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hNN, hfN, hNf, hff]
  ring

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {N : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  (hN : ∀ J, ∀ᵐ x ∂frameVolume e,
    (N J).1 x = (pairToTriple (J.1 x).1, fun i => pairToTriple ((J.1 x).2 i)))
  {F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
    (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
  {q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
  (hq : ∀ a, ∀ᵐ x ∂frameVolume e, ((q a).1 x).1 = (a.1 x).1.2.2)
  {Q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Configuration he}
  (hQ : ∀ a, ∀ᵐ x ∂frameVolume e,
    (Q a).1 x = (tripleToPair (a.1 x).1, fun i => tripleToPair ((a.1 x).2 i)))

omit [T2Space M] [CompactSpace M] in
include hN in
/-- The inclusion of the jets of a pair has the pair as value. -/
theorem tripleIncl_pairJet (k : Configuration he) :
    tripleIncl he (N k) = pairEmbedding (frameVolume e) (jetValue he _ k) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_tripleIncl he (N k), hN k, ContinuousLinearMap.coeFn_compLp
    ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
      (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) k), coeFn_jetValue he k] with x h1 h2 h3 h4
  rw [h1, show pairEmbedding (frameVolume e) (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) k) x = _ from h3, h4,
    h2]
  rfl

include hN hF hq hQ in
/-- A triple is its pair and its function. -/
theorem eq_pairJet_add_functionJet (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    a = N (Q a) + F (q a) := by
  refine sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ ?_)
  filter_upwards [Lp.coeFn_sub a.1 ((N (Q a)).1 + (F (q a)).1),
    Lp.coeFn_add (N (Q a)).1 (F (q a)).1, hN (Q a), hF (q a), hq a, hQ a]
    with x h1 h2 h3 h4 h5 h6
  rw [show (a - (N (Q a) + F (q a))).1 x = (a.1 - ((N (Q a)).1 + (F (q a)).1)) x from rfl, h1,
    Pi.sub_apply, h2, Pi.add_apply, h3, h4]
  simp [h5, h6, tripleToPair]

omit [T2Space M] [CompactSpace M] in
include hF in
/-- A function is orthogonal to the pairs. -/
theorem inner_pairEmbedding_functionJet (Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e))
    (w : ↥(frameSobolevJets ℝ he)) :
    ⟪pairEmbedding (frameVolume e) Y, tripleIncl he (F w)⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_tripleIncl he (F w), hF w, ContinuousLinearMap.coeFn_compLp
    ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y]
    with x h1 h2 h3
  rw [show pairEmbedding (frameVolume e) Y x = _ from h3, h1, h2, Pi.zero_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, inner_tripleEquiv 0]
  simp [spinorInner]

variable {T : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  {D : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
  (hTN : ∀ k y, ⟪T (N k), pairEmbedding (frameVolume e) y⟫ =
    ⟪pairEmbedding (frameVolume e) (D k), pairEmbedding (frameVolume e) y⟫)

include hN hF hq hQ hTN in
/-- A direction orthogonal to `D` sees only the function. -/
theorem inner_eq_inner_column {y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hy : ∀ k, ⟪pairEmbedding (frameVolume e) (D k), pairEmbedding (frameVolume e) y⟫ = 0)
    (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ⟪T a, pairEmbedding (frameVolume e) y⟫ = ⟪T (F (q a)), pairEmbedding (frameVolume e) y⟫ := by
  conv_lhs => rw [eq_pairJet_add_functionJet he hN hF hq hQ a, map_add, inner_add_left, hTN, hy,
    zero_add]

include hN hF hq hQ hTN in
/-- An operator orthogonal to all pairs at a pair has pairs part zero there. -/
theorem eq_zero_of_forall_inner_pairs {a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (ha : q a = 0) (h : ∀ b, q b = 0 → ⟪T a, tripleIncl he b⟫ = 0) :
    D (Q a) = 0 ∧ tripleIncl he a = pairEmbedding (frameVolume e) (jetValue he _ (Q a)) := by
  have hNa : a = N (Q a) := by
    conv_lhs => rw [eq_pairJet_add_functionJet he hN hF hq hQ a, ha, map_zero, add_zero]
  have hqN : ∀ k, q (N k) = 0 := fun k => frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ (by
    filter_upwards [hq (N k), hN k] with x h1 h2
    rw [h1, h2]
    rfl)
  have h0 : pairEmbedding (frameVolume e) (D (Q a)) = 0 := by
    refine eq_zero_of_forall_inner_tripleIncl he fun b => ?_
    rw [eq_pairJet_add_functionJet he hN hF hq hQ b, map_add, inner_add_right,
      inner_pairEmbedding_functionJet he hF, add_zero, tripleIncl_pairJet he hN, ← hTN,
      ← tripleIncl_pairJet he hN, ← hNa]
    exact h _ (hqN _)
  refine ⟨Lp.ext ?_, by rw [← tripleIncl_pairJet he hN, ← hNa]⟩
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) (D (Q a)),
    Lp.coeFn_zero TripleSpace 2 (frameVolume e),
    Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 h3
  have h4 : tripleEquiv (pairToTriple (D (Q a) x)) = 0 :=
    h1.symm.trans ((congrArg (fun Y : Lp TripleSpace 2 (frameVolume e) => Y x) h0).trans h2)
  rw [EmbeddingLike.map_eq_zero_iff, pairToTriple_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at h4
  rw [h3]
  exact Prod.ext h4.1 h4.2.1

variable {ι : WithLp 2 (sliceTarget he × ℝ) →ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {ιX : coclosedSlice he × ℝ →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  (hincl : ∀ σ, tripleIncl he (ιX σ) = ι (WithLp.toLp 2 (sliceIncl he σ.1, σ.2)))
  {κ : ℝ}
  (hX : ∀ σ, ∀ᵐ x ∂frameVolume e,
    (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) + (functionTriple (κ * σ.2), 0))

omit [T2Space M] [CompactSpace M] in
include hN hX in
/-- The inclusion of the slice and the line is that of the slice and a multiple of the constant. -/
theorem sliceDomain_apply (σ : coclosedSlice he × ℝ) :
    ιX σ = N σ.1.1 + σ.2 • ιX (0, 1) := by
  have h : ∀ f : coclosedSlice he, ιX (f, 0) = N f.1 := fun f => by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hX (f, 0), hN f.1] with x h1 h2
    rw [h1, h2, mul_zero, map_zero, Prod.mk_zero_zero, add_zero, pairJetToTriple_apply]
    rfl
  conv_lhs => rw [show σ = (σ.1, 0) + σ.2 • ((0, 1) : coclosedSlice he × ℝ) by simp]
  rw [map_add, map_smul, h]

omit [T2Space M] [CompactSpace M] in
include hN hX hincl hTN in
/-- **The compression is the projection of `D` bordered by the column of the constant.** -/
theorem compression_eq_pairBordered {w₁ : ↥(frameSobolevJets ℝ he)} (hw₁ : F w₁ = ιX (0, 1))
    (hsymm : ∀ a b, ⟪T a, tripleIncl he b⟫ = ⟪tripleIncl he a, T b⟫)
    (hTF : ⟪T (F w₁), tripleIncl he (F w₁)⟫ = 0)
    {A : coclosedSlice he →L[ℝ] sliceTarget he}
    (hA : ∀ w, A w = PathData.sliceProj he (D w.1))
    (hcr : SpectralFlow.CompactResolvent (sliceIncl he) A) :
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L T ∘L ιX =
      pairBordered (sliceIncl he) A
        ((sliceTarget he).orthogonalProjectionOnto (T (F w₁))) := by
  have := completeSpace_coclosedSlice he
  have hval : ∀ f : coclosedSlice he, tripleIncl he (N f.1) = sliceValue he f := fun f =>
    tripleIncl_pairJet he hN f.1
  have hNN : ∀ a b : coclosedSlice he,
      ⟪T (N a.1), tripleIncl he (N b.1)⟫ = ⟪A a, sliceIncl he b⟫ := fun a b => by
    rw [tripleIncl_pairJet he hN b.1, hTN, hA, PathData.inner_sliceProj]
    rfl
  have hFN : ∀ b : coclosedSlice he, ⟪T (F w₁), tripleIncl he (N b.1)⟫ =
      ⟪(sliceTarget he).orthogonalProjectionOnto (T (F w₁)), sliceIncl he b⟫ := fun b => by
    refine Eq.trans ?_ ((sliceTarget he).inner_orthogonalProjectionOnto_eq_of_mem_right
      (sliceIncl he b) (T (F w₁))).symm
    rw [coe_sliceIncl, hval]
  refine compression_eq_pairBordered_of_inner hcr ι T (tripleIncl he) ιX _
    (N ∘L (coclosedSlice he).subtypeL) (F w₁) hincl (fun σ => ?_) hsymm hNN hFN hTF
  exact hw₁.symm ▸ sliceDomain_apply he hN hX σ

end SeibergWitten
