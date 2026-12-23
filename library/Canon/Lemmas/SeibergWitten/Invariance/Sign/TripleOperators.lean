/-
Families of operators on triples with the blocks of the linearised operators.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.PairBordered
import Canon.Lemmas.SeibergWitten.Invariance.CompactResolvent
import Canon.Lemmas.SeibergWitten.Invariance.Kernel
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Compression
import Canon.Lemmas.SeibergWitten.Invariance.Sign.GaugeComplement
import Canon.Lemmas.SeibergWitten.Invariance.Sign.GaugeIdentity
import Canon.Lemmas.SpectralFlow.CompactResolvent.GaugeFixing

/-!
# Operators on triples with the blocks of the linearised operators

Operators `T c` on the triples of the reference frame are considered whose pairs part is the
derivative of the equations at time `t` and whose function column is weighted the direction of the
orbit of `c`.  At the trivial configuration they have the blocks of `GaugeBlocks`, and their
compressions to the slice and the constants are bordered derivatives of the family.

## Main definitions and results

* `SeibergWitten.PathData.configurationDeriv`: the derivative of the equations.
* `SeibergWitten.PathData.IsTripleFamily`: the blocks.
* `SeibergWitten.PathData.gaugeBlocks`: the blocks at the trivial configuration.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} (P : PathData he u) (t : ℝ)

namespace PathData

/-- The derivative of the equations at a configuration. -/
def configurationDeriv (c : Configuration he) :
    Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) :=
  P.lin t + P.quad t c + (P.quad t).flip c

omit [T2Space M] [CompactSpace M] in
theorem configurationDeriv_apply (c k : Configuration he) :
    P.configurationDeriv t c k = P.lin t k + P.quad t c k + P.quad t k c := rfl

omit [T2Space M] [CompactSpace M] in
theorem configurationDeriv_zero : P.configurationDeriv t 0 = P.lin t := by
  refine ContinuousLinearMap.ext fun k => ?_
  simp [configurationDeriv_apply]


/-- Operators on triples with the blocks of the linearised operators at time `t`. -/
structure IsTripleFamily
    (T : Configuration he →
      ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
    (N : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    Prop where
  compactResolvent : ∀ c, SpectralFlow.CompactResolvent (tripleIncl he) (T c)
  pairs : ∀ c k y, ⟪T c (N k), pairEmbedding (frameVolume e) y⟫ =
    ⟪pairEmbedding (frameVolume e) (P.configurationDeriv t c k),
      pairEmbedding (frameVolume e) y⟫
  function : ∀ c v w, ⟪T c (F v), tripleIncl he (F w)⟫ = 0
  spinor : ∀ w (y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
    (∀ᵐ x ∂frameVolume e, (y x).2 = 0) → ⟪T 0 (F w), pairEmbedding (frameVolume e) y⟫ = 0
  const : ∀ w, exactPair he w = 0 → T 0 (F w) = 0
  column : ∀ c (G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
    (∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2)) →
    ∀ w, 0 ≤ ⟪T c (F w), pairEmbedding (frameVolume e) (G w)⟫ ∧
      (⟪T c (F w), pairEmbedding (frameVolume e) (G w)⟫ = 0 → G w = 0)

omit [T2Space M] [CompactSpace M] in
/-- The double differential is the direction of the orbit at the trivial configuration. -/
theorem coeFn_two_exactPair (f : ↥(frameSobolevJets ℝ he)) :
    ⇑(((2 : ℝ) • exactPair he) f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • (((0 : Configuration he).1 x).1.1 * imQ (direction he u x)),
        (2 : ℝ) • (f.1 x).2) := by
  filter_upwards [Lp.coeFn_smul (2 : ℝ) (exactPair he f), coeFn_exactPair he f,
    Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)]
    with x h1 h2 h3
  rw [_root_.smul_apply, h1, Pi.smul_apply, h2, show (0 : Configuration he).1 x = 0 from h3]
  simp

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The embedding of pairs is injective. -/
theorem eq_zero_of_pairEmbedding_eq_zero {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hY : pairEmbedding (frameVolume e) Y = 0) : Y = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_pairEmbedding (frameVolume e) Y,
    Lp.coeFn_zero TripleSpace 2 (frameVolume e),
    Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)] with x h1 h2 h3
  rw [hY, h2, Pi.zero_apply, eq_comm, EmbeddingLike.map_eq_zero_iff, pairToTriple_apply,
    Prod.mk_eq_zero, Prod.mk_eq_zero] at h1
  rw [h3]
  exact Prod.ext h1.1 h1.2.1

variable {T : Configuration he →
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {N : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  {F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  (hT : P.IsTripleFamily t T N F)
  (hN : ∀ J, ∀ᵐ x ∂frameVolume e,
    (N J).1 x = (pairToTriple (J.1 x).1, fun i => pairToTriple ((J.1 x).2 i)))
  (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
    (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
  {q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] ↥(frameSobolevJets ℝ he)}
  (hq : ∀ a, ∀ᵐ x ∂frameVolume e,
    (q a).1 x = (functionPart (a.1 x).1, fun i => functionPart ((a.1 x).2 i)))
  {Q : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Configuration he}
  (hQ : ∀ a, ∀ᵐ x ∂frameVolume e,
    (Q a).1 x = (tripleToPair (a.1 x).1, fun i => tripleToPair ((a.1 x).2 i)))
  {ι : WithLp 2 (sliceTarget he × ℝ) →ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {ιX : coclosedSlice he × ℝ →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
  {π : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] coclosedSlice he × ℝ}
  (hι : ∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
    tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd)))
  (hincl : ∀ σ, tripleIncl he (ιX σ) = ι (WithLp.toLp 2 (sliceIncl he σ.1, σ.2)))
  (hιX : ∀ σ, ∀ᵐ x ∂frameVolume e, (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) +
    (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * σ.2), 0))
  (hπ : ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
    WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2))
  {w₁ : ↥(frameSobolevJets ℝ he)} (hw₁e : exactPair he w₁ = 0) (hw₁ : F w₁ = ιX (0, 1))

include hT hN hιX hincl hw₁ in
/-- The compression to the slice and the constants at a configuration of the slice. -/
theorem compression_eq (hE : finrank ℝ E = 3) (c : coclosedSlice he) :
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L T c.1 ∘L ιX =
      pairBordered (sliceIncl he) (spaceDeriv P.family (t, c))
        ((sliceTarget he).orthogonalProjectionOnto (T c.1 (F w₁))) :=
  compression_eq_pairBordered he hN (hT.pairs c.1) hincl hιX hw₁
    (hT.compactResolvent c.1).symm (hT.function _ _ _) (P.spaceDeriv_family (t, c))
    (P.compactResolvent_spaceDeriv hE (t, c))

include hT hN hιX hincl hw₁ in
/-- The compression has compact resolvent. -/
theorem compactResolvent_compression (hE : finrank ℝ E = 3) (c : coclosedSlice he) :
    SpectralFlow.CompactResolvent (pairIncl (sliceIncl he))
      (ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L T c.1 ∘L ιX) := by
  have := completeSpace_coclosedSlice he
  rw [P.compression_eq t hT hN hincl hιX hw₁ hE c]
  exact compactResolvent_pairBordered (P.compactResolvent_spaceDeriv hE _) _

include hT hN hF hq hQ in
/-- At zero the operator pairs the differentials only with the functions. -/
theorem inner_apply_exact (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (w : ↥(frameSobolevJets ℝ he)) :
    ⟪T 0 a, pairEmbedding (frameVolume e) (((2 : ℝ) • exactPair he) w)⟫ =
      ⟪T 0 (F (q a)), pairEmbedding (frameVolume e) (((2 : ℝ) • exactPair he) w)⟫ :=
  inner_eq_inner_column he hN hF (fun b => (hq b).mono fun x hx => congrArg Prod.fst hx) hQ
    (hT.pairs 0) (fun k => by
      rw [P.configurationDeriv_zero, _root_.smul_apply, map_smul, real_inner_smul_right,
        P.inner_lin_exact, mul_zero]) a

include hT hF hq hι hπ hw₁e hw₁ in
/-- At zero the constants go to zero. -/
theorem apply_constant (w : ↥(frameSobolevJets ℝ he)) : T 0 (ιX (π (F w))) = 0 := by
  have h1 := projection_functionTriple_functionPart hι hπ hF hq (F w)
  rw [functionPart_functionTriple_jet hF hq] at h1
  have h2 : π (F w) = (π (F w)).2 • ((0, 1) : coclosedSlice he × ℝ) := by
    conv_lhs => rw [h1]
    simp
  rw [h2, map_smul ιX, ← hw₁, map_smul, hT.const w₁ hw₁e, smul_zero]

include hι in
/-- The adjoint of the inclusion kills the doubled differentials. -/
theorem adjoint_two_exactPair (w : ↥(frameSobolevJets ℝ he)) :
    ContinuousLinearMap.adjoint ι.toContinuousLinearMap
      ((pairEmbedding (frameVolume e) ∘L ((2 : ℝ) • exactPair he)) w) = 0 := by
  have h : (pairEmbedding (frameVolume e) ∘L ((2 : ℝ) • exactPair he)) w =
      pairEmbedding (frameVolume e) (exactPair he ((2 : ℝ) • w)) := by
    rw [map_smul (exactPair he)]
    rfl
  rw [h, adjoint_exactPair hι]

include hι hπ hF in
/-- A function without differential which the projection kills vanishes. -/
theorem eq_zero_of_two_exactPair_eq_zero [ConnectedSpace M] {w : ↥(frameSobolevJets ℝ he)}
    (hw : (pairEmbedding (frameVolume e) ∘L ((2 : ℝ) • exactPair he)) w = 0)
    (hπw : π (F w) = 0) : w = 0 := by
  have h : exactPair he ((2 : ℝ) • w) = 0 := by
    rw [map_smul (exactPair he)]
    exact eq_zero_of_pairEmbedding_eq_zero hw
  have h2 : (2 : ℝ) • w = 0 := eq_zero_of_projection_functionTriple_eq_zero hι hπ hF h
    (by rw [map_smul F, map_smul π, hπw, smul_zero])
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

include hT hN hF hq hQ hι hincl hιX hπ hw₁e hw₁ in
/-- **The blocks at the trivial configuration.** -/
theorem gaugeBlocks [ConnectedSpace M] (hE : finrank ℝ E = 3) :
    GaugeBlocks (tripleIncl he) (pairIncl (sliceIncl he)) ι ιX π F q (T 0)
      (pairEmbedding (frameVolume e) ∘L ((2 : ℝ) • exactPair he)) :=
  { compactResolvent := hT.compactResolvent 0
    compactResolvent_compression := P.compactResolvent_compression t hT hN hincl hιX hw₁ hE 0
    incl := hincl
    proj := hπ
    q_copy := functionPart_functionTriple_jet hF hq
    q_proj := functionTriple_slice_comm hι hιX hπ hF hq
    adjoint_exact := adjoint_two_exactPair hι
    gauge := P.inner_apply_exact t hT hN hF hq hQ
    const := P.apply_constant t hT hF hq hι hπ hw₁e hw₁
    nonneg := fun w => (hT.column 0 _ coeFn_two_exactPair w).1
    exact_eq_zero := fun w hw => by
      rw [ContinuousLinearMap.comp_apply, (hT.column 0 _ coeFn_two_exactPair w).2 hw, map_zero]
    eq_zero := fun _ => eq_zero_of_two_exactPair_eq_zero hF hι hπ
    exists_exact := fun b hb hqb => exists_exact_of_projection_eq_zero hι hπ hq hb hqb }

end PathData

end SeibergWitten
