/-
The derivative of the Seiberg-Witten equations along a path and the official linearised operator.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.TripleOperators
import Canon.SeibergWitten.Linearization

/-!
# The derivative of the equations and the linearised operator

Along a path of metrics and perturbations the equations are written in the variables of one
reference frame, and `SeibergWitten.PathData.configurationDeriv` is their derivative in the spinor
and the one-form, without gauge fixing.  The official `SeibergWitten.linearization` acts on triples
of a spinor, a one-form and a function in the frame of the metric itself.  On triples with function
zero its spinor and its one-form are the derivative, after the change of frame.

## Main results

* `Published3.Links.configurationDeriv_ae_eq_linearization`: the two operators for given
  representatives.
* `Published3.Links.exists_configurationDeriv_ae_eq_linearization`: the change of frame exists and
  is an isomorphism, so this covers all configurations and directions.
-/

open MeasureTheory Set Quaternion Manifold Filter SeibergWitten Manifold.SobolevEmbedding
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

omit [T2Space M] in
/-- **The derivative of the equations is the linearised operator on pairs.**  Let `c'` be the
configuration `c` in the frame at time `t`, let `K` be the triple of the direction `k` in that frame
with function zero, and let `T` represent the official linearised operator at `c'` applied to `K`.
Then the derivative of the equations at `c` in the direction `k` is the pair of the spinor and the
one-form of `T`, read in the reference frame and weighted with the ratio of the volumes. -/
theorem configurationDeriv_ae_eq_linearization (P : PathData he u) (t : ℝ) (c k : Configuration he)
    {c' : Configuration (P.isFrame t)}
    (hc' : ∀ᵐ x ∂frameVolume (P.frame t), c'.1 x = transportJet he (P.frame t) x (c.1 x))
    {K : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (P.isFrame t))}
    (hK : ∀ᵐ x ∂frameVolume (P.frame t),
      K.1 x = pairJetToTriple (transportJet he (P.frame t) x (k.1 x)))
    {T : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (hT : linearization (P.isFrame t) (P.field t) (fun x => (c'.1 x).1.1)
      (fun x => (c'.1 x).1.2) K = (T : (ae (frameVolume (P.frame t))).Germ _)) :
    ⇑(P.configurationDeriv t c k) =ᵐ[frameVolume e] fun x =>
      weightedRow (frameMatrix he (P.frame t) x) (frameRatio he (P.frame t) x)
        (tripleToPair (T x)) := by
  have hac := frameVolume_absolutelyContinuous_of_frames (P.isFrame t) he
  filter_upwards [Lp.coeFn_add (P.lin t k + P.quad t c k) (P.quad t k c),
    Lp.coeFn_add (P.lin t k) (P.quad t c k), P.lin_eq t k, P.quad_eq t c k, P.quad_eq t k c,
    hac.ae_le hc', hac.ae_le hK, hac.ae_le (Germ.coe_eq.1 hT)] with x h1 h2 h3 h4 h5 h6 h7 h8
  rw [P.configurationDeriv_apply, h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5,
    transportDeriv_eq he (P.isFrame t) (P.direction_eq t) x (P.det_pos t x), ← h8, ← h7, ← h6]
  rfl

/-- Every configuration and every direction have such representatives: the change of frame is an
isomorphism `R` of the spaces of configurations, `N` adds the function zero, and the derivative of
the equations at `c` in the direction `k` is the pair of the official linearised operator at `R c`
applied to `N (R k)`. -/
theorem exists_configurationDeriv_ae_eq_linearization (P : PathData he u) (t : ℝ) :
    ∃ (R : Configuration he ≃L[ℝ] Configuration (P.isFrame t))
      (N : Configuration (P.isFrame t) →L[ℝ]
        ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (P.isFrame t))),
      (∀ c, ∀ᵐ x ∂frameVolume (P.frame t), (R c).1 x = transportJet he (P.frame t) x (c.1 x)) ∧
      (∀ k, ∀ᵐ x ∂frameVolume (P.frame t), (N k).1 x = pairJetToTriple (k.1 x)) ∧
      ∀ (c k : Configuration he) (T : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
        linearization (P.isFrame t) (P.field t) (fun x => ((R c).1 x).1.1)
          (fun x => ((R c).1 x).1.2) (N (R k)) = (T : (ae (frameVolume (P.frame t))).Germ _) →
        ⇑(P.configurationDeriv t c k) =ᵐ[frameVolume e] fun x =>
          weightedRow (frameMatrix he (P.frame t) x) (frameRatio he (P.frame t) x)
            (tripleToPair (T x)) := by
  obtain ⟨R, hR⟩ := exists_configurationTransport he (P.isFrame t)
  obtain ⟨N, hN⟩ := exists_jetComp (P.isFrame t) pairToTriple
  have hN' : ∀ k, ∀ᵐ x ∂frameVolume (P.frame t), (N k).1 x = pairJetToTriple (k.1 x) := hN
  refine ⟨R, N, hR, hN', fun c k T hT => ?_⟩
  refine configurationDeriv_ae_eq_linearization P t c k (hR c) ?_ hT
  filter_upwards [hN' (R k), hR k] with x h1 h2
  rw [h1, h2]

end Published3.Links
