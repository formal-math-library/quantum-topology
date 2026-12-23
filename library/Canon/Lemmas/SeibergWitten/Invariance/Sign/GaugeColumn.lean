/-
The column of the functions in the operators of a second frame on triples of the first.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.GaugeOrthogonal
import Canon.Lemmas.SeibergWitten.Invariance.Kernel
import Canon.Lemmas.SeibergWitten.Invariance.Sign.FrameCongruence
import Canon.Lemmas.SeibergWitten.Invariance.Sign.GaugeComplement

/-!
# The column of the functions

Let `A` be the matrix of `e'` in `e` and `ρ` the ratio of the volumes.  The congruent operator at
a configuration with spinor `ψ` sends a function `w` to `(ρ w ψ n, 2 ρ Aᵀ A dw, 0)`.  So its
product with the orbit direction `(w ψ n, 2 dw)` is `∫ ρ |w ψ n|² + 4 ρ |A dw|²`.  On pairs the
operator is the derivative of the transported equations.

## Main results

* `SeibergWitten.coeFn_gaugeColumn`: the column.
* `SeibergWitten.inner_gaugeColumn_nonneg`, `SeibergWitten.eq_zero_of_inner_gaugeColumn_eq_zero`:
  its product with the orbit direction.
* `SeibergWitten.inner_frameOperator_pairToTriple`: the operator on pairs.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The weighted transpose keeps pairs apart from functions. -/
theorem inner_tripleEquiv_weightedTriple_pairToTriple (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (X : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (q : ℍ[ℝ] × (Fin 3 → ℝ)) :
    ⟪tripleEquiv (weightedTriple A ρ X), tripleEquiv (pairToTriple q)⟫ =
      ⟪tripleEquiv (pairToTriple (weightedRow A ρ (tripleToPair X))),
        tripleEquiv (pairToTriple q)⟫ := by
  simp [inner_tripleEquiv_eq_add, weightedTriple_apply, weightedRow]

/-- The value of the column against a pair with spinor `s` and twice a form `d`. -/
theorem inner_tripleEquiv_column (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (s : ℍ[ℝ])
    (d : Fin 3 → ℝ) :
    ⟪tripleEquiv (weightedTriple A ρ (s, fun k => 2 * A.mulVec d k, 0)),
        tripleEquiv (pairToTriple (s, (2 : ℝ) • d))⟫ =
      ρ * (‖s‖ ^ 2 + 4 * ∑ k, A.mulVec d k ^ 2) := by
  rw [sq ‖s‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [inner_tripleEquiv_eq_add, weightedTriple_apply, Quaternion.inner_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {Te : Configuration he →
    ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {F : ↥(frameSobolevJets ℝ he) →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}

omit [T2Space M] [CompactSpace M] in
/-- **The column of the functions.** -/
theorem coeFn_gaugeColumn
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (c : Configuration he) (w : ↥(frameSobolevJets ℝ he)) :
    ⇑(Te c (F w)) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        ((w.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)),
          fun k => 2 * (frameMatrix he e' x).mulVec (w.1 x).2 k, 0)) := by
  filter_upwards [hTe c (F w), hF w] with x h1 h2
  have hjet : jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x ((F w).1 x) =
      ((0, 0, (w.1 x).1), fun i => (0, 0, (frameMatrix he e' x).mulVec (w.1 x).2 i)) := by
    rw [h2, jetTransportAt_tripleFrame he he']
    simp [Prod.ext_iff, funext_iff, Matrix.mulVec, dotProduct]
  rw [h1, hjet, linearizationSymbol_functionJet, hdir]
  simp [transportJet]

omit [T2Space M] [CompactSpace M] in
/-- **The column at the zero configuration has no spinor.** -/
theorem inner_gaugeColumn_zero_spinor
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    {y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hy : ∀ᵐ x ∂frameVolume e, (y x).2 = 0) (w : ↥(frameSobolevJets ℝ he)) :
    ⟪pairEmbedding (frameVolume e) y, Te 0 (F w)⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_gaugeColumn hTe hdir hF 0 w, coeFn_pairEmbedding (frameVolume e) y, hy,
    Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)]
    with x h1 h2 h3 h4
  rw [h1, h2, show (0 : Configuration he).1 x = 0 from h4, real_inner_comm,
    inner_tripleEquiv_weightedTriple_pairToTriple, inner_tripleEquiv_pairToTriple]
  simp [weightedRow, configurationPairing, h3]

omit [T2Space M] [CompactSpace M] in
/-- **At the zero configuration the column of a function without differential vanishes.** -/
theorem gaugeColumn_zero_eq_zero
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    {w : ↥(frameSobolevJets ℝ he)} (hw : exactPair he w = 0) : Te 0 (F w) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_gaugeColumn hTe hdir hF 0 w, coeFn_exactPair he w,
    Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e),
    Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
    Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3 h4 h5
  rw [hw, h4, Pi.zero_apply] at h2
  have hd : (w.1 x).2 = 0 := (congrArg Prod.snd h2).symm
  rw [h1, h5, Pi.zero_apply, show (0 : Configuration he).1 x = 0 from h3, hd]
  simp [weightedTriple_apply, Prod.ext_iff, funext_iff]

omit [T2Space M] [CompactSpace M] in
/-- The product of the column with the orbit direction, at a point. -/
theorem ae_inner_gaugeColumn
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    {c : Configuration he}
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    (w : ↥(frameSobolevJets ℝ he)) :
    ∀ᵐ x ∂frameVolume e,
      ⟪Te c (F w) x, pairEmbedding (frameVolume e) (G w) x⟫ =
        frameRatio he e' x * (‖(G w x).1‖ ^ 2 +
          4 * ∑ k, (frameMatrix he e' x).mulVec (w.1 x).2 k ^ 2) := by
  filter_upwards [coeFn_gaugeColumn hTe hdir hF c w, hG w,
    coeFn_pairEmbedding (frameVolume e) (G w)] with x h1 h2 h3
  rw [h1, h3, h2, inner_tripleEquiv_column]

omit [T2Space M] [CompactSpace M] in
/-- **The product of the column with the orbit direction is nonnegative.** -/
theorem inner_gaugeColumn_nonneg
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    {c : Configuration he}
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    (w : ↥(frameSobolevJets ℝ he)) :
    0 ≤ ⟪Te c (F w), pairEmbedding (frameVolume e) (G w)⟫ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_inner_gaugeColumn hTe hdir hF hG w] with x hx
  rw [Pi.zero_apply, hx]
  exact mul_nonneg (frameRatio_pos he he' x).le (by positivity)

omit [T2Space M] [CompactSpace M] in
/-- **The product of the column with the orbit direction vanishes only with the orbit
direction.** -/
theorem eq_zero_of_inner_gaugeColumn_eq_zero
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u) (hpos : ∀ x, (frameMatrix he e' x).PosDef)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    {c : Configuration he}
    {G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
      ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2))
    {w : ↥(frameSobolevJets ℝ he)}
    (h : ⟪Te c (F w), pairEmbedding (frameVolume e) (G w)⟫ = 0) : G w = 0 := by
  have hae := ae_inner_gaugeColumn hTe hdir hF hG w
  have hnn : 0 ≤ᵐ[frameVolume e] fun x =>
      ⟪Te c (F w) x, pairEmbedding (frameVolume e) (G w) x⟫ := by
    filter_upwards [hae] with x hx
    rw [Pi.zero_apply, hx]
    exact mul_nonneg (frameRatio_pos he he' x).le (by positivity)
  rw [L2.inner_def, integral_eq_zero_iff_of_nonneg_ae hnn (L2.integrable_inner _ _)] at h
  refine Lp.ext ?_
  filter_upwards [h, hae, hG w, Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)]
    with x h1 h2 h3 h4
  rw [h2, Pi.zero_apply, mul_eq_zero_iff_left (frameRatio_pos he he' x).ne',
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity), mul_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _] at h1
  have hd : (w.1 x).2 = 0 := by
    refine Matrix.mulVec_injective_iff_isUnit.2 (hpos x).isUnit ?_
    rw [Matrix.mulVec_zero]
    funext k
    exact (pow_eq_zero_iff two_ne_zero).1
      ((h1.2.resolve_left (by norm_num)) k (Finset.mem_univ k))
  rw [h4, Pi.zero_apply]
  exact Prod.ext (by simpa using h1.1) (by rw [h3, hd, smul_zero]; rfl)

omit [T2Space M] [CompactSpace M] in
/-- **The operator on pairs is the derivative of the transported equations.** -/
theorem inner_frameOperator_pairToTriple
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    {N : Configuration he →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hN : ∀ k, ∀ᵐ x ∂frameVolume e,
      (N k).1 x = (pairToTriple (k.1 x).1, fun i => pairToTriple ((k.1 x).2 i)))
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    (c k : Configuration he) (y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)) :
    ⟪Te c (N k), pairEmbedding (frameVolume e) y⟫ =
      ⟪pairEmbedding (frameVolume e) (L k + Q c k + Q k c),
        pairEmbedding (frameVolume e) y⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hTe c (N k), hN k, coeFn_pairEmbedding (frameVolume e) y,
    coeFn_pairEmbedding (frameVolume e) (L k + Q c k + Q k c),
    Lp.coeFn_add (L k + Q c k) (Q k c), Lp.coeFn_add (L k) (Q c k), hL k, hQ c k, hQ k c]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h3, h4, h5, Pi.add_apply, h6, Pi.add_apply, h7, h8, h9,
    transportDeriv_eq he he' hdir x (hdet x),
    show (N k).1 x = pairJetToTriple (k.1 x) from h2,
    jetTransportAt_tripleFrame_pairJetToTriple he he',
    inner_tripleEquiv_weightedTriple_pairToTriple]

omit [T2Space M] [CompactSpace M] in
/-- **The column has no function.** -/
theorem inner_gaugeColumn_function
    (hTe : ∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
      (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
        (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x)))))
    (hdir : direction he' u' = direction he u)
    (hF : ∀ w, ∀ᵐ x ∂frameVolume e,
      (F w).1 x = (functionTriple (w.1 x).1, fun i => functionTriple ((w.1 x).2 i)))
    (c : Configuration he) (v w : ↥(frameSobolevJets ℝ he)) :
    ⟪Te c (F v), tripleIncl he (F w)⟫ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_gaugeColumn hTe hdir hF c v, coeFn_tripleIncl he (F w), hF w]
    with x h1 h2 h3
  rw [h1, h2, h3, inner_tripleEquiv 0]
  simp [spinorInner, weightedTriple_apply]

end SeibergWitten
