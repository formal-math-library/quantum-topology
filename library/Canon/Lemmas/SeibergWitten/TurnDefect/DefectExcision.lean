/-
Excision of the flows between two defects on two manifolds with a common piece.
-/
import Canon.Lemmas.SeibergWitten.TurnDefect.OverlapCommutator
import Canon.Lemmas.SpectralFlow.SpectralGap.Excision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Excision of turn defects

Let two manifolds, compact or not, have a common piece on which their frames differ by a rotation
and two pairs of unit fields correspond, each pair being equal outside a compact part of the
piece.  If the operators at configurations which vanish on the piece have a gap along the segment
between the two defects, and commute at its ends with the turns, then the exchange of cut off
triples shows that both segments have one parity of spectral flow.

## Main definitions

* `SeibergWitten.CommutesWithTurn`: commuting with the turn by a direction and a field.

## Main results

* `SeibergWitten.IsFrameOverlap.negOnePow_segmentFlow_eq_of_defects`: the excision.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Exchange

variable {H₁ H₂ X₁ X₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] {j₁ A₁ C₁ : X₁ →L[ℝ] H₁}
  {j₂ A₂ C₂ : X₂ →L[ℝ] H₂}
  {P : H₁ →L[ℝ] H₁} {T : H₂ →L[ℝ] H₁} {T' : H₁ →L[ℝ] H₂} {P' : H₂ →L[ℝ] H₂}

/-- An exchange built from four maps gives excision in a gap. -/
private theorem negOnePow_segmentFlow_eq_of_exchange [CompleteSpace H₁] [CompleteSpace H₂]
    [CompleteSpace X₁] [CompleteSpace X₂] {g : ℝ} (hg : 0 < g)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j₁ (A₁ + t • C₁) g)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent j₂ (A₂ + t • C₂) g)
    {U : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℝ] WithLp 2 (H₁ × H₂)} {UX : (X₁ × X₂) ≃L[ℝ] (X₁ × X₂)}
    {PX : X₁ →L[ℝ] X₁} {TX : X₂ →L[ℝ] X₁} {TX' : X₁ →L[ℝ] X₂} {PX' : X₂ →L[ℝ] X₂}
    (hU : ∀ v w, U (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (P v + T w, T' v + P' w))
    (hUU : ∀ z, U (U z) = z)
    (hUX : ∀ a b, UX (a, b) = (PX a + TX b, TX' a + PX' b))
    (hUXj : ∀ a b, (j₁ (UX (a, b)).1, j₂ (UX (a, b)).2) =
      (P (j₁ a) + T (j₂ b), T' (j₁ a) + P' (j₂ b)))
    {K₁ : H₁ →L[ℝ] H₁} {K₂ : H₂ →L[ℝ] H₁} {K₃ : H₁ →L[ℝ] H₂} {K₄ : H₂ →L[ℝ] H₂}
    (hc₁ : IsCompactOperator (K₁ ∘L j₁)) (hc₂ : IsCompactOperator (K₂ ∘L j₂))
    (hc₃ : IsCompactOperator (K₃ ∘L j₁)) (hc₄ : IsCompactOperator (K₄ ∘L j₂))
    (e₁ : ∀ a, A₁ (PX a) = P (A₁ a) + K₁ (j₁ a))
    (e₂ : ∀ b, A₁ (TX b) = T (A₂ b) + K₂ (j₂ b))
    (e₃ : ∀ a, A₂ (TX' a) = T' (A₁ a) + K₃ (j₁ a))
    (e₄ : ∀ b, A₂ (PX' b) = P' (A₂ b) + K₄ (j₂ b))
    (d₁ : ∀ a, C₁ (PX a) = 0) (d₂ : ∀ b, C₁ (TX b) = T (C₂ b)) (d₄ : ∀ b, P' (C₂ b) = 0)
    {J₁ J₁' : H₁ →ₗ[ℝ] H₁} {J₂ J₂' : H₂ →ₗ[ℝ] H₂} {JX₁ JX₁' : X₁ → X₁} {JX₂ JX₂' : X₂ → X₂}
    (hJ₁ : ∀ v, J₁ (J₁ v) = -v) (hJ₂ : ∀ v, J₂ (J₂ v) = -v) (hJ₂' : ∀ v, J₂' (J₂' v) = -v)
    (hj₁ : ∀ a, j₁ (JX₁ a) = J₁ (j₁ a)) (hj₁' : ∀ a, j₁ (JX₁' a) = J₁' (j₁ a))
    (hj₂ : ∀ a, j₂ (JX₂ a) = J₂ (j₂ a)) (hj₂' : ∀ a, j₂ (JX₂' a) = J₂' (j₂ a))
    (hA₁ : ∀ a, A₁ (JX₁ a) = J₁ (A₁ a)) (hA₁' : ∀ a, (A₁ + C₁) (JX₁' a) = J₁' ((A₁ + C₁) a))
    (hA₂ : ∀ a, A₂ (JX₂ a) = J₂ (A₂ a)) (hA₂' : ∀ a, (A₂ + C₂) (JX₂' a) = J₂' ((A₂ + C₂) a))
    (c₁ : ∀ v, P (J₁ v) = J₁ (P v)) (c₁' : ∀ v, P (J₁ v) = J₁' (P v))
    (c₂ : ∀ w, T (J₂ w) = J₁ (T w)) (c₂' : ∀ w, T (J₂' w) = J₁' (T w))
    (c₃ : ∀ v, T' (J₁ v) = J₂ (T' v))
    (c₄ : ∀ w, P' (J₂ w) = J₂ (P' w)) (c₄' : ∀ w, P' (J₂' w) = J₂ (P' w)) :
    (SpectralFlow.segmentFlow j₁ (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (SpectralFlow.segmentFlow j₂ (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  let E₂ := WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂
  let K : WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) :=
    (E₂.symm : H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)) ∘L
      ((K₁.coprod K₂).prod (K₃.coprod K₄)) ∘L (E₂ : WithLp 2 (H₁ × H₂) →L[ℝ] H₁ × H₂)
  have hK : ∀ v w, K (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (K₁ v + K₂ w, K₃ v + K₄ w) :=
    fun v w => rfl
  refine SpectralFlow.GapResolvent.negOnePow_segmentFlow_eq_of_swap hg h₁ h₂ U UX (fun a => ?_)
    (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L K) ?_ (fun a => ?_) (fun a => ?_)
    J₁ J₁' J₂ J₂' JX₁ JX₁' JX₂ JX₂' hJ₁ hJ₂ hJ₂' hj₁ hj₁' hj₂ hj₂' hA₁ hA₁' hA₂ hA₂'
    (fun v w => ?_) (fun v w => ?_)
  · obtain ⟨a, b⟩ := a
    simp only [SpectralFlow.CompactResolvent.pairOp_apply, hU]
    exact congrArg (WithLp.toLp 2) (hUXj a b)
  · have hs₁ := (hc₁.comp_clm (ContinuousLinearMap.fst ℝ X₁ X₂)).add
      (hc₂.comp_clm (ContinuousLinearMap.snd ℝ X₁ X₂))
    have hs₂ := (hc₃.comp_clm (ContinuousLinearMap.fst ℝ X₁ X₂)).add
      (hc₄.comp_clm (ContinuousLinearMap.snd ℝ X₁ X₂))
    have h := ((hs₁.clm_comp (ContinuousLinearMap.inl ℝ H₁ H₂)).add
      (hs₂.clm_comp (ContinuousLinearMap.inr ℝ H₁ H₂))).clm_comp
        (U.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (E₂.symm : H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)))
    refine (congrArg IsCompactOperator (funext fun a => ?_)).mpr h
    simp [hK, E₂, SpectralFlow.CompactResolvent.pairOp_apply]
  · obtain ⟨a, b⟩ := a
    simp only [SpectralFlow.CompactResolvent.pairOp_apply, hUX, map_add, e₁, e₂, e₃, e₄,
      ContinuousLinearMap.comp_apply, hK]
    show _ = U (WithLp.toLp 2 (A₁ a, A₂ b)) + U (U _)
    rw [hUU, hU, ← WithLp.toLp_add, Prod.mk_add_mk]
    congr 2 <;> abel
  · obtain ⟨a, b⟩ := a
    simp only [SpectralFlow.CompactResolvent.pairOp_apply, hUX, map_add, d₁, d₂, _root_.zero_apply,
      zero_add, hU, map_zero, d₄]
  · simp only [hU, map_add, c₁, c₂, c₃, c₄]
  · simp only [hU, map_add, c₁', c₂', c₃, c₄']

end Exchange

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

/-- A map of jets to triples **commutes with the turn** by the direction of `u` and the field `q`
of triples, on both. -/
def CommutesWithTurn (he : IsLocalFrameOn I E ∞ e univ) (u : (y : M) → TangentSpace I y)
    (q : M → Fin 3 → ℝ)
    (A : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)) : Prop :=
  ∃ (J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e))
    (JX : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he)),
    (∀ v, J (J v) = -v) ∧ (∀ a, tripleIncl he (JX a) = J (tripleIncl he a)) ∧
    (∀ a, A (JX a) = J (A a)) ∧ ∀ v, J v =ᵐ[frameVolume e] fun x =>
      tripleEquiv (turnPair (direction he u x, q x) (tripleEquiv.symm (v x)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The defect depends only on the field near the point. -/
private theorem turnDefect_congr (he : IsLocalFrameOn I E ∞ e univ) {q q' : M → Fin 3 → ℝ} {y : M}
    (h : q =ᶠ[𝓝 y] q') : turnDefect he q y = turnDefect he q' y := by
  have hd : ∀ i, frameDeriv e i q y = frameDeriv e i q' y := fun i => by
    unfold frameDeriv
    rw [h.mfderiv_eq]
    rfl
  show (-(1 / 2) : ℝ) • (_ : V₈ →L[ℝ] V₈) = (-(1 / 2) : ℝ) • _
  simp only [hd, h.eq_of_nhds]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Turns which agree where a function does not vanish commute with its multiplication. -/
private theorem scaling_turn {n q q' : M → Fin 3 → ℝ} {φ : M → ℝ}
    (hqq : ∀ y, φ y ≠ 0 → q y = q' y)
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {J J' : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => φ y • w y)
    (hJ : ∀ v, J v =ᵐ[frameVolume e] fun y =>
      tripleEquiv (turnPair (n y, q y) (tripleEquiv.symm (v y))))
    (hJ' : ∀ v, J' v =ᵐ[frameVolume e] fun y =>
      tripleEquiv (turnPair (n y, q' y) (tripleEquiv.symm (v y))))
    (v : Lp TripleSpace 2 (frameVolume e)) : P (J v) = J' (P v) := by
  refine Lp.ext ?_
  filter_upwards [hP (J v), hJ v, hJ' (P v), hP v] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rcases eq_or_ne (φ y) 0 with h0 | h0
  · simp [h0]
  · simp [hqq y h0]

omit [T2Space M] [T2Space N] [T2Space S] [BoundarylessManifold I N] [SigmaCompactSpace N] in
/-- Turns which correspond through the piece commute with the transport. -/
private theorem overlapMap_turn (h : IsFrameOverlap hf' f e e' j j') {χM : M → ℝ}
    (h0 : ∀ y ∉ j.target, χM y = 0) {n q : M → Fin 3 → ℝ} {n' q' : N → Fin 3 → ℝ}
    (hn : ∀ x, n (j x) = frameMatrix hf' f x *ᵥ n' (j' x))
    (hq : ∀ x, q (j x) = frameMatrix hf' f x *ᵥ q' (j' x))
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {J : Lp TripleSpace 2 (frameVolume e) →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {J' : Lp TripleSpace 2 (frameVolume e') →ₗ[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hJ : ∀ v, J v =ᵐ[frameVolume e] fun y =>
      tripleEquiv (turnPair (n y, q y) (tripleEquiv.symm (v y))))
    (hJ' : ∀ v, J' v =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (turnPair (n' y, q' y) (tripleEquiv.symm (v y))))
    (w : Lp TripleSpace 2 (frameVolume e')) : T (J' w) = J (T w) := by
  refine Lp.ext ?_
  filter_upwards [hT (J' w), h.ae_eq_comp_symm (hJ' w), hJ (T w), hT w] with y h1 h2 h3 h4
  rw [h1, h3, h4]
  by_cases hy : y ∈ j.target
  · obtain ⟨x, rfl⟩ : ∃ x, j x = y := ⟨_, j.right_inv hy⟩
    have hx : x ∈ j.source := h.source_eq ▸ mem_univ x
    rw [h2 hy, j.left_inv hx, hn x, hq x]
    simp only [map_smul, tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply,
      turnPair_tripleRotation (h.orthogonal x) (h.det_eq_one x)]
  · simp [h0 y hy]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The change of the defect does not see what is multiplied by a function vanishing where the
fields differ. -/
private theorem change_scaling (he : IsLocalFrameOn I E ∞ e univ) {q₁ q₂ : M → Fin 3 → ℝ}
    {φ : M → ℝ} (hqq : ∀ y, φ y ≠ 0 → turnDefect he q₁ y = turnDefect he q₂ y)
    {C : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hC : ∀ a, C a =ᵐ[frameVolume e] fun y =>
      tripleEquiv (turnDefect he q₂ y (a.1 y).1 - turnDefect he q₁ y (a.1 y).1))
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => φ y • w y)
    (hPj : ∀ J, tripleIncl he (PX J) = P (tripleIncl he J))
    (a : ↥(frameSobolevJets V₈ he)) : C (PX a) = 0 ∧ P (C a) = 0 := by
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · have h4 := coeFn_tripleIncl he (PX a)
    rw [hPj] at h4
    filter_upwards [hC (PX a), hP (tripleIncl he a), h4,
      coeFn_tripleIncl he a, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with y h1 h2 h3 h5 h6
    rw [h1, h6, Pi.zero_apply]
    have hv : ((PX a).1 y).1 = φ y • (a.1 y).1 := tripleEquiv.injective (by
      rw [← h3, h2, h5, map_smul])
    rcases eq_or_ne (φ y) 0 with h0 | h0
    · simp [hv, h0]
    · simp [hqq y h0]
  · filter_upwards [hP (C a), hC a, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with y h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    rcases eq_or_ne (φ y) 0 with h0 | h0
    · simp [h0]
    · simp [hqq y h0]

omit [T2Space M] [T2Space N] [SigmaCompactSpace N] [T2Space S] in
/-- Changes of defects which correspond through the piece commute with the transport. -/
private theorem change_overlapMap (h : IsFrameOverlap hf' f e e' j j')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {χM : M → ℝ}
    (h0 : ∀ y ∉ j.target, χM y = 0) {q₁ q₂ : M → Fin 3 → ℝ} {q₁' q₂' : N → Fin 3 → ℝ}
    (hD₁ : ∀ x v, turnDefect he q₁ (j x) (tripleRotation (frameMatrix hf' f x) v) =
      tripleRotation (frameMatrix hf' f x) (turnDefect he' q₁' (j' x) v))
    (hD₂ : ∀ x v, turnDefect he q₂ (j x) (tripleRotation (frameMatrix hf' f x) v) =
      tripleRotation (frameMatrix hf' f x) (turnDefect he' q₂' (j' x) v))
    {C : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {C' : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hC : ∀ a, C a =ᵐ[frameVolume e] fun y =>
      tripleEquiv (turnDefect he q₂ y (a.1 y).1 - turnDefect he q₁ y (a.1 y).1))
    (hC' : ∀ a, C' a =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (turnDefect he' q₂' y (a.1 y).1 - turnDefect he' q₁' y (a.1 y).1))
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hTj : ∀ J, tripleIncl he (TX J) = T (tripleIncl he' J))
    (b : ↥(frameSobolevJets V₈ he')) : C (TX b) = T (C' b) := by
  have h4 := coeFn_tripleIncl he (TX b)
  rw [hTj] at h4
  refine Lp.ext ?_
  filter_upwards [hC (TX b), hT (C' b), h.ae_eq_comp_symm (hC' b), h4,
    hT (tripleIncl he' b), h.ae_eq_comp_symm (coeFn_tripleIncl he' b)] with y h1 h2 h3 h4 h5 h6
  rw [h1, h2]
  by_cases hy : y ∈ j.target
  · obtain ⟨x, rfl⟩ : ∃ x, j x = y := ⟨_, j.right_inv hy⟩
    have hx : x ∈ j.source := h.source_eq ▸ mem_univ x
    have hv : ((TX b).1 (j x)).1 =
        χM (j x) • tripleRotation (frameMatrix hf' f x) (b.1 (j' x)).1 := tripleEquiv.injective (by
      rw [← h4, h5, h6 hy, j.left_inv hx, map_smul, tripleConj_apply,
        ContinuousLinearEquiv.symm_apply_apply])
    rw [h3 hy, j.left_inv hx, hv]
    simp only [map_smul, hD₁, hD₂, tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply,
      map_sub, smul_sub]
  · have hv : ((TX b).1 y).1 = 0 := tripleEquiv.injective (by
      rw [← h4, h5, h0 y hy, zero_smul, map_zero])
    simp [hv, h0 y hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace S] [BorelSpace S]
  [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S] [IsManifold I ∞ M]
  [IsManifold I ∞ S] in
/-- The sine and the cosine of the angle of a shared cut-off. -/
private theorem exists_angleCutoffs {δ : ℝ} {s : S → ℝ} {sM : M → ℝ}
    (hM : IsSharedCutoff e j δ s sM) (hj : j.source = univ) (hc : HasCompactSupport s) :
    ∃ δ' : ℝ, IsSharedCutoff e j δ' (fun x => Real.sin (Real.pi / 2 * s x))
        (fun y => Real.sin (Real.pi / 2 * sM y)) ∧
      IsBoundedCutoff e (fun y => Real.cos (Real.pi / 2 * sM y)) ∧
      HasCompactSupport fun y => Real.cos (Real.pi / 2 * sM y) - 1 := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => Real.pi / 2 * t) (Real.pi / 2) t := fun t => by
    simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
  have hb : ∀ y i, |frameDeriv e i sM y| ≤ δ := fun y i => hM.abs_frameDeriv_le i y
  have hsin : IsBoundedCutoff e fun y => Real.sin (Real.pi / 2 * sM y) :=
    isBoundedCutoff_comp hM.contMDiff' hb
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) (C := max 1 (Real.pi / 2)) fun (t : ℝ) =>
      ⟨(Real.abs_sin_le_one _).trans (le_max_left _ _), by
        rw [show (Real.sin ∘ fun t : ℝ => Real.pi / 2 * id t) =
          fun t => Real.sin (Real.pi / 2 * t) from rfl, (hlin t).sin.deriv, abs_mul, abs_of_nonneg hpi]
        exact (mul_le_of_le_one_left hpi (Real.abs_cos_le_one _)).trans (le_max_right _ _)⟩
  have hcos : IsBoundedCutoff e fun y => Real.cos (Real.pi / 2 * sM y) :=
    isBoundedCutoff_comp hM.contMDiff' hb
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) (C := max 1 (Real.pi / 2)) fun t =>
      ⟨(Real.abs_cos_le_one _).trans (le_max_left _ _), by
        rw [show (Real.cos ∘ fun t : ℝ => Real.pi / 2 * id t) =
          fun t => Real.cos (Real.pi / 2 * t) from rfl, (hlin t).cos.deriv, abs_mul, abs_neg, abs_of_nonneg hpi]
        exact (mul_le_of_le_one_left hpi (Real.abs_sin_le_one _)).trans (le_max_right _ _)⟩
  obtain ⟨C, hC⟩ := hsin.exists_bound
  refine ⟨max C 0, ⟨(Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).comp_contMDiff
      hM.contMDiff, hsin.contMDiff, hj ▸ subset_univ _, ?_, fun x hx => by
        simp only [hM.apply_eq x hx], fun y => Real.abs_sin_le_one _, le_max_right _ _,
      fun i y => ((hC y).2 i).trans (le_max_left _ _)⟩, hcos, ?_⟩
  · exact (tsupport_comp_subset (g := fun t : ℝ => Real.sin (Real.pi / 2 * t)) (by simp) sM).trans
      hM.tsupport_subset'
  · refine HasCompactSupport.intro
      (hc.image_of_continuousOn (j.continuousOn.mono (hj ▸ subset_univ _))) fun y hy => ?_
    have h0 : sM y = 0 := by
      by_cases hyt : y ∈ j.target
      · rw [← j.right_inv hyt, hM.apply_eq _ (j.map_target hyt)]
        exact image_eq_zero_of_notMem_tsupport fun h' => hy ⟨_, h', j.right_inv hyt⟩
      · exact hM.eq_zero' hyt
    simp [h0]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [ChartedSpace H S] [IsManifold I ∞ S] [MeasurableSpace S] [BorelSpace S]
  [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S] in
/-- The fields agree near the points where the cosine does not vanish. -/
private theorem eventuallyEq_of_cos_ne_zero {s : S → ℝ} {sM : M → ℝ} (hsM : Continuous sM)
    (happ : ∀ x, sM (j x) = s x) {q₁ q₂ : M → Fin 3 → ℝ}
    (hoff : ∀ y, q₁ y ≠ q₂ y → y ∈ j '' {x | s x = 1}) {y : M}
    (hy : Real.cos (Real.pi / 2 * sM y) ≠ 0) : q₁ =ᶠ[𝓝 y] q₂ := by
  filter_upwards [(Real.continuous_cos.comp (continuous_const.mul hsM)).continuousAt.eventually_ne hy]
    with z hz
  by_contra h
  obtain ⟨x, hx, rfl⟩ := hoff z h
  exact hz (by simp [happ x, show s x = 1 from hx])

namespace IsFrameOverlap

section Assembly

variable {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  (h : IsFrameOverlap hf' f e e' j j') (hf : IsLocalFrameOn I E ∞ f univ)
  (hu : ContMDiff I I.tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle I M)) ∧ ∀ y, u y ≠ 0)
  (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
  (hdir : ∀ x, direction he u (j x) = frameMatrix hf' f x *ᵥ direction he' u' (j' x))
  {q₁ q₂ : M → Fin 3 → ℝ} {q₁' q₂' : N → Fin 3 → ℝ}
  (hq₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁) (hq₂ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂)
  (hq₁' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁') (hq₂' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂')
  (hq₁1 : ∀ y, q₁ y ⬝ᵥ q₁ y = 1) (hq₁'1 : ∀ y, q₁' y ⬝ᵥ q₁' y = 1)
  (hq₂'1 : ∀ y, q₂' y ⬝ᵥ q₂' y = 1)
  (hqq₁ : ∀ x, q₁ (j x) = frameMatrix hf' f x *ᵥ q₁' (j' x))
  (hqq₂ : ∀ x, q₂ (j x) = frameMatrix hf' f x *ᵥ q₂' (j' x))
  {χ : S → ℝ} {δ δ' : ℝ} {χM ψM : M → ℝ} {χN ψN : N → ℝ}
  (hM : IsSharedCutoff e j δ χ χM) (hN : IsSharedCutoff e' j' δ' χ χN)
  (hψ : ∀ y, ψM y ≠ 0 → q₁ =ᶠ[𝓝 y] q₂) (hψ' : ∀ y, ψN y ≠ 0 → q₁' =ᶠ[𝓝 y] q₂')
  [CompleteSpace ↥(frameSobolevJets V₈ he)] [CompleteSpace ↥(frameSobolevJets V₈ he')]
  {A₁ C₁ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
  {A₂ C₂ : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
  (hC₁ : ∀ a, C₁ a =ᵐ[frameVolume e] fun y =>
    tripleEquiv (turnDefect he q₂ y (a.1 y).1 - turnDefect he q₁ y (a.1 y).1))
  (hC₂ : ∀ a, C₂ a =ᵐ[frameVolume e'] fun y =>
    tripleEquiv (turnDefect he' q₂' y (a.1 y).1 - turnDefect he' q₁' y (a.1 y).1))
  {g : ℝ} (hg : 0 < g)
  (hgap₁ : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he) (A₁ + t • C₁) g)
  (hgap₂ : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he') (A₂ + t • C₂) g)
  (hJ₁ : CommutesWithTurn he u q₁ A₁) (hJ₁' : CommutesWithTurn he u q₂ (A₁ + C₁))
  (hJ₂ : CommutesWithTurn he' u' q₁' A₂) (hJ₂' : CommutesWithTurn he' u' q₂' (A₂ + C₂))
include h hf hdir hq₁ hq₂ hq₁' hq₂' hq₁'1 hq₂'1 hqq₁ hqq₂ hM hN hψ hψ' hC₁ hC₂ hg hgap₁ hgap₂
  hJ₁ hJ₁' hJ₂ hJ₂'

/-- The excision, for given maps. -/
private theorem negOnePow_segmentFlow_eq_of_maps
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {T' : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {P' : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {TX' : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {PX' : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hψe : ∀ x, ψM (j x) = ψN (j' x)) (hsum : ∀ y, χM y ^ 2 + ψM y ^ 2 = 1)
    (hsum' : ∀ y, χN y ^ 2 + ψN y ^ 2 = 1)
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hT' : ∀ w, T' w =ᵐ[frameVolume e'] fun y => χN y •
      tripleConj (tripleRotation (frameMatrix hf f' (j'.symm y))) (w (j (j'.symm y))))
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => ψM y • w y)
    (hP' : ∀ w, P' w =ᵐ[frameVolume e'] fun y => ψN y • w y)
    (hTj : ∀ J, tripleIncl he (TX J) = T (tripleIncl he' J))
    (hTj' : ∀ J, tripleIncl he' (TX' J) = T' (tripleIncl he J))
    (hPj : ∀ J, tripleIncl he (PX J) = P (tripleIncl he J))
    (hPj' : ∀ J, tripleIncl he' (PX' J) = P' (tripleIncl he' J))
    {K₁ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {K₂ : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {K₃ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {K₄ : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hK₁ : IsCompactOperator (K₁ ∘L tripleIncl he))
    (hK₂ : IsCompactOperator (K₂ ∘L tripleIncl he'))
    (hK₃ : IsCompactOperator (K₃ ∘L tripleIncl he))
    (hK₄ : IsCompactOperator (K₄ ∘L tripleIncl he'))
    (e₁ : ∀ a, A₁ (PX a) = P (A₁ a) + K₁ (tripleIncl he a))
    (e₂ : ∀ b, A₁ (TX b) = T (A₂ b) + K₂ (tripleIncl he' b))
    (e₃ : ∀ a, A₂ (TX' a) = T' (A₁ a) + K₃ (tripleIncl he a))
    (e₄ : ∀ b, A₂ (PX' b) = P' (A₂ b) + K₄ (tripleIncl he' b)) :
    (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (SpectralFlow.segmentFlow (tripleIncl he') (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  have hPn : ∀ w, (-P') w =ᵐ[frameVolume e'] fun y => -ψN y • w y := fun w => by
    filter_upwards [Lp.coeFn_neg (P' w), hP' w] with y h1 h2
    rw [_root_.neg_apply, h1, Pi.neg_apply, h2, neg_smul]
  have hPjn : ∀ J, tripleIncl he' ((-PX') J) = (-P') (tripleIncl he' J) := fun J => by
    simp only [_root_.neg_apply, map_neg, hPj']
  obtain ⟨U, UX, hU, hUU, hUX, hUXj⟩ :=
    h.exists_swapMap hf he he' hM hN hψe hsum hsum' hT hT' hP hPn hTj hTj' hPj hPjn
  obtain ⟨J₁, JX₁, hJJ₁, hj₁, hAJ₁, hJf₁⟩ := hJ₁
  obtain ⟨J₁', JX₁', -, hj₁', hAJ₁', hJf₁'⟩ := hJ₁'
  obtain ⟨J₂, JX₂, hJJ₂, hj₂, hAJ₂, hJf₂⟩ := hJ₂
  obtain ⟨J₂', JX₂', hJJ₂', hj₂', hAJ₂', hJf₂'⟩ := hJ₂'
  have hrev : ∀ (a : M → Fin 3 → ℝ) (a' : N → Fin 3 → ℝ),
      (∀ x, a (j x) = frameMatrix hf' f x *ᵥ a' (j' x)) →
      ∀ x, a' (j' x) = frameMatrix hf f' x *ᵥ a (j x) := fun a a' haa x => by
    rw [haa x, Matrix.mulVec_mulVec, Manifold.frameMatrix_mul_frameMatrix hf hf', Matrix.one_mulVec]
  refine negOnePow_segmentFlow_eq_of_exchange hg hgap₁ hgap₂ hU hUU hUX hUXj hK₁ hK₂ hK₃
    (K₄ := -K₄) hK₄.neg e₁ e₂ e₃ (fun b => ?_)
    (fun a => (change_scaling he (fun y hy => turnDefect_congr he (hψ y hy)) hC₁ hP hPj a).1)
    (change_overlapMap h he he' (fun y hy => hM.eq_zero' hy)
      (h.turnDefect_eq hf he he' hq₁ hq₁' hq₁'1 hqq₁)
      (h.turnDefect_eq hf he he' hq₂ hq₂' hq₂'1 hqq₂) hC₁ hC₂ hT hTj) (fun b => ?_)
    hJJ₁ hJJ₂ hJJ₂' hj₁ hj₁' hj₂ hj₂' hAJ₁ hAJ₁' hAJ₂ hAJ₂'
    (scaling_turn (fun _ _ => rfl) hP hJf₁ hJf₁)
    (scaling_turn (fun y hy => (hψ y hy).eq_of_nhds) hP hJf₁ hJf₁')
    (overlapMap_turn h (fun y hy => hM.eq_zero' hy) hdir hqq₁ hT hJf₁ hJf₂)
    (overlapMap_turn h (fun y hy => hM.eq_zero' hy) hdir hqq₂ hT hJf₁' hJf₂')
    (overlapMap_turn (h.symm hf) (fun y hy => hN.eq_zero' hy) (hrev _ _ hdir) (hrev _ _ hqq₁)
      hT' hJf₂ hJf₁)
    (fun w => ?_) (fun w => ?_)
  · simp only [_root_.neg_apply, map_neg, e₄, neg_add]
  · rw [_root_.neg_apply, (change_scaling he' (fun y hy => turnDefect_congr he' (hψ' y hy)) hC₂
      hP' hPj' b).2, neg_zero]
  · rw [_root_.neg_apply, _root_.neg_apply, map_neg,
      scaling_turn (fun _ _ => rfl) hP' hJf₂ hJf₂ w]
  · rw [_root_.neg_apply, _root_.neg_apply, map_neg,
      scaling_turn (fun y hy => (hψ' y hy).eq_of_nhds.symm) hP' hJf₂' hJf₂ w]

include hu hu' hq₁1 in
/-- The excision, for given transports. -/
private theorem negOnePow_segmentFlow_eq_of_transports (hc : HasCompactSupport χ)
    {ρ : M → C₇} {ρ' : N → C₇}
    (hρ : ∀ x ∈ tsupport χ, ρ (j x) = 0 ∧ ρ' (j' x) = 0)
    (hA₁ : ∀ a, A₁ a =ᵐ[frameVolume e] fun y =>
      tripleEquiv (scaledSymbol he u y (ρ y) (a.1 y) + turnDefect he q₁ y (a.1 y).1))
    (hA₂ : ∀ a, A₂ a =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (scaledSymbol he' u' y (ρ' y) (a.1 y) + turnDefect he' q₁' y (a.1 y).1))
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {T' : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {P' : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {TX' : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {PX' : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hψe : ∀ x, ψM (j x) = ψN (j' x)) (hsum : ∀ y, χM y ^ 2 + ψM y ^ 2 = 1)
    (hsum' : ∀ y, χN y ^ 2 + ψN y ^ 2 = 1)
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hT' : ∀ w, T' w =ᵐ[frameVolume e'] fun y => χN y •
      tripleConj (tripleRotation (frameMatrix hf f' (j'.symm y))) (w (j (j'.symm y))))
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => ψM y • w y)
    (hP' : ∀ w, P' w =ᵐ[frameVolume e'] fun y => ψN y • w y)
    (hTj : ∀ J, tripleIncl he (TX J) = T (tripleIncl he' J))
    (hTj' : ∀ J, tripleIncl he' (TX' J) = T' (tripleIncl he J))
    (hPj : ∀ J, tripleIncl he (PX J) = P (tripleIncl he J))
    (hPj' : ∀ J, tripleIncl he' (PX' J) = P' (tripleIncl he' J))
    (hTX : ∀ J, ∀ᵐ y ∂frameVolume e, (TX J).1 y =
      (χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
          (J.1 (j' (j.symm y)))).1,
        fun i => χM y • (jetTransportAt hf' f (fun x => tripleRotation (frameMatrix hf' f x))
            (j.symm y) (J.1 (j' (j.symm y)))).2 i +
          frameDeriv e i χM y • (jetTransportAt hf' f
            (fun x => tripleRotation (frameMatrix hf' f x)) (j.symm y)
            (J.1 (j' (j.symm y)))).1))
    (hTX' : ∀ J, ∀ᵐ y ∂frameVolume e', (TX' J).1 y =
      (χN y • (jetTransportAt hf f' (fun x => tripleRotation (frameMatrix hf f' x)) (j'.symm y)
          (J.1 (j (j'.symm y)))).1,
        fun i => χN y • (jetTransportAt hf f' (fun x => tripleRotation (frameMatrix hf f' x))
            (j'.symm y) (J.1 (j (j'.symm y)))).2 i +
          frameDeriv e' i χN y • (jetTransportAt hf f'
            (fun x => tripleRotation (frameMatrix hf f' x)) (j'.symm y)
            (J.1 (j (j'.symm y)))).1))
    {K₁ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {K₄ : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hK₁ : IsCompactOperator (K₁ ∘L tripleIncl he))
    (hK₄ : IsCompactOperator (K₄ ∘L tripleIncl he'))
    (e₁ : ∀ a, A₁ (PX a) = P (A₁ a) + K₁ (tripleIncl he a))
    (e₄ : ∀ b, A₂ (PX' b) = P' (A₂ b) + K₄ (tripleIncl he' b)) :
    (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (SpectralFlow.segmentFlow (tripleIncl he') (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  obtain ⟨K₂, hK₂, e₂⟩ := h.exists_commutator_overlapMap hf he he' hu hu' hdir hq₁ hq₁' hq₁'1
    hqq₁ hc hM hρ hA₁ hA₂ hT hTX
  have hrev : ∀ (a : M → Fin 3 → ℝ) (a' : N → Fin 3 → ℝ),
      (∀ x, a (j x) = frameMatrix hf' f x *ᵥ a' (j' x)) →
      ∀ x, a' (j' x) = frameMatrix hf f' x *ᵥ a (j x) := fun a a' haa x => by
    rw [haa x, Matrix.mulVec_mulVec, Manifold.frameMatrix_mul_frameMatrix hf hf', Matrix.one_mulVec]
  obtain ⟨K₃, hK₃, e₃⟩ := (h.symm hf).exists_commutator_overlapMap hf' he' he hu' hu
    (hrev _ _ hdir) hq₁' hq₁ hq₁1 (hrev _ _ hqq₁) hc hN (fun x hx => (hρ x hx).symm) hA₂ hA₁
    hT' hTX'
  exact negOnePow_segmentFlow_eq_of_maps h hf hdir hq₁ hq₂ hq₁' hq₂' hq₁'1 hq₂'1 hqq₁ hqq₂ hM hN
    hψ hψ' hC₁ hC₂ hg hgap₁ hgap₂ hJ₁ hJ₁' hJ₂ hJ₂' hψe hsum hsum' hT hT' hP hP' hTj hTj' hPj
    hPj' hK₁ hK₂ hK₃ hK₄ e₁ e₂ e₃ e₄

include hu hu' hq₁1 in
/-- The excision, for given cut-offs. -/
private theorem negOnePow_segmentFlow_eq_of_cutoffs (hc : HasCompactSupport χ)
    (hψb : IsBoundedCutoff e ψM) (hψb' : IsBoundedCutoff e' ψN)
    (hψc : HasCompactSupport fun y => ψM y - 1) (hψc' : HasCompactSupport fun y => ψN y - 1)
    (hψe : ∀ x, ψM (j x) = ψN (j' x)) (hsum : ∀ y, χM y ^ 2 + ψM y ^ 2 = 1)
    (hsum' : ∀ y, χN y ^ 2 + ψN y ^ 2 = 1) {ρ : M → C₇} {ρ' : N → C₇}
    (hρ : ∀ x ∈ tsupport χ, ρ (j x) = 0 ∧ ρ' (j' x) = 0)
    (hA₁ : ∀ a, A₁ a =ᵐ[frameVolume e] fun y =>
      tripleEquiv (scaledSymbol he u y (ρ y) (a.1 y) + turnDefect he q₁ y (a.1 y).1))
    (hA₂ : ∀ a, A₂ a =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (scaledSymbol he' u' y (ρ' y) (a.1 y) + turnDefect he' q₁' y (a.1 y).1)) :
    (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (SpectralFlow.segmentFlow (tripleIncl he') (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  obtain ⟨T, TX, hT, hTX, hTj⟩ := h.exists_overlapMap hf he he' hc hM hN
  obtain ⟨T', TX', hT', hTX', hTj'⟩ := (h.symm hf).exists_overlapMap hf' he' he hc hN hM
  obtain ⟨P, PX, hP, hPX, hPj⟩ := exists_scalingMap he hψb
  obtain ⟨P', PX', hP', hPX', hPj'⟩ := exists_scalingMap he' hψb'
  obtain ⟨K₁, hK₁, e₁⟩ := exists_commutator_scalingMap (u := u) (q := q₁) he (ρ := ρ)
    hψb.contMDiff hψc hA₁ hP hPX
  obtain ⟨K₄, hK₄, e₄⟩ := exists_commutator_scalingMap (u := u') (q := q₁') he' (ρ := ρ')
    hψb'.contMDiff hψc' hA₂ hP' hPX'
  exact negOnePow_segmentFlow_eq_of_transports h hf hu hu' hdir hq₁ hq₂ hq₁' hq₂' hq₁1 hq₁'1
    hq₂'1 hqq₁ hqq₂ hM hN hψ hψ' hC₁ hC₂ hg hgap₁ hgap₂ hJ₁ hJ₁' hJ₂ hJ₂' hc hρ hA₁ hA₂ hψe hsum
    hsum' hT hT' hP hP' hTj hTj' hPj hPj' hTX hTX' hK₁ hK₄ e₁ e₄

end Assembly

/-- **Excision of defects.**  The segments between two defects on two manifolds with a common
piece have one parity of flow, when the fields correspond on the piece and agree outside a
compact part of it and the configurations vanish near that part. -/
theorem negOnePow_segmentFlow_eq_of_defects (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu : ContMDiff I I.tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle I M)) ∧ ∀ y, u y ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle I N)) ∧ ∀ y, u' y ≠ 0)
    (hdir : ∀ x, direction he u (j x) = frameMatrix hf' f x *ᵥ direction he' u' (j' x))
    {q₁ q₂ : M → Fin 3 → ℝ} {q₁' q₂' : N → Fin 3 → ℝ}
    (hq₁ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁) (hq₂ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂)
    (hq₁' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₁') (hq₂' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ q₂')
    (hq₁1 : ∀ y, q₁ y ⬝ᵥ q₁ y = 1) (hq₁'1 : ∀ y, q₁' y ⬝ᵥ q₁' y = 1) (hq₂'1 : ∀ y, q₂' y ⬝ᵥ q₂' y = 1)
    (hqq₁ : ∀ x, q₁ (j x) = frameMatrix hf' f x *ᵥ q₁' (j' x))
    (hqq₂ : ∀ x, q₂ (j x) = frameMatrix hf' f x *ᵥ q₂' (j' x))
    {s : S → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hsc : HasCompactSupport s) (hs1 : ∀ x, |s x| ≤ 1)
    (hoff : ∀ y, q₁ y ≠ q₂ y → y ∈ j '' {x | s x = 1})
    (hoff' : ∀ y, q₁' y ≠ q₂' y → y ∈ j' '' {x | s x = 1})
    {ρ : M → C₇} {ρ' : N → C₇} (hρ : ∀ x ∈ tsupport s, ρ (j x) = 0 ∧ ρ' (j' x) = 0)
    [CompleteSpace ↥(frameSobolevJets V₈ he)] [CompleteSpace ↥(frameSobolevJets V₈ he')]
    {A₁ C₁ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {A₂ C₂ : ↥(frameSobolevJets V₈ he') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hA₁ : ∀ a, A₁ a =ᵐ[frameVolume e] fun y =>
      tripleEquiv (scaledSymbol he u y (ρ y) (a.1 y) + turnDefect he q₁ y (a.1 y).1))
    (hC₁ : ∀ a, C₁ a =ᵐ[frameVolume e] fun y =>
      tripleEquiv (turnDefect he q₂ y (a.1 y).1 - turnDefect he q₁ y (a.1 y).1))
    (hA₂ : ∀ a, A₂ a =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (scaledSymbol he' u' y (ρ' y) (a.1 y) + turnDefect he' q₁' y (a.1 y).1))
    (hC₂ : ∀ a, C₂ a =ᵐ[frameVolume e'] fun y =>
      tripleEquiv (turnDefect he' q₂' y (a.1 y).1 - turnDefect he' q₁' y (a.1 y).1))
    {g : ℝ} (hg : 0 < g)
    (hgap₁ : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he) (A₁ + t • C₁) g)
    (hgap₂ : ∀ t ∈ Icc (0 : ℝ) 1, SpectralFlow.GapResolvent (tripleIncl he') (A₂ + t • C₂) g)
    (hJ₁ : CommutesWithTurn he u q₁ A₁) (hJ₁' : CommutesWithTurn he u q₂ (A₁ + C₁))
    (hJ₂ : CommutesWithTurn he' u' q₁' A₂) (hJ₂' : CommutesWithTurn he' u' q₂' (A₂ + C₂)) :
    (SpectralFlow.segmentFlow (tripleIncl he) (fun t : ℝ => A₁ + t • C₁) 0 1).negOnePow =
      (SpectralFlow.segmentFlow (tripleIncl he') (fun t : ℝ => A₂ + t • C₂) 0 1).negOnePow := by
  obtain ⟨δ₀, sM, hsM⟩ := h.exists_cutoff he hs hsc hs1
  obtain ⟨δ₀', sN, hsN⟩ := (h.symm hf).exists_cutoff he' hs hsc hs1
  have happ : ∀ x, sM (j x) = s x := fun x => hsM.apply_eq x (h.source_eq ▸ mem_univ x)
  have happ' : ∀ x, sN (j' x) = s x := fun x => hsN.apply_eq x (h.source_eq' ▸ mem_univ x)
  obtain ⟨δ, hM, hψb, hψc⟩ := exists_angleCutoffs hsM h.source_eq hsc
  obtain ⟨δ', hN, hψb', hψc'⟩ := exists_angleCutoffs hsN h.source_eq' hsc
  have hsub : tsupport (fun x => Real.sin (Real.pi / 2 * s x)) ⊆ tsupport s :=
    tsupport_comp_subset (g := fun t : ℝ => Real.sin (Real.pi / 2 * t)) (by simp) s
  exact negOnePow_segmentFlow_eq_of_cutoffs h hf hu hu' hdir hq₁ hq₂ hq₁' hq₂' hq₁1 hq₁'1 hq₂'1
    hqq₁ hqq₂ hM hN
    (fun y hy => eventuallyEq_of_cos_ne_zero hsM.contMDiff'.continuous happ hoff hy)
    (fun y hy => eventuallyEq_of_cos_ne_zero hsN.contMDiff'.continuous happ' hoff' hy)
    hC₁ hC₂ hg hgap₁ hgap₂ hJ₁ hJ₁' hJ₂ hJ₂'
    (hc := HasCompactSupport.of_support_subset_isCompact hsc ((subset_tsupport _).trans hsub))
    (hψb := hψb) (hψb' := hψb') (hψc := hψc) (hψc' := hψc')
    (hψe := fun x => by simp only [happ, happ'])
    (hsum := fun y => Real.sin_sq_add_cos_sq _) (hsum' := fun y => Real.sin_sq_add_cos_sq _)
    (hρ := fun x hx => hρ x (hsub hx)) (hA₁ := hA₁) (hA₂ := hA₂)

end IsFrameOverlap

end SeibergWitten

end
