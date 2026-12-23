/-
The exchange of cut off triples between two framed manifolds with a common piece.
-/
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Lemmas.SeibergWitten.TurnDefect.Overlap
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Exchanging triples through a common piece

Let `χ` be a cut-off on a common piece of two framed manifolds and `ψ` functions on the
manifolds which correspond there, with `ψ² + χ² = 1`.  The map
`(v, w) ↦ (ψ v + χ R w, χ R⁻¹ v - ψ w)`, with `R` the rotation between the frames, is a symmetric
involution of square integrable triples of the two manifolds, and it acts on triples of class
`L²_1`.

## Main results

* `SeibergWitten.exists_scalingMap`: multiplication by a bounded smooth function.
* `SeibergWitten.IsFrameOverlap.exists_swapMap`: the exchange.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

/-- Two maps on each of two Hilbert spaces and two between them, whose matrix is a symmetric
involution, give an isometry of the sum, which lifts to the domains. -/
private theorem exists_pairInvolution {H₁ H₂ X₁ X₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {j₁ : X₁ →L[ℝ] H₁} {j₂ : X₂ →L[ℝ] H₂} (hj₁ : Function.Injective j₁)
    (hj₂ : Function.Injective j₂) (P : H₁ →L[ℝ] H₁) (T : H₂ →L[ℝ] H₁) (T' : H₁ →L[ℝ] H₂)
    (P' : H₂ →L[ℝ] H₂) (PX : X₁ →L[ℝ] X₁) (TX : X₂ →L[ℝ] X₁) (TX' : X₁ →L[ℝ] X₂)
    (PX' : X₂ →L[ℝ] X₂) (hPj : ∀ a, j₁ (PX a) = P (j₁ a)) (hTj : ∀ b, j₁ (TX b) = T (j₂ b))
    (hTj' : ∀ a, j₂ (TX' a) = T' (j₁ a)) (hPj' : ∀ b, j₂ (PX' b) = P' (j₂ b))
    (h11 : ∀ v, P (P v) + T (T' v) = v) (h22 : ∀ w, P' (P' w) + T' (T w) = w)
    (h12 : ∀ w, P (T w) + T (P' w) = 0) (h21 : ∀ v, T' (P v) + P' (T' v) = 0)
    (hP : ∀ v v', ⟪P v, v'⟫ = ⟪v, P v'⟫) (hP' : ∀ w w', ⟪P' w, w'⟫ = ⟪w, P' w'⟫)
    (hT : ∀ v w, ⟪T w, v⟫ = ⟪w, T' v⟫) :
    ∃ (U : WithLp 2 (H₁ × H₂) ≃ₗᵢ[ℝ] WithLp 2 (H₁ × H₂)) (UX : (X₁ × X₂) ≃L[ℝ] (X₁ × X₂)),
      (∀ v w, U (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (P v + T w, T' v + P' w)) ∧
      (∀ z, U (U z) = z) ∧ (∀ a b, UX (a, b) = (PX a + TX b, TX' a + PX' b)) ∧
      ∀ a b, (j₁ (UX (a, b)).1, j₂ (UX (a, b)).2) =
        (P (j₁ a) + T (j₂ b), T' (j₁ a) + P' (j₂ b)) := by
  let U₀ : WithLp 2 (H₁ × H₂) →ₗ[ℝ] WithLp 2 (H₁ × H₂) :=
    { toFun := fun z => WithLp.toLp 2 (P (WithLp.ofLp z).1 + T (WithLp.ofLp z).2,
        T' (WithLp.ofLp z).1 + P' (WithLp.ofLp z).2)
      map_add' := fun z z' => (WithLp.ofLp_injective 2) (by simp; constructor <;> abel)
      map_smul' := fun c z => (WithLp.ofLp_injective 2) (by simp [smul_add]) }
  have hinv : ∀ z, U₀ (U₀ z) = z := fun z => (WithLp.ofLp_injective 2) <| by
    set v := (WithLp.ofLp z).1
    set w := (WithLp.ofLp z).2
    show (P (P v + T w) + T (T' v + P' w), T' (P v + T w) + P' (T' v + P' w)) = _
    refine Prod.ext ?_ ?_ <;> simp only [map_add]
    · rw [show P (P v) + P (T w) + (T (T' v) + T (P' w)) =
        (P (P v) + T (T' v)) + (P (T w) + T (P' w)) by abel, h11, h12, add_zero]
    · rw [show T' (P v) + T' (T w) + (P' (T' v) + P' (P' w)) =
        (P' (P' w) + T' (T w)) + (T' (P v) + P' (T' v)) by abel, h22, h21, add_zero]
  have hsymm : ∀ z z', ⟪U₀ z, z'⟫ = ⟪z, U₀ z'⟫ := fun z z' => by
    have e1 : ⟪T' (WithLp.ofLp z).1, (WithLp.ofLp z').2⟫ =
        ⟪(WithLp.ofLp z).1, T (WithLp.ofLp z').2⟫ := by
      rw [real_inner_comm, ← hT, real_inner_comm]
    simp only [U₀, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_inner_apply, inner_add_left,
      inner_add_right, hP, hP', hT, e1]
    abel
  let W : (X₁ × X₂) →L[ℝ] (X₁ × X₂) := (PX.coprod TX).prod (TX'.coprod PX')
  have hWj : ∀ a, (j₁ (W a).1, j₂ (W a).2) =
      (P (j₁ a.1) + T (j₂ a.2), T' (j₁ a.1) + P' (j₂ a.2)) := fun a => by
    simp [W, hPj, hTj, hTj', hPj']
  have hW : ∀ a, W (W a) = a := fun a => by
    have h1 := hWj (W a)
    have h2 := hWj a
    simp only [Prod.mk.injEq] at h1 h2
    have h3 := congrArg WithLp.ofLp (hinv (WithLp.toLp 2 (j₁ a.1, j₂ a.2)))
    refine Prod.ext (hj₁ ?_) (hj₂ ?_)
    · rw [h1.1, h2.1, h2.2]
      exact congrArg Prod.fst h3
    · rw [h1.2, h2.1, h2.2]
      exact congrArg Prod.snd h3
  have hnorm : ∀ z, ‖U₀ z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hsymm, hinv]
  let eU : WithLp 2 (H₁ × H₂) ≃ₗ[ℝ] WithLp 2 (H₁ × H₂) :=
    LinearEquiv.ofLinearMap U₀ U₀ (LinearMap.ext hinv) (LinearMap.ext hinv)
  exact ⟨⟨eU, hnorm⟩,
    ContinuousLinearEquiv.equivOfInverse W W hW hW, fun v w => rfl, hinv, fun a b => rfl,
    fun a b => hWj (a, b)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e : Fin 3 → (y : M) → TangentSpace I y} {e' : Fin 3 → (y : N) → TangentSpace I y}

/-- **Multiplication by a bounded function** with bounded derivatives, on square integrable
triples and on jets. -/
theorem exists_scalingMap (he : IsLocalFrameOn I E ∞ e univ) {ψ : M → ℝ}
    (hψ : IsBoundedCutoff e ψ) :
    ∃ (P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e))
      (PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)),
      (∀ w, P w =ᵐ[frameVolume e] fun y => ψ y • w y) ∧
      (∀ J, ∀ᵐ y ∂frameVolume e, (PX J).1 y =
        (ψ y • (J.1 y).1, fun i => ψ y • (J.1 y).2 i + frameDeriv e i ψ y • (J.1 y).1)) ∧
      ∀ J, tripleIncl he (PX J) = P (tripleIncl he J) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨C, hC⟩ := hψ.exists_bound
  obtain ⟨P, hP⟩ := exists_transportLp_of_norm_le (ν := frameVolume e) (ν' := frameVolume e)
    (C := 1) (by rw [one_smul])
    (A := fun y => ψ y • ContinuousLinearMap.id ℝ TripleSpace)
    (hψ.contMDiff.continuous.smul continuous_const) (c := C) fun y => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC y).1
  have hP' : ∀ w, P w =ᵐ[frameVolume e] fun y => ψ y • w y := fun w => by
    filter_upwards [hP w] with y hy
    rw [hy]
    rfl
  refine ⟨P, jetSmul he hψ, hP', coeFn_jetSmul he hψ, fun J => Lp.ext ?_⟩
  filter_upwards [coeFn_tripleIncl he (jetSmul he hψ J), coeFn_jetSmul he hψ J,
    hP' (tripleIncl he J), coeFn_tripleIncl he J] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  exact map_smul tripleEquiv (ψ y) (J.1 y).1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [MeasurableSpace S]
  [BorelSpace S] [BoundarylessManifold I S] [T2Space S] [SigmaCompactSpace S]
  {f f' : Fin 3 → (x : S) → TangentSpace I x} {j : OpenPartialHomeomorph S M}
  {j' : OpenPartialHomeomorph S N} {hf : IsLocalFrameOn I E ∞ f univ}
  {hf' : IsLocalFrameOn I E ∞ f' univ}

/-- Multiplication by a real function is symmetric. -/
private theorem inner_of_ae_smul {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {ψ : Y → ℝ}
    {P : Lp TripleSpace 2 μ →L[ℝ] Lp TripleSpace 2 μ}
    (hP : ∀ w, P w =ᵐ[μ] fun y => ψ y • w y) (v v' : Lp TripleSpace 2 μ) :
    ⟪P v, v'⟫ = ⟪v, P v'⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hP v, hP v'] with y a1 a2
  rw [a1, a2, real_inner_smul_left, real_inner_smul_right]

namespace IsFrameOverlap

omit [T2Space M] [T2Space S] [BoundarylessManifold I N] [T2Space N]
  [SigmaCompactSpace N] in
/-- What holds almost everywhere on one manifold holds almost everywhere through the piece. -/
theorem ae_eq_comp_symm
    (h : IsFrameOverlap hf' f e e' j j') {W : Type*}
    [NormedAddCommGroup W] {F G : N → W} (hFG : F =ᵐ[frameVolume e'] G) :
    ∀ᵐ y ∂frameVolume e, y ∈ j.target → F (j' (j.symm y)) = G (j' (j.symm y)) := by
  have h1 : (fun x => F (j' x)) =ᵐ[frameVolume f] fun x => G (j' x) := by
    rw [h.frameVolume_eq]
    have h2 : ∀ᵐ x ∂frameVolume f', x ∈ j'.source → F (j' x) = G (j' x) :=
      IsFrameIdentification.ae_eq_comp (W := W) h.identification' (F := F) (G := G) hFG
    filter_upwards [h2] with x hx
    exact hx (h.source_eq' ▸ mem_univ x)
  exact IsFrameIdentification.ae_eq_comp (W := W) h.identification.symm
    (F := fun x => F (j' x)) (G := fun x => G (j' x)) h1

omit [T2Space M] [T2Space N] [T2Space S] [BoundarylessManifold I N] [IsManifold I ∞ N]
  [SigmaCompactSpace N] in
/-- Carried there and back is multiplication by the square of the cut-off, and the functions
commute with the transport. -/
private theorem ae_swap_relations (h : IsFrameOverlap hf' f e e' j j')
    (hf : IsLocalFrameOn I E ∞ f univ) [IsManifold I ∞ N] {χ : S → ℝ} {δ δ' : ℝ} {χM ψM : M → ℝ}
    {χN ψN : N → ℝ} (hM : IsSharedCutoff e j δ χ χM) (hN : IsSharedCutoff e' j' δ' χ χN)
    (hψ : ∀ x, ψM (j x) = ψN (j' x)) (hsum : ∀ y, χM y ^ 2 + ψM y ^ 2 = 1)
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {T' : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {P' : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hT' : ∀ w, T' w =ᵐ[frameVolume e'] fun y => χN y •
      tripleConj (tripleRotation (frameMatrix hf f' (j'.symm y))) (w (j (j'.symm y))))
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => ψM y • w y)
    (hP' : ∀ w, P' w =ᵐ[frameVolume e'] fun y => -ψN y • w y)
    (v : Lp TripleSpace 2 (frameVolume e)) (w : Lp TripleSpace 2 (frameVolume e')) :
    P (P v) + T (T' v) = v ∧ P (T w) + T (P' w) = 0 := by
  have hpull : ∀ {F G : N → TripleSpace}, F =ᵐ[frameVolume e'] G →
      ∀ᵐ y ∂frameVolume e, y ∈ j.target → F (j' (j.symm y)) = G (j' (j.symm y)) :=
    fun hFG => h.ae_eq_comp_symm hFG
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_add (P (P v)) (T (T' v)), hP (P v), hP v, hT (T' v),
      hpull (hT' v)] with y a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, a4]
    by_cases hyt : y ∈ j.target
    · have hs : j.symm y ∈ j'.source := h.source_eq' ▸ mem_univ _
      have hinv : ∀ p : TripleSpace,
          tripleConj (tripleRotation (frameMatrix hf' f (j.symm y)))
            (tripleConj (tripleRotation (frameMatrix hf f' (j.symm y))) p) = p := fun p => by
        simp only [tripleConj_apply, ContinuousLinearEquiv.symm_apply_apply, tripleRotation_apply,
          rotTriple_rotTriple_of_mul_eq_one (Manifold.frameMatrix_mul_frameMatrix hf' hf _),
          ContinuousLinearEquiv.apply_symm_apply]
      rw [a5 hyt, j'.left_inv hs, j.right_inv hyt, hN.apply_eq _ hs, hM.apply_symm hyt, map_smul,
        hinv, smul_smul, smul_smul, ← add_smul, show ψM y * ψM y + χM y * χM y = 1 by
          rw [← sq, ← sq, add_comm, hsum], one_smul]
    · rw [hM.eq_zero' hyt, zero_smul, add_zero, smul_smul]
      have h1 : ψM y * ψM y = 1 := by
        have := hsum y
        rw [hM.eq_zero' hyt] at this
        linarith
      rw [h1, one_smul]
  · filter_upwards [Lp.coeFn_add (P (T w)) (T (P' w)), Lp.coeFn_zero TripleSpace 2 (frameVolume e),
      hP (T w), hT w, hT (P' w), hpull (hP' w)] with y a0 a5 a1 a2 a3 a4
    rw [a0, a5, Pi.add_apply, Pi.zero_apply, a1, a2, a3]
    by_cases hyt : y ∈ j.target
    · rw [a4 hyt, ← hψ, j.right_inv hyt, map_smul, smul_smul, smul_smul, mul_neg, neg_smul,
        mul_comm, add_neg_cancel]
    · simp [hM.eq_zero' hyt]

omit [T2Space S] in
/-- **The exchange through a common piece.**  Maps which are the transports and the two
multiplications make a symmetric involution of the pairs. -/
theorem exists_swapMap (h : IsFrameOverlap hf' f e e' j j') (hf : IsLocalFrameOn I E ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {χ : S → ℝ}
    {δ δ' : ℝ} {χM ψM : M → ℝ} {χN ψN : N → ℝ}
    (hM : IsSharedCutoff e j δ χ χM) (hN : IsSharedCutoff e' j' δ' χ χN)
    (hψ : ∀ x, ψM (j x) = ψN (j' x)) (hsum : ∀ y, χM y ^ 2 + ψM y ^ 2 = 1)
    (hsum' : ∀ y, χN y ^ 2 + ψN y ^ 2 = 1)
    {T : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {T' : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {P : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {P' : Lp TripleSpace 2 (frameVolume e') →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    {TX : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {TX' : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
    {PX : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he)}
    {PX' : ↥(frameSobolevJets V₈ he') →L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hT : ∀ w, T w =ᵐ[frameVolume e] fun y => χM y •
      tripleConj (tripleRotation (frameMatrix hf' f (j.symm y))) (w (j' (j.symm y))))
    (hT' : ∀ w, T' w =ᵐ[frameVolume e'] fun y => χN y •
      tripleConj (tripleRotation (frameMatrix hf f' (j'.symm y))) (w (j (j'.symm y))))
    (hP : ∀ w, P w =ᵐ[frameVolume e] fun y => ψM y • w y)
    (hP' : ∀ w, P' w =ᵐ[frameVolume e'] fun y => -ψN y • w y)
    (hTj : ∀ J, tripleIncl he (TX J) = T (tripleIncl he' J))
    (hTj' : ∀ J, tripleIncl he' (TX' J) = T' (tripleIncl he J))
    (hPj : ∀ J, tripleIncl he (PX J) = P (tripleIncl he J))
    (hPj' : ∀ J, tripleIncl he' (PX' J) = P' (tripleIncl he' J)) :
    ∃ (U : WithLp 2 (Lp TripleSpace 2 (frameVolume e) × Lp TripleSpace 2 (frameVolume e')) ≃ₗᵢ[ℝ]
        WithLp 2 (Lp TripleSpace 2 (frameVolume e) × Lp TripleSpace 2 (frameVolume e')))
      (UX : (↥(frameSobolevJets V₈ he) × ↥(frameSobolevJets V₈ he')) ≃L[ℝ]
        (↥(frameSobolevJets V₈ he) × ↥(frameSobolevJets V₈ he'))),
      (∀ v w, U (WithLp.toLp 2 (v, w)) = WithLp.toLp 2 (P v + T w, T' v + P' w)) ∧
      (∀ z, U (U z) = z) ∧
      (∀ a b, UX (a, b) = (PX a + TX b, TX' a + PX' b)) ∧
      ∀ a b, (tripleIncl he (UX (a, b)).1, tripleIncl he' (UX (a, b)).2) =
        (P (tripleIncl he a) + T (tripleIncl he' b),
          T' (tripleIncl he a) + P' (tripleIncl he' b)) := by
  have hPn : ∀ w, P w =ᵐ[frameVolume e] fun y => -(-ψM y) • w y := fun w => by
    simpa only [neg_neg] using hP w
  refine exists_pairInvolution (injective_tripleIncl he) (injective_tripleIncl he') P T T' P'
    PX TX TX' PX' hPj hTj hTj' hPj'
    (fun v => (h.ae_swap_relations hf hM hN hψ hsum hT hT' hP hP' v 0).1)
    (fun w => ((h.symm hf).ae_swap_relations hf' hN hM (ψM := fun y => -ψN y)
      (ψN := fun y => -ψM y) (fun x => by simp [hψ x]) (fun y => by simpa using hsum' y)
      hT' hT hP' hPn w 0).1)
    (fun w => (h.ae_swap_relations hf hM hN hψ hsum hT hT' hP hP' 0 w).2)
    (fun v => ?_) (inner_of_ae_smul hP) (inner_of_ae_smul hP')
    fun v w => h.inner_overlapMap hf hM hN (hT w) (hT' v)
  rw [add_comm]
  exact ((h.symm hf).ae_swap_relations hf' hN hM (ψM := fun y => -ψN y)
    (ψN := fun y => -ψM y) (fun x => by simp [hψ x]) (fun y => by simpa using hsum' y)
    hT' hT hP' hPn 0 v).2

end IsFrameOverlap

end SeibergWitten

end
