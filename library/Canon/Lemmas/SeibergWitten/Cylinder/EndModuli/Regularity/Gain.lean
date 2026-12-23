/-
Solutions of class `L²_1` of quadratic perturbations of the linearised operator gain derivatives
locally.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity.Derivative
import Canon.Lemmas.SeibergWitten.Generic.Bootstrap

/-!
# Local gain of derivatives

Let `T₀` be the operator of the trivial configuration on a framed three-manifold, `A` a smooth
field of linear maps, `B` a smooth field of bilinear maps and `v` the value of a triple of class
`L²_1`, such that `A + B (v, ·)` is symmetric and square integrable weak solutions of
`T₀ + A + B (v, ·)` are of class `L²_1`.  Then the derivatives of a solution, cut off, are
solutions again, so every solution is locally one class better than `v` and the right hand side;
and if `T₀ v + A v + q (v, v)` is smooth for `B = 2 q`, then `v` is smooth.

## Main results

* `SeibergWitten.Cylinder.exists_jet_smul_deriv`: cut-off derivatives are solutions.
* `SeibergWitten.Cylinder.memLocFrameL2Sobolev_succ_of_solution`: the gain for linear equations.
* `SeibergWitten.Cylinder.exists_contMDiff_ae_eq_of_quadratic`: smoothness.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {he : IsLocalFrameOn I E ∞ e univ}

/-- A jet whose value is locally of class `L²_{k+1}` is itself locally of class `L²_k`. -/
theorem memLocFrameL2Sobolev_jet {k : ℕ} (J : ↥(frameSobolevJets V he))
    (h : MemLocFrameL2Sobolev he (k + 1) fun x => (J.1 x).1) :
    MemLocFrameL2Sobolev he k fun x => J.1 x := fun θ hθ hθc => by
  have hsum := (h.of_succ.clm_comp (ContinuousLinearMap.inl ℝ V (ι → V)) θ hθ hθc).add
    (MemFrameL2Sobolev.finsetSum Finset.univ fun i _ =>
      ((h.of_isWeakFrameDeriv (J.2 i)).clm_comp ((ContinuousLinearMap.inr ℝ V (ι → V)).comp
        (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)) θ hθ hθc))
  convert hsum using 2 with x
  refine Prod.ext ?_ (funext fun i => ?_) <;>
    simp [Prod.fst_sum, Prod.snd_sum, ← Finset.smul_sum]

end Manifold

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

/-- The symbol of the differential of a function. -/
def differentialSymbol (e : Fin 3 → (x : M) → TangentSpace I x) (θ : M → ℝ) (x : M) :
    V₈ →L[ℝ] TripleSpace :=
  principalCLM ∘L (ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈)).comp
    (ContinuousLinearMap.pi fun i => frameDeriv e i θ x • ContinuousLinearMap.id ℝ V₈)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
/-- It is skew. -/
theorem inner_differentialSymbol (θ : M → ℝ) (x : M) (p q : V₈) :
    ⟪tripleEquiv p, differentialSymbol e θ x q⟫ = -⟪differentialSymbol e θ x p, tripleEquiv q⟫ := by
  simp only [differentialSymbol, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    principalCLM_apply, ContinuousLinearMap.pi_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, sum_inner, inner_sum, ← Finset.sum_neg_distrib, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_doubleFunction (frameClifford i (doubleFunction (tripleEquiv p))),
    inner_frameClifford, ← inner_doubleFunction (tripleEquiv p)]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
/-- It vanishes outside the support of the function. -/
theorem differentialSymbol_eq_zero {θ : M → ℝ} {x : M} (hx : x ∉ tsupport θ) :
    differentialSymbol e θ x = 0 := by
  have h0 : (ContinuousLinearMap.pi fun i =>
      frameDeriv e i θ x • ContinuousLinearMap.id ℝ V₈ : V₈ →L[ℝ] Fin 3 → V₈) = 0 :=
    ContinuousLinearMap.ext fun p => funext fun i => by
      simp [frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  rw [differentialSymbol, h0, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include he in
/-- It is smooth. -/
theorem contMDiff_differentialSymbol {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ (differentialSymbol e θ) :=
  contMDiff_clm_of_apply fun v => by
    simp only [differentialSymbol, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    exact principalCLM.contMDiff.comp ((contMDiff_const (c := (0 : V₈))).prodMk_space
      (contMDiff_pi_space.2 fun i =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hθ).smul
          contMDiff_const))

/-- The symbol of a function of compact support on a function locally of class `L²_k`. -/
theorem memFrameL2Sobolev_differentialSymbol {k : ℕ} {f : M → V₈}
    (hf : MemLocFrameL2Sobolev he k f) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) :
    MemFrameL2Sobolev he k fun x => differentialSymbol e θ x (f x) := by
  obtain ⟨θ', hθ', hθ'c, h1⟩ := exists_testCutoff e hθc.isCompact
  refine ((hf.clm_field (contMDiff_differentialSymbol he hθ)) θ' hθ' hθ'c).congr_ae
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport θ
  · simp only [(h1 x hx).1, one_smul]
  · simp only [differentialSymbol_eq_zero hx, _root_.zero_apply, smul_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The operator on a product with a function. -/
theorem operatorZeroAt_smul {θ : M → ℝ} {b : M → V₈} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b) (x : M) :
    operatorZeroAt he u x (θ x • b x, fun i => frameDeriv e i (fun y => θ y • b y) x) =
      θ x • operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) +
        differentialSymbol e θ x (b x) := by
  have hd : ∀ i, frameDeriv e i (fun y => θ y • b y) x =
      θ x • frameDeriv e i b x + frameDeriv e i θ x • b x := fun i =>
    frameDeriv_fun_smul e i (hθ.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  rw [show ((θ x • b x, fun i => frameDeriv e i (fun y => θ y • b y) x) : V₈ × (Fin 3 → V₈)) =
      θ x • (b x, fun i => frameDeriv e i b x) + (0, fun i => frameDeriv e i θ x • b x) from
    Prod.ext (by simp) (funext fun i => by simp [hd i]), map_add, map_smul]
  simp [operatorZeroAt, differentialSymbol]

variable (A : M → V₈ →L[ℝ] TripleSpace) (B : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) (v : M → V₈)
  (hA : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ A)
  (hB : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
  (hsym : ∀ x h p q, ⟪A x p + B x h p, tripleEquiv q⟫ = ⟪tripleEquiv p, A x q + B x h q⟫)
  (hreg : ∀ (w : M → V₈) (R : M → TripleSpace), MemLp w 2 (frameVolume e) →
    MemLp R 2 (frameVolume e) →
    (∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b → HasCompactSupport b →
      ∫ x, ⟪tripleEquiv (w x), operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) +
          (A x (b x) + B x (v x) (b x))⟫ ∂frameVolume e =
        ∫ x, ⟪R x, tripleEquiv (b x)⟫ ∂frameVolume e) →
    ∃ a : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (a.1 x).1 = w x) ∧
      ∀ᵐ x ∂frameVolume e,
        operatorZeroAt he u x (a.1 x) + (A x (a.1 x).1 + B x (v x) (a.1 x).1) = R x)

include hu hsym hreg in
/-- **Cut-off derivatives are solutions.**  If the weak derivative of the image of a jet under
`T₀` and the commutator combine to `R - (A + B (v, ·)) (J')` with `J'` a derivative of the jet,
then the cut-off of `J'` is of class `L²_1` and solves the equation with the cut-off right hand
side plus the symbol. -/
theorem exists_jet_smul_deriv (j : Fin 3)
    (J : ↥(frameSobolevJets V₈ he)) {κ κ' R : M → TripleSpace}
    (hκ : ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (J.1 x) = κ x)
    (hκi : LocallyIntegrable κ (frameVolume e)) (hκ' : IsWeakFrameDeriv he j κ κ')
    (hR : MemLocFrameL2Sobolev he 0 R)
    (heq : ∀ᵐ x ∂frameVolume e, κ' x + derivCommutator he u j x (J.1 x) =
      R x - (A x ((J.1 x).2 j) + B x (v x) ((J.1 x).2 j)))
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθc : HasCompactSupport θ) :
    ∃ w : ↥(frameSobolevJets V₈ he),
      (∀ᵐ x ∂frameVolume e, (w.1 x).1 = θ x • (J.1 x).2 j) ∧
      ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (w.1 x) + (A x (w.1 x).1 + B x (v x) (w.1 x).1) =
        θ x • R x + differentialSymbol e θ x ((J.1 x).2 j) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hJj : MemLp (fun x => (J.1 x).2 j) 2 (frameVolume e) :=
    ((ContinuousLinearMap.proj j : (Fin 3 → V₈) →L[ℝ] V₈).comp
      (ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' (Lp.memLp J.1)
  have hσ : ∀ x ∉ tsupport θ, differentialSymbol e θ x = 0 := fun x hx =>
    differentialSymbol_eq_zero hx
  have hσm : MemLp (fun x => differentialSymbol e θ x ((J.1 x).2 j)) 2 (frameVolume e) :=
    memLp_clm_field_of_hasCompactSupport (contMDiff_differentialSymbol he hθ).continuous
      (HasCompactSupport.intro hθc.isCompact hσ) hJj
  have hw : MemLp (fun x => θ x • (J.1 x).2 j) 2 (frameVolume e) :=
    memLp_clm_field_of_hasCompactSupport (A := fun x => θ x • ContinuousLinearMap.id ℝ V₈)
      (hθ.continuous.smul continuous_const) hθc.smul_right hJj
  refine hreg _ _ hw ((hR θ hθ hθc).memLp.add hσm) fun b hb hbc => ?_
  set θb : M → V₈ := fun y => θ y • b y
  have hθb : ContMDiff I 𝓘(ℝ, V₈) ∞ θb := hθ.smul hb
  have hθbc : HasCompactSupport θb := HasCompactSupport.intro hbc.isCompact fun x hx => by
    simp only [θb, image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have hθbc' : HasCompactSupport fun x => tripleEquiv (θb x) :=
    HasCompactSupport.intro hbc.isCompact fun x hx => by
      simp only [θb, image_eq_zero_of_notMem_tsupport hx, smul_zero, map_zero]
  have hθb' : Continuous fun x => tripleEquiv (θb x) := tripleEquiv.continuous.comp hθb.continuous
  have hJ1 : MemLocFrameL2Sobolev he 1 fun x => (J.1 x).1 :=
    (memFrameL2Sobolev_one_jet J).memLocFrameL2Sobolev
  obtain ⟨i1, hkey⟩ := integral_inner_locDeriv he hu j (a := fun x => (J.1 x).1)
    (a' := fun i x => (J.1 x).2 i) hJ1 J.2 hκ hκi hκ' hθb hθbc
  have i2 : Integrable (fun x => ⟪derivCommutator he u j x (J.1 x), tripleEquiv (θb x)⟫)
      (frameVolume e) := by
    refine integrable_inner_of_hasCompactSupport ?_ hθb' hθbc'
    exact ((memLocFrameL2Sobolev_jet J hJ1).clm_field
      (contMDiff_derivCommutator he hu j)).locallyIntegrable
  have i3 : Integrable (fun x => ⟪R x, tripleEquiv (θb x)⟫) (frameVolume e) :=
    integrable_inner_of_hasCompactSupport hR.locallyIntegrable hθb' hθbc'
  have hP : (fun x => ⟪tripleEquiv (θ x • (J.1 x).2 j), A x (b x) + B x (v x) (b x)⟫)
      =ᵐ[frameVolume e] fun x => ⟪R x, tripleEquiv (θb x)⟫ - (⟪κ' x, tripleEquiv (θb x)⟫ +
        ⟪derivCommutator he u j x (J.1 x), tripleEquiv (θb x)⟫) := by
    filter_upwards [heq] with x hx
    rw [← inner_add_left, hx, inner_sub_left, sub_sub_cancel, hsym]
    simp only [θb, map_smul, real_inner_smul_left]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  have t2 : Integrable (fun x => ⟪tripleEquiv (θ x • (J.1 x).2 j), A x (b x) + B x (v x) (b x)⟫)
      (frameVolume e) := (i3.sub (i1.add i2)).congr hP.symm
  have hTb : Continuous fun x => operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) :=
    (contMDiff_operatorZeroAt he hu).continuous.clm_apply (hb.prodMk_space
      (contMDiff_pi_space.2 fun i => contMDiff_frameDeriv (hei i) hb)).continuous
  have hTb0 : ∀ x ∉ tsupport b,
      operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) = 0 := fun x hx => by
    rw [show ((b x, fun i => frameDeriv e i b x) : V₈ × (Fin 3 → V₈)) = 0 from
      Prod.ext (image_eq_zero_of_notMem_tsupport (f := b) hx)
        (funext fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx), map_zero]
  have t1 : Integrable (fun x => ⟪tripleEquiv (θ x • (J.1 x).2 j),
      operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫) (frameVolume e) := by
    refine integrable_inner_of_hasCompactSupport
      (((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp_memLp' hw).locallyIntegrable one_le_two) hTb
      (HasCompactSupport.intro hbc.isCompact hTb0)
  have i4 : Integrable (fun x => ⟪differentialSymbol e θ x ((J.1 x).2 j), tripleEquiv (b x)⟫)
      (frameVolume e) :=
    integrable_inner_of_hasCompactSupport (hσm.locallyIntegrable one_le_two)
      (tripleEquiv.continuous.comp hb.continuous)
      (HasCompactSupport.intro hbc.isCompact fun x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx, map_zero])
  have hlhs : ∫ x, ⟪tripleEquiv ((J.1 x).2 j),
      operatorZeroAt he u x (θb x, fun i => frameDeriv e i θb x)⟫ ∂frameVolume e =
      ∫ x, (⟪tripleEquiv (θ x • (J.1 x).2 j),
        operatorZeroAt he u x (b x, fun i => frameDeriv e i b x)⟫ -
          ⟪differentialSymbol e θ x ((J.1 x).2 j), tripleEquiv (b x)⟫) ∂frameVolume e :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only [θb, operatorZeroAt_smul he hθ hb, inner_add_right, inner_differentialSymbol,
        map_smul, real_inner_smul_left, real_inner_smul_right]
      ring)
  have hrhs : ∫ x, ⟪θ x • R x + differentialSymbol e θ x ((J.1 x).2 j), tripleEquiv (b x)⟫
      ∂frameVolume e = ∫ x, (⟪R x, tripleEquiv (θb x)⟫ +
        ⟪differentialSymbol e θ x ((J.1 x).2 j), tripleEquiv (b x)⟫) ∂frameVolume e :=
    integral_congr_ae (ae_of_all _ fun x => by
      simp only [θb, inner_add_left, map_smul, real_inner_smul_left, real_inner_smul_right])
  rw [hrhs, integral_add i3 i4]
  simp only [inner_add_right (tripleEquiv _) (operatorZeroAt _ _ _ _)]
  rw [integral_add t1 t2, integral_congr_ae hP, integral_sub i3
    (g := fun x => ⟪κ' x, tripleEquiv (θb x)⟫ +
      ⟪derivCommutator he u j x (J.1 x), tripleEquiv (θb x)⟫) (i1.add i2),
    integral_add i1 i2]
  rw [hlhs, integral_sub t1 i4] at hkey
  linarith

include hu hA hB hsym hreg in
/-- **The gain for linear equations.**  If `v` is locally of class `L²_{k+1}`, a solution of
`T₀ + A + B (v, ·)` with right hand side of class `L²_k` is locally of class `L²_{k+1}`. -/
theorem memLocFrameL2Sobolev_succ_of_solution (hE : finrank ℝ E = 3)
    (V : ↥(frameSobolevJets V₈ he)) (hV : ∀ x, v x = (V.1 x).1) :
    ∀ k : ℕ, MemLocFrameL2Sobolev he (k + 1) v → ∀ (a : ↥(frameSobolevJets V₈ he))
      {R : M → TripleSpace}, MemFrameL2Sobolev he k R →
      (∀ᵐ x ∂frameVolume e,
        operatorZeroAt he u x (a.1 x) + (A x (a.1 x).1 + B x (v x) (a.1 x).1) = R x) →
      MemLocFrameL2Sobolev he (k + 1) fun x => (a.1 x).1 := by
  intro k
  induction k with
  | zero => exact fun _ a _ _ _ => (memFrameL2Sobolev_one_jet a).memLocFrameL2Sobolev
  | succ k ih =>
    intro hvk a R hR ha
    have := isLocallyFiniteMeasure_frameVolume he
    have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
    have hei := contMDiff_totalSpace_of_isLocalFrameOn he
    obtain ⟨R', hR'⟩ := hR.2
    have hak : MemLocFrameL2Sobolev he (k + 1) fun x => (a.1 x).1 := ih hvk.of_succ a hR.of_succ ha
    have ha1 : MemLocFrameL2Sobolev he 1 fun x => (a.1 x).1 :=
      (memFrameL2Sobolev_one_jet a).memLocFrameL2Sobolev
    have hv1 : MemLocFrameL2Sobolev he 1 v :=
      (memFrameL2Sobolev_one_jet V).memLocFrameL2Sobolev.congr_ae (ae_of_all _ fun x => (hV x).symm)
    have hv' : ∀ i, IsWeakFrameDeriv he i v fun x => (V.1 x).2 i := fun i =>
      (V.2 i).congr (ae_of_all _ fun x => (hV x).symm) (ae_eq_refl _)
    refine MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv
      ((memFrameL2Sobolev_one_jet a).of_succ.memLocFrameL2Sobolev) ha1.locallyIntegrable a.2
      fun j => ?_
    have hBl : MemLocFrameL2Sobolev he 0 fun x => B x (v x) (a.1 x).1 :=
      MemLocFrameL2Sobolev.bilin_field hE hB hv1 ha1
    set κ : M → TripleSpace := fun x => R x - (A x (a.1 x).1 + B x (v x) (a.1 x).1)
    set κ' : M → TripleSpace := fun x => R' j x -
      (A x ((a.1 x).2 j) + frameDeriv e j A x (a.1 x).1 +
      (B x ((V.1 x).2 j) (a.1 x).1 + B x (v x) ((a.1 x).2 j) + frameDeriv e j B x (v x) (a.1 x).1))
    have hκ' : IsWeakFrameDeriv he j κ κ' := by
      have hq := MemLocFrameL2Sobolev.isWeakFrameDeriv_bilin_field hB hv1 hv' ha1 (a.2 j)
      simpa only [κ, κ', neg_one_smul, ← sub_eq_add_neg] using
        (hR' j).1.add ((((a.2 j).clm_field hA ha1.locallyIntegrable).add hq).const_smul (-1))
    have hκi : LocallyIntegrable κ (frameVolume e) :=
      ((hR.memLp.locallyIntegrable one_le_two).sub
        (((ha1.clm_field hA).of_succ.add hBl).locallyIntegrable))
    set R₁ : M → TripleSpace := fun x => R' j x + derivCommutator he u j x (a.1 x) -
      (frameDeriv e j A x (a.1 x).1 + (B x ((V.1 x).2 j) (a.1 x).1 +
        frameDeriv e j B x (v x) (a.1 x).1))
    have hR₁ : MemLocFrameL2Sobolev he k R₁ :=
      ((hR' j).2.memLocFrameL2Sobolev.add ((memLocFrameL2Sobolev_jet a hak).clm_field
        (contMDiff_derivCommutator he hu j))).sub
        ((hak.of_succ.clm_field (contMDiff_frameDeriv (hei j) hA)).add
          (((hvk.of_isWeakFrameDeriv (hv' j)).bilin_field hE hB hak).add
            (hvk.of_succ.bilin_field hE (contMDiff_frameDeriv (hei j) hB) hak)))
    intro θ hθ hθc
    obtain ⟨θ₁, hθ₁, hθ₁c, hone⟩ := exists_testCutoff e hθc.isCompact
    obtain ⟨w, hw, hweq⟩ := exists_jet_smul_deriv he hu A B v hsym hreg j a
      (κ := κ) (R := R₁) (ha.mono fun x hx => eq_sub_of_add_eq hx) hκi hκ'
      (by intro φ hφ hφc; exact (hR₁ φ hφ hφc).memLp)
      (ae_of_all _ fun x => by simp only [κ', R₁]; abel) hθ₁ hθ₁c
    have hwk := ih hvk.of_succ w ((hR₁ θ₁ hθ₁ hθ₁c).add (memFrameL2Sobolev_differentialSymbol he
      (hak.of_isWeakFrameDeriv (a.2 j)) hθ₁ hθ₁c)) hweq θ hθ hθc
    refine hwk.congr_ae (hw.mono fun x hx => ?_)
    by_cases hxθ : x ∈ tsupport θ
    · simp [hx, (hone x hxθ).1]
    · simp [image_eq_zero_of_notMem_tsupport hxθ]

omit hsym in
include hu hA hreg in
/-- **The step of the bootstrap.**  If the value `v` of a jet solves `T₀ v + A v + q (v, v) = g`
with `g` smooth and `B = 2 q`, and is locally of class `L²_{k+1}`, so are its derivatives. -/
theorem memLocFrameL2Sobolev_deriv_of_quadratic (hE : finrank ℝ E = 3)
    (hB : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B)
    {q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hq : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ q)
    (hBq : ∀ x p, B x (v x) p = q x p (v x) + q x (v x) p)
    (hsym : ∀ x h p p', ⟪A x p + B x h p, tripleEquiv p'⟫ = ⟪tripleEquiv p, A x p' + B x h p'⟫)
    (V : ↥(frameSobolevJets V₈ he)) (hV : ∀ x, v x = (V.1 x).1) {g : M → TripleSpace}
    (hg : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ g)
    (heq : ∀ᵐ x ∂frameVolume e,
      operatorZeroAt he u x (V.1 x) + (A x (v x) + q x (v x) (v x)) = g x)
    {k : ℕ} (hk : MemLocFrameL2Sobolev he (k + 1) v) (j : Fin 3) :
    MemLocFrameL2Sobolev he (k + 1) fun x => (V.1 x).2 j := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hv1 : MemLocFrameL2Sobolev he 1 v :=
    (memFrameL2Sobolev_one_jet V).memLocFrameL2Sobolev.congr_ae (ae_of_all _ fun x => (hV x).symm)
  have hv' : ∀ i, IsWeakFrameDeriv he i v fun x => (V.1 x).2 i := fun i =>
    (V.2 i).congr (ae_of_all _ fun x => (hV x).symm) (ae_eq_refl _)
  have hql : MemLocFrameL2Sobolev he 0 fun x => q x (v x) (v x) :=
    MemLocFrameL2Sobolev.bilin_field hE hq hv1 hv1
  set κ : M → TripleSpace := fun x => g x - (A x (v x) + q x (v x) (v x))
  set κ' : M → TripleSpace := fun x => frameDeriv e j g x -
    (A x ((V.1 x).2 j) + frameDeriv e j A x (v x) + (q x ((V.1 x).2 j) (v x) +
      q x (v x) ((V.1 x).2 j) + frameDeriv e j q x (v x) (v x)))
  have hκ' : IsWeakFrameDeriv he j κ κ' := by
    have hD := MemLocFrameL2Sobolev.isWeakFrameDeriv_bilin_field hq hv1 hv' hv1 (hv' j)
    simpa only [κ, κ', neg_one_smul, ← sub_eq_add_neg] using
      (isWeakFrameDeriv_frameDeriv he j (hg.of_le (by simp))).add
        ((((hv' j).clm_field hA hv1.locallyIntegrable).add hD).const_smul (-1))
  have hκi : LocallyIntegrable κ (frameVolume e) :=
    (((memLocFrameL2Sobolev_of_contMDiff he 0 hg).sub
      ((hv1.clm_field hA).of_succ.add hql)).locallyIntegrable)
  set R₁ : M → TripleSpace := fun x => frameDeriv e j g x + derivCommutator he u j x (V.1 x) -
    (frameDeriv e j A x (v x) + frameDeriv e j q x (v x) (v x))
  have hVk : MemLocFrameL2Sobolev he (k + 1) fun x => (V.1 x).1 := hk.congr_ae (ae_of_all _ hV)
  have hR₁ : MemLocFrameL2Sobolev he k R₁ :=
    ((memLocFrameL2Sobolev_of_contMDiff he k (contMDiff_frameDeriv (hei j) hg)).add
      ((memLocFrameL2Sobolev_jet V hVk).clm_field (contMDiff_derivCommutator he hu j))).sub
      ((hk.of_succ.clm_field (contMDiff_frameDeriv (hei j) hA)).add
        (hk.bilin_field hE (contMDiff_frameDeriv (hei j) hq) hk))
  intro θ hθ hθc
  obtain ⟨θ₁, hθ₁, hθ₁c, hone⟩ := exists_testCutoff e hθc.isCompact
  obtain ⟨w, hw, hweq⟩ := exists_jet_smul_deriv he hu A B v hsym hreg j V
    (κ := κ) (R := R₁) (heq.mono fun x hx => eq_sub_of_add_eq hx) hκi hκ'
    (by intro φ hφ hφc; exact (hR₁ φ hφ hφc).memLp)
    (ae_of_all _ fun x => by
      simp only [κ', R₁, hBq]
      abel) hθ₁ hθ₁c
  have hwk := memLocFrameL2Sobolev_succ_of_solution he hu A B v hA hB hsym hreg hE V hV k hk w
    ((hR₁ θ₁ hθ₁ hθ₁c).add (memFrameL2Sobolev_differentialSymbol he
      (hk.of_isWeakFrameDeriv (hv' j)) hθ₁ hθ₁c)) hweq θ hθ hθc
  refine hwk.congr_ae (hw.mono fun x hx => ?_)
  by_cases hxθ : x ∈ tsupport θ
  · simp [hx, (hone x hxθ).1]
  · simp [image_eq_zero_of_notMem_tsupport hxθ]

omit hsym in
include hu hA hreg in
/-- **Smoothness.**  If `B = 2 q` for a symmetric smooth `q` and the value of a jet solves
`T₀ v + A v + q (v, v) = g` with `g` smooth, the jet is that of a smooth triple. -/
theorem exists_contMDiff_ae_eq_of_quadratic (hE : finrank ℝ E = 3)
    {q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}
    (hq : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ q)
    (hqs : ∀ x p p', q x p p' = q x p' p) (hBq : ∀ x, B x = (2 : ℝ) • q x)
    (hsym : ∀ x h p p', ⟪A x p + B x h p, tripleEquiv p'⟫ = ⟪tripleEquiv p, A x p' + B x h p'⟫)
    (V : ↥(frameSobolevJets V₈ he)) (hV : ∀ x, v x = (V.1 x).1) {g : M → TripleSpace}
    (hg : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ g)
    (heq : ∀ᵐ x ∂frameVolume e,
      operatorZeroAt he u x (V.1 x) + (A x (v x) + q x (v x) (v x)) = g x) :
    ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧
      ∀ᵐ x ∂frameVolume e, V.1 x = (w x, fun i => frameDeriv e i w x) := by
  have hB : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B :=
    ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := (2 : ℝ))).smul hq).congr fun x => hBq x
  have hv1 : MemLocFrameL2Sobolev he 1 v :=
    (memFrameL2Sobolev_one_jet V).memLocFrameL2Sobolev.congr_ae (ae_of_all _ fun x => (hV x).symm)
  have hv' : ∀ i, IsWeakFrameDeriv he i v fun x => (V.1 x).2 i := fun i =>
    (V.2 i).congr (ae_of_all _ fun x => (hV x).symm) (ae_eq_refl _)
  have hdouble : ∀ x p, B x (v x) p = q x p (v x) + q x (v x) p := fun x p => by
    rw [hBq x, hqs x p (v x)]
    exact two_smul ℝ (q x (v x) p)
  have hall : ∀ k, MemLocFrameL2Sobolev he (k + 1) v := fun k => by
    induction k with
    | zero => exact hv1
    | succ k ih =>
      exact MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv hv1.of_succ hv1.locallyIntegrable hv'
        (memLocFrameL2Sobolev_deriv_of_quadratic he hu A B v hA hreg hE hB hq hdouble hsym V hV
          hg heq ih)
  obtain ⟨w, hw, hvw⟩ := exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he
    fun k => (hall k).of_succ
  have hd : ∀ i, ∀ᵐ x ∂frameVolume e, (V.1 x).2 i = frameDeriv e i w x := fun i =>
    ((hv' i).congr hvw (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv he i (hw.of_le (by simp)))
  refine ⟨w, hw, ?_⟩
  filter_upwards [hvw, ae_all_iff.2 hd] with x hx hx'
  exact Prod.ext ((hV x).symm.trans hx) (funext hx')

end SeibergWitten.Cylinder

end
