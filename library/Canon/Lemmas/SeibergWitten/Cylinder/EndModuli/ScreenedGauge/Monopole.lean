/-
A configuration near a reference in the screened gauge, as a jet of class `L²_1`.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Phase
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Screen

/-!
# A configuration in the screened gauge

Let `f` be a configuration whose difference from the reference `c` is square integrable with its
derivatives, with spinor in `L⁴`.  The screened phase `w` of the one-form of the difference moves
`f` to `f'`, whose difference from `c` is of class `L²_1`.  On this difference the operator is
the quadratic part plus the equations at `f'` less those at `c`, and its function component is a
bounded field applied to the difference of the spinor and the spinor of the gauge direction of
`w`.  The reference need not be a monopole.

## Main results

* `SeibergWitten.Cylinder.exists_jetFour`: values of jets in `L⁴`.
* `SeibergWitten.Cylinder.linearization_pairGaugeFixed_eq`: the equation after the phase of a pair.
* `SeibergWitten.Cylinder.exists_gaugeFixed`: the configuration in the screened gauge.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {f c : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The values of jets in `L⁴`**, when they are bounded in `L⁶`. -/
theorem exists_jetFour {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) :
    ∃ (Λ : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp V₈ 4 (frameVolume e)) (S₄ : ℝ), 0 ≤ S₄ ∧
      (∀ J, Λ J =ᵐ[frameVolume e] fun x => (J.1 x).1) ∧
      ∀ J, ‖Λ J‖ ≤ S₄ * ‖tripleIncl he J‖ ^ (1 / 4 : ℝ) * ‖J‖ ^ (3 / 4 : ℝ) := by
  set a := ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
  have hm : ∀ J : ↥(frameSobolevJets V₈ he),
      AEStronglyMeasurable (fun x => (J.1 x).1) (frameVolume e) := fun J =>
    ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)).1
  have h2 : ∀ J : ↥(frameSobolevJets V₈ he), eLpNorm (fun x => (J.1 x).1) 2 (frameVolume e) ≤
      ENNReal.ofReal (a * ‖tripleIncl he J‖) := fun J => by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (tripleIncl he J), Lp.enorm_def]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2).trans (le_of_eq rfl)
    filter_upwards [coeFn_tripleIncl he J] with x hx
    refine le_trans ?_ ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈).le_opNorm _)
    rw [hx]
    simp
  have h4 : ∀ J : ↥(frameSobolevJets V₈ he), eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      ENNReal.ofReal (a ^ (1 / 4 : ℝ) * (S : ℝ) ^ (3 / 4 : ℝ) *
        ‖tripleIncl he J‖ ^ (1 / 4 : ℝ) * ‖J‖ ^ (3 / 4 : ℝ)) := fun J => by
    refine (eLpNorm_four_le_interpolation (hm J)).trans ((mul_le_mul'
      (ENNReal.rpow_le_rpow (h2 J) (by norm_num))
      (ENNReal.rpow_le_rpow (hsob J) (by norm_num))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul S.coe_nonneg,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      Real.mul_rpow S.coe_nonneg (norm_nonneg _)]
    congr 1
    rw [show ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖ = a from rfl]
    ring
  have hL : ∀ J : ↥(frameSobolevJets V₈ he), MemLp (fun x => (J.1 x).1) 4 (frameVolume e) :=
    fun J => ⟨hm J, (h4 J).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨{ toFun := fun J => (hL J).toLp _
            map_add' := fun J K => by
              rw [← MemLp.toLp_add]
              refine MemLp.toLp_congr _ _ ?_
              filter_upwards [Lp.coeFn_add J.1 K.1] with x hx
              simp only [Submodule.coe_add, hx, Pi.add_apply, Prod.fst_add]
            map_smul' := fun t J => by
              rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
              refine MemLp.toLp_congr _ _ ?_
              filter_upwards [Lp.coeFn_smul t J.1] with x hx
              simp only [SetLike.val_smul, hx, Pi.smul_apply, Prod.smul_fst] },
    a ^ (1 / 4 : ℝ) * (S : ℝ) ^ (3 / 4 : ℝ), by positivity, fun J => (hL J).coeFn_toLp,
    fun J => ?_⟩
  show ‖(hL J).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h4 J)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The part of order zero is the operator on a jet without derivatives. -/
theorem linearizationField_apply_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : M → C₇) (x : M) (v : V₈) :
    linearizationField he u c x v =
      tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 (v, 0)) := by
  rw [linearizationSymbol_eq_add, linearizationField, add_apply, baseAt_apply]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The derivative along a frame field of a difference. -/
private theorem frameDeriv_sub' (i : Fin 3) {g g' : M → C₇} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, C₇) g x) (hg' : MDifferentiableAt I 𝓘(ℝ, C₇) g' x) :
    frameDeriv e i (fun y => g y - g' y) x = frameDeriv e i g x - frameDeriv e i g' x :=
  congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e i x))
    (hg.hasMFDerivAt.sub hg'.hasMFDerivAt).mfderiv

variable [T2Space M] [SigmaCompactSpace M]
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- The derivatives of the transformed difference, bounded by square integrable functions. -/
private theorem norm_frameDeriv_sub_le (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) {B N : ℝ} (x : M)
    (hB : ‖(c x).1‖ ≤ B) (i : Fin 3) (hN : ‖imQ (frameDeriv e i (direction he u) x)‖ ≤ N) :
    ‖frameDeriv e i (fun y => phaseGauge he u w f y - c y) x‖ ≤
      2 * ‖frameDeriv e i f x - frameDeriv e i c x‖ +
        2 * ‖frameDeriv e i (gaugeDirectionField he u c w) x‖ +
        (|frameDeriv e i w x| * ‖(f x).1 - (c x).1‖ + 2 * B * |frameDeriv e i w x| +
          N * ‖(f x).1 - (c x).1‖ + 2 * B * N * |w x|) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn1 := direction_sq_add_sq_add_sq he u (hu.2 x)
  have hn : direction he u x ⬝ᵥ direction he u x = 1 := by
    rw [← hn1]; simp [dotProduct, Fin.sum_univ_three, sq]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hN0 : 0 ≤ N := (norm_nonneg _).trans hN
  have hG := congrArg (fun K : C₇ × (Fin 3 → C₇) => K.2 i)
    ((gaugeDirectionField_jet he hdir (hcs.of_le (by simp)) hw).2 x)
  simp only [gaugeDirectionJet] at hG
  rw [frameDeriv_sub' i ((contMDiff_phaseGauge hu hf hw).mdifferentiableAt (by simp))
    (hcs.mdifferentiableAt (by simp)), frameDeriv_phaseGauge hu hf hw x i]
  set g := phaseQuat (direction he u x) (w x)
  set m := imQ (direction he u x)
  set mi := imQ (frameDeriv e i (direction he u) x) with hmi
  set dw := frameDeriv e i w x
  set df := frameDeriv e i f x
  set dc := frameDeriv e i c x
  set dG := frameDeriv e i (gaugeDirectionField he u c w) x
  set ψ := (f x).1
  set ψc := (c x).1
  have hg : ‖g‖ = 1 := norm_phaseQuat hn _
  have hm : ‖m‖ = 1 := norm_imQ hn
  -- the derivative of the reference spinor, weighted by the angle
  have hdc : |w x| * ‖dc.1‖ ≤ ‖dG‖ + |dw| * B + |w x| * (B * N) := by
    have h1 : w x • (dc.1 * m) = dG.1 - dw • (ψc * m) - w x • (ψc * mi) := by
      rw [hG]
      simp only [smul_add]
      abel
    calc |w x| * ‖dc.1‖ = ‖w x • (dc.1 * m)‖ := by
          rw [norm_smul, norm_mul, hm, mul_one, Real.norm_eq_abs]
      _ ≤ ‖dG.1‖ + ‖dw • (ψc * m)‖ + ‖w x • (ψc * mi)‖ := by
          rw [h1]
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by
          rw [norm_smul, norm_smul, norm_mul, norm_mul, hm, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs]
          exact add_le_add
            (add_le_add (norm_fst_le _) (mul_le_mul_of_nonneg_left hB (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (mul_le_mul hB hN (norm_nonneg _) hB0) (abs_nonneg _))
  have hψ : ‖ψ‖ ≤ ‖ψ - ψc‖ + B := (norm_le_norm_sub_add ψ ψc).trans (add_le_add le_rfl hB)
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h2 : (dw • (ψ * (g * m)) + (df.1 * g + Real.sin (w x) • (ψ * mi))) - dc.1 =
        (df - dc).1 * g + dc.1 * (g - 1) + dw • (ψ * (g * m)) +
          Real.sin (w x) • ((ψ - ψc) * mi) + Real.sin (w x) • (ψc * mi) := by
      simp only [Prod.fst_sub, sub_mul, mul_sub, mul_one, smul_sub]
      abel
    show ‖_ - dc.1‖ ≤ _
    rw [h2]
    have e1 : ‖(df - dc).1 * g‖ ≤ ‖df - dc‖ := by
      rw [norm_mul, hg, mul_one]
      exact norm_fst_le _
    have e2 : ‖dc.1 * (g - 1)‖ ≤ |w x| * ‖dc.1‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_phaseQuat_sub_one_le hn _) (norm_nonneg _)
    have e3 : ‖dw • (ψ * (g * m))‖ ≤ |dw| * (‖ψ - ψc‖ + B) := by
      rw [norm_smul, norm_mul, norm_mul, hg, hm, mul_one, mul_one, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hψ (abs_nonneg _)
    have e4 : ‖Real.sin (w x) • ((ψ - ψc) * mi)‖ ≤ N * ‖ψ - ψc‖ := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)).trans
        ((mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans_eq (mul_comm _ _))
    have e5 : ‖Real.sin (w x) • (ψc * mi)‖ ≤ |w x| * (B * N) := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (Real.abs_sin_le_abs) (mul_le_mul hB hN (norm_nonneg _) hB0)
        (by positivity) (abs_nonneg _)
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3)) e4))
      e5)).trans ?_
    nlinarith [norm_nonneg (df - dc), norm_nonneg dG]
  · have h3 : (df.2 + (2 : ℝ) • fun j => frameDeriv e i (frameDeriv e j w) x) - dc.2 =
        (df - dc).2 + dG.2 := by
      rw [hG]
      simp only [Prod.snd_sub]
      abel
    show ‖_ - dc.2‖ ≤ _
    rw [h3]
    have e1 : ‖(df - dc).2‖ ≤ ‖df - dc‖ := norm_snd_le _
    have e2 : ‖dG.2‖ ≤ ‖dG‖ := norm_snd_le _
    nlinarith [norm_add_le (df - dc).2 dG.2, norm_nonneg (ψ - ψc), abs_nonneg dw, abs_nonneg (w x),
      mul_nonneg (abs_nonneg dw) (norm_nonneg (ψ - ψc)), mul_nonneg hB0 (abs_nonneg dw),
      mul_nonneg hN0 (norm_nonneg (ψ - ψc)), mul_nonneg (mul_nonneg hB0 hN0) (abs_nonneg (w x)),
      norm_nonneg (df - dc), norm_nonneg dG]

/-- The one-form of a difference as a jet. -/
private theorem exists_formJet (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hf2 : MemLp (fun x => f x - c x) 2 (frameVolume e))
    (hdf2 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e)) :
    ∃ Dβ : ↥(frameSobolevJets V₈ he), ∀ᵐ x ∂frameVolume e,
      Dβ.1 x = (pairToTriple (((0 : ℍ[ℝ]), (f x).2 - (c x).2) : C₇),
        fun i => frameDeriv e i
          (fun y => pairToTriple (((0 : ℍ[ℝ]), (f y).2 - (c y).2) : C₇)) x) := by
  set L : C₇ →L[ℝ] V₈ := pairToTriple ∘L (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘L
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)) with hL
  have heq : (fun y => pairToTriple (((0 : ℍ[ℝ]), (f y).2 - (c y).2) : C₇)) =
      fun y => L (f y - c y) := funext fun y => by simp [hL]
  have hsm : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => L (f y - c y) := L.contMDiff.comp (hf.sub hcs)
  have hd : ∀ i x, frameDeriv e i (fun y => L (f y - c y)) x =
      L (frameDeriv e i f x - frameDeriv e i c x) := fun i x => by
    rw [← frameDeriv_sub' i (hf.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))]
    exact frameDeriv_clm_apply e i L ((hf.sub hcs).mdifferentiableAt (by simp))
  have hF : MemLp (fun x => ((L (f x - c x), fun i => frameDeriv e i (fun y => L (f y - c y)) x) :
      V₈ × (Fin 3 → V₈))) 2 (frameVolume e) := by
    exact memLp_prod_iff.2 ⟨L.comp_memLp' hf2, memLp_pi_iff.2 fun i =>
      (L.comp_memLp' (hdf2 i)).ae_eq (ae_of_all _ fun x => (hd i x).symm)⟩
  refine ⟨sobolevJetOf he _ hF fun i => isWeakFrameDeriv_frameDeriv he i (hsm.of_le (by simp)), ?_⟩
  simp only [heq]
  filter_upwards [sobolevJetOf_ae he _ hF fun i =>
    isWeakFrameDeriv_frameDeriv he i (hsm.of_le (by simp))] with x hx
  rw [hx]
  simp [hL]

include hu in
/-- The difference from the reference in the new gauge as a jet. -/
theorem exists_jet_phaseGauge {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {B N : ℝ} (hB : ∀ x, ‖(c x).1‖ ≤ B) (hN : ∀ x i, ‖imQ (frameDeriv e i (direction he u) x)‖ ≤ N)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hf2 : MemLp (fun x => f x - c x) 2 (frameVolume e))
    (hdf2 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e))
    (hf4 : MemLp (fun x => (f x).1 - (c x).1) 4 (frameVolume e))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) {k : ↥(frameSobolevJets ℝ he)}
    (hk : ∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x))
    {J : ↥(frameSobolevJets V₈ he)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (gaugeDirectionField he u c w x),
      fun i => frameDeriv e i (fun y => pairToTriple (gaugeDirectionField he u c w y)) x)) :
    ∃ D : ↥(frameSobolevJets V₈ he), ∀ᵐ x ∂frameVolume e,
      D.1 x = (pairToTriple (phaseGauge he u w f x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (phaseGauge he u w f y - c y)) x) := by
  obtain ⟨Λ, S₄, -, hΛ, -⟩ := exists_jetFour hsob
  set G := gaugeDirectionField he u c w
  set F : M → C₇ := fun y => phaseGauge he u w f y - c y with hFdef
  have hG : ContMDiff I 𝓘(ℝ, C₇) ∞ G := contMDiff_gaugeDirectionField he hu hcs hw
  have hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F := (contMDiff_phaseGauge hu hf hw).sub hcs
  have hFt : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (F y) := pairToTriple.contMDiff.comp hF
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x => by
    rw [← direction_sq_add_sq_add_sq he u (hu.2 x)]; simp [dotProduct, Fin.sum_univ_three, sq]
  have hJn : ∀ᵐ x ∂frameVolume e, ‖G x‖ ≤ ‖J.1 x‖ ∧
      ∀ i, ‖frameDeriv e i G x‖ ≤ ‖J.1 x‖ := by
    filter_upwards [hJ] with x hx
    have hpt : ∀ p : C₇, ‖p‖ ≤ ‖pairToTriple p‖ := fun p => by simp [Prod.norm_def]
    rw [hx]
    refine ⟨(hpt _).trans (norm_fst_le ((pairToTriple (G x),
      fun i => frameDeriv e i (fun y => pairToTriple (G y)) x) : V₈ × (Fin 3 → V₈))), fun i => ?_⟩
    refine (hpt _).trans (le_trans ?_ (norm_snd_le _))
    rw [← frameDeriv_clm_apply e i pairToTriple (hG.mdifferentiableAt (by simp))]
    exact norm_le_pi_norm (fun i => frameDeriv e i (fun y => pairToTriple (G y)) x) i
  have hG2 : MemLp G 2 (frameVolume e) := MemLp.of_le (Lp.memLp J.1).norm
    hG.continuous.aestronglyMeasurable (hJn.mono fun x hx => by simpa using hx.1)
  have hw2 : MemLp w 2 (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp k.1)).ae_eq
      (hk.mono fun x hx => by simp [hx])
  have hdwc : ∀ i, Continuous (frameDeriv e i w) := fun i => continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)
  have hdw2 : ∀ i, MemLp (frameDeriv e i w) 2 (frameVolume e) := fun i =>
    MemLp.of_le (Lp.memLp k.1).norm (hdwc i).aestronglyMeasurable (hk.mono fun x hx => by
      rw [norm_norm, hx]
      exact (norm_le_pi_norm (fun i => frameDeriv e i w x) i).trans
        (norm_snd_le ((w x, fun i => frameDeriv e i w x) : ℝ × (Fin 3 → ℝ))))
  have hdw4 : ∀ i, MemLp (frameDeriv e i w) 4 (frameVolume e) := fun i => by
    refine MemLp.of_le (Lp.memLp (Λ J)).norm (hdwc i).aestronglyMeasurable ?_
    filter_upwards [hΛ J, hJ] with x h1 h2
    rw [norm_norm, h1, h2]
    refine le_trans ?_ ((norm_fst_le _).trans (norm_snd_le _))
    refine le_trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two) (le_trans (le_of_eq ?_)
      (norm_le_pi_norm _ i))
    simp [G, gaugeDirectionField]
  have hsp : MemLp (fun x => ‖(f x).1 - (c x).1‖) 2 (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp_memLp' hf2).norm
  have hprod : ∀ i, MemLp (fun x => |frameDeriv e i w x| * ‖(f x).1 - (c x).1‖) 2
      (frameVolume e) := fun i => by
    have : ENNReal.HolderTriple 4 4 2 := holderTriple_four
    exact hf4.norm.mul' (hdw4 i).abs
  have hF2 : MemLp F 2 (frameVolume e) := by
    refine MemLp.of_le (hf2.norm.add hG2.norm) hF.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (by positivity)]
    refine norm_prod_le_iff.2 ⟨(norm_phaseGauge_fst_sub_le hn x).trans (add_le_add
      (norm_fst_le (f x - c x)) (le_trans (le_of_eq ?_) (norm_fst_le (G x)))), ?_⟩
    · simp [G, gaugeDirectionField, norm_smul, norm_imQ (hn x)]
    · have h1 : (F x).2 = (f x - c x).2 + (G x).2 := by
        simp [F, G, phaseGauge, gaugeDirectionField]
        abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_snd_le _) (norm_snd_le _))
  have hdG2 : ∀ i, MemLp (fun x => ‖frameDeriv e i G x‖) 2 (frameVolume e) := fun i =>
    MemLp.of_le (Lp.memLp J.1).norm (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hG (by simp)
      ).norm.aestronglyMeasurable (hJn.mono fun x hx => by simpa using hx.2 i)
  have hdF2 : ∀ i, MemLp (fun x => frameDeriv e i F x) 2 (frameVolume e) := fun i => by
    refine MemLp.of_le (((hdf2 i).norm.const_mul 2).add ((hdG2 i).const_mul 2) |>.add
      ((((hprod i).add ((hdw2 i).abs.const_mul (2 * B))).add (hsp.const_mul N)).add
        (hw2.abs.const_mul (2 * B * N))))
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hF
        (by simp)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (norm_frameDeriv_sub_le hu hf hcs hw x (hB x) i (hN x i)).trans
      (le_trans (le_of_eq rfl) (le_abs_self _))
  have hFm : MemLp (fun x => ((pairToTriple (F x),
      fun i => frameDeriv e i (fun y => pairToTriple (F y)) x) : V₈ × (Fin 3 → V₈))) 2
      (frameVolume e) := memLp_prod_iff.2 ⟨pairToTriple.comp_memLp' hF2, memLp_pi_iff.2 fun i =>
    (pairToTriple.comp_memLp' (hdF2 i)).ae_eq (ae_of_all _ fun x =>
      (frameDeriv_clm_apply e i pairToTriple (hF.mdifferentiableAt (by simp))).symm)⟩
  have hweak := fun i => isWeakFrameDeriv_frameDeriv he i (hFt.of_le (by simp))
  set D := sobolevJetOf he _ hFm hweak
  have hDae := sobolevJetOf_ae he _ hFm hweak
  exact ⟨D, hDae⟩

omit [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- The equation of the difference in the new gauge, for a base and a pair with the one-form of
the difference. -/
theorem linearization_pairGaugeFixed_eq (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    {p : M → C₇} (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) (hp2 : ∀ y, (p y).2 = (f y).2 - (c y).2)
    {J Dp D : ↥(frameSobolevJets V₈ he)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (pairToTriple (gaugeDirectionField he u c w x),
      fun i => frameDeriv e i (fun y => pairToTriple (gaugeDirectionField he u c w y)) x))
    (hDp : ∀ᵐ x ∂frameVolume e, Dp.1 x = (pairToTriple (p x),
      fun i => frameDeriv e i (fun y => pairToTriple (p y)) x))
    (hfn : ∀ᵐ x ∂frameVolume e,
      functionPart (tripleEquiv.symm (boundedLinearization he u c hc J x)) +
        functionPart (tripleEquiv.symm (boundedLinearization he u c hc Dp x)) = 0)
    (hDae : ∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (phaseGauge he u w f x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (phaseGauge he u w f y - c y)) x)) :
    ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x =
      -((1 / 2 : ℝ) • pairPotentialAt (direction he u x) (phaseGauge he u w f x - c x)
          (pairToTriple (phaseGauge he u w f x - c x))) +
        tripleEquiv (functionTriple (functionPart (tripleEquiv.symm (linearizationField he u c x
          ((phaseGauge he u w f x).1 - (c x).1 - (gaugeDirectionField he u c w x).1 - (p x).1,
            0, 0))))) +
        tripleEquiv (pairToTriple (seibergWittenAt he u η x
            (phaseGauge he u w f x, fun i => frameDeriv e i (phaseGauge he u w f) x) -
          seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x))) := by
  set G := gaugeDirectionField he u c w
  set F : M → C₇ := fun y => phaseGauge he u w f y - c y with hFdef
  have hG : ContMDiff I 𝓘(ℝ, C₇) ∞ G := contMDiff_gaugeDirectionField he hu hcs hw
  have hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F := (contMDiff_phaseGauge hu hf hw).sub hcs
  filter_upwards [coeFn_boundedLinearization hc D, hDae, coeFn_boundedLinearization hc J, hJ,
    coeFn_boundedLinearization hc Dp, hDp, hfn] with x hTD hDx hTJ hJx hTβ hβx hfnx
  rw [hTJ, hTβ, hJx, hβx, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply] at hfnx
  rw [hTD, hDx, linearizationField_apply_zero he u c x]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  set R : M → C₇ := fun y =>
    (((phaseGauge he u w f y).1 - (c y).1 - (G y).1 - (p y).1, 0) : C₇)
  have hR : ContMDiff I 𝓘(ℝ, C₇) ∞ R :=
    ((((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hF).sub
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hG)).sub
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hp)).prodMk_space contMDiff_const
  have hsplit : F = fun y => G y + p y + R y := funext fun y => by
    refine Prod.ext ?_ ?_ <;> simp [F, G, R, phaseGauge, gaugeDirectionField, hp2]
    abel
  have hdR : ∀ i, (frameDeriv e i R x).2 = 0 := fun i => by
    have h1 := frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hR.mdifferentiableAt (by simp) (x := x))
    refine h1.symm.trans ?_
    show frameDeriv e i (fun _ => (0 : Fin 3 → ℝ)) x = 0
    exact frameDeriv_fun_const e i _ x
  have hjet : ∀ {Y : M → C₇}, ContMDiff I 𝓘(ℝ, C₇) ∞ Y →
      (fun i => frameDeriv e i (fun y => pairToTriple (Y y)) x) =
        fun i => pairToTriple (frameDeriv e i Y x) := fun hY =>
    funext fun i => frameDeriv_clm_apply e i pairToTriple (hY.mdifferentiableAt (by simp))
  rw [hjet hF]
  rw [hjet hG, hjet hp] at hfnx
  have hsum : ((pairToTriple (F x), fun i => pairToTriple (frameDeriv e i F x)) :
      V₈ × (Fin 3 → V₈)) = (pairToTriple (G x), fun i => pairToTriple (frameDeriv e i G x)) +
      (pairToTriple (p x), fun i => pairToTriple (frameDeriv e i p x)) +
      (pairToTriple (R x), fun i => pairToTriple (frameDeriv e i R x)) := by
    refine Prod.ext (by simp only [hsplit, map_add, Prod.fst_add]) (funext fun i => ?_)
    simp only [Prod.snd_add, Pi.add_apply, ← map_add]
    have hGB : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => G y + p y := hG.add hp
    rw [hsplit, frameDeriv_fun_add e i (hGB.mdifferentiableAt (by simp))
      (hR.mdifferentiableAt (by simp)), frameDeriv_fun_add e i (hG.mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp))]
  have hexp := seibergWittenAt_add he u η x (c x, fun i => frameDeriv e i c x)
    (F x, fun i => frameDeriv e i F x)
  have hcF : ((c x, fun i => frameDeriv e i c x) : C₇ × (Fin 3 → C₇)) +
      (F x, fun i => frameDeriv e i F x) =
      (phaseGauge he u w f x, fun i => frameDeriv e i (phaseGauge he u w f) x) := by
    refine Prod.ext (by simp [F]) (funext fun i => ?_)
    show frameDeriv e i c x + frameDeriv e i F x = _
    rw [hFdef, frameDeriv_sub' i ((contMDiff_phaseGauge hu hf hw).mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp)), add_sub_cancel]
  rw [hcF] at hexp
  set R' := seibergWittenAt he u η x
    (phaseGauge he u w f x, fun i => frameDeriv e i (phaseGauge he u w f) x)
  set v := linearizationSymbol he u x (c x).1 (c x).2
    (pairToTriple (F x), fun i => pairToTriple (frameDeriv e i F x)) with hv
  have hpair : tripleToPair v =
      -((1 / 2 : ℝ) • tripleToPair (linearizationCross (direction he u x) (F x)
        (pairToTriple (F x)))) +
        (R' - seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) := by
    rw [hexp, hv, pairJetToTriple_apply]
    abel
  have hfun : functionPart v = functionPart (linearizationSymbol he u x (c x).1 (c x).2
      (pairToTriple (R x), 0)) := by
    rw [hv, hsum, linearizationSymbol_add, linearizationSymbol_add, map_add, map_add, hfnx,
      zero_add]
    simp [linearizationSymbol, linearizationFunction, hdR]
  have hdec : v = pairToTriple (tripleToPair v) + functionTriple (functionPart v) := by
    obtain ⟨v₁, v₂, v₃⟩ := v
    simp
  rw [hdec, map_add, hpair, hfun, map_add, map_add, map_neg, map_neg, map_smul, map_smul,
    pairPotentialAt_apply, add_right_comm]
  simp [R, F, tripleToPair, pairToTriple]

include hu in
/-- **A configuration in the screened gauge** at a reference with bounded smooth defect. -/
theorem exists_gaugeFixed (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (hZs : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ (gaugeDefect he u c))
    {C : ℝ} (hC : 0 ≤ C) (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {B N : ℝ} (hB : ∀ x, ‖(c x).1‖ ≤ B) (hN : ∀ x i, ‖imQ (frameDeriv e i (direction he u) x)‖ ≤ N)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hf2 : MemLp (fun x => f x - c x) 2 (frameVolume e))
    (hdf2 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i c x) 2 (frameVolume e))
    (hf4 : MemLp (fun x => (f x).1 - (c x).1) 4 (frameVolume e)) :
    ∃ (w : M → ℝ) (k : ↥(frameSobolevJets ℝ he)) (b : Lp TripleSpace 2 (frameVolume e))
      (D : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      (∀ z, ⟪gaugeImage he u c hc k, gaugeImage he u c hc z⟫ = -⟪b, gaugeImage he u c hc z⟫) ∧
      ‖gaugeImage he u c hc k‖ ≤ ‖b‖ ∧
      (∀ᵐ x ∂frameVolume e,
        b x = tripleEquiv (pairToTriple (((0 : ℍ[ℝ]), (f x).2 - (c x).2) : C₇))) ∧
      (∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (phaseGauge he u w f x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (phaseGauge he u w f y - c y)) x)) ∧
      ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x =
        -((1 / 2 : ℝ) • pairPotentialAt (direction he u x) (phaseGauge he u w f x - c x)
            (pairToTriple (phaseGauge he u w f x - c x))) +
          tripleEquiv (functionTriple (functionPart (tripleEquiv.symm (linearizationField he u c x
            ((phaseGauge he u w f x).1 - (c x).1 -
              (gaugeDirectionField he u c w x).1, 0, 0))))) +
          tripleEquiv (pairToTriple (seibergWittenAt he u η x
              (phaseGauge he u w f x, fun i => frameDeriv e i (phaseGauge he u w f) x) -
            seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x))) := by
  obtain ⟨Dβ, hDβ⟩ := exists_formJet (he := he) hf hcs hf2 hdf2
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (f x).2 - (c x).2 :=
    ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf).sub
      ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hcs)
  obtain ⟨w, k, J, hw, hk, hJ, hJP, horth, hPk, hfn⟩ :=
    exists_pairPhase hu hc hend hs hlim hcs hZ hZs hC hCb (contMDiff_const.prodMk_space hβ) Dβ hDβ
  obtain ⟨D, hD⟩ := exists_jet_phaseGauge hu hsob hB hN hcs hf hf2 hdf2 hf4 hw hk hJ
  refine ⟨w, k, tripleIncl he Dβ, D, hw, hk, horth, hPk, ?_, hD, ?_⟩
  swap
  · refine (linearization_pairGaugeFixed_eq (η := η) hu hc hcs hf hw
      (contMDiff_const.prodMk_space hβ)
      (fun _ => rfl) hJ hDβ hfn hD).mono fun x hx => ?_
    simpa using hx
  filter_upwards [coeFn_tripleIncl he Dβ, hDβ] with x h1 h2
  rw [h1, h2]

end SeibergWitten.Cylinder

end
