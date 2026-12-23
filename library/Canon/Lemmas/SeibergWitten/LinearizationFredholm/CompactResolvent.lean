/-
The linearised Seiberg-Witten operator is self-adjoint with compact resolvent.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.SmoothTriples
import Canon.Lemmas.SpectralFlow.CompactResolvent.Maximal

/-!
# Compact resolvent of the linearised operator

On a closed three-manifold with a frame, for a smooth field without zeros, the operator `T_c` of
a configuration of class `L⁴` is self-adjoint with compact resolvent.  For the trivial
configuration a square integrable weak solution `(h, k)` gives a weak solution `D h` of a system
of Dirac type, so `h` is of class `L²_1` and `T h = k`; the general operator is a compact
symmetric perturbation.

## Main results

* `SeibergWitten.exists_tripleIncl_eq_of_weakSolution`: weak solutions are of class `L²_1`.
* `SeibergWitten.compactResolvent_linearizationL`: compact resolvent.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- A smooth triple is of class `L²_1`, with its derivatives along the frame. -/
theorem exists_jet_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ) {F : M → V₈}
    (hF : ContMDiff I 𝓘(ℝ, V₈) ∞ F) :
    ∃ J : ↥(frameSobolevJets V₈ he),
      ∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x) :=
  exists_jet_of_hasCompactSupport he hF (HasCompactSupport.of_compactSpace _)

/-- The transpose of the part of order zero of the trivial configuration. -/
def baseTranspose (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    TripleSpace →L[ℝ] TripleSpace :=
  ContinuousLinearMap.adjoint (baseAt he u x ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The transpose moves the part of order zero across the scalar product. -/
theorem inner_baseTranspose (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (p : TripleSpace) (v : V₈) :
    ⟪baseTranspose he u x p, tripleEquiv v⟫ =
      ⟪p, tripleEquiv (linearizationSymbol he u x 0 0 (v, 0))⟫ := by
  rw [baseTranspose, ContinuousLinearMap.adjoint_inner_left, ← baseAt_apply]
  simp

omit [T2Space M] in
/-- The transpose of the part of order zero preserves square integrability. -/
theorem memLp_baseTranspose (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {h : M → TripleSpace} (hh : MemLp h 2 (frameVolume e)) :
    MemLp (fun x => baseTranspose he u x (h x)) 2 (frameVolume e) := by
  have hZ : Continuous (baseTranspose he u) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := TripleSpace) (F := TripleSpace)).continuous.comp
      ((continuous_baseAt he hu).clm_comp continuous_const)
  obtain ⟨R, hR'⟩ := (isCompact_range ((continuous_norm (E := TripleSpace →L[ℝ] TripleSpace)).comp hZ)).bddAbove
  have hR : ∀ x, ‖baseTranspose he u x‖ ≤ R := fun x => hR' ⟨x, rfl⟩
  refine MemLp.of_le_mul (c := R) hh
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hZ.aestronglyMeasurable hh.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  exact ((baseTranspose he u x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _))

/-- The right-hand side of the system of Dirac type solved by `D h` for a weak solution
`(h, k)`. -/
def diracDatum (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (h k : M → TripleSpace) (x : M) : TripleSpace :=
  halveFunction (k x - baseTranspose he u x (h x))

omit [T2Space M] in
/-- The right-hand side is square integrable. -/
theorem memLp_diracDatum (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {h k : M → TripleSpace} (hh : MemLp h 2 (frameVolume e)) (hk : MemLp k 2 (frameVolume e)) :
    MemLp (diracDatum he u h k) 2 (frameVolume e) :=
  halveFunction.comp_memLp' (hk.sub (memLp_baseTranspose he hu hh))

/-- The jet of `D⁻¹ χ` for a smooth test field `χ`. -/
theorem exists_jet_halveFunction (he : IsLocalFrameOn I E ∞ e univ) {χ : M → TripleSpace}
    (hχ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ χ) :
    ∃ b : ↥(frameSobolevJets V₈ he), ∀ᵐ x ∂frameVolume e,
      tripleEquiv (b.1 x).1 = halveFunction (χ x) ∧
        ∀ i, tripleEquiv ((b.1 x).2 i) = halveFunction (frameDeriv e i χ x) := by
  set L : TripleSpace →L[ℝ] V₈ :=
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) ∘L halveFunction with hL
  obtain ⟨b, hb⟩ := exists_jet_of_contMDiff he (F := fun x => L (χ x)) (L.contMDiff.comp hχ)
  refine ⟨b, hb.mono fun x hx => ?_⟩
  rw [hx]
  refine ⟨by simp [hL], fun i => ?_⟩
  show tripleEquiv (frameDeriv e i (fun y => L (χ y)) x) = _
  rw [frameDeriv_clm_apply e i L (hχ.mdifferentiableAt (by simp))]
  simp [hL]

/-- A weak solution of the operator of the trivial configuration gives a weak solution of a
system of Dirac type. -/
theorem integral_inner_doubleFunction_eq (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (h k : Lp TripleSpace 2 (frameVolume e))
    (hweak : ∀ b, ⟪h, linearizationL hE he hu 0 b⟫ = ⟪k, tripleIncl he b⟫)
    (χ : M → TripleSpace) (hχ : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ χ) :
    ∫ x, ⟪doubleFunction (h x), ∑ i, frameClifford i (frameDeriv e i χ x)⟫ ∂frameVolume e =
      ∫ x, ⟪diracDatum he u h k x, χ x⟫ ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨b, hb⟩ := exists_jet_halveFunction he hχ
  have hi1 : Integrable (fun x => ⟪h x, linearizationL hE he hu 0 b x⟫) (frameVolume e) :=
    L2.integrable_inner _ _
  have hi2 : Integrable (fun x => ⟪k x, tripleIncl he b x⟫) (frameVolume e) :=
    L2.integrable_inner _ _
  have hpt : ∀ᵐ x ∂frameVolume e,
      ⟪h x, linearizationL hE he hu 0 b x⟫ - ⟪k x, tripleIncl he b x⟫ =
        ⟪doubleFunction (h x), ∑ i, frameClifford i (frameDeriv e i χ x)⟫ -
          ⟪diracDatum he u h k x, χ x⟫ := by
    filter_upwards [coeFn_linearizationL hE he hu 0 b, coeFn_tripleIncl he b, hb,
      Lp.coeFn_zero C₇ 4 (frameVolume e)] with x hT hj hbx h0
    rw [hT, hj, linearizationSymbol_eq_add, h0]
    simp only [Pi.zero_apply, map_zero, _root_.zero_apply, add_zero, inner_add_right, inner_sum,
      hbx.2, doubleFunction_halveFunction, ← inner_doubleFunction, ← inner_baseTranspose, hbx.1,
      diracDatum, inner_halveFunction, inner_sub_left]
    ring
  have hji : Integrable (fun x => ⟪diracDatum he u h k x, χ x⟫) (frameVolume e) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1
      (memLp_diracDatum he hu (Lp.memLp h) (Lp.memLp k))
      (hχ.continuous.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)))
  have hsi : Integrable
      (fun x => ⟪doubleFunction (h x), ∑ i, frameClifford i (frameDeriv e i χ x)⟫)
      (frameVolume e) := by
    refine ((hi1.sub hi2).add hji).congr ?_
    filter_upwards [hpt] with x hx
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  have hw : ∫ x, (⟪h x, linearizationL hE he hu 0 b x⟫ - ⟪k x, tripleIncl he b x⟫)
      ∂frameVolume e = 0 := by
    rw [integral_sub hi1 hi2, ← L2.inner_def, ← L2.inner_def, hweak b, sub_self]
  rw [← sub_eq_zero, ← integral_sub hsi hji, ← hw]
  exact integral_congr_ae (hpt.mono fun x hx => hx.symm)

/-- A square integrable field orthogonal to all smooth triples vanishes. -/
theorem eq_zero_of_forall_inner_tripleIncl (he : IsLocalFrameOn I E ∞ e univ)
    {d : Lp TripleSpace 2 (frameVolume e)} (horth : ∀ b, ⟪d, tripleIncl he b⟫ = 0) : d = 0 :=
  eq_zero_of_forall_inner_jet he horth

/-- **Regularity.**  A square integrable weak solution of the operator of the trivial
configuration is of class `L²_1` and a solution. -/
theorem exists_tripleIncl_eq_of_weakSolution (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (h k : Lp TripleSpace 2 (frameVolume e))
    (hweak : ∀ b, ⟪h, linearizationL hE he hu 0 b⟫ = ⟪k, tripleIncl he b⟫) :
    ∃ a, tripleIncl he a = h ∧ linearizationL hE he hu 0 a = k := by
  choose G hG hGw using fun i => FrameDiracType.exists_isWeakFrameDeriv_of_weakSolution he
    inner_frameClifford frameClifford_anticomm (doubleFunction.comp_memLp' (Lp.memLp h))
    (memLp_diracDatum he hu (Lp.memLp h) (Lp.memLp k))
    (integral_inner_doubleFunction_eq hE he hu h k hweak) i
  set L : TripleSpace →L[ℝ] V₈ :=
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) ∘L halveFunction with hL
  set F : M → V₈ × (Fin 3 → V₈) := fun x => (L (doubleFunction (h x)), fun i => L (G i x))
  have hFm : MemLp F 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨L.comp_memLp' (doubleFunction.comp_memLp' (Lp.memLp h)),
      memLp_pi_iff.mpr fun i => L.comp_memLp' (hG i)⟩
  set a := sobolevJetOf he F hFm fun i => (hGw i).clm_comp L
  have ha : tripleIncl he a = h := by
    refine Lp.ext ?_
    filter_upwards [coeFn_tripleIncl he a, sobolevJetOf_ae he F hFm fun i => (hGw i).clm_comp L]
      with x hx hx'
    rw [hx, show (a.1 x) = F x from hx']
    simp [F, hL, halveFunction_doubleFunction]
  refine ⟨a, ha, sub_eq_zero.1 (eq_zero_of_forall_inner_tripleIncl he fun b => ?_)⟩
  rw [inner_sub_left, inner_linearizationL, ha, hweak, sub_self]

/-- The inclusion of triples of class `L²_1` in `L²` is compact. -/
theorem isCompactOperator_tripleIncl (he : IsLocalFrameOn I E ∞ e univ) :
    IsCompactOperator (tripleIncl he) :=
  (isCompactOperator_jetValue (V := V₈) he).clm_comp
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace).compLpL 2 (frameVolume e))

/-- The operator is the one of the trivial configuration plus the multiplication by the
configuration. -/
theorem linearizationL_eq_add (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) :
    linearizationL hE he hu c =
      linearizationL hE he hu 0 + jetFieldMul hE he (potentialField he hu) c := by
  unfold linearizationL
  rw [map_zero, add_zero]

/-- Multiplication by a configuration is symmetric. -/
theorem inner_jetFieldMul_potentialField (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) (a b : ↥(frameSobolevJets V₈ he)) :
    ⟪jetFieldMul hE he (potentialField he hu) c a, tripleIncl he b⟫ =
      ⟪tripleIncl he a, jetFieldMul hE he (potentialField he hu) c b⟫ := by
  have h1 := inner_linearizationL hE he hu c a b
  rw [linearizationL_eq_add, _root_.add_apply, _root_.add_apply, inner_add_left, inner_add_right,
    inner_linearizationL hE he hu 0 a b] at h1
  exact add_left_cancel h1

/-- **The operator of every configuration of class `L⁴` is self-adjoint with compact
resolvent.** -/
theorem compactResolvent_linearizationL (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) :
    SpectralFlow.CompactResolvent (tripleIncl he) (linearizationL hE he hu c) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  rw [linearizationL_eq_add]
  exact SpectralFlow.CompactResolvent.add
    (SpectralFlow.CompactResolvent.of_maximal (isCompactOperator_tripleIncl he)
      (injective_tripleIncl he) (inner_linearizationL hE he hu 0)
      (exists_tripleIncl_eq_of_weakSolution hE he hu))
    (isCompactOperator_jetFieldMul hE he (potentialField he hu) c)
    (inner_jetFieldMul_potentialField hE he hu c)

end SeibergWitten
