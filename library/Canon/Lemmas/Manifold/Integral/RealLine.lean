/-
A compactly supported one-form on the real line, and its integral.
-/
import Canon.Lemmas.Manifold.Integral.ModelSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A one-form on the real line

The real line `ℝ` is a manifold over itself.  This file holds an explicit continuous one-form with
compact support on it, `Manifold.tentForm = max 0 (1 - |x|) dx`, the two bases `1` and `-1` of
`ℝ`, and the integrals of the coefficient of the form on these bases: `1` and `-1`.

It also relates integrals over the line `EuclideanSpace ℝ (Fin 1)` with integrals over `ℝ`
(`Manifold.setIntegral_line`), and computes sums of chart integrals over the closed half-line
`x ≥ 0`, a manifold with boundary: for the form `f dx` they give the integral of `f` over
`x > 0` (`Manifold.chartSum_halfLine`).
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- The basis of `ℝ` given by the number `1`, indexed by the dimension of `ℝ`. -/
def realBasis : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis.reindex (finCongr (finrank_self ℝ).symm)

theorem realBasis_apply (i : Fin (finrank ℝ ℝ)) : realBasis i = 1 := by
  unfold realBasis
  rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.singleton_apply]

/-- The Lebesgue measure of the basis `1` of `ℝ` is the usual one. -/
theorem realBasis_addHaar : realBasis.addHaar = volume := by
  unfold realBasis
  rw [Basis.addHaar_reindex]
  exact (OrthonormalBasis.singleton (Fin 1) ℝ).addHaar_eq_volume

/-- The basis of `ℝ` given by the number `-1`. -/
def realBasisNeg : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ := realBasis.map (LinearEquiv.neg ℝ)

theorem realBasisNeg_apply (i : Fin (finrank ℝ ℝ)) : realBasisNeg i = -1 := by
  unfold realBasisNeg
  rw [Basis.map_apply, realBasis_apply]
  rfl

/-- The Lebesgue measure of the basis `-1` of `ℝ` is the usual one. -/
theorem realBasisNeg_addHaar : realBasisNeg.addHaar = volume := by
  rw [← realBasis_addHaar]
  unfold realBasisNeg
  have h := Basis.map_addHaar realBasis (ContinuousLinearEquiv.neg ℝ (M := ℝ))
  have h2 : Measure.map (ContinuousLinearEquiv.neg ℝ (M := ℝ)) realBasis.addHaar =
      realBasis.addHaar := by
    rw [realBasis_addHaar]
    exact Measure.map_neg_eq_self (volume : Measure ℝ)
  rw [h2] at h
  exact h.symm

/-- The one-form `max 0 (1 - |x|) dx` on the real line: its value at `x` on a tangent vector `v`
is `max 0 (1 - |x|) * v`. -/
def tentForm : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
  max 0 (1 - |x|) •
    ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

theorem tentForm_apply (x : ℝ) (v : Fin 1 → ℝ) : tentForm x v = max 0 (1 - |x|) * v 0 := rfl

theorem continuous_tentForm : Continuous tentForm := by
  unfold tentForm
  exact (continuous_const.max (continuous_const.sub continuous_abs)).smul continuous_const

theorem hasCompactSupport_tentForm : HasCompactSupport tentForm := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    fun x hx => ?_
  by_contra hx'
  apply hx
  have h : 1 - |x| ≤ 0 := by
    by_contra h
    push Not at h
    have := abs_lt.1 (sub_pos.1 h : |x| < 1)
    exact hx' ⟨this.1.le, this.2.le⟩
  unfold tentForm
  rw [max_eq_left h, zero_smul]

/-- The integral of `max 0 (1 - |x|)` over the real line is `1`. -/
theorem integral_tent : ∫ x : ℝ, max 0 (1 - |x|) = 1 := by
  have hsupp : ∀ x ∉ Ioc (-1 : ℝ) 1, max 0 (1 - |x|) = 0 := by
    intro x hx
    refine max_eq_left ?_
    by_contra h
    push Not at h
    have := abs_lt.1 (sub_pos.1 h : |x| < 1)
    exact hx ⟨this.1, this.2.le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
  · have h1 : ∫ x in (-1 : ℝ)..0, max 0 (1 - |x|) = ∫ x in (-1 : ℝ)..0, (1 + x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      show max 0 (1 - |x|) = 1 + x
      rw [abs_of_nonpos hx.2, max_eq_right (sub_nonneg.2 (neg_le.2 hx.1))]
      exact sub_neg_eq_add _ _
    have h2 : ∫ x in (0 : ℝ)..1, max 0 (1 - |x|) = ∫ x in (0 : ℝ)..1, (1 - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      show max 0 (1 - |x|) = 1 - x
      rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.2 hx.2)]
    have e1 : ∫ x in (-1 : ℝ)..0, (1 + x) = 1 / 2 := by
      have h := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 0)
        (f := fun _ => (1 : ℝ)) (g := fun x => x) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _)
      rw [h, intervalIntegral.integral_const, integral_id]
      norm_num
    have e2 : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
      have h := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun _ => (1 : ℝ)) (g := fun x => x) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _)
      rw [h, intervalIntegral.integral_const, integral_id]
      norm_num
    rw [h1, h2, e1, e2]
    norm_num
  · exact (continuous_const.max (continuous_const.sub continuous_abs)).intervalIntegrable _ _
  · exact (continuous_const.max (continuous_const.sub continuous_abs)).intervalIntegrable _ _

/-- The coefficient of the form `max 0 (1 - |x|) dx` on the basis `1` has integral `1`. -/
theorem integral_tentForm_realBasis (h : 1 = finrank ℝ ℝ) :
    ∫ x, tentForm x (fun i => realBasis (Fin.cast h i)) ∂realBasis.addHaar = 1 := by
  rw [realBasis_addHaar, ← integral_tent]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show tentForm x _ = _
  rw [tentForm_apply, realBasis_apply, mul_one]

/-- The coefficient of the form `max 0 (1 - |x|) dx` on the basis `-1` has integral `-1`. -/
theorem integral_tentForm_realBasisNeg (h : 1 = finrank ℝ ℝ) :
    ∫ x, tentForm x (fun i => realBasisNeg (Fin.cast h i)) ∂realBasisNeg.addHaar = -1 := by
  rw [realBasisNeg_addHaar, ← integral_tent, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show tentForm x _ = _
  rw [tentForm_apply, realBasisNeg_apply, mul_neg, mul_one]

/-- The basis of the line `EuclideanSpace ℝ (Fin 1)` given by its standard basis vector, indexed
by its dimension. -/
def lineBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)

theorem lineBasis_apply (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    lineBasis i = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  unfold lineBasis
  rw [Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem lineBasis_apply_zero (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    lineBasis i 0 = 1 := by
  rw [lineBasis_apply]
  simp

/-- The Lebesgue measure of the standard basis of the line is its volume. -/
theorem lineBasis_addHaar : lineBasis.addHaar = volume := by
  unfold lineBasis
  rw [Basis.addHaar_reindex]
  exact (EuclideanSpace.basisFun (Fin 1) ℝ).addHaar_eq_volume

/-- The coordinate of a point of the line `EuclideanSpace ℝ (Fin 1)`, as a measurable
equivalence with the real line. -/
def lineCoord : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

theorem measurePreserving_lineCoord : MeasurePreserving lineCoord volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

/-- An integral over the part of the line `EuclideanSpace ℝ (Fin 1)` whose coordinate lies in a
set `s` is an integral over `s`. -/
theorem setIntegral_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set ℝ)
    (f : ℝ → F) :
    ∫ z in {z : EuclideanSpace ℝ (Fin 1) | z 0 ∈ s}, f (z 0) ∂lineBasis.addHaar =
      ∫ t in s, f t := by
  rw [lineBasis_addHaar]
  exact measurePreserving_lineCoord.setIntegral_preimage_emb lineCoord.measurableEmbedding f s

/-- The coordinate of the line `EuclideanSpace ℝ (Fin 1)`, as a homeomorphism with the real
line. -/
def lineHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph

/-- The one-form `f dx` on the closed half-line, for a continuous function `f` with compact
support, is continuous with compact support. -/
theorem continuous_hasCompactSupport_halfLine {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f)
    {α : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ (x : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)),
      α x ![v] = f (x.1 0) * v 0) :
    Continuous α ∧ HasCompactSupport α := by
  have hαe : α = fun x : EuclideanHalfSpace 1 => f (x.1 0) •
      ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 1)) ℝ (0 : Fin 1)
        (EuclideanSpace.proj (0 : Fin 1)) := by
    funext x
    ext v
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv, hα]
    rfl
  have hcoord : Continuous fun x : EuclideanHalfSpace 1 => x.1 0 :=
    lineHomeomorph.continuous.comp continuous_subtype_val
  refine ⟨?_, ?_⟩
  · rw [hαe]
    exact (hf.comp hcoord).smul continuous_const
  · have hK : IsCompact ((fun x : EuclideanHalfSpace 1 => x.1 0) ⁻¹' tsupport f) := by
      have h1 : IsCompact (lineHomeomorph ⁻¹' tsupport f) :=
        lineHomeomorph.isCompact_preimage.2 hc
      have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ y 0} :=
        isClosed_le continuous_const lineHomeomorph.continuous
      exact hcl.isClosedEmbedding_subtypeVal.isCompact_preimage h1
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    refine subset_closure fun h0 => hx ?_
    rw [hαe]
    show f (x.1 0) • _ = 0
    rw [h0, zero_smul]

/-- **Integration on the half-line.**  For a continuous function `f` with compact support, a
sum of chart integrals of the one-form `f dx` over the closed half-line `x ≥ 0`, a manifold with
boundary, oriented by the direction of increasing `x`, is the integral of `f` over the half-line
`x > 0`. -/
theorem chartSum_halfLine {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {α : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ∀ (x : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 1)),
      α x ![v] = f (x.1 0) * v 0)
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)))
    {ι : Type*} (ρ : PartitionOfUnity ι (EuclideanHalfSpace 1))
    (c : ι → EuclideanHalfSpace 1) :
    chartSum (𝓡∂ 1) (Orientation.ofModel (𝓡∂ 1) ((Orientation.euclidean 1).toFun 0)) α
        finrank_euclideanSpace_fin.symm b' b'.addHaar (fun i => ⇑(ρ i)) c =
      ∫ t in Ioi (0 : ℝ), f t := by
  obtain ⟨hα1, hα2⟩ := continuous_hasCompactSupport_halfLine hf hc hα
  rw [chartSum_halfSpace 1 hα1 hα2 b' ρ c, ← setIntegral_line (Ioi (0 : ℝ)) f, lineBasis_addHaar]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const
    lineHomeomorph.continuous.measurable) fun y hy => ?_
  have hy0 : (0 : ℝ) < y 0 := hy
  have hv : (fun i : Fin 1 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 1))) =
      ![EuclideanSpace.single 0 1] := by
    funext i
    fin_cases i
    rfl
  show α ((𝓡∂ 1).symm y) _ = f (y 0)
  rw [hv, hα, modelWithCornersEuclideanHalfSpace_symm_apply]
  simp [max_eq_left hy0.le]

/-- The integral of `max 0 (1 - |x|)` over the half-line `x > 0` is `1 / 2`. -/
theorem integral_tent_Ioi : ∫ x in Ioi (0 : ℝ), max 0 (1 - |x|) = 1 / 2 := by
  have hsupp : ∀ x ∈ Ioi (0 : ℝ) \ Ioc (0 : ℝ) 1, max 0 (1 - |x|) = 0 := by
    intro x hx
    refine max_eq_left ?_
    have h0 : (0 : ℝ) < x := hx.1
    have h1 : ¬ x ≤ 1 := fun h => hx.2 ⟨h0, h⟩
    rw [abs_of_pos h0]
    exact (sub_neg.2 (not_le.1 h1)).le
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => hx.1) hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h2 : ∫ x in (0 : ℝ)..1, max 0 (1 - |x|) = ∫ x in (0 : ℝ)..1, (1 - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    show max 0 (1 - |x|) = 1 - x
    rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.2 hx.2)]
  have e2 : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
    have h := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun _ => (1 : ℝ)) (g := fun x => x) (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _)
    rw [h, intervalIntegral.integral_const, integral_id]
    norm_num
  rw [h2, e2]

end Manifold
