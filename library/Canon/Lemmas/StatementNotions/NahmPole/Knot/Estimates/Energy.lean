/-
The derivative along a straight knot in the critical weight.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Slice
import Mathlib.Algebra.Order.Chebyshev

/-!
# The derivative along the knot

In the critical weight the cross term of the derivative along the knot and the system on the slices
is one of order zero.  The symbols of the system in all four directions satisfy the Clifford
relations.

## Main definitions

* `KapustinWitten.KnotEstimate.System.allSymbol`: the symbols.

## Main results

* `KapustinWitten.KnotEstimate.System.integral_cross_knot`: the cross term.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- Where `y > 0` the distance to the axis is positive and at least `y`. -/
theorem axisDist_pos {z : Coord} (hz : 0 < z 3) : 0 < axisDist z ∧ z 3 ≤ axisDist z :=
  radius_tail z ▸ ⟨radius_pos (tail_mem_upperThree hz), height_le_radius (Fin.tail z)⟩

/-- The distance to the axis is continuous. -/
theorem continuous_axisDist : Continuous axisDist := by
  simp only [← funext radius_tail]
  exact continuous_radius.comp tailMap.continuous

/-- Its derivatives are at most one, and that along the knot vanishes. -/
theorem hasFDerivAt_axisDist {z : Coord} (hz : 0 < z 3) :
    ∃ L : Coord →L[ℝ] ℝ, HasFDerivAt axisDist L z ∧ L (Pi.single 0 1) = 0 ∧
      (∀ b : Fin 3, L (Pi.single b.succ 1) = z b.succ / axisDist z) ∧
      ∀ i, |L (Pi.single i 1)| ≤ 1 := by
  have h : HasFDerivAt (fun w => radius (tailMap w)) _ z :=
    (hasFDerivAt_radius (tail_mem_upperThree hz)).comp (f := tailMap) z tailMap.hasFDerivAt
  rw [show (fun w => radius (tailMap w)) = axisDist from funext radius_tail] at h
  have hL : ∀ b : Fin 3, ((∑ b : Fin 3, (Fin.tail z b / radius (Fin.tail z)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b) ∘L tailMap)
        (Pi.single b.succ 1) = z b.succ / axisDist z := fun b => by
    simp [tailMap_apply, sum_apply, Fin.tail, Pi.single_apply, ← radius_tail]
  refine ⟨_, h, ?_, hL, fun i => ?_⟩
  · simp [tailMap_apply, sum_apply, Fin.tail, Fin.succ_ne_zero]
  cases i using Fin.cases with
  | zero => simp [tailMap_apply, sum_apply, Fin.tail, Fin.succ_ne_zero]
  | succ b =>
    have hR := (axisDist_pos hz).1
    rw [hL b, abs_div, abs_of_pos hR, div_le_one hR, ← radius_tail]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => Fin.tail z j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ b))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
/-- The norm of a linear map on the coordinates. -/
theorem opNorm_sq_le_sum [NormedSpace ℝ F] (L : Coord →L[ℝ] F) :
    ‖L‖ ^ 2 ≤ 4 * ∑ i, ‖L (Pi.single i 1)‖ ^ 2 := by
  have h : ‖L‖ ≤ ∑ i, ‖L (Pi.single i 1)‖ := by
    refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 4 => ‖L (Pi.single i 1)‖)
  simpa using this

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The symbols are isometries. -/
theorem norm_symbol (j : Fin 3) (p : F) : ‖S.symbol j p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, S.skew, (S.symbol_symbol j p).1, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]

/-- The symbol along the knot against the others. -/
theorem spatialAdj_symbol (b : Fin 3) (p : F) :
    S.spatialAdj b (S.symbol 0 p) = S.symbol 0 (S.spatial b p) := by
  have h1 := (S.symbol_symbol 0 p).2 1 (by decide)
  have h2 := (S.symbol_symbol 0 p).2 2 (by decide)
  fin_cases b <;> simp [spatial, spatialAdj, h1, h2]

/-- **The cross term.** -/
theorem integral_cross_knot {u : Coord → F} (hu : IsTestFour u) :
    2 * ∫ z, axisDist z * ⟪S.symbol 0 (fderiv ℝ u z (Pi.single 0 1)), S.opSpace u z⟫ =
      ∫ z, (axisDist z)⁻¹ *
        ⟪S.symbol 0 (u z), S.radialSymbol (Fin.tail z) (fderiv ℝ u z (Pi.single 0 1))⟫ := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hu2 : ContDiff ℝ 2 u := hu.1.of_le (WithTop.coe_le_coe.2 le_top)
  set t : Coord →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3
  set D : Fin 4 → Coord → F := fun i z => fderiv ℝ u z (Pi.single i 1)
  have hD : ∀ i, ContDiff ℝ 1 (D i) := fun i =>
    (hu2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  set φ : Coord → ℝ := fun z => axisDist z * ⟪S.symbol 0 (u z), S.opSpace u z⟫
  set ψ : Fin 3 → Coord → ℝ :=
    fun b z => axisDist z * ⟪S.symbol 0 (u z), S.spatial b (D 0 z)⟫
  have hsp : ∀ z, 0 < z 3 → ContDiffAt ℝ 1 (S.opSpace u) z := fun z hz =>
    (ContDiffAt.sum fun b _ => ((S.spatial b).contDiff.comp (hD b.succ)).contDiffAt).add
      ((((S.contDiffOn_zero.contDiffAt (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz))).comp
        (g := S.zero) z tailMap.contDiff.contDiffAt).of_le (by simp)).clm_apply hu1.contDiffAt)
  have hA : ∀ z, 0 < z 3 → ContDiffAt ℝ 1 axisDist z := fun z hz => by
    simp only [← funext radius_tail]
    exact ((contDiffAt_radius (tail_mem_upperThree hz)).comp (g := radius) z
      tailMap.contDiff.contDiffAt).of_le (by simp)
  have hφ : ContDiff ℝ 1 φ := NahmPole.contDiff_of_support (t := t) (fun z hz => hu.2.2 hz)
    (fun z hz => (hA z hz).mul (((S.symbol 0).contDiff.comp hu1).contDiffAt.inner ℝ (hsp z hz)))
    fun z hz => by simp [φ, hz]
  have hψ : ∀ b, ContDiff ℝ 1 (ψ b) := fun b =>
    NahmPole.contDiff_of_support (t := t) (fun z hz => hu.2.2 hz)
      (fun z hz => (hA z hz).mul (((S.symbol 0).contDiff.comp hu1).contDiffAt.inner ℝ
        ((S.spatial b).contDiff.comp (hD 0)).contDiffAt))
      fun z hz => by simp [ψ, hz]
  have hφc : HasCompactSupport φ := hu.2.1.mono fun z hz h => hz (by simp [φ, h])
  have hψc : ∀ b, HasCompactSupport (ψ b) := fun b => hu.2.1.mono fun z hz h => hz (by simp [ψ, h])
  have key : ∀ z, fderiv ℝ φ z (Pi.single 0 1) - ∑ b, fderiv ℝ (ψ b) z (Pi.single b.succ 1) =
      2 * (axisDist z * ⟪S.symbol 0 (D 0 z), S.opSpace u z⟫) -
        (axisDist z)⁻¹ * ⟪S.symbol 0 (u z), S.radialSymbol (Fin.tail z) (D 0 z)⟫ := by
    intro z
    by_cases hz : z ∈ tsupport u
    · have hz3 := hu.2.2 hz
      obtain ⟨L, hL, hL0, hLb, -⟩ := hasFDerivAt_axisDist hz3
      have hsym : ∀ b : Fin 3, fderiv ℝ (D b.succ) z (Pi.single 0 1) =
          fderiv ℝ (D 0) z (Pi.single b.succ 1) := fun b => by
        have hf : DifferentiableAt ℝ (fderiv ℝ u) z :=
          (hu2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero z
        simp only [D, fderiv_clm_apply hf (differentiableAt_const _)]
        simpa using (hu2.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
      have hd : ∀ i, HasFDerivAt (D i) (fderiv ℝ (D i) z) z := fun i =>
        ((hD i).differentiable one_ne_zero z).hasFDerivAt
      have hu' := (hu1.differentiable one_ne_zero z).hasFDerivAt
      have hZ : HasFDerivAt (fun w => S.zero (tailMap w))
          ((fderiv ℝ S.zero (Fin.tail z)) ∘L tailMap) z :=
        (((S.contDiffOn_zero.contDiffAt (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz3))
          ).differentiableAt (by simp)).hasFDerivAt).comp (f := tailMap) z tailMap.hasFDerivAt
      have hS : HasFDerivAt (S.opSpace u) _ z :=
        (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun b _ =>
          (S.spatial b).hasFDerivAt.comp z (hd b.succ)).add (hZ.clm_apply hu')
      have hs0 : fderiv ℝ (S.opSpace u) z (Pi.single 0 1) =
          (∑ b, S.spatial b (fderiv ℝ (D 0) z (Pi.single b.succ 1))) +
            S.zero (Fin.tail z) (D 0 z) := by
        rw [hS.fderiv]
        have h0 : Fin.tail (Pi.single 0 1 : Coord) = 0 := by ext; simp [Fin.tail, Fin.succ_ne_zero]
        simp [sum_apply, hsym, tailMap_apply, h0, D]
      have h0 : fderiv ℝ φ z (Pi.single 0 1) = axisDist z *
          (⟪S.symbol 0 (D 0 z), S.opSpace u z⟫ +
            ⟪S.symbol 0 (u z), fderiv ℝ (S.opSpace u) z (Pi.single 0 1)⟫) := by
        rw [show fderiv ℝ φ z = _ from (hL.fun_mul (((S.symbol 0).hasFDerivAt.comp z hu').inner ℝ
          ((hsp z hz3).differentiableAt one_ne_zero).hasFDerivAt)).fderiv]
        simp [hL0, D]
        left
        ring
      have hb : ∀ b : Fin 3, fderiv ℝ (ψ b) z (Pi.single b.succ 1) =
          z b.succ / axisDist z * ⟪S.symbol 0 (u z), S.spatial b (D 0 z)⟫ + axisDist z *
            (⟪S.symbol 0 (D b.succ z), S.spatial b (D 0 z)⟫ +
              ⟪S.symbol 0 (u z), S.spatial b (fderiv ℝ (D 0) z (Pi.single b.succ 1))⟫) :=
          fun b => by
        rw [show fderiv ℝ (ψ b) z = _ from
          (hL.fun_mul (((S.symbol 0).hasFDerivAt.comp z hu').inner ℝ
          ((S.spatial b).hasFDerivAt.comp z (hd 0)))).fderiv]
        simp [hLb, D]
        ring
      have hB : ⟪S.symbol 0 (u z), S.zero (Fin.tail z) (D 0 z)⟫ =
          ⟪S.zero (Fin.tail z) (u z), S.symbol 0 (D 0 z)⟫ := by
        have hm := tail_mem_upperThree hz3
        rw [← S.symm _ hm, ← neg_neg (S.zero (Fin.tail z) (S.symbol 0 (u z))),
          ← S.anticomm _ hm, inner_neg_left, S.skew, neg_neg]
      have hab : ∀ b, ⟪S.symbol 0 (D b.succ z), S.spatial b (D 0 z)⟫ =
          -⟪S.spatial b (D b.succ z), S.symbol 0 (D 0 z)⟫ := fun b => by
        rw [real_inner_comm, S.inner_spatial, S.spatialAdj_symbol, real_inner_comm, S.skew]
      simp only [h0, hb, hs0, inner_add_right, hB, hab, opSpace,
        radialSymbol, smul_apply, real_inner_smul_right, Fin.sum_univ_three,
        Fin.tail, D, add_apply, real_inner_comm (S.symbol 0 (fderiv ℝ u z (Pi.single 0 1)))]
      ring
    · have hf : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ fun h => hz
        (closure_mono (fun y (hy : φ y ≠ 0) (hy' : u y = 0) => hy (by simp [φ, hy'])) h)
      have hg : ∀ b, fderiv ℝ (ψ b) z = 0 := fun b => fderiv_of_notMem_tsupport ℝ fun h => hz
        (closure_mono (fun y (hy : ψ b y ≠ 0) (hy' : u y = 0) => hy (by simp [ψ, hy'])) h)
      simp [hf, hg, D, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  have i0 : Integrable fun z => fderiv ℝ φ z (Pi.single 0 1) :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ _)
  have ib : ∀ b : Fin 3, Integrable fun z => fderiv ℝ (ψ b) z (Pi.single b.succ 1) := fun b =>
    (((hψ b).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hψc b).fderiv_apply ℝ _)
  have i1 : Integrable fun z => 2 * (axisDist z * ⟪S.symbol 0 (D 0 z), S.opSpace u z⟫) :=
    (integrable_of_four hu.2.1 hu.2.2 (fun z hz => continuous_axisDist.continuousAt.mul
      (((S.symbol 0).continuous.comp (hD 0).continuous).continuousAt.inner
        (S.continuousAt_opSpace hu1 hz))) fun z hz => by simp [S.opSpace_eq_zero hz]).const_mul 2
  have i2 : Integrable fun z =>
      (axisDist z)⁻¹ * ⟪S.symbol 0 (u z), S.radialSymbol (Fin.tail z) (D 0 z)⟫ :=
    integrable_of_four hu.2.1 hu.2.2 (fun z hz =>
      (continuous_axisDist.continuousAt.inv₀ (axisDist_pos hz).1.ne').mul
        (((S.symbol 0).continuous.comp hu1.continuous).continuousAt.inner
          (((continuous_finsetSum _ fun b _ => (continuous_apply b).smul
            continuous_const).comp tailMap.continuous).clm_apply (hD 0).continuous).continuousAt))
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have h : ∫ z, (fderiv ℝ φ z (Pi.single 0 1) - ∑ b, fderiv ℝ (ψ b) z (Pi.single b.succ 1)) =
      0 := by
    rw [integral_sub i0 (integrable_finsetSum _ fun b _ => ib b),
      integral_finsetSum _ fun b _ => ib b, DiracSystem.integral_fderiv_apply_eq_zero hφ hφc]
    simp [DiracSystem.integral_fderiv_apply_eq_zero (hψ _) (hψc _)]
  simp only [key] at h
  rw [integral_sub i1 i2, integral_const_mul, sub_eq_zero] at h
  exact h

/-- The symbols along the four coordinates. -/
def allSymbol : Fin 4 → F →L[ℝ] F :=
  ![S.symbol 0, S.symbol 1, S.symbol 2, ContinuousLinearMap.id ℝ F]

/-- Their adjoints. -/
def allSymbolAdj : Fin 4 → F →L[ℝ] F :=
  ![-S.symbol 0, -S.symbol 1, -S.symbol 2, ContinuousLinearMap.id ℝ F]

/-- The system in these symbols. -/
theorem op_eq_sum (u : Coord → F) (z : Coord) :
    S.op u z = (∑ i, S.allSymbol i (fderiv ℝ u z (Pi.single i 1))) +
      S.zero (Fin.tail z) (u z) := by
  simp [op, allSymbol, Fin.sum_univ_three, Fin.sum_univ_four]
  abel

/-- Their Clifford relations. -/
theorem allSymbolAdj_allSymbol (i j : Fin 4) (p : F) :
    S.allSymbolAdj i (S.allSymbol j p) + S.allSymbolAdj j (S.allSymbol i p) =
      if i = j then (2 : ℝ) • p else 0 := by
  have h0 := (S.symbol_symbol 0 p).1
  have h1 := (S.symbol_symbol 1 p).1
  have h2 := (S.symbol_symbol 2 p).1
  have h01 := (S.symbol_symbol 1 p).2 0 (by decide)
  have h02 := (S.symbol_symbol 2 p).2 0 (by decide)
  have h12 := (S.symbol_symbol 2 p).2 1 (by decide)
  fin_cases i <;> fin_cases j <;>
    simp [allSymbol, allSymbolAdj, h0, h1, h2, h01, h02, h12, two_smul]

/-- They are isometries. -/
theorem norm_allSymbol (i : Fin 4) (p : F) : ‖S.allSymbol i p‖ = ‖p‖ := by
  fin_cases i <;> simp [allSymbol, S.norm_symbol]

end KapustinWitten.KnotEstimate.System

end
