/-
Smooth pairs as configurations of class `L²_1` for the equations with a fixed one-form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.PairJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Symbol
import Canon.Lemmas.SeibergWitten.Invariance.Spaces
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.Generic.Coefficients.Core.Basic

/-!
# Smooth pairs as configurations

The Chern-Simons-Dirac functional is perturbed by the scalar product with a fixed one-form `c`.  Its
gradient at a smooth pair is the value of the Seiberg-Witten map with the two-form `*c` at the
configuration of class `L²_1` of the pair, up to signs and factors.  The norms of the pair and of
the gradient are compared with those of the configuration and of the value.

## Main results

* `SeibergWitten.FlowAsymptotics.seibergWittenAt_frameTwoForm`: the equations.
* `SeibergWitten.FlowAsymptotics.norm_pairJet_le`,
  `SeibergWitten.FlowAsymptotics.norm_le_fieldNorm`: the norms.
* `SeibergWitten.FlowAsymptotics.pairJet_mem_coclosedSlice`: the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}

/-- The Seiberg-Witten map with the two-form `*c` is minus the gradient with the term `c`, with the
spinor doubled. -/
theorem seibergWittenAt_frameTwoForm (c : Y → Fin 3 → ℝ) (hx : IsSmoothField x) (y : Y) :
    seibergWittenAt he u (frameTwoForm he c) y (doubledJet e x y) =
      -doubledPair (gradient he u (fun _ => (c, 0)) x) y := by
  have h := seibergWittenAt_doubledJet he u hx y
  rw [gradient_eq_add]
  refine Prod.ext ((congrArg Prod.fst h).trans ?_) (funext fun k => ?_)
  · simp [doubledPair]
  · have h1 := congrFun (congrArg Prod.snd h) k
    have h0 : (0 : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) y
      ![e (k + 1) y, e (k + 2) y] = 0 := rfl
    simp only [seibergWittenAt, h0, add_zero] at h1
    simp only [seibergWittenAt, frameTwoForm_apply_succ]
    rw [← sub_sub, h1]
    simp only [doubledPair, Prod.snd_neg, Pi.neg_apply, Prod.fst_add, Pi.add_apply]
    ring

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

/-- The configuration of a smooth pair is bounded by the norm of order one of the pair. -/
theorem norm_pairJet_le (hx : IsSmoothField x) : ‖pairJet he hx‖ ≤ 2 * fieldNorm e 1 x := by
  set S : ℕ → Y → ℝ := fun l y =>
    derivNormSq e l x.2 y + ∑ i, derivNormSq e l (fun z => x.1 z i) y
  have hS (l : ℕ) : Integrable (S l) (frameVolume e) := (integrable_derivNormSq he hx.2 l).add
    (integrable_finsetSum _ fun i _ => integrable_derivNormSq he (contMDiff_pi_space.1 hx.1 i) l)
  have hS0 (l : ℕ) (y : Y) : 0 ≤ S l y := add_nonneg (derivNormSq_nonneg _ _ _)
    (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)
  have h1 : fieldNorm e 1 x ^ 2 = ∫ y, (S 0 y + S 1 y) ∂frameVolume e := by
    rw [fieldNorm, Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg (hS0 l)),
      Finset.sum_range_succ, Finset.sum_range_one, integral_add (hS 0) (hS 1)]
  have h2 (y : Y) : ‖doubledJet e x y‖ ≤ 2 * √(S 0 y + S 1 y) := by
    have h3 {l : ℕ} {r : ℝ} (hl : l < 2) (h : r ^ 2 ≤ S l y) : r ≤ √(S 0 y + S 1 y) := by
      refine Real.le_sqrt_of_sq_le (h.trans ?_)
      interval_cases l
      exacts [le_add_of_nonneg_right (hS0 1 y), le_add_of_nonneg_left (hS0 0 y)]
    have h4 (l : ℕ) : derivNormSq e l x.2 y ≤ S l y := le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _)
    have h5 (l : ℕ) (i : Fin 3) : derivNormSq e l (fun z => x.1 z i) y ≤ S l y :=
      (Finset.single_le_sum (f := fun i => derivNormSq e l (fun z => x.1 z i) y)
        (fun _ _ => derivNormSq_nonneg _ _ _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left (derivNormSq_nonneg _ _ _))
    have h6 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Y → V) (i : Fin 3) :
        ‖frameDeriv e i f y‖ ^ 2 ≤ derivNormSq e 1 f y :=
      Finset.single_le_sum (f := fun i => ‖frameDeriv e i f y‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h7 : 0 ≤ √(S 0 y + S 1 y) := Real.sqrt_nonneg _
    have h8 {v : ℍ[ℝ]} (h : ‖v‖ ≤ √(S 0 y + S 1 y)) : ‖(2 : ℝ) • v‖ ≤ 2 * √(S 0 y + S 1 y) := by
      rw [norm_smul, Real.norm_two]
      exact mul_le_mul_of_nonneg_left h zero_le_two
    have h9 {r : ℝ} (h : r ≤ √(S 0 y + S 1 y)) : r ≤ 2 * √(S 0 y + S 1 y) := by linarith
    have h10 : 0 ≤ 2 * √(S 0 y + S 1 y) := by positivity
    rw [doubledJet_eq hx]
    refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨h8 (h3 two_pos (h4 0)),
      (pi_norm_le_iff_of_nonneg h10).2 fun i => h9 (h3 two_pos (h5 0 i))⟩,
      (pi_norm_le_iff_of_nonneg h10).2 fun i => norm_prod_le_iff.2 ⟨h8 (h3 one_lt_two
        ((h6 _ i).trans (h4 1))), (pi_norm_le_iff_of_nonneg h10).2 fun j => h9 (h3 one_lt_two
          ((h6 _ i).trans (h5 1 j)))⟩⟩
  have h0 : 0 ≤ fieldNorm e 1 x := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, h1, ← integral_const_mul]
  refine ((norm_sq_lp (pairJet he hx).1).trans (integral_congr_ae ((coeFn_pairJet hx).mono
    fun p hp => congrArg (‖·‖ ^ 2) hp))).trans_le ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
    (((hS 0).add (hS 1)).const_mul _) (ae_of_all _ fun y => ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) (h2 y) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg (hS0 0 y) (hS0 1 y))]

omit [T2Space Y] in
/-- A square integrable function with the values of a smooth pair, the spinor doubled. -/
theorem norm_le_fieldNorm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hx : IsSmoothField x) {v : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hv : ∀ᵐ y ∂frameVolume e, v y = -doubledPair x y) : ‖v‖ ≤ 2 * fieldNorm e 0 x := by
  obtain ⟨G, hG, hGn⟩ := exists_norm_eq_fieldNorm he hx
  rw [← hGn]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hv, hG] with y h1 h2
  rw [h1, h2, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h3 : 0 ≤ ∑ i, x.1 y i ^ 2 := by positivity
  have h4 : 0 ≤ 2 * √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) := by positivity
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg h4).2 fun i => ?_⟩
  · rw [doubledPair, norm_smul, Real.norm_two]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right h3)) zero_le_two
  · have h5 : |x.1 y i| ≤ √(‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2) := Real.abs_le_sqrt
      ((Finset.single_le_sum (f := fun i => x.1 y i ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _)))
    exact h5.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two)

/-- The configuration of a smooth pair with co-closed one-form lies in the slice. -/
theorem pairJet_mem_coclosedSlice (hx : IsSmoothField x) :
    pairJet he hx ∈ coclosedSlice he ↔ orbitAdjoint he u 0 x = 0 := by
  have h1 (y : Y) : orbitAdjoint he u 0 x y = 1 / 2 *
      ∑ i, (frameDeriv e i (fun z => x.1 z i) y + frameDivergence he i y * x.1 y i) := by
    simp [orbitAdjoint, spinorSMul_I]
  have hc : Continuous (orbitAdjoint he u 0 x) := by
    refine (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
        (contMDiff_pi_space.1 hx.1 i)).continuous.add
          ((contMDiff_frameDivergence he i).continuous.mul
            (contMDiff_pi_space.1 hx.1 i).continuous))).congr fun y => (h1 y).symm
  have := isOpenPosMeasure_frameVolume he
  rw [mem_coclosedSlice, ← hc.ae_eq_iff_eq (frameVolume e) continuous_zero]
  refine Filter.eventually_congr ((coeFn_pairJet (he := he) hx).mono fun y hy => ?_)
  rw [hy, doubledJet_eq hx, h1]
  simp

end SeibergWitten.FlowAsymptotics
