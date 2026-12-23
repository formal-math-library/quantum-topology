/-
Gauge transforms of pairs that converge, by gauge transformations that converge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits

/-!
# Moving gauge transformations

If functions `f t` on a closed three-manifold converge smoothly, then so do the gauge
transformations `exp (i f t)`, and gauge transforms of pairs that converge by gauge transformations
that converge tend to the transform of the limit.

## Main results

* `MonopoleFloer.isSupClose_exp`: the gauge transformations `exp (i f)`.
* `MonopoleFloer.tendsToField_gaugeField`: the pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (direction spinorSMul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- The gauge transformation `exp (i f)` is smooth. -/
theorem contMDiff_expI {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => Complex.exp (f y * Complex.I) := by
  simpa only [one_mul] using (exp_mem_gaugeGroup hf 1).1

include he in
/-- The gauge transformations `exp (i f)` of functions that converge. -/
theorem isSupClose_exp {α : Type*} {l : Filter α} {f : α → Y → ℝ} {g : Y → ℝ}
    (hf : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f a)) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (h : ∀ k, IsSupClose e univ k l f fun _ => g) (k : ℕ) :
    IsSupClose e univ k l (fun a y => Complex.exp (f a y * Complex.I)) fun _ y =>
      Complex.exp (g y * Complex.I) := by
  induction k with
  | zero =>
    refine tendsto_zero_of_le_mul ENNReal.one_ne_top (h 0) (.of_forall fun a => ?_)
    rw [one_mul]
    refine iSup₂_mono fun y _ => ?_
    have h1 : Complex.exp (f a y * Complex.I) - Complex.exp (g y * Complex.I) =
        Complex.exp (g y * Complex.I) * (Complex.exp (Complex.I * (f a y - g y : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [Pi.sub_apply, h1, enorm_mul, ← ofReal_norm (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
      ENNReal.ofReal_one, one_mul]
    exact Real.enorm_exp_I_mul_ofReal_sub_one_le
  | succ k ih =>
    have hi := contMDiff_totalSpace_of_isLocalFrameOn he
    have h1 (i : Fin 3) : IsSupClose e univ k l
        (fun a => frameDeriv e i fun y => Complex.exp (f a y * Complex.I)) fun _ =>
          frameDeriv e i fun y => Complex.exp (g y * Complex.I) := by
      have h2 := (h (k + 1)).frameDeriv he hf (fun _ => hg) i
      obtain ⟨C, hC⟩ := ih.eventually_le_limit he (fun a => contMDiff_expI (hf a))
        (contMDiff_expI hg) isCompact_univ
      have h3 := h2.bilin he (fun a => contMDiff_frameDeriv (hi i) (hf a))
        (fun _ => contMDiff_frameDeriv (hi i) hg) linearPhase (fun a => contMDiff_expI (hf a))
        (fun _ => contMDiff_expI hg) ih (C := (supSize e univ k (frameDeriv e i g)).toNNReal)
        (.of_forall fun _ => (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ
          (contMDiff_frameDeriv (hi i) hg)).ne).ge) hC
      have h4 {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
          frameDeriv e i (fun y => Complex.exp (f y * Complex.I)) =
            fun y => linearPhase (frameDeriv e i f y) (Complex.exp (f y * Complex.I)) := by
        funext y
        rw [SeibergWitten.frameDeriv_expI (hf.mdifferentiableAt (by simp)), linearPhase_apply,
          Complex.real_smul]
        ring
      simpa only [h4 (hf _), h4 hg] using h3
    have h5 := Tendsto.add ih (tendsto_finsetSum Finset.univ fun i _ => h1 i)
    rw [Finset.sum_const_zero, add_zero] at h5
    refine h5.congr fun a => ?_
    rw [supSize_succ]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    exact (foldr_frameDeriv_sub he (contMDiff_expI (hf a)) (contMDiff_expI hg) [i]).symm

/-- **Gauge transforms of pairs that converge**, by gauge transformations that converge. -/
theorem tendsToField_gaugeField {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {l : Filter ℝ} {g : ℝ → Y → ℂ}
    {k : Y → ℂ} (hg : ∀ t, g t ∈ gaugeGroup Y) (hk : k ∈ gaugeGroup Y)
    (hgk : ∀ j, IsSupClose e univ j l g fun _ => k) {z : ℝ → Field Y} {x : Field Y}
    (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x) (h : TendsToField e l z x) :
    TendsToField e l (fun t => gaugeField he u (g t) (z t)) (gaugeField he u k x) := by
  have hG (t : ℝ) := isSmoothField_gaugeField (he := he) hn (hg t) (hz t)
  have hG' := isSmoothField_gaugeField (he := he) hn hk hx
  have hP {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      phaseFactor (direction he u y) (g y) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) (contMDiff_phaseFactor hn) hg.1
  refine ⟨(tendsSmoothly_iff_isSupClose he (fun t => (hG t).1) hG'.1).2 fun j => ?_,
    (tendsSmoothly_iff_isSupClose he (fun t => (hG t).2) hG'.2).2 fun j => ?_⟩
  · have h1 := (tendsSmoothly_iff_isSupClose he (fun t => (hz t).1) hx.1).1 h.1 j
    have hL {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y =>
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (gaugeShift e g y) :=
      ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (contMDiff_gaugeShift he hg)
    have h2 := h1.add he (fun t => (hz t).1) (fun _ => hx.1) (fun t => hL (hg t)) (fun _ => hL hk)
      ((isSupClose_gaugeShift he hg hk hgk j).clm he (fun t => contMDiff_gaugeShift he (hg t))
        (fun _ => contMDiff_gaugeShift he hk) _)
    have h3 (g : Y → ℂ) (x : Field Y) : (gaugeField he u g x).1 = fun y => x.1 y +
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (gaugeShift e g y) := by
      funext y i
      simp [gaugeField, gaugeShift]
      ring
    simpa only [h3] using h2
  · have h1 := (tendsSmoothly_iff_isSupClose he (fun t => (hz t).2) hx.2).1 h.2 j
    have h2 := isSupClose_phaseFactor he hg hk hgk hn j
    obtain ⟨C, hC⟩ := h2.eventually_le_limit he (fun t => hP (hg t)) (hP hk) isCompact_univ
    have h3 := h1.bilin he (fun t => (hz t).2) (fun _ => hx.2) (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (fun t => hP (hg t)) (fun _ => hP hk) h2 (C := (supSize e univ j x.2).toNNReal)
      (.of_forall fun _ => (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ hx.2).ne).ge) hC
    simp only [ContinuousLinearMap.mul_apply', mul_phaseFactor] at h3
    exact h3

end MonopoleFloer
