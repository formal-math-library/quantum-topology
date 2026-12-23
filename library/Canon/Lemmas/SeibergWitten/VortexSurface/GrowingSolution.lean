/-
Scalar equations on the cylinder with sources that do not decay.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.ScalarSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Scalar equations with bounded sources

On the cylinder over a closed framed three-manifold the equation `div (∇x + a) - m x = g` with a
bounded potential `m ≥ 0` and bounded `a` and `g` has approximate solutions `x` of slow growth: the
error is bounded by `x` and its first derivatives.

## Main result

* `SeibergWitten.VortexSurface.exists_growingSolution`: the solution.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs FurtherProofs.PropertyP FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Scalar equations with bounded sources** have approximate solutions of slow growth. -/
theorem exists_growingSolution
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ c : ℝ, ∀ (C : ℝ) (m g : ℝ × Y → ℝ) (a : Fin 4 → ℝ × Y → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ g →
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (a i)) →
      (∀ z, 0 ≤ m z ∧ m z ≤ C ∧ |g z| ≤ C ∧ ∀ i, |a i z| ≤ C) →
      ∃ x : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ x ∧
        Integrable (fun z => (∑ i, frameDeriv (cylinderFrame e) i x z ^ 2 + x z ^ 2) /
          (1 + z.1 ^ 2) ^ 2) (volume.prod (frameVolume e)) ∧
        ∀ z, |∑ i, frameDeriv (cylinderFrame e) i
          (fun z => frameDeriv (cylinderFrame e) i x z + a i z) z - m z * x z - g z| ≤
            c * (|x z| + ∑ i, (|frameDeriv (cylinderFrame e) i x z| + |a i z|)) := by
  have hce := isLocalFrameOn_cylinderFrame he
  have := (𝓡 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume hce
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hV : frameVolume (cylinderFrame e) = Measure.prod volume (frameVolume e) :=
    (InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  have hB (i : Fin 3) := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_frameDivergence he i).continuous.continuousOn
  choose B hB using hB
  have hdiv (i : Fin 4) (z : ℝ × Y) : |frameDivergence hce i z| ≤ ∑ i, |B i| := by
    rw [frameDivergence_cylinderFrame he]
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using Finset.sum_nonneg fun i _ => abs_nonneg (B i)
    · exact ((hB i z.2 trivial).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨17 + 4 * ∑ i, |B i|, fun C m g a hm hg ha hC => ?_⟩
  have hd {f : ℝ × Y → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) (i : Fin 4) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (frameDeriv (cylinderFrame e) i f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hf
  -- the weight
  let w (z : ℝ × Y) : ℝ := (1 + z.1 ^ 2)⁻¹
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ w := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (1 + t ^ 2)⁻¹ :=
      (contDiff_const.add (contDiff_id.pow 2)).inv fun t => by positivity
    exact h1.contMDiff.comp contMDiff_fst
  have hw2 {f : ℝ × Y → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) (hfC : ∀ z, |f z| ≤ C) :
      MemLp (fun z => -(w z * f z)) 2 (frameVolume (cylinderFrame e)) := by
    have h1 : Continuous fun z => -(w z * f z) := (hw.continuous.mul hf.continuous).neg
    rw [memLp_two_iff_integrable_sq h1.aestronglyMeasurable, hV]
    refine ((integrable_inv_one_add_sq.mul_prod (integrable_const (μ := frameVolume e) 1)).const_mul
      (C ^ 2)).mono' (h1.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h2 : 0 ≤ w z := by positivity
    have h3 : w z ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg z.1])
    have h4 : f z ^ 2 ≤ C ^ 2 := sq_le_sq' (by linarith [(abs_le.1 (hfC z)).1]) (abs_le.1 (hfC z)).2
    rw [Real.norm_of_nonneg (sq_nonneg _), neg_sq, mul_pow, mul_one]
    calc w z ^ 2 * f z ^ 2 ≤ w z * C ^ 2 := by
          gcongr
          nlinarith
      _ = _ := mul_comm _ _
  obtain ⟨L, hL⟩ := exists_solution_of_gap hce (m := fun z => m z + 1) (hm.add contMDiff_const)
    (fun z => by linarith [(hC z).1]) (C := C + 1) (K := 1) (fun z => by linarith [(hC z).2.1])
      fun f hf hfc => by
        have hi {u : ℝ × Y → ℝ} (hu : Continuous u) (h : ∀ z ∉ tsupport f, u z = 0) :
            Integrable u (frameVolume (cylinderFrame e)) :=
          hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hfc h)
        rw [one_mul]
        refine integral_mono (hi (hf.continuous.pow 2) fun z hz => ?_)
          (hi ((continuous_finsetSum _ fun i _ => (hd hf i).continuous.pow 2).add
            ((hm.continuous.add continuous_const).mul (hf.continuous.pow 2))) fun z hz => ?_)
              fun z => ?_
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_pow two_ne_zero]
        · rw [Finset.sum_eq_zero fun i _ => by
            rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ hz, zero_pow two_ne_zero],
            image_eq_zero_of_notMem_tsupport hz, zero_pow two_ne_zero, mul_zero, add_zero]
        · have h1 : 0 ≤ ∑ i, frameDeriv (cylinderFrame e) i f z ^ 2 :=
            Finset.sum_nonneg fun i _ => sq_nonneg _
          have h2 := mul_nonneg (hC z).1 (sq_nonneg (f z))
          change f z ^ 2 ≤ _ + (m z + 1) * f z ^ 2
          linarith
  obtain ⟨F, hF, hF1, hF2, hF3⟩ := hL (fun z => -(w z * g z)) (fun i z => -(w z * a i z))
    (hw.mul hg).neg (fun i => (hw.mul (ha i)).neg) (hw2 hg fun z => (hC z).2.2.1)
      fun i => hw2 (ha i) fun z => (hC z).2.2.2 i
  -- the solution and its derivatives
  let δ (i : Fin 4) : ℝ := if i = 0 then 1 else 0
  let q (z : ℝ × Y) : ℝ := 1 + z.1 ^ 2
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (Prod.fst : ℝ × Y → ℝ) := contMDiff_fst
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ q := contMDiff_const.add (ht.pow 2)
  have hqd (i : Fin 4) (z : ℝ × Y) : frameDeriv (cylinderFrame e) i q z = 2 * z.1 * δ i := by
    have h1 := frameDeriv_mul_of_contMDiff (e := cylinderFrame e) ht ht i z
    rw [frameDeriv_cylinderFrame_fst] at h1
    have h2 : frameDeriv (cylinderFrame e) i q z =
        frameDeriv (cylinderFrame e) i (fun z : ℝ × Y => z.1 * z.1) z := by
      have h3 := frameDeriv_fun_add (cylinderFrame e) i (f := fun _ : ℝ × Y => (1 : ℝ))
        (g := fun z : ℝ × Y => z.1 * z.1) (x := z) mdifferentiableAt_const
          ((ht.mul ht).mdifferentiableAt (by simp))
      have h4 : frameDeriv (cylinderFrame e) i (fun _ : ℝ × Y => (1 : ℝ)) z = 0 := by
        rw [frameDeriv, mfderiv_const]
        rfl
      rw [h4, zero_add] at h3
      rw [← h3]
      congr 1
      funext z
      simp only [q, sq]
    rw [h2, h1]
    ring
  have hk (k : ℝ) {f : ℝ × Y → ℝ} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ f) (i : Fin 4)
      (z : ℝ × Y) : frameDeriv (cylinderFrame e) i (fun z => k * f z) z =
        k * frameDeriv (cylinderFrame e) i f z :=
    frameDeriv_clm_apply (cylinderFrame e) i (k • ContinuousLinearMap.id ℝ ℝ)
      (hf.mdifferentiableAt (by simp))
  let x (z : ℝ × Y) : ℝ := q z * F z
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ x := hq.mul hF
  have hxd (i : Fin 4) (z : ℝ × Y) : frameDeriv (cylinderFrame e) i x z =
      q z * frameDeriv (cylinderFrame e) i F z + 2 * z.1 * δ i * F z := by
    rw [← hqd]
    exact frameDeriv_mul_of_contMDiff hq hF i z
  let c (i : Fin 4) (z : ℝ × Y) : ℝ := -(w z * a i z) - frameDeriv (cylinderFrame e) i F z
  have hc (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (c i) :=
    (hw.mul (ha i)).neg.sub (hd hF i)
  have hqw (z : ℝ × Y) : q z * w z = 1 := mul_inv_cancel₀ (by positivity)
  have hb (i : Fin 4) (z : ℝ × Y) : frameDeriv (cylinderFrame e) i x z + a i z =
      q z * (-1 * c i z) + 2 * δ i * (z.1 * F z) := by
    rw [hxd]
    simp only [c]
    linear_combination -a i z * hqw z
  have hbd (i : Fin 4) (z : ℝ × Y) : frameDeriv (cylinderFrame e) i
      (fun z => frameDeriv (cylinderFrame e) i x z + a i z) z =
        -(q z * frameDeriv (cylinderFrame e) i (c i) z) - 2 * z.1 * δ i * c i z +
          2 * δ i * (z.1 * frameDeriv (cylinderFrame e) i F z + δ i * F z) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun z => -1 * c i z :=
      contMDiff_const.mul (hc i)
    have h2 := ht.mul hF
    have h3 := frameDeriv_fun_add (cylinderFrame e) i (f := fun z => q z * (-1 * c i z))
      (g := fun z => 2 * δ i * (z.1 * F z)) (x := z) ((hq.mul h1).mdifferentiableAt (by simp))
        ((contMDiff_const.mul h2).mdifferentiableAt (by simp))
    have h4 := hk (2 * δ i) (f := fun z => z.1 * F z) h2 i z
    have h5 := frameDeriv_mul_of_contMDiff (e := cylinderFrame e) (a := fun z => -1 * c i z) hq h1 i
      z
    rw [funext (hb i), h3, h4, h5, hk _ (hc i), frameDeriv_mul_of_contMDiff ht hF, hqd,
      frameDeriv_cylinderFrame_fst]
    ring
  have hδ (i : Fin 4) : 0 ≤ δ i ∧ δ i ≤ 1 := by
    simp only [δ]
    split_ifs <;> norm_num
  have ht1 (z : ℝ × Y) : |2 * z.1| ≤ q z := by
    rw [abs_mul, abs_two]
    simp only [q]
    nlinarith [sq_nonneg (|z.1| - 1), sq_abs z.1]
  have hq1 (z : ℝ × Y) : 1 ≤ q z := le_add_of_nonneg_right (sq_nonneg z.1)
  refine ⟨x, hx, ?_, fun z => ?_⟩
  · have hfin : (L : ℝ≥0∞) * (eLpNorm (fun z => -(w z * g z)) 2 (frameVolume (cylinderFrame e)) +
        ∑ i, eLpNorm (fun z => -(w z * a i z)) 2 (frameVolume (cylinderFrame e))) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨(hw2 hg fun z =>
        (hC z).2.2.1).2, ENNReal.sum_lt_top.2 fun i _ => (hw2 (ha i) fun z => (hC z).2.2.2 i).2⟩)
    have i0 : Integrable (fun z => F z ^ 2) (volume.prod (frameVolume e)) := by
      rw [← hV]
      exact MemLp.integrable_sq ⟨hF.continuous.aestronglyMeasurable, hF1.trans_lt hfin⟩
    have i1 (i : Fin 4) : Integrable (fun z => frameDeriv (cylinderFrame e) i F z ^ 2)
        (volume.prod (frameVolume e)) := by
      rw [← hV]
      exact MemLp.integrable_sq ⟨(hd hF i).continuous.aestronglyMeasurable, (hF2 i).trans_lt hfin⟩
    refine (((integrable_finsetSum Finset.univ fun i _ => i1 i).const_mul 2).add
      (i0.const_mul 9)).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_finsetSum _ fun i _ => (hd hx i).continuous.pow 2).add
        (hx.continuous.pow 2)).div (hq.continuous.pow 2) fun z => (pow_pos
          (zero_lt_one.trans_le (hq1 z)) 2).ne').aestronglyMeasurable
    · have h1 (i : Fin 4) : frameDeriv (cylinderFrame e) i x z ^ 2 ≤
          (2 * frameDeriv (cylinderFrame e) i F z ^ 2 + 2 * F z ^ 2) * (1 + z.1 ^ 2) ^ 2 := by
        have h2 : (2 * z.1 * δ i * F z) ^ 2 ≤ (q z * F z) ^ 2 := by
          rw [mul_pow, mul_pow (q z)]
          refine mul_le_mul_of_nonneg_right (sq_le_sq.2 ?_) (sq_nonneg _)
          rw [abs_mul, abs_of_nonneg (hδ i).1]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hδ i).2).trans
            ((ht1 z).trans (le_abs_self _))
        rw [hxd]
        have h3 := add_sq_le (a := q z * frameDeriv (cylinderFrame e) i F z)
          (b := 2 * z.1 * δ i * F z)
        calc _ ≤ _ := h3
          _ ≤ 2 * ((q z * frameDeriv (cylinderFrame e) i F z) ^ 2 + (q z * F z) ^ 2) := by gcongr
          _ = _ := by ring
      rw [Real.norm_of_nonneg (div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (sq_nonneg _)) (by positivity)), div_le_iff₀ (by positivity)]
      refine (add_le_add_left (Finset.sum_le_sum fun i _ => h1 i) _).trans_eq ?_
      simp only [x, q, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.add_apply]
      push_cast
      ring
  · have h1 := hF3 z
    set S := |x z| + ∑ i, (|frameDeriv (cylinderFrame e) i x z| + |a i z|)
    have h2 (i : Fin 4) : |q z * (frameDivergence hce i z * c i z) - 2 * z.1 * δ i * c i z +
        2 * δ i * (z.1 * frameDeriv (cylinderFrame e) i F z + δ i * F z)| ≤
          (∑ i, |B i| + 4) * S := by
      have k1 : |frameDeriv (cylinderFrame e) i x z| + |a i z| ≤
          ∑ i, (|frameDeriv (cylinderFrame e) i x z| + |a i z|) :=
        Finset.single_le_sum (f := fun i => |frameDeriv (cylinderFrame e) i x z| + |a i z|)
          (fun i _ => by positivity) (Finset.mem_univ i)
      have k2 : |2 * z.1 * δ i * F z| ≤ |x z| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hδ i).1, abs_mul (q z)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (mul_le_of_le_one_right (abs_nonneg _) (hδ i).2).trans ((ht1 z).trans (le_abs_self _))
      have k3 : |q z * c i z| ≤ S := by
        have h4 : q z * c i z =
            2 * z.1 * δ i * F z - frameDeriv (cylinderFrame e) i x z - a i z := by
          linear_combination hb i z
        rw [h4]
        refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
        linarith
      have k4 : |q z * frameDeriv (cylinderFrame e) i F z| ≤ S := by
        have h4 : q z * frameDeriv (cylinderFrame e) i F z =
            frameDeriv (cylinderFrame e) i x z - 2 * z.1 * δ i * F z := by
          rw [hxd]
          ring
        rw [h4]
        refine (abs_sub _ _).trans ?_
        linarith [abs_nonneg (a i z)]
      have k5 : |F z| ≤ |x z| := by
        rw [abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) ((hq1 z).trans (le_abs_self _))
      have k6 (b : ℝ) (hb : |q z * b| ≤ S) : |2 * z.1 * δ i * b| ≤ S := by
        refine le_trans ?_ hb
        rw [abs_mul, abs_mul, abs_of_nonneg (hδ i).1, abs_mul (q z)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (mul_le_of_le_one_right (abs_nonneg _) (hδ i).2).trans ((ht1 z).trans (le_abs_self _))
      have k7 : |frameDivergence hce i z * (q z * c i z)| ≤ (∑ i, |B i|) * S := by
        rw [abs_mul]
        exact mul_le_mul (hdiv i z) k3 (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
      have k8 : |2 * (δ i * δ i) * F z| ≤ 2 * S := by
        rw [abs_mul, abs_of_nonneg (by have := (hδ i).1; positivity)]
        have h4 : 2 * (δ i * δ i) ≤ 2 := by nlinarith [hδ i]
        have h5 : |x z| ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
        exact mul_le_mul h4 (k5.trans h5) (abs_nonneg _) two_pos.le
      have h4 : q z * (frameDivergence hce i z * c i z) - 2 * z.1 * δ i * c i z +
          2 * δ i * (z.1 * frameDeriv (cylinderFrame e) i F z + δ i * F z) =
            frameDivergence hce i z * (q z * c i z) - 2 * z.1 * δ i * c i z +
              (2 * z.1 * δ i * frameDeriv (cylinderFrame e) i F z + 2 * (δ i * δ i) * F z) := by
        ring
      rw [h4]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_)
      linarith [k6 _ k3, k6 _ k4]
    have h3 : ∑ i, frameDeriv (cylinderFrame e) i
        (fun z => frameDeriv (cylinderFrame e) i x z + a i z) z - m z * x z - g z =
          x z + ∑ i, (q z * (frameDivergence hce i z * c i z) - 2 * z.1 * δ i * c i z +
            2 * δ i * (z.1 * frameDeriv (cylinderFrame e) i F z + δ i * F z)) := by
      simp only [hbd]
      have h4 := congrArg (q z * ·) h1
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib] at h4 ⊢
      have h5 : q z * (m z * F z) = m z * x z := by ring
      linear_combination -h4 + g z * hqw z
    rw [h3]
    refine (abs_add_le _ _).trans ((add_le_add (b := S) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => by positivity)) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => h2 i))).trans_eq ?_)
    simp
    ring

end SeibergWitten.VortexSurface
