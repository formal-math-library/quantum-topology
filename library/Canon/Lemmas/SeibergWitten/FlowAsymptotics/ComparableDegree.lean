/-
The degree of nearly parallel unit quaternions against the functional, for comparable frames.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ComparableFrames
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Functional
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Pieces
import Canon.Lemmas.SeibergWitten.FrameTransport.Path

/-!
# The degree against the functional in comparable frames

The degree of nearly parallel unit quaternions is the Chern-Simons-Dirac functional of the one-form
up to a small error.  Neither of them depends on the frame, so the constant is the same for all
frames which are bounded in terms of a given one.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_gaugeDegree_add_le_of_isComparable`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The derivatives of a nearly parallel function are continuous. -/
theorem continuous_twistedDeriv {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n σ : Y → ℍ[ℝ]}
    (hn : Continuous n) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ) {a : Fin 3 → Y → ℝ} {k : Fin 3}
    (ha : Continuous (a k)) : Continuous (twistedDeriv e n a k σ) :=
  (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hσ).continuous.sub
    (ha.smul (hσ.continuous.mul hn))

private theorem sum_add_sq_le {C D S T : Fin 3 → ℝ} {L : ℝ} (hS : ∀ k, 0 ≤ S k)
    (hD : ∀ k, 0 ≤ D k) (h₁ : ∀ k, C k ≤ 9 * L ^ 2 * ∑ m, S m)
    (h₂ : ∀ k, D k ≤ 3 * (L * ∑ m, T m)) :
    ∑ k, (C k + D k ^ 2) ≤ 81 * L ^ 2 * ∑ k, (S k + T k ^ 2) := by
  have h3 (k : Fin 3) := pow_le_pow_left₀ (hD k) (h₂ k) 2
  have h4 := mul_le_mul_of_nonneg_left
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := T)) (sq_nonneg L)
  have h5 (k : Fin 3) := mul_nonneg (sq_nonneg L) (hS k)
  simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, mul_pow] at h₁ h3 h4 ⊢
  push_cast at h4
  linarith [h₁ 0, h₁ 1, h₁ 2, h3 0, h3 1, h3 2, h5 0, h5 1, h5 2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)

/-- **The degree of nearly parallel unit quaternions** is the functional up to a small error, with
one constant for comparable frames. -/
theorem exists_abs_gaugeDegree_add_le_of_isComparable {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x, (∀ x, u x ≠ 0) → direction e'.isFrame u = n →
      ∀ r ≥ 1, ∀ a : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
        (∀ k y, |frameCurl e'.isFrame (fun k y => a y k) k y| ≤ K * r ^ 2) →
        ∀ h ∈ InstantonFloer.Closed.gaugeGroup M, (∀ k y, ‖twistedDeriv e'.toFun
          (fun y => imQ (n y)) (fun k y => a y k / 2) k h y‖ ≤ K * r) →
        |2 * Real.pi ^ 2 * InstantonFloer.Closed.gaugeDegree e' h +
          chernSimonsDirac e'.isFrame u (a, 0)| ≤
            C * (r * (1 + ∫ y, ∑ k, (|frameCurl e'.isFrame (fun k y => a y k) k y| +
              ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => a y k / 2) k h y‖ ^ 2)
                ∂frameVolume e'.toFun)) := by
  by_cases hn1 : ∀ y, ∑ j, n y j ^ 2 = 1
  swap
  · refine ⟨0, fun e' _ u hu0 hu => absurd (fun y => ?_) hn1⟩
    rw [Fin.sum_univ_three, ← hu]
    exact direction_sq_add_sq_add_sq e'.isFrame u (hu0 y)
  set u₀ : (x : M) → TangentSpace (𝓡 3) x := fun x => ∑ i, n x i • e.toFun i x
  have hu₀ : direction e.isFrame u₀ = n := funext fun y => direction_sum_smul e.isFrame (hn1 y)
  have hu1 : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u₀ x⟩ : TangentBundle (𝓡 3) M)) := ContMDiff.sum_section fun i _ =>
    ((contMDiff_pi_space.1 hn) i).smul_section (e.contMDiff_toFun i)
  have hu2 (x : M) : u₀ x ≠ 0 := fun h => by
    have h1 := congrFun hu₀ x
    simp only [direction, h, map_zero] at h1
    have h2 := hn1 x
    rw [← h1] at h2
    simp at h2
  set L := |K|
  obtain ⟨C, hC⟩ := exists_abs_gaugeDegree_add_chernSimonsDirac_le_integral e hu1 hu2
    (27 * L ^ 3 + 9 * L ^ 2)
  rw [hu₀] at hC
  refine ⟨|C| * (1 + 486 * L ^ 5), fun e' he u hu0 hu r hr a ha hcurl h hh hhd => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hL : 0 ≤ L := abs_nonneg K
  have hKL : K ≤ L := le_abs_self K
  have he' := he.mono hKL
  set b : M → Fin 3 → ℝ := fun y => frameMatrix e'.isFrame e.toFun y *ᵥ a y
  set S : Fin 3 → M → ℝ := fun k y => |frameCurl e'.isFrame (fun k y => a y k) k y|
  set T : Fin 3 → M → ℝ := fun k y => ‖twistedDeriv e'.toFun (fun y => imQ (n y))
    (fun k y => a y k / 2) k h y‖
  have hS (k : Fin 3) (y : M) : 0 ≤ S k y := abs_nonneg _
  have hT (k : Fin 3) (y : M) : 0 ≤ T k y := norm_nonneg _
  have h1 (k : Fin 3) (y : M) : |frameCurl e.isFrame (fun k y => b y k) k y| ≤
      9 * L ^ 2 * ∑ m, S m y :=
    abs_frameCurl_mulVec_le e'.isFrame e.isFrame (he'.matrix_symm_le y) ha
      (fun k => Finset.single_le_sum (fun k _ => hS k y) (Finset.mem_univ k)) k
  have h2 (k : Fin 3) (y : M) : ‖twistedDeriv e.toFun (fun y => imQ (n y))
      (fun k y => b y k / 2) k h y‖ ≤ 3 * (L * ∑ m, T m y) := by
    have h3 : (fun (k : Fin 3) y => b y k / 2) =
        fun k y => (frameMatrix e'.isFrame e.toFun y *ᵥ fun j => a y j / 2) k := by
      funext k y
      simp only [b, Matrix.mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    rw [h3]
    exact norm_twistedDeriv_mulVec_le e'.isFrame (a := fun y j => a y j / 2)
      (he'.matrix_symm_le y)
      (fun k => Finset.single_le_sum (fun k _ => hT k y) (Finset.mem_univ k)) k
  have h3 := hC r hr b (contMDiff_mulVec e'.isFrame e.isFrame ha) (fun k y => (h1 k y).trans ?_) h
    hh fun k y => (h2 k y).trans ?_
  · set F : M → ℝ := fun y => ∑ k, (S k y + T k y ^ 2)
    have hFc : Continuous F := continuous_finsetSum _ fun k _ =>
      (continuous_pi_iff.1 (FrameHodge.contMDiff_frameCurl_pi e'.isFrame ha).continuous k).abs.add
        ((continuous_twistedDeriv e'.isFrame (imQCLM.continuous.comp hn.continuous) hh.1
          ((contMDiff_pi_space.1 ha k).continuous.div_const 2)).norm.pow 2)
    have hF0 (y : M) : 0 ≤ F y := by positivity
    have h5 : ∫ y, ∑ k, (|frameCurl e.isFrame (fun k y => b y k) k y| + ‖twistedDeriv e.toFun
        (fun y => imQ (n y)) (fun k y => b y k / 2) k h y‖ ^ 2) ∂frameVolume e.toFun ≤
          81 * L ^ 2 * ∫ y, F y ∂frameVolume e.toFun := by
      rw [← integral_const_mul]
      exact integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
        ((integrable_frameVolume e.isFrame hFc).const_mul _) (ae_of_all _ fun y =>
          sum_add_sq_le (hS · y) (fun k => norm_nonneg _) (h1 · y) (h2 · y))
    have h6 : ∫ y, F y ∂frameVolume e.toFun ≤ 6 * L ^ 3 * ∫ y, F y ∂frameVolume e'.toFun := by
      refine (integral_mono_measure (frameVolume_le_smul e.isFrame e'.isFrame he'.matrix_le)
        (ae_of_all _ hF0) ((integrable_frameVolume e'.isFrame hFc).smul_measure
          ENNReal.ofReal_ne_top)).trans_eq ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
      simp [Nat.factorial]
    rw [chernSimonsDirac_mulVec e' e (hu₀.trans hu.symm) ha,
      FarTopology.InstantonClosed.gaugeDegree_frame_eq e e' hh] at h3
    have h7 : 0 ≤ ∫ y, F y ∂frameVolume e'.toFun := integral_nonneg hF0
    refine h3.trans ?_
    rw [mul_assoc |C|, mul_left_comm (1 + 486 * L ^ 5)]
    refine mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left ?_ hr0) (mul_nonneg
      hr0 (add_nonneg zero_le_one (integral_nonneg fun y => by positivity))) (abs_nonneg C)
    have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 81 * L ^ 2)
    have h9 : 0 ≤ L ^ 5 := by positivity
    linarith
  · have h4 : ∑ m, S m y ≤ 3 * (L * r ^ 2) := (Finset.sum_le_sum fun m _ => (hcurl m y).trans
      (mul_le_mul_of_nonneg_right hKL (sq_nonneg r))).trans_eq (by simp)
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 9 * L ^ 2)
    have h6 : 0 ≤ L ^ 2 * r ^ 2 := by positivity
    linarith
  · have h4 : ∑ m, T m y ≤ 3 * (L * r) := (Finset.sum_le_sum fun m _ => (hhd m y).trans
      (mul_le_mul_of_nonneg_right hKL hr0)).trans_eq (by simp)
    have h5 := mul_le_mul_of_nonneg_left h4 hL
    have h6 : 0 ≤ L ^ 3 * r := by positivity
    linarith

end SeibergWitten.FlowAsymptotics
