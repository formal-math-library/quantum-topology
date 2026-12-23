/-
The energy of trajectories is bounded, uniformly in the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.NearZero
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Limits.HillFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.BlowDownZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm

/-!
# The energy of trajectories

If the determinant line has a flat connection, the perturbed functional does not change under gauge
transformations.  So the energy of a trajectory is controlled by the values of the functional at
representatives of its ends.  These can be chosen bounded, with a bound that depends only on the
growth of the perturbation, and so the energy is bounded.

## Main results

* `MonopoleFloer.exists_fieldNorm_le_of_isStationary`: these representatives.
* `MonopoleFloer.exists_integral_gradient_le_of_isLinearlyBounded`: the bound for perturbations
  which grow at most linearly.
* `MonopoleFloer.exists_integral_gradient_le`: the bound for perturbations with hills.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- **The energy of a flow line** is at most a multiple of the change of the functional. -/
theorem integral_gradient_le {D : SliceDatum} {x y : Field D.Slice} {z : ℝ → Field D.Slice}
    (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {s t : ℝ} (hst : s ≤ t) :
    ∫ τ in s..t, fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field D.perturbation (z τ)) ^ 2 ≤
      4 * (D.functional x - D.functional y) := by
  have he := D.isLocalFrameOn
  have hs := isSmoothField_slice hz.smooth
  have hF : Antitone fun t => D.functional (z t) := fun s t hst =>
    SliceDatum.functional_le_of_isFlowOn hst ⟨hz.smooth, fun r _ => hz.flow r⟩
  have h0 := hF.ge_of_tendsto (D.tendsto_functional hs hx
    ((tendsToField_iff he hs hx).1 hz.tendsto_atBot)) s
  have h1 := hF.le_of_tendsto (D.tendsto_functional hs hy
    ((tendsToField_iff he hs hy).1 hz.tendsto_atTop)) t
  have h2 (τ : ℝ) : fieldNorm D.frame 0 (gradient he D.field D.perturbation (z τ)) =
      fieldNorm D.frame 0 (timeDeriv 1 z τ) := by
    rw [hz.flow]
    simp [fieldNorm, derivNormSq]
  simp only [h2]
  refine (SliceDatum.integral_fieldNorm_sq_le hst ⟨hz.smooth, fun r _ => hz.flow r⟩).trans ?_
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The values of the functional at bounded pairs with bounded gradients. -/
theorem exists_functional_sub_le (B G R : ℝ) :
    ∃ A, ∀ p (hp : IsTame he u p), IsLinearlyBounded e B p → ∀ x y, IsSmoothField x →
      IsSmoothField y → fieldNorm e 0 (gradient he u p x) ≤ G →
        fieldNorm e 0 (gradient he u p y) ≤ G → fieldNorm e 0 x ≤ R → fieldNorm e 0 y ≤ R →
          (chernSimonsDirac he u x + hp.exists_gradient.choose x) -
            (chernSimonsDirac he u y + hp.exists_gradient.choose y) ≤ A := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_chernSimonsDirac_sub_le he u hu hu0
  obtain ⟨K, hK0, hK⟩ := exists_sq_le_fieldInner he hu hu0 B
  set L := K * (1 + G)
  refine ⟨C * (1 + L + L) * (R + R) + |B| * (R + (R + R) + 1) * (R + R),
    fun p hp hB x y hx hy hxG hyG hxR hyR => ?_⟩
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans hxR
  have hxy := isSmoothField_sub hx hy
  have h1 : fieldNorm e 0 (x - y) ≤ R + R := by
    have h1 := fieldNorm_add_le he 0 hx (isSmoothField_smul hy (-1))
    rw [fieldNorm_smul he 0 hy, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h1
    exact h1.trans (add_le_add hxR hyR)
  have h2 {z : Field Y} (hz : IsSmoothField z) (hzG : fieldNorm e 0 (gradient he u p z) ≤ G) :
      fieldNorm e 0 (gradient he u (fun _ => 0) z) ≤ L :=
    (hK z (p z) hz (isSmoothField_apply hp.smooth hz) (hB z hz)).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hzG 1) hK0)
  have h3 : chernSimonsDirac he u x - chernSimonsDirac he u y ≤ C * (1 + L + L) * (R + R) := by
    have hL : 0 ≤ L := mul_nonneg hK0 (by linarith [(Real.sqrt_nonneg _).trans hxG])
    refine (le_abs_self _).trans ((hC y x hy hx).trans ?_)
    gcongr
    exacts [Real.sqrt_nonneg _, h2 hy hyG, h2 hx hxG]
  set f := hp.exists_gradient.choose
  have hf : IsGradientOf e f p := hp.exists_gradient.choose_spec.2
  have h4 : f x - f y ≤ |B| * (R + (R + R) + 1) * (R + R) := by
    have h4 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => f (y + s • (x - y))) (C := |B| * (R + (R + R) + 1) * (R + R))
      (fun s _ => (hf.hasDerivAt_line hy hxy s).hasDerivWithinAt) fun s hs => ?_
    · simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h4
      exact (le_abs_self _).trans h4
    have h5 : IsSmoothField (y + s • (x - y)) := isSmoothField_add_smul hy hxy s
    have h6 : fieldNorm e 0 (y + s • (x - y)) ≤ R + (R + R) := by
      refine (fieldNorm_add_le he 0 hy (isSmoothField_smul hxy s)).trans (add_le_add hyR ?_)
      rw [fieldNorm_smul he 0 hxy, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2.le).trans h1
    refine (abs_fieldInner_le he (isSmoothField_apply hp.smooth h5) hxy).trans
      (mul_le_mul ((hB _ h5).trans ?_) h1 (Real.sqrt_nonneg _) (by positivity))
    exact mul_le_mul (le_abs_self B) (add_le_add_left ((sqrt_integral_spinor_le he h5).trans h6) 1)
      (by positivity) (abs_nonneg B)
  refine le_trans (le_of_eq ?_) (add_le_add h3 h4)
  exact add_sub_add_comm _ _ _ _

/-- **Stationary pairs have bounded representatives**, on which the functional takes the same
value. -/
theorem exists_fieldNorm_le_of_isStationary (hf : HasFlatConnection he u) (B : ℝ) :
    ∃ R, ∀ p (hp : IsTame he u p), IsLinearlyBounded e B p → ∀ x, IsStationary he u p x →
      ∃ y, IsStationary he u p y ∧ fieldNorm e 0 y ≤ R ∧
        chernSimonsDirac he u y + hp.exists_gradient.choose y =
          chernSimonsDirac he u x + hp.exists_gradient.choose x := by
  obtain ⟨K, hK0, hK⟩ := exists_sq_le_fieldInner he hu hu0 B
  obtain ⟨R, hR⟩ := exists_fieldNorm_gaugeField_le_of_gradient he hu hu0 K
  refine ⟨R, fun p hp hB x ⟨hx, h0⟩ => ?_⟩
  obtain ⟨g, hg, hgR⟩ := hR x hx (by
    have h1 := (hK x (p x) hx (isSmoothField_apply hp.smooth hx) (hB _ hx)).2
    change _ ≤ K * (1 + fieldNorm e 0 (gradient he u p x)) at h1
    rwa [h0, fieldNorm_zero_right, add_zero, mul_one] at h1)
  exact ⟨_, ⟨isSmoothField_gaugeField (SeibergWitten.contMDiff_direction he u hu hu0) hg hx,
    (gradient_gaugeField_eq_zero_iff hu hu0 hp hg hx).2 h0⟩, hgR,
    congrArg₂ (· + ·) (chernSimonsDirac_gaugeField_of_hasFlatConnection hu hu0 hf hg hx)
      (hp.exists_gradient.choose_spec.1 g hg _ hx)⟩

/-- **The energy of trajectories is bounded** by the growth of the perturbation. -/
theorem exists_integral_gradient_le_of_isLinearlyBounded [ConnectedSpace Y]
    (hf : HasFlatConnection he u) (B : ℝ) : ∃ A, ∀ p, IsTame he u p → IsLinearlyBounded e B p →
      ∀ (a b : CriticalClass he u p) γ, IsTrajectory he u p a b γ → ∀ s t, ∫ τ in s..t,
        fieldNorm e 0 (gradient he u p (γ τ).blowDown) ^ 2 ≤ A := by
  borelize Y
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨R, hR⟩ := exists_fieldNorm_le_of_isStationary hu hu0 hf B
  obtain ⟨A, hA⟩ := exists_functional_sub_le (he := he) hu hu0 B 0 R
  refine ⟨max (4 * A) 0, fun p hp hB a b γ hγ s t => ?_⟩
  let D : SliceDatum := ⟨Y, e, he, u, hu, hu0, p, hp, univ, fun _ _ _ _ => trivial⟩
  obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h1⟩ := hγ.2.2.2.2
  have hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation c.blowDown c'.blowDown
    fun t => (γ t).blowDown := isFlowLine_blowDown hu hu0 hp hγ hc.1.1 hc'.1.1 h0 h1
  have h2 {c : BlownUp Y} (hc : IsCriticalPoint he u p c) : IsStationary he u p c.blowDown :=
    ⟨isSmoothField_blowDown hc.1.1, gradient_blowDown_eq_zero_of_isTame hp hu0 hn hc⟩
  obtain ⟨x, ⟨hx, hx0⟩, hxR, hxc⟩ := hR p hp hB _ (h2 hc.1)
  obtain ⟨y, ⟨hy, hy0⟩, hyR, hyc⟩ := hR p hp hB _ (h2 hc'.1)
  have h3 : D.functional c.blowDown - D.functional c'.blowDown ≤ A := by
    change chernSimonsDirac he u c.blowDown + _ - (chernSimonsDirac he u c'.blowDown + _) ≤ A
    rw [← hxc, ← hyc]
    exact hA p hp hB x y hx hy (by rw [hx0, fieldNorm_zero_right])
      (by rw [hy0, fieldNorm_zero_right]) hxR hyR
  rcases le_total s t with hst | hst
  · refine le_trans ?_ (le_max_left _ _)
    refine (integral_gradient_le (D := D) (isSmoothField_blowDown hc.1.1.1)
      (isSmoothField_blowDown hc'.1.1.1) hz hst).trans ?_
    exact mul_le_mul_of_nonneg_left h3 zero_le_four
  · refine le_trans ?_ (le_max_right _ _)
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hst fun τ _ => sq_nonneg _

/-- **The energy of trajectories is bounded**, uniformly for perturbations with hills. -/
theorem exists_integral_gradient_le [ConnectedSpace Y] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {q : Field Y → Field Y} (hq : IsTame he u q)
    (hf : HasFlatConnection he u) : ∃ A, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ) (ε : ℕ → E)
      (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' →
        ∀ᶠ n in atTop, ∀ (a b : CriticalClass he u (q' n)) γ, IsTrajectory he u (q' n) a b γ →
          ∀ s t, ∫ τ in s..t, fieldNorm e 0 (gradient he u (q' n) (γ τ).blowDown) ^ 2 ≤ A := by
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded E hq
  obtain ⟨A, hA⟩ := exists_integral_gradient_le_of_isLinearlyBounded hu hu0 hf B
  refine ⟨A, fun Q k ε δ q' h => ?_⟩
  filter_upwards [hB Q k ε δ q' h] with n hn
  exact hA (q' n) ((h.isTameFamily hu hu0 hq).2 n) hn

end MonopoleFloer
