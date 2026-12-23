/-
Interpolating data outside the interval of interpolation.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.HomotopicFrame
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds.Core

/-!
# The flow equation of interpolating data at the two ends

Before the time `0` the time dependent flow equation of interpolating data is the flow equation of
the first choice of metric and perturbation, and after the time `1` that of the second, in the
frame of the second.

## Main results

* `FarTopology.InstantonClosed.flowField_of_neg`: the field before the time `0`.
* `FarTopology.InstantonClosed.flowField_of_one_lt`: the field after the time `1`.
* `FarTopology.InstantonClosed.exists_norm_deriv_le`: bounds on first derivatives pass from one
  frame to another.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The unit field of matrices fixes every form. -/
theorem matForm_one (A : Form M) : matForm (fun _ => 1) A = A := by
  funext a x
  simp [matForm, Matrix.one_apply]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The zero field of matrices kills every form. -/
theorem matForm_zero (A : Form M) : matForm (fun _ => 0) A = 0 := by
  funext a x
  simp [matForm]

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

/-- Outside the interval of interpolation the components do not move. -/
theorem frameVelocity_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    H.frameVelocity t = fun _ => 0 := by
  have key : ∀ (f : OrientedFrame o), (∀ᶠ s in 𝓝 t, H.frame s = f) →
      H.frameVelocity t = fun _ => 0 := fun f hf => by
    funext x
    have h : (Matrix.of fun a b => deriv (fun s => H.matrix s x a b) t) =
        (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext a b
      rw [Matrix.of_apply, Filter.EventuallyEq.deriv_eq (f := fun _ => e.transition f x a b)
        (hf.mono fun s hs => by simp [Homotopy.matrix, hs])]
      simp
    rw [Homotopy.frameVelocity, h, zero_mul]
  rcases lt_or_ge t 0 with h | h
  · exact key e ((eventually_lt_nhds h).mono fun s hs => H.frame_left s hs.le)
  · have h1 : 1 < t := lt_of_not_ge fun h1 => ht ⟨h, h1⟩
    exact key e' ((eventually_gt_nhds h1).mono fun s hs => H.frame_right s hs.le)

/-- **Before the time `0` the equation is that of the first perturbation.** -/
theorem flowField_of_neg {t : ℝ} (ht : t < 0) (A : Form M) :
    matForm (H.frameVelocity t) A + starCurvature (H.frame t) A + H.gradient t A =
      vectorField P π A := by
  have hm : H.matrix t = fun _ => 1 := by
    rw [Homotopy.matrix, H.frame_left t ht.le, transition_self_eq_one]
  have hc : H.coeff t = 0 := H.coeff_support t fun h => ht.not_ge h.1
  rw [frameVelocity_eq_zero_of_notMem H fun h => ht.not_ge h.1, matForm_zero, zero_add,
    H.frame_left t ht.le, vectorField, Homotopy.gradient, hm]
  funext a x
  simp [matForm_one, Homotopy.baseGradient, hc, Real.smoothTransition.zero_of_nonpos ht.le]

/-- **After the time `1` the equation is that of the second perturbation, in its frame.** -/
theorem flowField_of_one_lt {t : ℝ} (ht : 1 < t) (A : Form M) :
    matForm (H.frameVelocity t) A + starCurvature (H.frame t) A + H.gradient t A =
      vectorField P' π' A := by
  have hc : H.coeff t = 0 := H.coeff_support t fun h => ht.not_ge h.2
  rw [frameVelocity_eq_zero_of_notMem H fun h => ht.not_ge h.2, matForm_zero, zero_add,
    H.frame_right t ht.le, vectorField, Homotopy.gradient]
  simp only [Homotopy.baseGradient, Homotopy.matrix, H.frame_right t ht.le, hc,
    Real.smoothTransition.one_of_one_le ht.le, sub_self, zero_smul, zero_add, one_smul]
  rw [show (fun a x => ∑' i, ((0 : ℕ → ℝ) i) •
      P.grad i (matForm (fun x => (e.transition e' x)⁻¹) A) a x) = (0 : Form M) by
    funext a x; simp, add_zero, matForm_matForm, matForm_matForm]
  have h0 : ∀ x, IsUnit (e.transition e' x).det := fun x => (det_transition_pos e e' x).ne'.isUnit
  have h1 : (fun x => (e.transition e' x).det • ((e.transition e' x)ᵀ)⁻¹ *
      ((e.transition e' x).det⁻¹ • (e.transition e' x)ᵀ)) = fun _ => 1 := by
    funext x
    rw [smul_mul_smul_comm, Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact h0 x),
      mul_inv_cancel₀ (h0 x).ne_zero, one_smul]
  have h2 : (fun x => e.transition e' x * (e.transition e' x)⁻¹) = fun _ => 1 :=
    funext fun x => Matrix.mul_nonsing_inv _ (h0 x)
  rw [h1, h2, matForm_one, matForm_one]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **First derivatives in another frame.** On a compact manifold a bound on the derivatives of a
function along one frame bounds those along another. -/
theorem exists_norm_deriv_le [CompactSpace M] (e e' : OrientedFrame o) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : M → ℍ[ℝ]) (R : ℝ) (x : M), (∀ c, ‖e.deriv c f x‖ ≤ R) →
      ∀ c, ‖e'.deriv c f x‖ ≤ K * R := by
  choose C hC using fun a b => isCompact_univ.exists_bound_of_continuousOn
    (Manifold.contMDiff_frameMatrix e.isFrame e'.isFrame a b).continuous.continuousOn
  refine ⟨∑ a, ∑ b, |C a b|, by positivity, fun f R x hR c => ?_⟩
  have h0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  rw [deriv_eq_sum_transition e e']
  refine (norm_sum_le_of_le _ fun b _ => ?_).trans
    ((Finset.sum_mul ..).ge.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun a => ∑ b, |C a b|) (fun a _ => by positivity)
        (Finset.mem_univ c)) h0))
  rw [norm_smul]
  exact mul_le_mul ((hC c b x (mem_univ x)).trans (le_abs_self _)) (hR b) (norm_nonneg _)
    (abs_nonneg _)

end FarTopology.InstantonClosed

end
