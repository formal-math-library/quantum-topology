/-
Trajectories of the perturbed functional are solutions with a large perturbation.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm

/-!
# Trajectories as solutions with a large perturbation

The trajectories of the functional with the perturbation `r v - b` are the solutions of the
Seiberg-Witten equations for this perturbation, after the spinor is divided by `√r`. If a solution
has limits at both ends, it is bounded. Its energy is at most four times the drop of the functional.

## Main results

* `SeibergWitten.LargeField.IsPath.timeDeriv_eq`,
  `SeibergWitten.LargeField.isPath_of_timeDeriv_eq`: trajectories are solutions.
* `SeibergWitten.LargeField.IsPath.exists_norm_le`: solutions with limits are bounded.
* `SeibergWitten.LargeField.IsPath.integral_le_functional_sub`,
  `SeibergWitten.LargeField.IsPath.integral_le_of_tendsToField`: the energy of solutions.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {r : ℝ}
  {y z : ℝ → MonopoleFloer.Field Y}

/-- **The solutions are trajectories** of the perturbed functional. -/
theorem IsPath.timeDeriv_eq (hr : 0 ≤ r) (hz : IsPath he u v b r z) :
    IsSmoothFamily (fun t => ((z t).1, √r • (z t).2)) ∧
      ∀ t, timeDeriv 1 (fun t => ((z t).1, √r • (z t).2)) t =
        -gradient he u (perturbation v b r) ((z t).1, √r • (z t).2) := by
  have h := contDiff_of_isSmoothFamily hz.smooth
  refine ⟨⟨hz.smooth.1, (√r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.smooth.2⟩,
    fun t => ?_⟩
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h1 : deriv (fun s => (z s).1 y) t k = deriv (fun s => (z s).1 y k) t :=
      (hasDerivAt_pi.1 (((h y).1.differentiable (by simp)) t).hasDerivAt k).deriv.symm
    refine h1.trans ((hz.deriv_form t y k).trans ?_)
    change _ = -(starCurvature he u (z t).1 y k - 2 * (quadratic (direction he u y)
      (√r • (z t).2 y) (Pi.single k 1)).im + (r * v y k - b y k))
    rw [two_mul_quadratic_im, spinorVector_smul, Real.sq_sqrt hr]
    ring
  · refine (deriv_const_smul _ (((h y).2.differentiable (by simp)) t)).trans ?_
    have hd (i : Fin 3) : frameDeriv e i (√r • (z t).2) y = √r • frameDeriv e i (z t).2 y :=
      frameDeriv_const_smul i _ ((isSmoothField_slice hz.smooth t).2.mdifferentiableAt (by simp))
    change _ = -(diracOperator he u (z t).1 (√r • (z t).2) y + 0)
    rw [hz.deriv_spinor, add_zero, diracOperator, neg_neg, ← dirac_smul]
    simp only [hd]
    rfl

/-- **Trajectories** of the perturbed functional are solutions. -/
theorem isPath_of_timeDeriv_eq (hr : 0 < r) (hy : IsSmoothFamily y)
    (h : ∀ t, timeDeriv 1 y t = -gradient he u (perturbation v b r) (y t)) :
    IsPath he u v b r fun t => ((y t).1, (√r)⁻¹ • (y t).2) := by
  have hd := contDiff_of_isSmoothFamily hy
  simp only [timeDeriv_one] at h
  refine ⟨⟨hy.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hy.2⟩, fun t p k => ?_,
    fun t p => ?_⟩
  · have h1 : deriv (fun s => (y s).1 p) t k = deriv (fun s => (y s).1 p k) t :=
      (hasDerivAt_pi.1 (((hd p).1.differentiable (by simp)) t).hasDerivAt k).deriv.symm
    refine h1.symm.trans ((congrFun (congrFun (congrArg Prod.fst (h t)) p) k).trans ?_)
    change -(starCurvature he u (y t).1 p k - 2 * (quadratic (direction he u p) ((y t).2 p)
      (Pi.single k 1)).im + (r * v p k - b p k)) = -starCurvature he u (y t).1 p k +
        r * (spinorVector (direction he u p) ((√r)⁻¹ • (y t).2 p) k - v p k) + b p k
    rw [two_mul_quadratic_im, spinorVector_smul, inv_pow, Real.sq_sqrt hr.le]
    field_simp
    ring
  · have hf (i : Fin 3) : frameDeriv e i ((√r)⁻¹ • (y t).2) p = (√r)⁻¹ • frameDeriv e i (y t).2 p :=
      frameDeriv_const_smul i _ ((isSmoothField_slice hy t).2.mdifferentiableAt (by simp))
    refine (deriv_const_smul _ (((hd p).2.differentiable (by simp)) t)).trans ?_
    have h2 : deriv (fun s => (y s).2 p) t = -(diracOperator he u (y t).1 (y t).2 p + 0) :=
      congrFun (congrArg Prod.snd (h t)) p
    rw [h2, add_zero, diracOperator, neg_neg, ← dirac_smul]
    simp only [hf]
    rfl

/-- **Solutions with limits** at both ends are bounded. -/
theorem IsPath.exists_norm_le [CompactSpace Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hz : IsPath he u v b r z)
    {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (h : TendsToField e atBot z x) (h' : TendsToField e atTop z x') : ∃ B, ∀ t p,
      ‖(z t).2 p‖ ≤ B ∧ gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t p ≤ B := by
  have hE (i : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he i
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  obtain ⟨A, hA⟩ := exists_norm_le_of_eventually hz.smooth.1.continuous hx.1.continuous
    hx'.1.continuous (h.1 [] 1 one_pos) (h'.1 [] 1 one_pos)
  obtain ⟨C, hC⟩ := exists_norm_le_of_eventually hz.smooth.2.continuous hx.2.continuous
    hx'.2.continuous (h.2 [] 1 one_pos) (h'.2 [] 1 one_pos)
  have h1 (i : Fin 3) := exists_norm_le_of_eventually (f := fun t => frameDeriv e i (z t).2)
    (hφ.pathDeriv he (some i)).continuous
    (contMDiff_frameDeriv (hE i) hx.2).continuous (contMDiff_frameDeriv (hE i) hx'.2).continuous
    (h.2 [i] 1 one_pos) (h'.2 [i] 1 one_pos)
  choose D hD using h1
  obtain ⟨K, hK, h2⟩ := exists_norm_le_of_continuous fun i : Fin 3 =>
    (contMDiff_leftForm (he := he) (some i)).continuous
  obtain ⟨K', hK', h3⟩ := exists_norm_le_of_continuous fun i : Fin 3 =>
    (contMDiff_baseConnection hdir i).continuous
  obtain ⟨N, hN, h4⟩ := exists_norm_le_of_continuous fun _ : Unit =>
    imQCLM.continuous.comp hdir.continuous
  have h5 (i : Fin 3) (t : ℝ) (p : Y) :
      ‖covariantPath he u (fun t => (z t).1) (some i) (fun t => (z t).2) t p‖ ≤
        |D i| + K * |C| + |C| * (K' + |A| / 2 * N) := by
    have hC' := (hC t p).trans (le_abs_self C)
    have h6 : |(z t).1 p i / 2| ≤ |A| / 2 := by
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (((norm_le_pi_norm ((z t).1 p) i).trans (hA t p)).trans
        (le_abs_self A)) two_pos.le
    refine norm_add₃_le.trans (add_le_add (add_le_add ((hD i t p).trans (le_abs_self _)) ?_) ?_)
    · rw [norm_mul]
      exact mul_le_mul (h2 i p) hC' (norm_nonneg _) hK
    · rw [norm_mul]
      refine mul_le_mul hC' ((norm_sub_le _ _).trans (add_le_add (h3 i p) ?_)) (norm_nonneg _)
        (abs_nonneg C)
      rw [norm_smul]
      exact mul_le_mul h6 (h4 () p) (norm_nonneg _) (by positivity)
  have h6 (t : ℝ) (p : Y) : ‖covariantPath he u (fun t => (z t).1) none (fun t => (z t).2) t p‖ ≤
      ∑ i, (|D i| + K * |C| + |C| * (K' + |A| / 2 * N)) := by
    rw [covariantPath_none, hz.deriv_spinor, dirac_eq_sum_covariantPath]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, norm_imQ (by simp), one_mul]
    exact h5 k t p
  set S := ∑ i, (|D i| + K * |C| + |C| * (K' + |A| / 2 * N))
  have h7 (i : Fin 3) : |D i| + K * |C| + |C| * (K' + |A| / 2 * N) ≤ S :=
    Finset.single_le_sum (f := fun i => |D i| + K * |C| + |C| * (K' + |A| / 2 * N))
      (fun i _ => by positivity) (Finset.mem_univ i)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨max C (2 * S), fun t p => ⟨(hC t p).trans (le_max_left _ _),
    (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩).trans (le_max_right _ _)⟩⟩
  refine (Finset.sum_le_card_nsmul Finset.univ _ (S ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans_eq ?_
  · cases i with
    | none => exact h6 t p
    | some i => exact (h5 i t p).trans (h7 i)
  · simp
    ring

/-- **The energy of a solution** is at most four times the drop of the functional. -/
theorem IsPath.integral_le_functional_sub {D : SliceDatum} {v b : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = perturbation v b r) (hr : 0 ≤ r) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsPath D.isLocalFrameOn D.field v b r z) {s s' : ℝ} (hs : s ≤ s') :
    ∫ t in s..s', ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume D.frame ≤
        4 * (D.functional ((z s).1, √r • (z s).2) - D.functional ((z s').1, √r • (z s').2)) := by
  obtain ⟨hζ, hζ'⟩ := hz.timeDeriv_eq hr
  have h4 := SliceDatum.integral_fieldNorm_sq_le hs (D := D)
    (z := fun t => ((z t).1, √r • (z t).2)) ⟨hζ, fun t _ => by rw [hD, hζ']⟩
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans_le h4
  rw [fieldNorm_zero_sq, timeDeriv_one]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hd := contDiff_of_isSmoothFamily hz.smooth y
  have h10 (k : Fin 3) : deriv (fun s => (z s).1 y) t k = deriv (fun s => (z s).1 y k) t :=
    (hasDerivAt_pi.1 ((hd.1.differentiable (by simp)) t).hasDerivAt k).deriv.symm
  have h11 : deriv (fun s => (√r • (z s).2) y) t = √r • deriv (fun s => (z s).2 y) t :=
    deriv_const_smul _ ((hd.2.differentiable (by simp)) t)
  simp only [h10, h11, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr, norm_sq_imQ]
  ring

/-- **The energy of a solution with limits** at both ends. -/
theorem IsPath.integral_le_of_tendsToField {D : SliceDatum} {v b : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = perturbation v b r) (hr : 0 ≤ r) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsPath D.isLocalFrameOn D.field v b r z) {x x' : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (h : TendsToField D.frame atBot (fun t => ((z t).1, √r • (z t).2)) x)
    (h' : TendsToField D.frame atTop (fun t => ((z t).1, √r • (z t).2)) x') {s s' : ℝ}
    (hs : s ≤ s') : ∫ t in s..s', ∫ y, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume D.frame ≤
        4 * (D.functional x - D.functional x') := by
  obtain ⟨hζ, hζ'⟩ := hz.timeDeriv_eq hr
  have h1 : Antitone fun t => D.functional ((z t).1, √r • (z t).2) := fun s t hst =>
    SliceDatum.functional_le_of_isFlowOn (z := fun t => ((z t).1, √r • (z t).2)) hst
      ⟨hζ, fun t _ => by rw [hD, hζ']⟩
  have h2 {l : Filter ℝ} {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
      (h : TendsToField D.frame l (fun t => ((z t).1, √r • (z t).2)) x) :=
    D.tendsto_functional (isSmoothField_slice hζ) hx
      ((tendsToField_iff D.isLocalFrameOn (isSmoothField_slice hζ) hx).1 h)
  refine (hz.integral_le_functional_sub hD hr hs).trans ?_
  linarith [h1.le_of_tendsto (h2 hx' h') s', h1.ge_of_tendsto (h2 hx h) s]

end SeibergWitten.LargeField
