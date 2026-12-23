/-
Annihilators of the range and of the coefficient directions along time dependent data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.PathGaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.Annihilator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Slice
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Annihilators along time dependent data

Let a decaying section be orthogonal to the range along a solution of a path of frames and
covariant gradients, constant frames at both ends, and to the directions `χ(t) grad_i`, `χ`
supported in an open set of times `U`.  Its function vanishes.  At each time in `U` its form `c`,
moved to the first frame, is orthogonal to all gradients, so tangent to the orbit where the
connection is irreducible: `det T · c = d_A ξ` in the moving frame.  Orthogonality to the range
says that `c` is orthogonal to all `d_A ζ`, so it vanishes there.

* `FarTopology.InstantonClosed.continuous_coefficientPairing`: the pairings are continuous.
* `FarTopology.InstantonClosed.path_form_eq_zero_of_orthogonal_gradients`: the vanishing.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationSpace e} {α β : Form M} {A : ℝ → Form M}
  {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}

omit [T2Space M] [PreconnectedSpace M] in
/-- A continuous function of the time with vanishing integral against all test functions supported
in an open set vanishes on it. -/
theorem eq_zero_of_forall_integral_test {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∫ t, χ t * f t = 0) : ∀ t ∈ U, f t = 0 :=
  (Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hU.measurableSet).2
    (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn U) h))
    hU hf.continuousOn continuousOn_const)

omit [T2Space M] [PreconnectedSpace M] in
/-- The pairings of a smooth path of forms with the moved gradients of the perturbations along a
path of connections are continuous in the time. -/
theorem continuous_coefficientPairing
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) (hs : IsSmoothPath A)
    (hAc : ∀ t, IsConnection (A t)) {v : ℝ → Form M} (hb : IsSmoothPath v) (i : ℕ) :
    Continuous fun t => l2Inner e
      (matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x).transpose⁻¹)
        (P.grad i (matForm (fun x => (e.transition (F t) x)⁻¹) (A t)))) (v t) := by
  have hT : ∀ a b, IsSmoothFamily fun s x => e.transition (F s) x a b := fun a b => hF a b
  have hJ := Cylinder.contMDiff_det_transition hF
  have hJp : ∀ s x, 0 < (e.transition (F s) x).det := fun s x => det_transition_pos e (F s) x
  have hadj : ∀ a b, IsSmoothFamily fun s x => (e.transition (F s) x).adjugate a b := fun a b => by
    simp only [Matrix.adjugate_fin_three]
    have h := hT
    fin_cases a <;> fin_cases b <;> simp <;>
      first
        | exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
        | exact (((h _ _).mul (h _ _)).neg).add ((h _ _).mul (h _ _))
  have hinvT : ∀ a b, IsSmoothFamily fun s x => (e.transition (F s) x)⁻¹ a b := fun a b =>
    ((hJ.inv₀ fun p => (hJp p.1 p.2).ne').mul (hadj a b)).congr fun p => by
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
  set U : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ := fun s x => (e.transition (F s) x)⁻¹
  set A₁ : ℝ → Form M := fun s => matForm (U s) (A s)
  have hA₁ : IsSmoothPath A₁ := fun a =>
    contMDiff_finsetSum fun b _ => (hinvT a b).smul (hs b)
  have hA₁c : ∀ s, IsConnection (A₁ s) := fun s => by
    show IsConnection (matForm (U s) (A s))
    rw [show U s = (F s).transition e from inv_transition e (F s)]
    exact isConnection_matForm _ _ (hAc s)
  set b₁ : ℝ → Form M := fun s => matForm (fun x => (e.transition (F s) x).det • U s x) (v s)
  have hb₁ : IsSmoothPath b₁ := fun a =>
    contMDiff_finsetSum fun b _ => (hJ.mul (hinvT a b)).smul (hb b)
  have hmove : ∀ s g, l2Inner e
      (matForm (fun x => (e.transition (F s) x).det • (e.transition (F s) x).transpose⁻¹) g)
        (v s) =
      l2Inner e g (b₁ s) := fun s g => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [b₁, U, matForm, Fin.sum_univ_three, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, ← Matrix.transpose_nonsing_inv,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  refine continuous_iff_continuousAt.2 fun t => ?_
  let ρ : ContDiffBump (0 : ℝ) := ⟨|t| + 1, |t| + 2, by positivity, by linarith⟩
  set w : ℝ → Form M := fun s => ρ s • b₁ s
  have hw : IsSmoothPath w := fun a => ((ρ.contDiff.contMDiff).comp contMDiff_fst).smul (hb₁ a)
  have hwb : ∀ a, ∃ C, ∀ s x, ‖w s a x‖ ≤ C := fun a => by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -(|t| + 2)) (b := |t| + 2)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn (hw a).continuous.continuousOn
    refine ⟨max C 0, fun s x => ?_⟩
    by_cases hs : s ∈ Icc (-(|t| + 2)) (|t| + 2)
    · exact (hC (s, x) ⟨hs, trivial⟩).trans (le_max_left _ _)
    · have h0 : ρ s = 0 := ρ.zero_of_le_dist (by
        show |t| + 2 ≤ dist s 0
        rw [Real.dist_eq, sub_zero]
        exact (not_le.1 fun h => hs (abs_le.1 h)).le)
      simp [w, h0]
  choose C hC using hwb
  have hcont := continuous_l2Inner_grad_path P.toPerturbationFamily i hA₁ hA₁c hw
    (C := |C 0| + |C 1| + |C 2|) fun s a x => (hC a s x).trans (by
      fin_cases a <;> simp <;>
        linarith [le_abs_self (C 0), le_abs_self (C 1), le_abs_self (C 2), abs_nonneg (C 0),
          abs_nonneg (C 1), abs_nonneg (C 2)])
  refine hcont.continuousAt.congr ?_
  filter_upwards [(continuous_abs.tendsto t).eventually (Iio_mem_nhds (lt_add_one |t|))] with s hs
  rw [hmove]
  simp [w, A₁, U, ρ.one_of_mem_closedBall (show s ∈ Metric.closedBall (0 : ℝ) (|t| + 1) by
    simpa using le_of_lt hs)]

/-- **The form of an annihilator vanishes at irreducible times** of the set of times of the
coefficients. -/
theorem path_form_eq_zero_of_orthogonal_gradients
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    (hGd : Cylinder.HasChainRule e F G)
    (hGc : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hleft : ∀ t ≤ -R₀, F t = F (-R₀)) (hright : ∀ t, R₀ ≤ t → F t = F R₀)
    (hA : IsPathSolution e F G α β A)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (pathLinearization e F G A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0)
    {U : Set ℝ} (hU : IsOpen U)
    (hcoeff : ∀ (i : ℕ) (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∫ t, χ t * l2Inner e
        (matForm (fun x => (e.transition (F t) x).det • (e.transition (F t) x).transpose⁻¹)
          (P.grad i (matForm (fun x => (e.transition (F t) x)⁻¹) (A t)))) (c t).2 = 0)
    {t : ℝ} (ht : t ∈ U) (hirr : IsIrreducible (F t) (A t)) :
    (c t).2 = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hc0 := Cylinder.path_fst_eq_zero_of_orthogonal hF hGd hGc hR₀ hleft hright hA
    hc horth
  obtain ⟨-, hb, hcre, -⟩ := hc
  have hs : IsSmoothPath A := hA.2.1
  -- the matrix of the moving frame and its inverse along the paths
  have hT : ∀ a b, IsSmoothFamily fun s x => e.transition (F s) x a b := fun a b => hF a b
  have hJ := Cylinder.contMDiff_det_transition hF
  have hJp : ∀ s x, 0 < (e.transition (F s) x).det := fun s x => det_transition_pos e (F s) x
  have hadj : ∀ a b, IsSmoothFamily fun s x => (e.transition (F s) x).adjugate a b := fun a b => by
    simp only [Matrix.adjugate_fin_three]
    have h := hT
    fin_cases a <;> fin_cases b <;> simp <;>
      first
        | exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
        | exact (((h _ _).mul (h _ _)).neg).add ((h _ _).mul (h _ _))
  have hinvT : ∀ a b, IsSmoothFamily fun s x => (e.transition (F s) x)⁻¹ a b := fun a b =>
    ((hJ.inv₀ fun p => (hJp p.1 p.2).ne').mul (hadj a b)).congr fun p => by
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
  set U : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ := fun s x => (e.transition (F s) x)⁻¹
  set A₁ : ℝ → Form M := fun s => matForm (U s) (A s)
  have hA₁ : IsSmoothPath A₁ := fun a =>
    contMDiff_finsetSum fun b _ => (hinvT a b).smul (hs b)
  have hA₁c : ∀ s, IsConnection (A₁ s) := fun s => by
    show IsConnection (matForm (U s) (A s))
    rw [show U s = (F s).transition e from inv_transition e (F s)]
    exact isConnection_matForm _ _ (hA.1 s)
  set b₁ : ℝ → Form M := fun s => matForm (fun x => (e.transition (F s) x).det • U s x) (c s).2
  have hb₁ : IsSmoothPath b₁ := fun a =>
    contMDiff_finsetSum fun b _ => (hJ.mul (hinvT a b)).smul (hb b)
  have hb₁c : ∀ s, IsConnection (b₁ s) := fun s a => ⟨contMDiff_slice (hb₁ a) s, fun x => by
    simp [b₁, matForm, Fin.sum_univ_three, (hcre s x).2]⟩
  have hmove : ∀ s g, l2Inner e
      (matForm (fun x => (e.transition (F s) x).det • (e.transition (F s) x).transpose⁻¹) g)
        (c s).2 =
      l2Inner e g (b₁ s) := fun s g => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [b₁, U, matForm, Fin.sum_univ_three, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, ← Matrix.transpose_nonsing_inv,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  -- orthogonality to the gradients at each time of the set
  have hgrad : ∀ i, l2Inner e (P.grad i (A₁ t)) (b₁ t) = 0 := fun i => by
    rw [← hmove]
    exact eq_zero_of_forall_integral_test hU (continuous_coefficientPairing hF hs hA.1 hb i)
      (hcoeff i) t ht
  have hirr₁ : IsIrreducible e (A₁ t) := fun g hg hfix => hirr g hg (by
    have h := congrArg (matForm (e.transition (F t))) hfix
    simp only [A₁, matForm_matForm, ← gaugeTransform_matForm, U,
      Matrix.mul_nonsing_inv _ (det_transition_pos e (F t) _).ne'.isUnit, matForm_one] at h
    exact h)
  obtain ⟨ξ, hξ, hξre, hξb⟩ :=
    exists_covDeriv_eq_of_orthogonal_gradients e P (hA₁c t) hirr₁ (hb₁c t) hgrad
  have hd : covDeriv (F t) (A t) ξ = fun a x => (e.transition (F t) x).det • (c t).2 a x := by
    have h := covDeriv_matForm e (F t) (A₁ t) ξ
    rw [hξb] at h
    simp only [A₁, b₁, matForm_matForm, U, Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ (det_transition_pos e (F t) _).ne'.isUnit, matForm_one] at h
    rw [h]
    funext a x
    simp [matForm, Matrix.one_apply]
  -- orthogonality to the orbit at each time
  set J : ℝ → ℝ := fun s => l2Inner e (covDeriv (F s) (A s) ξ) (c s).2
  have hξs : IsSmoothFamily fun (_ : ℝ) x => ξ x := hξ.comp contMDiff_snd
  have hdξ : IsSmoothPath fun s => covDeriv (F s) (A s) ξ :=
    (Cylinder.pathPureGauge_mem_smoothPaths hF hs hA.1 hξs fun _ x => hξre x).1.2
  have hJc : Continuous J := by
    simpa [J, l2Inner] using continuous_parametric_integral_of_continuous
      (μ := Manifold.frameVolume e.toFun)
      (f := fun (s : ℝ) x => ∑ a, ⟪covDeriv (F s) (A s) ξ a x, (c s).2 a x⟫)
      (continuous_finsetSum _ fun a _ => (hdξ a).continuous.inner (hb a).continuous)
      (isCompact_univ (X := M))
  have hJ0 := eq_zero_of_forall_integral_test isOpen_univ hJc (fun χ hχ hχc _ => by
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
    set u : PairPath M := fun s => (fun x => χ s • ξ x, 0)
    have hu : u ∈ sections e := Cylinder.mem_sections_of_eq_zero (R := R)
      ⟨⟨((hχ.contMDiff).comp contMDiff_fst).smul hξs, fun _ => contMDiff_const⟩,
        fun s x => ⟨by simp [u, hξre x], fun _ => by simp [u]⟩⟩ fun s hs => by
        have h0 : χ s = 0 := image_eq_zero_of_notMem_tsupport fun h => (hR s h).not_gt hs
        exact Prod.ext (funext fun x => by simp [u, h0]) rfl
    rw [← neg_eq_zero, ← horth u hu, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [J, l2Inner, pairInner, hc0 s, inner_zero_right, zero_add]
    rw [← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hL : (pathLinearization e F G A u s).2 a x = -χ s • covDeriv (F s) (A s) ξ a x := by
      have hsm : (F s).deriv a (fun y => χ s • ξ y) x = χ s • (F s).deriv a ξ x :=
        (F s).deriv_const_smul a (χ s) ((hξ x).mdifferentiableAt (by simp))
      have hcc : starCovCurl (F s) (A s) 0 a x = 0 := by
        simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
          Ring.lie_def]
        exact sub_self _
      show deriv (fun _ => (0 : ℍ[ℝ])) s - (covDeriv (F s) (A s) (fun y => χ s • ξ y) a x +
        starCovCurl (F s) (A s) 0 a x +
        (deriv (fun r : ℝ => pathGradient e F G s (A s + r • (0 : Form M)) a x) 0 +
          matForm (pathVelocity e F s) 0 a x)) = _
      simp [hcc, matForm, covDeriv, hsm, Ring.lie_def, smul_sub]
      abel
    rw [hL, real_inner_smul_left]) t trivial
  have hpos : ∀ x, 0 ≤ (e.transition (F t) x).det * ∑ a, ⟪(c t).2 a x, (c t).2 a x⟫ := fun x =>
    mul_nonneg (hJp t x).le (Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
  have hcont : Continuous fun x => (e.transition (F t) x).det * ∑ a, ⟪(c t).2 a x, (c t).2 a x⟫ :=
    (contMDiff_slice hJ t).continuous.mul (continuous_finsetSum _ fun a _ =>
      (contMDiff_slice (F := fun s => (c s).2 a) (hb a) t).continuous.inner
        (contMDiff_slice (F := fun s => (c s).2 a) (hb a) t).continuous)
  have h0 : ∫ x, (e.transition (F t) x).det * ∑ a, ⟪(c t).2 a x, (c t).2 a x⟫
      ∂Manifold.frameVolume e.toFun = 0 := by
    rw [← hJ0]
    simp [J, l2Inner, hd, Finset.mul_sum, real_inner_smul_left]
  funext a x
  have hz := congrFun ((hcont.ae_eq_iff_eq _ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hpos
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h0)) x
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => real_inner_self_nonneg).1 ((mul_eq_zero.1 hz).resolve_left (hJp t x).ne') a
      (Finset.mem_univ a))

end FarTopology.InstantonClosed

end
