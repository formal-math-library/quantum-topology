/-
The vector field of the perturbed functional is orthogonal to the gauge orbits.
-/
import Canon.Lemmas.InstantonFloer.Closed.DegreeInteger
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# Orthogonality to the gauge orbits

For an imaginary `ξ` the gauge transformations `(1 + s ξ) / |1 + s ξ|` change the perturbed
functional by integers only, so by nothing near `s = 0`.  The derivative there is the inner
product of the vector field with `d_A ξ`, hence the vector field lies in the kernel of `d_A^*`.

## Main results

* `FarTopology.InstantonClosed.exists_gauge_path`: a path in the orbit with given velocity.
* `FarTopology.InstantonClosed.perturbedChernSimons_gaugeTransform`: the shift by the degree.
* `FarTopology.InstantonClosed.isConnection_vectorField`: the vector field is a smooth imaginary
  form.
* `FarTopology.InstantonClosed.l2Inner_vectorField_covDeriv`: orthogonality to the orbits.
* `FarTopology.InstantonClosed.covAdjoint_eq_zero_of_forall_l2Inner`: orthogonality to the orbit
  gives coclosedness.
* `FarTopology.InstantonClosed.covAdjoint_vectorField`: `d_A^* (*F_A + grad π A) = 0`.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- One plus a multiple of an imaginary quaternion is not zero. -/
theorem one_add_smul_ne_zero {v : ℍ[ℝ]} (hv : v.re = 0) (s : ℝ) : (1 : ℍ[ℝ]) + s • v ≠ 0 :=
  fun h => by simpa [hv] using congrArg QuaternionAlgebra.re h

omit [IsManifold (𝓡 3) ∞ M] in
/-- An infinitesimal gauge transformation integrates to a family of gauge transformations with
that derivative. -/
theorem exists_gauge_family {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) :
    ∃ g : ℝ → M → ℍ[ℝ], IsSmoothFamily g ∧ (∀ s, g s ∈ gaugeGroup M) ∧ (g 0 = fun _ => 1) ∧
      ∀ x, HasDerivAt (fun s => g s x) (ξ x) 0 := by
  set q : ℝ → M → ℍ[ℝ] := fun s x => 1 + s • ξ x
  have hq : IsSmoothFamily q :=
    contMDiff_const.add (contMDiff_fst.smul (hξ.comp contMDiff_snd))
  set N : ℍ[ℝ] → ℍ[ℝ] := fun p => ‖p‖⁻¹ • p
  have hN : ∀ p : ℍ[ℝ], p ≠ 0 → ContDiffAt ℝ ∞ N p := fun p hp =>
    ((contDiffAt_norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_id
  have hg : IsSmoothFamily fun s x => N (q s x) := fun p =>
    ContDiffAt.comp_contMDiffAt (g := N) (f := fun p : ℝ × M => q p.1 p.2)
      (hN _ (one_add_smul_ne_zero (hre p.2) p.1)) (hq p)
  refine ⟨fun s x => N (q s x), hg, fun s => ⟨contMDiff_slice hg s, fun x => ?_⟩, ?_, fun x => ?_⟩
  · simp only [N, q, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (one_add_smul_ne_zero (hre x) s))]
  · funext x; simp [N, q]
  · have hd : HasDerivAt (fun s : ℝ => (1 : ℍ[ℝ]) + s • ξ x) (ξ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ξ x)).const_add (1 : ℍ[ℝ])
    have hn : HasDerivAt (fun s : ℝ => ‖(1 : ℍ[ℝ]) + s • ξ x‖⁻¹) 0 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ‖(1 : ℍ[ℝ]) + s • ξ x‖ ^ 2) 0 0 := by
        simpa [Quaternion.inner_def, hre x] using hd.norm_sq
      have h2 := (h1.sqrt (by simp)).fun_inv (by simp)
      simpa [Real.sqrt_sq (norm_nonneg _)] using h2
    simpa [N, q] using hn.fun_smul hd

/-- The curvature of a connection is a smooth imaginary form. -/
theorem isConnection_starCurvature {A : Form M} (hA : IsConnection A) :
    IsConnection (starCurvature e A) := fun a =>
  ⟨contMDiff_slice (isSmoothPath_starCurvature e (A := fun _ => A)
      (fun b => (hA b).1.comp contMDiff_snd) a) 0,
    fun x => by
      have hd : ∀ i b, (e.deriv i (A b) x).re = 0 := fun i b =>
        re_deriv_eq_zero e (hA b).1 (hA b).2 i x
      simp [starCurvature, Ring.lie_def, Fin.sum_univ_three, hd, (hA _).2 x]
      ring⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] [CompactSpace M] in
/-- The vector field at a connection is a smooth imaginary form. -/
theorem isConnection_vectorField {A : Form M} (hA : IsConnection A) :
    IsConnection (vectorField P π A) :=
  (isConnection_starCurvature hA).add (P.isConnection_gradient π hA)

/-- **A gauge transformation shifts the perturbed functional by its degree.** -/
theorem perturbedChernSimons_gaugeTransform {A : Form M} (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    perturbedChernSimons P π (gaugeTransform e g A) =
      perturbedChernSimons P π A + gaugeDegree e g := by
  have he : P.eval π (gaugeTransform e g A) = P.eval π A :=
    tsum_congr fun i => by rw [(P.data i).eval_gaugeTransform e hg hA]
  rw [perturbedChernSimons, perturbedChernSimons, chernSimons_gaugeTransform e hA hg, he]
  ring

/-- A gauge transformation changes the perturbed functional by an integer. -/
theorem exists_int_perturbedChernSimons_gaugeTransform {A : Form M} (hA : IsConnection A)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    ∃ k : ℤ, perturbedChernSimons P π (gaugeTransform e g A) = perturbedChernSimons P π A + k :=
  let ⟨k, hk⟩ := exists_int_gaugeDegree_eq (e := e) hg
  ⟨k, by rw [perturbedChernSimons_gaugeTransform P π hA hg, hk]⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- An infinitesimal gauge transformation moves a connection along its covariant derivative. -/
theorem exists_gauge_path {A : Form M} (hA : IsConnection A) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) :
    ∃ g : ℝ → M → ℍ[ℝ], (∀ s, g s ∈ gaugeGroup M) ∧
      IsSmoothPath (fun s => gaugeTransform e (g s) A) ∧ gaugeTransform e (g 0) A = A ∧
      formVelocity (fun s => gaugeTransform e (g s) A) 0 = covDeriv e A ξ ∧
      g 0 = (fun _ => 1) ∧ ∀ x, HasDerivAt (fun s => g s x) (ξ x) 0 := by
  obtain ⟨g, hg, hgG, hg0, hgd⟩ := exists_gauge_family hξ hre
  set B : ℝ → Form M := fun s => gaugeTransform e (g s) A with hB
  have hBeq : ∀ s a x, B s a x =
      star (g s x) * A a x * g s x + star (g s x) * e.deriv a (g s) x := fun s a x => by
    simp [hB, gaugeTransform, inv_eq_star_of_mem_gaugeGroup (hgG s)]
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hsg : IsSmoothFamily fun s x => star (g s x) := by
    simp only [← hL]
    exact L.contDiff.comp_contMDiff hg
  have hm : ∀ {f f' : ℝ → M → ℍ[ℝ]}, IsSmoothFamily f → IsSmoothFamily f' →
      IsSmoothFamily fun t x => f t x * f' t x := fun hf hf' =>
    contDiff_mul.comp_contMDiff (hf.prodMk_space hf')
  have hBs : IsSmoothPath B := fun a => by
    have hAs : IsSmoothFamily fun (_ : ℝ) x => A a x := (hA a).1.comp contMDiff_snd
    have hdg : IsSmoothFamily fun s x => e.deriv a (g s) x := contMDiff_deriv_family e hg a
    have h1 := hm (hm hsg hAs) hg
    have h2 := hm hsg hdg
    exact (h1.add h2).congr fun p => hBeq p.1 a p.2
  have hB0 : B 0 = A := by
    funext a x
    rw [hBeq, hg0, show e.deriv a (fun _ => (1 : ℍ[ℝ])) x = 0 by
      simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]; rfl]
    simp
  have hv : formVelocity B 0 = covDeriv e A ξ := by
    funext a x
    have hs : HasDerivAt (fun s => star (g s x)) (star (ξ x)) 0 := by
      simp only [← hL]
      exact L.hasFDerivAt.comp_hasDerivAt 0 (hgd x)
    have hd : HasDerivAt (fun s => e.deriv a (g s) x) (e.deriv a ξ x) 0 := by
      have h := hasDerivAt_deriv_family e hg a 0 x
      rwa [show (fun y => deriv (fun s => g s y) 0) = ξ from funext fun y => (hgd y).deriv] at h
    have h := ((hs.mul_const (A a x)).fun_mul (hgd x)).fun_add (hs.fun_mul hd)
    refine (h.congr_of_eventuallyEq (.of_forall fun s => hBeq s a x)).deriv.trans ?_
    have hst : star (ξ x) = -ξ x := by ext <;> simp [hre x]
    have hd0 : e.deriv a (g 0) x = 0 := by
      rw [hg0]
      simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
      rfl
    simp [covDeriv, congrFun hg0 x, hd0, hst, Ring.lie_def]
    abel
  exact ⟨g, hgG, hBs, hB0, hv, hg0, hgd⟩

/-- **The vector field is orthogonal to the gauge orbit.** -/
theorem l2Inner_vectorField_covDeriv {A : Form M} (hA : IsConnection A) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) :
    l2Inner e (vectorField P π A) (covDeriv e A ξ) = 0 := by
  obtain ⟨g, hgG, hBs, hB0, hv, -⟩ := exists_gauge_path (e := e) hA hξ hre
  set B : ℝ → Form M := fun s => gaugeTransform e (g s) A with hB
  have hder := hasDerivAt_perturbedChernSimons P π hBs
    (fun s => isConnection_gaugeTransform e (hgG s) hA) 0
  rw [show B 0 = A from hB0, hv] at hder
  have hconst : (fun s => perturbedChernSimons P π (B s)) =ᶠ[𝓝 0]
      fun _ => perturbedChernSimons P π A := by
    have hev := hder.continuousAt.eventually_mem
      (Metric.ball_mem_nhds (perturbedChernSimons P π (B 0)) one_pos)
    filter_upwards [hev] with s hs
    obtain ⟨k, hk⟩ := exists_int_perturbedChernSimons_gaugeTransform P π hA (hgG s)
    rw [show B 0 = A from hB0, Metric.mem_ball, Real.dist_eq, hB, hk, add_sub_cancel_left] at hs
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hs)
    simp [hB, hk, hk0]
  have h0 := hder.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst)
  simpa [Real.pi_ne_zero] using h0

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The adjoint applied to a connection is smooth and imaginary. -/
theorem contMDiff_covAdjoint_and_re {A V : Form M} (hA : IsConnection A) (hV : IsConnection V) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (covAdjoint e A V) ∧ ∀ x, (covAdjoint e A V x).re = 0 :=
  let ⟨hs, hr, _⟩ := isSmoothPair_extendedHessian (e := e) hA
    (u := ((0 : M → ℍ[ℝ]), V)) ⟨contMDiff_const, fun _ => by simp, hV⟩
  ⟨hs, hr⟩

/-- **A form orthogonal to the infinitesimal gauge orbit lies in the kernel of `d_A^*`.** -/
theorem covAdjoint_eq_zero_of_forall_l2Inner {A V : Form M} (hA : IsConnection A)
    (hV : IsConnection V)
    (hort : ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
      l2Inner e V (covDeriv e A ξ) = 0) :
    covAdjoint e A V = 0 := by
  obtain ⟨hs, hr⟩ := contMDiff_covAdjoint_and_re (e := e) hA hV
  set ξ := covAdjoint e A V
  replace hort := hort ξ hs hr
  have h := integral_inner_extendedHessian e A hA (ξ, 0) (0, V) hs
    (fun _ => contMDiff_const) contMDiff_const fun a => (hV a).1
  have hc : ∀ a x, starCovCurl e A 0 a x = 0 := fun a x => by
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_self _
  have h' : ∫ x, ⟪ξ x, ξ x⟫ ∂Manifold.frameVolume e.toFun = 0 := by
    rw [l2Inner] at hort
    simp only [pairInner, extendedHessian, hc, add_zero, Pi.zero_apply, inner_zero_left,
      inner_zero_right, zero_add, Finset.sum_const_zero] at h
    rw [← hort]
    refine h.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact Finset.sum_congr rfl fun a _ => real_inner_comm _ _
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
    ((hs.continuous.inner hs.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).1 h'
  exact funext fun x => inner_self_eq_zero.1 (congrFun
    (((hs.continuous.inner hs.continuous).ae_eq_iff_eq (Manifold.frameVolume e.toFun)
      continuous_const).1 hz) x)

/-- **The vector field lies in the kernel of `d_A^*`.** -/
theorem covAdjoint_vectorField {A : Form M} (hA : IsConnection A) :
    covAdjoint e A (vectorField P π A) = 0 :=
  covAdjoint_eq_zero_of_forall_l2Inner hA (isConnection_vectorField P π hA)
    fun _ hs hr => l2Inner_vectorField_covDeriv P π hA hs hr

end FarTopology.InstantonClosed
