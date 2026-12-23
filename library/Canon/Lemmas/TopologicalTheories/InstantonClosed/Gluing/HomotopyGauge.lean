/-
Gauge transformations of solutions of interpolating data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyEnds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedOperators
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge

/-!
# Gauge transformations of solutions of interpolating data

A gauge transformation constant in time acts on paths written in the moving frame through the
frame of each time.  It carries solutions of the time dependent equation to solutions, the ends
being transformed in the frames of the two ends: so a broken solution may be written with one
connection at the common end.

## Main results

* `FarTopology.InstantonClosed.baseGradient_gaugeTransform`,
  `FarTopology.InstantonClosed.homotopyGradient_gaugeTransform`: covariance of the gradients.
* `FarTopology.InstantonClosed.homotopy_isFlowLine_gaugeTransform`: covariance of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Fields of matrices commute with conjugation. -/
theorem matForm_conj (T : M → Matrix (Fin 3) (Fin 3) ℝ) (p q : M → ℍ[ℝ]) (B : Form M) :
    matForm T (fun a x => p x * B a x * q x) = fun a x => p x * matForm T B a x * q x := by
  funext a x
  simp only [matForm, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]

/-- The matrices of two frames in one another are inverse. -/
theorem transition_mul_transition_eq_one (e e' : OrientedFrame o) (x : M) :
    e'.transition e x * e.transition e' x = 1 := by
  ext a b
  simp only [Matrix.mul_apply, OrientedFrame.transition, Matrix.of_apply]
  have hv : ∑ c, e'.isFrame.coeff c x (e.toFun a x) • e'.toFun c x = e.toFun a x :=
    (e'.isFrame.coeff_sum_eq (e.toFun a) (mem_univ x)).symm
  have hc := congrArg (fun v => e.isFrame.coeff b x v) hv
  simp only [map_sum, map_smul, smul_eq_mul, e.isFrame.coeff_self (mem_univ x)] at hc
  rw [hc, Matrix.one_apply]

/-- The inverse of the matrix of a frame is the matrix of the other direction. -/
theorem inv_transition (e e' : OrientedFrame o) :
    (fun x => (e.transition e' x)⁻¹) = e'.transition e :=
  funext fun x => Matrix.inv_eq_left_inv (transition_mul_transition_eq_one e e' x)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Two paths of pairs which agree on an open set of times have there the same time
derivatives. -/
theorem iterate_timeDeriv_eqOn {u v : PairPath M} {O : Set ℝ} (hO : IsOpen O) (h : EqOn u v O)
    (j : ℕ) : EqOn (timeDeriv^[j] u) (timeDeriv^[j] v) O := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have he : ∀ᶠ s in 𝓝 t, timeDeriv^[j] u s = timeDeriv^[j] v s :=
      eventually_of_mem (hO.mem_nhds ht) fun s hs => ih hs
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · exact Filter.EventuallyEq.deriv_eq (he.mono fun s hs => by simp only [hs])
    · exact Filter.EventuallyEq.deriv_eq (he.mono fun s hs => by simp only [hs])

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {g : M → ℍ[ℝ]}

/-- **The gradient of interpolating data in the first frame is covariant.** -/
theorem baseGradient_gaugeTransform (hg : g ∈ gaugeGroup M) (t : ℝ) {B : Form M}
    (hB : IsConnection B) :
    H.baseGradient t (gaugeTransform e g B) =
      fun a x => star (g x) * H.baseGradient t B a x * g x := by
  funext a x
  simp only [Homotopy.baseGradient, ← gaugeTransform_matForm,
    P.gradient_gaugeTransform π hg hB,
    P'.gradient_gaugeTransform π' hg (isConnection_matForm e e' hB), matForm_conj,
    P.grad_gaugeTransform hg hB, Pi.add_apply, Pi.smul_apply, ← tsum_mul_left, ← tsum_mul_right,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-- **The gradient of interpolating data in the moving frame is covariant.** -/
theorem homotopyGradient_gaugeTransform (hg : g ∈ gaugeGroup M) (t : ℝ) {A : Form M}
    (hA : IsConnection A) :
    H.gradient t (gaugeTransform (H.frame t) g A) =
      fun a x => star (g x) * H.gradient t A a x * g x := by
  simp only [Homotopy.gradient, Homotopy.matrix, inv_transition, ← gaugeTransform_matForm,
    baseGradient_gaugeTransform H hg t (isConnection_matForm (H.frame t) e hA), matForm_conj]

omit [CompactSpace M] in
/-- The derivative in time of the derivative of a fixed function along the moving frame. -/
theorem hasDerivAt_deriv_frame (f : M → ℍ[ℝ]) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => (H.frame s).deriv a f x)
      (∑ b, H.frameVelocity t x a b • (H.frame t).deriv b f x) t := by
  have hd : ∀ a c, HasDerivAt (fun s => H.matrix s x a c)
      (deriv (fun s => H.matrix s x a c) t) t := fun a c =>
    ((mdifferentiable_iff_differentiable.1 (((H.smooth_frame a c).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt
  have hfun : (fun s => (H.frame s).deriv a f x) =
      fun s => ∑ c, H.matrix s x a c • e.deriv c f x :=
    funext fun s => deriv_eq_sum_transition e (H.frame s) a f x
  rw [hfun]
  refine (HasDerivAt.fun_sum fun c _ => (hd a c).smul_const (e.deriv c f x)).congr_deriv ?_
  have hV : H.frameVelocity t x * H.matrix t x =
      Matrix.of fun a b => deriv (fun s => H.matrix s x a b) t := by
    rw [Homotopy.frameVelocity, Matrix.mul_assoc, Homotopy.matrix, Matrix.nonsing_inv_mul _
      (det_transition_pos e (H.frame t) x).ne'.isUnit, Matrix.mul_one]
  have hc : ∀ c, ∑ b, H.frameVelocity t x a b * H.matrix t x b c =
      deriv (fun s => H.matrix s x a c) t := fun c => congrFun (congrFun hV a) c
  simp only [deriv_eq_sum_transition e (H.frame t), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • e.deriv c f x) (hc c).symm

/-- **A gauge transformation constant in time carries solutions to solutions.** -/
theorem homotopy_isFlowLine_gaugeTransform [T2Space M] (hg : g ∈ gaugeGroup M)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (h : H.IsFlowLine α β A) :
    H.IsFlowLine (gaugeTransform e g α) (gaugeTransform e' g β)
      fun t => gaugeTransform (H.frame t) g (A t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := (star_mem_gaugeGroup hg).1
  have hsmooth : IsSmoothPath fun t => gaugeTransform (H.frame t) g (A t) := fun a => by
    have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        IsSmoothFamily fun (_ : ℝ) (x : M) => f x := fun hf => hf.comp contMDiff_snd
    have hdg : IsSmoothFamily fun t x => ∑ b, H.matrix t x a b • e.deriv b g x :=
      contMDiff_finsetSum fun b _ => (H.smooth_frame a b).smul (hc (e.contMDiff_deriv b hg.1))
    have h' : IsSmoothFamily fun t x =>
        star (g x) * A t a x * g x + star (g x) * ∑ b, H.matrix t x a b • e.deriv b g x :=
      (contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
        ((hc hsg).prodMk_space (h2 a))).prodMk_space (hc hg.1))).add
          (contDiff_mul.comp_contMDiff ((hc hsg).prodMk_space hdg))
    refine Eq.mp (congrArg IsSmoothFamily (funext fun t => funext fun x => ?_)) h'
    simp only [gaugeTransform, hinv, deriv_eq_sum_transition e (H.frame t), Homotopy.matrix]
  have hconj : ∀ (f : OrientedFrame o) (B γ : Form M),
      ((0 : M → ℍ[ℝ]), gaugeTransform f g B - gaugeTransform f g γ) =
        (fun x => star (g x) * (0 : M → ℍ[ℝ]) x * g x,
          fun a x => star (g x) * (B - γ) a x * g x) := fun f B γ => by
    refine Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => ?_)
    simp [gaugeTransform, hinv, mul_sub, sub_mul]
  have hend : ∀ {S : Set ℝ} (f : OrientedFrame o) {γ : Form M}, IsConnection γ →
      IsExpSmall e S (fun t => ((0 : M → ℍ[ℝ]), A t - γ)) →
      IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), gaugeTransform f g (A t) - gaugeTransform f g γ) := by
    intro S f γ hγ hS
    simp only [hconj]
    exact isExpSmall_mul e (isSmoothPairPath_sub h2 hγ) hsg hg.1 hS
  refine ⟨fun t => isConnection_gaugeTransform _ hg (h1 t), hsmooth, fun t a x => ?_, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => gaugeTransform (H.frame s) g (A s) a x)
        ((g x)⁻¹ * deriv (fun s => A s a x) t * g x +
          (g x)⁻¹ * ∑ b, H.frameVelocity t x a b • (H.frame t).deriv b g x) t :=
      (((((mdifferentiable_iff_differentiable.1 (((h2 a).comp
        (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt.const_mul
        (g x)⁻¹).mul_const (g x)).add
          ((hasDerivAt_deriv_frame H g t a x).const_mul (g x)⁻¹))
    rw [hd.deriv, h3]
    simp only [Pi.add_apply, starCurvature_gaugeTransform (H.frame t) hg (h1 t),
      homotopyGradient_gaugeTransform H hg t (h1 t)]
    simp only [matForm, gaugeTransform, hinv, smul_add, Finset.sum_add_distrib, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    abel
  · obtain ⟨δ, hδ, hC⟩ := hend e hα h4
    refine ⟨δ, hδ, fun j w => ?_⟩
    obtain ⟨C, hC⟩ := hC j w
    obtain ⟨D, hD⟩ := exists_bound_timeDeriv e
      (isSmoothPairPath_sub hsmooth (isConnection_gaugeTransform e hg hα)) j w
      (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
    refine ⟨|C| + |D| * Real.exp δ, fun t ht x => ?_⟩
    have heq : t < 0 → timeDeriv^[j] (fun s => ((0 : M → ℍ[ℝ]),
        gaugeTransform (H.frame s) g (A s) - gaugeTransform e g α)) t =
        timeDeriv^[j] (fun s => ((0 : M → ℍ[ℝ]),
          gaugeTransform e g (A s) - gaugeTransform e g α)) t := fun h0 =>
      iterate_timeDeriv_eqOn isOpen_Iio (fun s hs => by simp [H.frame_left s (mem_Iio.1 hs).le]) j
        (mem_Iio.2 h0)
    have hE := (Real.exp_pos (-δ * |t|)).le
    have key : ∀ n : ℝ, (t < 0 → n ≤ C * Real.exp (-δ * |t|)) → (t ∈ Icc (-1 : ℝ) 0 → n ≤ D) →
        n ≤ (|C| + |D| * Real.exp δ) * Real.exp (-δ * |t|) := by
      intro n hn hn'
      rw [add_mul]
      rcases (mem_Iic.1 ht).lt_or_eq with h0 | h0
      · exact (hn h0).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) hE).trans
          (le_add_of_nonneg_right (by positivity)))
      · subst h0
        simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
        exact (hn' ⟨by norm_num, le_rfl⟩).trans ((le_abs_self D).trans
          ((le_mul_of_one_le_right (abs_nonneg D) (Real.one_le_exp hδ.le)).trans
            (le_add_of_nonneg_left (abs_nonneg C))))
    exact ⟨key _ (fun h0 => by rw [heq h0]; exact (hC t ht x).1) (fun h' => (hD t h' x).1),
      fun b => key _ (fun h0 => by rw [heq h0]; exact (hC t ht x).2 b) (fun h' => (hD t h' x).2 b)⟩
  · have hu := isSmoothPairPath_sub hsmooth (isConnection_gaugeTransform e' hg hβ)
    have h2' : IsExpSmall e (Ici 2) fun t =>
        ((0 : M → ℍ[ℝ]), gaugeTransform (H.frame t) g (A t) - gaugeTransform e' g β) := by
      obtain ⟨δ, hδ, hC⟩ := hend e' hβ h5
      refine ⟨δ, hδ, fun j w => (hC j w).imp fun C hC t ht => ?_⟩
      have ht' : (2 : ℝ) ≤ t := ht
      rw [iterate_timeDeriv_eqOn (v := fun s => ((0 : M → ℍ[ℝ]),
          gaugeTransform e' g (A s) - gaugeTransform e' g β)) isOpen_Ioi
        (fun s (hs : (1 : ℝ) < s) => by simp [H.frame_right s hs.le]) j
        (mem_Ioi.2 (by linarith : (1 : ℝ) < t))]
      exact hC t (mem_Ici.2 (by linarith))
    simpa using isExpSmall_translate hu (isCompact_Icc (a := (0 : ℝ)) (b := 2)) (c := 0)
      (S' := Ici 0) (fun t ht => by
        rcases le_or_gt 2 t with h' | h'
        · exact Or.inl (by simpa using h')
        · exact Or.inr ⟨by simpa using ht, by simpa using h'.le⟩) h2'

end FarTopology.InstantonClosed

end
