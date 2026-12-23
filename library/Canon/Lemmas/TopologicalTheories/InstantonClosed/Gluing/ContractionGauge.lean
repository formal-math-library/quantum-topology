/-
Gauge transformations of solutions along the contraction.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ContractionData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyGauge

/-!
# Gauge transformations of solutions along the contraction

For a smooth path of frames and covariant gradients the time dependent equation is covariant
under gauge transformations constant in time, acting through the frame of each time.  Where the
frame is that of the first choice outside a compact interval, as along the contraction, solutions
go to solutions with both ends transformed in that frame.  So an exceptional solution broken
against a trajectory may be written with one connection at the common end.

## Main results

* `FarTopology.InstantonClosed.contractionGradient_gaugeTransform`: the gradients of the
  contraction are covariant.
* `FarTopology.InstantonClosed.isPathSolution_gaugeTransform`: covariance of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {g : M → ℍ[ℝ]} {F : ℝ → OrientedFrame o}

/-- The derivative in time of the derivative of a fixed function along a path of frames. -/
theorem hasDerivAt_deriv_pathFrame
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (f : M → ℍ[ℝ]) (t : ℝ) (a : Fin 3) (x : M) :
    HasDerivAt (fun s => (F s).deriv a f x)
      (∑ b, pathVelocity e F t x a b • (F t).deriv b f x) t := by
  have hd : ∀ a c, HasDerivAt (fun s => e.transition (F s) x a c)
      (deriv (fun s => e.transition (F s) x a c) t) t := fun a c =>
    ((mdifferentiable_iff_differentiable.1 (((hF a c).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt
  rw [funext fun s => deriv_eq_sum_transition e (F s) a f x]
  refine (HasDerivAt.fun_sum fun c _ => (hd a c).smul_const (e.deriv c f x)).congr_deriv ?_
  have hV : pathVelocity e F t x * e.transition (F t) x =
      Matrix.of fun a b => deriv (fun s => e.transition (F s) x a b) t := by
    rw [pathVelocity, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (det_transition_pos e (F t) x).ne'.isUnit, Matrix.mul_one]
  simp only [deriv_eq_sum_transition e (F t), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • e.deriv c f x) (congrFun (congrFun hV a) c).symm

/-- The gradient of a path, moved to the moving frame, is covariant where it is in the first. -/
theorem pathGradient_gaugeTransform {G : ℝ → Form M → Form M}
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    (t : ℝ) {A : Form M} (hA : IsConnection A) :
    pathGradient e F G t (gaugeTransform (F t) g A) =
      fun a x => star (g x) * pathGradient e F G t A a x * g x := by
  simp only [pathGradient, inv_transition, ← gaugeTransform_matForm,
    hG t _ (isConnection_matForm (F t) e hA), matForm_conj]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The gradients of the contraction are covariant.** -/
theorem contractionGradient_gaugeTransform (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (T : ℝ) (c : ℝ → ℝ → ℕ → ℝ) (hg : g ∈ gaugeGroup M) (r t : ℝ) {B : Form M}
    (hB : IsConnection B) :
    contractionGradient H K T c r t (gaugeTransform e g B) =
      fun a x => star (g x) * contractionGradient H K T c r t B a x * g x := by
  have hc : concatGradient H K T t (gaugeTransform e g B) =
      fun a x => star (g x) * concatGradient H K T t B a x * g x := by
    by_cases ht : t ≤ 0
    · simp only [concatGradient, ht, if_true, baseGradient_gaugeTransform H hg (t + T) hB]
    · simp only [concatGradient, ht, if_false, ← gaugeTransform_matForm,
        baseGradient_gaugeTransform K hg (t - T) (isConnection_matForm e e' hB), matForm_conj]
  funext a x
  simp only [contractionGradient, hc, P.gradient_gaugeTransform π hg hB,
    P.grad_gaugeTransform hg hB, Pi.add_apply, Pi.smul_apply, ← tsum_mul_left, ← tsum_mul_right,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **A gauge transformation constant in time carries solutions to solutions**, where the frame is
`e` outside a compact interval of times. -/
theorem isPathSolution_gaugeTransform [T2Space M] {G : ℝ → Form M → Form M} {R : ℝ}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hR : ∀ t, R ≤ |t| → F t = e) (hg : g ∈ gaugeGroup M)
    (hG : ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    {α β : Form M} (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (h : IsPathSolution e F G α β A) :
    IsPathSolution e F G (gaugeTransform e g α) (gaugeTransform e g β)
      fun t => gaugeTransform (F t) g (A t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hinv := inv_eq_star_of_mem_gaugeGroup hg
  have hsg := (star_mem_gaugeGroup hg).1
  have hsmooth : IsSmoothPath fun t => gaugeTransform (F t) g (A t) := fun a => by
    have hc : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        IsSmoothFamily fun (_ : ℝ) (x : M) => f x := fun hf => hf.comp contMDiff_snd
    have hdg : IsSmoothFamily fun t x => ∑ b, e.transition (F t) x a b • e.deriv b g x :=
      contMDiff_finsetSum fun b _ => (hF a b).smul (hc (e.contMDiff_deriv b hg.1))
    have h' : IsSmoothFamily fun t x => star (g x) * A t a x * g x +
        star (g x) * ∑ b, e.transition (F t) x a b • e.deriv b g x :=
      (contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
        ((hc hsg).prodMk_space (h2 a))).prodMk_space (hc hg.1))).add
          (contDiff_mul.comp_contMDiff ((hc hsg).prodMk_space hdg))
    refine Eq.mp (congrArg IsSmoothFamily (funext fun t => funext fun x => ?_)) h'
    simp only [gaugeTransform, hinv, deriv_eq_sum_transition e (F t)]
  have hend : ∀ {γ : Form M} {S S' : Set ℝ} (_ : IsConnection γ)
      (_ : ∀ t ∈ S', t ∈ {t | t ∈ S ∧ R + 1 ≤ |t|} ∪ Icc (-(|R| + 1)) (|R| + 1)),
      IsExpSmall e S (fun t => ((0 : M → ℍ[ℝ]), A t - γ)) →
      IsExpSmall e S' fun t =>
        ((0 : M → ℍ[ℝ]), gaugeTransform (F t) g (A t) - gaugeTransform e g γ) := by
    intro γ S S' hγ hS' hS
    obtain ⟨δ, hδ, hC⟩ := isExpSmall_mul e (isSmoothPairPath_sub h2 hγ) hsg hg.1 hS
    have hfar : IsExpSmall e {t | t ∈ S ∧ R + 1 ≤ |t|} fun t =>
        ((0 : M → ℍ[ℝ]), gaugeTransform (F t) g (A t) - gaugeTransform e g γ) := by
      refine ⟨δ, hδ, fun j w => (hC j w).imp fun C hC t ht => ?_⟩
      rw [iterate_timeDeriv_eqOn (O := {s | R < |s|})
        (v := fun s => ((fun x => star (g x) * (0 : M → ℍ[ℝ]) x * g x,
          fun a x => star (g x) * (A s - γ) a x * g x) : Pair M))
        (isOpen_lt continuous_const continuous_abs) (fun s (hs : R < |s|) => by
          refine Prod.ext (funext fun x => by simp) (funext fun a => funext fun x => ?_)
          simp [hR s hs.le, gaugeTransform, hinv, mul_sub, sub_mul]) j
        (show R < |t| by linarith [ht.2])]
      exact hC t ht.1
    simpa using isExpSmall_translate
      (isSmoothPairPath_sub hsmooth (isConnection_gaugeTransform e hg hγ))
      (isCompact_Icc (a := -(|R| + 1)) (b := |R| + 1)) (c := 0) (S' := S')
      (fun t ht => by simpa using hS' t ht) hfar
  have hsplit : ∀ {S : Set ℝ} t, t ∈ S →
      t ∈ {t | t ∈ S ∧ R + 1 ≤ |t|} ∪ Icc (-(|R| + 1)) (|R| + 1) := fun {S} t ht => by
    rcases le_or_gt (R + 1) |t| with h' | h'
    · exact Or.inl ⟨ht, h'⟩
    · exact Or.inr (abs_le.1 (by linarith [le_abs_self R]))
  refine ⟨fun t => isConnection_gaugeTransform _ hg (h1 t), hsmooth, fun t a x => ?_,
    hend hα (fun t => hsplit t) h4, hend hβ (fun t => hsplit t) h5⟩
  have hd : HasDerivAt (fun s => gaugeTransform (F s) g (A s) a x)
      ((g x)⁻¹ * deriv (fun s => A s a x) t * g x +
        (g x)⁻¹ * ∑ b, pathVelocity e F t x a b • (F t).deriv b g x) t :=
    (((((mdifferentiable_iff_differentiable.1 (((h2 a).comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp))) t).hasDerivAt.const_mul
      (g x)⁻¹).mul_const (g x)).add
        ((hasDerivAt_deriv_pathFrame hF g t a x).const_mul (g x)⁻¹))
  rw [hd.deriv, h3]
  simp only [pathField, Pi.add_apply, starCurvature_gaugeTransform (F t) hg (h1 t),
    pathGradient_gaugeTransform hG t (h1 t)]
  simp only [matForm, gaugeTransform, hinv, smul_add, Finset.sum_add_distrib, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  abel

end FarTopology.InstantonClosed
