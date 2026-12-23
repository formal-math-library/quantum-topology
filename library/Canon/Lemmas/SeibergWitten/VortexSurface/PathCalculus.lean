/-
Rules of calculus on the product of the line with a three-manifold.
-/
import Canon.Lemmas.Manifold.FrameHodge.SmallDivergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.LargeField.CovariantPath
import Canon.Lemmas.SeibergWitten.VortexSurface.Field

/-!
# Calculus on the product of the line with a three-manifold

The derivative, the Dirac operator and the self-dual curvature on the product `ℝ × Y` obey the rules
of Leibniz. The curvature does not see gradients.

## Main results

* `SeibergWitten.VortexSurface.pathDeriv_bilin`, `SeibergWitten.VortexSurface.pathDirac_smul`,
  `SeibergWitten.VortexSurface.pathCurvature_add_smul`: the rules of Leibniz.
* `SeibergWitten.VortexSurface.pathDirac_mul_direction`: the Dirac operator is complex linear.
* `SeibergWitten.VortexSurface.pathCurvature_add_pathGradient`: gradients have no curvature.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {t : ℝ} {y : Y}

/-- Functions on the product that are differentiable are so in both variables. -/
theorem differentiableAt_and_mdifferentiableAt {f : ℝ → Y → V}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => f p.1 p.2) (t, y)) :
    DifferentiableAt ℝ (fun s => f s y) t ∧ MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) (f t) y :=
  ⟨(hf.comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt,
    hf.comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)⟩

/-- **The rule of Leibniz** for a bilinear map. -/
theorem pathDeriv_bilin (B : V →L[ℝ] W →L[ℝ] Z) {f : ℝ → Y → V} {g : ℝ → Y → W}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => B (f s z) (g s z)) t y h =
      B (pathDeriv e f t y h) (g t y) + B (f t y) (pathDeriv e g t y h) := by
  obtain ⟨hf1, hf2⟩ := differentiableAt_and_mdifferentiableAt hf
  obtain ⟨hg1, hg2⟩ := differentiableAt_and_mdifferentiableAt hg
  have h1 := ((B.hasFDerivAt.comp_hasDerivAt t hf1.hasDerivAt).clm_apply hg1.hasDerivAt).deriv
  have h1' : deriv (fun s => B (f s y) (g s y)) t = _ := h1
  have h2 (k : Fin 3) := frameDeriv_fun_bilin e k B hf2 hg2
  simp only [pathDeriv, h1', h2, Function.comp_apply, map_add, map_smul, smul_add, add_apply,
    smul_apply]
  abel

/-- **The chain rule.** -/
theorem pathDeriv_comp {f : ℝ → Y → V} {g : V → W}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : DifferentiableAt ℝ g (f t y)) (h : ℍ[ℝ]) :
    pathDeriv e (fun s z => g (f s z)) t y h = fderiv ℝ g (f t y) (pathDeriv e f t y h) := by
  obtain ⟨hf1, hf2⟩ := differentiableAt_and_mdifferentiableAt hf
  have h1 : deriv (fun s => g (f s y)) t = _ :=
    (hg.hasFDerivAt.comp_hasDerivAt t hf1.hasDerivAt).deriv
  have h2 (k : Fin 3) := FrameHodge.frameDeriv_comp_fderiv (e := e) hf2 hg k
  simp only [pathDeriv, h1, h2, map_add, map_smul]

/-- The derivative is additive. -/
theorem pathDeriv_add {f g : ℝ → Y → V}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun s z => f s z + g s z) t y h =
      pathDeriv e f t y h + pathDeriv e g t y h := by
  obtain ⟨hf1, hf2⟩ := differentiableAt_and_mdifferentiableAt hf
  obtain ⟨hg1, hg2⟩ := differentiableAt_and_mdifferentiableAt hg
  have h1 : deriv (fun s => f s y + g s y) t = _ := (hf1.hasDerivAt.add hg1.hasDerivAt).deriv
  have h2 (k : Fin 3) := frameDeriv_fun_add e k hf2 hg2
  simp only [pathDeriv, h1, h2, smul_add]
  abel

/-- The derivative depends on the function near the point. -/
theorem pathDeriv_congr {f g : ℝ → Y → V}
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), f p.1 p.2 = g p.1 p.2) :
    pathDeriv e f t y = pathDeriv e g t y := by
  have h1 : deriv (fun s => f s y) t = deriv (fun s => g s y) t :=
    Filter.EventuallyEq.deriv_eq
      ((continuous_id.prodMk continuous_const).continuousAt.eventually h)
  have h2 (k : Fin 3) : frameDeriv e k (f t) y = frameDeriv e k (g t) y :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] V => L (e k y))
      (Filter.EventuallyEq.mfderiv_eq
        ((continuous_const.prodMk continuous_id).continuousAt.eventually h))
  funext w
  simp only [pathDeriv, h1, h2]

/-- The components of the gradient. -/
theorem pathGradient_eq (f : ℝ → Y → ℝ) (t : ℝ) (y : Y) : pathGradient e f t y =
    ((deriv (fun s => f s y) t : ℝ) : ℍ[ℝ]) + imQ fun i => frameDeriv e i (f t) y := by
  have h : unit = ![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] := rfl
  simp only [pathGradient, Fin.sum_univ_four, pathDeriv, h]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The gradient is determined by the derivatives. -/
theorem pathGradient_eq_smul {f g : ℝ → Y → ℝ} {c : ℝ}
    (h : ∀ w, pathDeriv e f t y w = c * pathDeriv e g t y w) :
    pathGradient e f t y = c • pathGradient e g t y := by
  simp only [pathGradient, h, Finset.smul_sum, smul_smul]

/-- The gradient is additive. -/
theorem pathGradient_add {f g : ℝ → Y → ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => g p.1 p.2) (t, y)) :
    pathGradient e (fun s z => f s z + g s z) t y =
      pathGradient e f t y + pathGradient e g t y := by
  simp only [pathGradient, pathDeriv_add hf hg, add_smul, Finset.sum_add_distrib]

/-- **The rule of Leibniz** for gradients. -/
theorem pathGradient_mul {f g : ℝ → Y → ℝ}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => g p.1 p.2) (t, y)) :
    pathGradient e (fun s z => f s z * g s z) t y =
      f t y • pathGradient e g t y + g t y • pathGradient e f t y := by
  have h := pathDeriv_bilin (e := e) (ContinuousLinearMap.mul ℝ ℝ) hf hg
  simp only [ContinuousLinearMap.mul_apply'] at h
  simp only [pathGradient, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [add_comm]
  simp only [mul_comm (g t y)]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {P Q φ χ : ℝ → Y → ℍ[ℝ]} {c : ℝ → Y → ℝ}

/-- The Dirac operator for another connection. -/
theorem pathDirac_eq_sub (P Q φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    pathDirac he u Q φ t y = pathDirac he u P φ t y -
      (1 / 2 : ℝ) • (star (Q t y - P t y) * φ t y * imQ (direction he u y)) := by
  simp only [pathDirac, star_sub, sub_mul]
  module

/-- The Dirac operator is additive. -/
theorem pathDirac_add
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y))
    (hχ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => χ p.1 p.2) (t, y)) :
    pathDirac he u P (fun s z => φ s z + χ s z) t y =
      pathDirac he u P φ t y + pathDirac he u P χ t y := by
  obtain ⟨hφ1, hφ2⟩ := differentiableAt_and_mdifferentiableAt hφ
  obtain ⟨hχ1, hχ2⟩ := differentiableAt_and_mdifferentiableAt hχ
  have h1 : deriv (fun s => φ s y + χ s y) t = _ := (hφ1.hasDerivAt.add hχ1.hasDerivAt).deriv
  have h2 : (fun i => frameDeriv e i (fun z => φ t z + χ t z) y) =
      (fun i => frameDeriv e i (φ t) y) + fun i => frameDeriv e i (χ t) y :=
    funext fun i => frameDeriv_fun_add e i hφ2 hχ2
  simp only [pathDirac, h1, h2, dirac_add, mul_add, add_mul]
  module

/-- **The rule of Leibniz** for the Dirac operator. -/
theorem pathDirac_smul
    (hc : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => c p.1 p.2) (t, y))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y)) :
    pathDirac he u P (fun s z => c s z • φ s z) t y =
      star (pathGradient e c t y) * φ t y + c t y • pathDirac he u P φ t y := by
  obtain ⟨hc1, hc2⟩ := differentiableAt_and_mdifferentiableAt hc
  obtain ⟨hφ1, hφ2⟩ := differentiableAt_and_mdifferentiableAt hφ
  have h1 : deriv (fun s => c s y • φ s y) t = _ := (hc1.hasDerivAt.smul hφ1.hasDerivAt).deriv
  have h2 : (fun i => frameDeriv e i (fun z => c t z • φ t z) y) =
      (c t y • fun i => frameDeriv e i (φ t) y) + fun i => frameDeriv e i (c t) y • φ t y :=
    funext fun i => (frameDeriv_fun_bilin e i (.lsmul ℝ ℝ) hc2 hφ2).trans (add_comm _ _)
  have h3 : dirac he u y 0 0 (fun i => frameDeriv e i (c t) y • φ t y) =
      imQ (fun i => frameDeriv e i (c t) y) * φ t y := by
    rw [← clifford, ← sum_clifford_single_smul]
    simp [dirac, spinorDeriv, clifford]
  have h4 : star (pathGradient e c t y) = ((deriv (fun s => c s y) t : ℝ) : ℍ[ℝ]) -
      imQ fun i => frameDeriv e i (c t) y := by
    rw [pathGradient_eq]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h5 := dirac_add he u y 0 (c t y • φ t y) 0 (c t y • fun i => frameDeriv e i (φ t) y)
    fun i => frameDeriv e i (c t) y • φ t y
  rw [add_zero, dirac_smul, h3] at h5
  rw [pathDirac, h1, h2, h5, h4, sub_mul, Quaternion.coe_mul_eq_smul, pathDirac]
  simp only [mul_smul_comm, smul_mul_assoc]
  module

/-- The curvature in terms of the derivatives of the one-form. -/
theorem pathCurvature_eq
    (hP : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P p.1 p.2) (t, y)) :
    pathCurvature he u P t y = imQ fun k => imPart (deriv (fun s => P s y) t) k -
      (frameDeriv e k (P t) y).re + (imPart (frameDeriv e (k + 1) (P t) y) (k + 2) -
        imPart (frameDeriv e (k + 2) (P t) y) (k + 1) -
        ∑ l, structureFunction he (k + 1) (k + 2) l y * imPart (P t y) l -
        areaComponent e (direction he u) (k + 1) (k + 2) y) := by
  obtain ⟨h1, h2⟩ := differentiableAt_and_mdifferentiableAt hP
  have h3 (k : Fin 3) : deriv (fun s => imPart (P s y) k) t = imPart (deriv (fun s => P s y) t) k :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
      imVecCLM).hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt).deriv
  have h4 (i k : Fin 3) : frameDeriv e i (fun z => imPart (P t z) k) y =
      imPart (frameDeriv e i (P t) y) k :=
    frameDeriv_clm_apply e i ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
      imVecCLM) h2
  have h5 (i : Fin 3) : frameDeriv e i (fun z => (P t z).re) y = (frameDeriv e i (P t) y).re := by
    simpa [Quaternion.inner_def] using frameDeriv_clm_apply e i (innerSL ℝ (1 : ℍ[ℝ])) h2
  simp only [pathCurvature, starCurvature_eq_frameCurl_sub, frameCurl, h3, h4, h5]

/-- The curvature of a sum of one-forms. -/
theorem pathCurvature_add_smul
    (hP : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P p.1 p.2) (t, y))
    (hQ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => Q p.1 p.2) (t, y))
    (hc : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => c p.1 p.2) (t, y)) :
    pathCurvature he u (fun s z => P s z + c s z • (Q s z - P s z)) t y =
      (1 - c t y) • pathCurvature he u P t y + c t y • pathCurvature he u Q t y -
        (pathGradient e c t y * star (Q t y - P t y)).im := by
  obtain ⟨hP1, hP2⟩ := differentiableAt_and_mdifferentiableAt hP
  obtain ⟨hQ1, hQ2⟩ := differentiableAt_and_mdifferentiableAt hQ
  obtain ⟨hc1, hc2⟩ := differentiableAt_and_mdifferentiableAt hc
  have hR : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => P p.1 p.2 + c p.1 p.2 • (Q p.1 p.2 - P p.1 p.2)) (t, y) :=
    hP.add (hc.smul (hQ.sub hP))
  have h1 : deriv (fun s => P s y + c s y • (Q s y - P s y)) t = _ :=
    (hP1.hasDerivAt.add (hc1.hasDerivAt.smul (hQ1.hasDerivAt.sub hP1.hasDerivAt))).deriv
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => Q t z - P t z) y := hQ2.sub hP2
  have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => c t z • (Q t z - P t z)) y :=
    hc2.smul h3
  have h2 (i : Fin 3) : frameDeriv e i (fun z => P t z + c t z • (Q t z - P t z)) y =
      frameDeriv e i (P t) y + (frameDeriv e i (c t) y • (Q t y - P t y) +
        c t y • (frameDeriv e i (Q t) y - frameDeriv e i (P t) y)) := by
    have h5 : frameDeriv e i (fun z => Q t z - P t z) y = _ :=
      congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e i y))
        (hQ2.hasMFDerivAt.sub hP2.hasMFDerivAt).mfderiv
    have h6 : frameDeriv e i (fun z => c t z • (Q t z - P t z)) y = _ :=
      frameDeriv_fun_bilin e i (.lsmul ℝ ℝ) hc2 h3
    rw [frameDeriv_fun_add e i hP2 h4, h6, h5]
    rfl
  rw [pathCurvature_eq hP, pathCurvature_eq hQ, pathCurvature_eq hR, pathGradient_eq, h1]
  simp only [h2]
  ext
  · simp [imQ_re]
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, Fin.sum_univ_three]
    ring
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, Fin.sum_univ_three]
    ring
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart, Fin.sum_univ_three]
    ring

/-- The gradient of a smooth function is smooth. -/
theorem contMDiff_pathGradient
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => pathGradient e c p.1 p.2 := by
  have h1 : IsSmoothFunctionFamily c := hc
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × Y => fun i => frameDeriv e i (c p.1) p.2 :=
    contMDiff_pi_space.2 fun i => h1.frameDeriv he i
  simp only [pathGradient_eq]
  refine ContMDiff.add ?_ (imQCLM.contMDiff.comp h2)
  have h3 := h1.deriv.clm_comp (.toSpanSingleton ℝ (1 : ℍ[ℝ]))
  exact h3.congr fun p => by simp [← Quaternion.coe_mul_eq_smul]

/-- The Dirac operator of a smooth connection on a smooth spinor is smooth. -/
theorem contMDiff_pathDirac (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => pathDirac he u P φ p.1 p.2 := by
  have h1 : IsSmoothFunctionFamily φ := hφ
  have h2 : IsSmoothFunctionFamily fun t y => star (P t y) :=
    IsSmoothFunctionFamily.clm_comp (u := P) hP starQuaternionCLM
  have h3 : IsSmoothFunctionFamily fun (_ : ℝ) y => imQ (direction he u y) :=
    LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)
  have h4 : IsSmoothFunctionFamily fun t y =>
      dirac he u y 0 (φ t y) fun i => frameDeriv e i (φ t) y := by
    refine IsSmoothFunctionFamily.sum fun i => ?_
    have h5 := LargeField.isSmoothFunctionFamily_covariantPath (he := he) hn
      (a := fun _ _ => 0) contMDiff_const (some i) h1
    have h6 := h5.clm_comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1)))
    simpa only [LargeField.covariantPath_some] using! h6
  exact (h1.deriv.sub h4).sub ((LargeField.isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
    (LargeField.isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) h2 h1) h3).const_smul (1 / 2))

/-- The Dirac operator is complex linear. -/
theorem pathDirac_mul_direction (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) (t : ℝ) (y : Y) :
    pathDirac he u P (fun s z => φ s z * imQ (direction he u z)) t y =
      pathDirac he u P φ t y * imQ (direction he u y) := by
  have h1 (i : Option (Fin 3)) := congrFun (congrFun (LargeField.covariantPath_mul_direction
    (he := he) (u := u) (a := fun _ _ => 0) hn hn1 i (f := φ) hφ) t) y
  have h2 (φ : ℝ → Y → ℍ[ℝ]) : pathDirac he u P φ t y =
      LargeField.covariantPath he u (fun _ _ => 0) none φ t y -
        (∑ i, imQ (Pi.single i 1) * LargeField.covariantPath he u (fun _ _ => 0) (some i) φ t y) -
        (1 / 2 : ℝ) • (star (P t y) * φ t y * imQ (direction he u y)) := by
    simp only [LargeField.covariantPath_none, LargeField.covariantPath_some]
    rfl
  simp only [h2, h1, sub_mul, Finset.sum_mul, smul_mul_assoc, mul_assoc]

/-- The curvature depends on the one-form near the point. -/
theorem pathCurvature_congr (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), P p.1 p.2 = Q p.1 p.2) :
    pathCurvature he u P t y = pathCurvature he u Q t y := by
  have h1 : ∀ᶠ s in 𝓝 t, P s y = Q s y :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually h
  have h2 : ∀ᶠ z in 𝓝 y, P t z = Q t z :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually h
  have h3 (k : Fin 3) : deriv (fun s => imPart (P s y) k) t = deriv (fun s => imPart (Q s y) k) t :=
    Filter.EventuallyEq.deriv_eq (h1.mono fun s hs => by simp only [hs])
  have h4 (F : ℍ[ℝ] → ℝ) (k : Fin 3) :
      frameDeriv e k (fun z => F (P t z)) y = frameDeriv e k (fun z => F (Q t z)) y :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e k y))
      (Filter.EventuallyEq.mfderiv_eq (h2.mono fun s hs => by simp only [hs]))
  have h5 (j k : Fin 3) := h4 (fun q => imPart q j) k
  simp only [pathCurvature, starCurvature_eq_frameCurl_sub, frameCurl, h3, h4 (fun q => q.re), h5,
    h.self_of_nhds]

/-- The curvature of a smooth one-form is smooth. -/
theorem contMDiff_pathCurvature (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => pathCurvature he u P p.1 p.2 := by
  have h1 : IsSmoothFunctionFamily P := hP
  have h2 := h1.clm_comp imVecCLM
  have h3 : IsSmoothFunctionFamily fun t y => (P t y).re := by
    have h4 := h1.clm_comp (innerSL ℝ (1 : ℍ[ℝ]))
    simpa [Quaternion.inner_def] using h4
  have h4 (k : Fin 3) : IsSmoothFunctionFamily fun t y => imPart (P t y) k :=
    h2.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have h5 (k : Fin 3) : IsSmoothFunctionFamily fun t y =>
      starCurvature he u (fun z => imPart (P t z)) y k :=
    contMDiff_starCurvature_family he hn (z := fun t => (fun z => imPart (P t z), 0))
      ⟨h2, contMDiff_const⟩ k
  exact imQCLM.contMDiff.comp (contMDiff_pi_space.2 fun k =>
    ((h4 k).deriv.sub (h3.frameDeriv he k)).add (h5 k))

/-- **The curvature does not change** if a gradient is added to the one-form. -/
theorem pathCurvature_add_pathGradient
    (hP : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P p.1 p.2) (t, y))
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    pathCurvature he u (fun s z => P s z + pathGradient e c s z) t y =
      pathCurvature he u P t y := by
  have hc' : IsSmoothFunctionFamily c := hc
  obtain ⟨hP1, hP2⟩ := differentiableAt_and_mdifferentiableAt hP
  have h1 (s : ℝ) (z : Y) (k : Fin 3) : imPart (P s z + pathGradient e c s z) k =
      imPart (P s z) k + frameDeriv e k (c s) z := by
    rw [pathGradient_eq]
    fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK]
  have h2 (s : ℝ) (z : Y) : (P s z + pathGradient e c s z).re =
      (P s z).re + deriv (fun s => c s z) s := by
    simp [pathGradient_eq, imQ_re]
  have h3 (k : Fin 3) : deriv (fun s => imPart (P s y) k + frameDeriv e k (c s) y) t =
      deriv (fun s => imPart (P s y) k) t +
        frameDeriv e k (fun z => deriv (fun s => c s z) t) y := by
    rw [← deriv_frameDeriv hc' k t y]
    exact (((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
      imVecCLM).differentiableAt.comp t hP1).hasDerivAt).add
        ((hc'.frameDeriv he k).differentiableAt y t).hasDerivAt).deriv
  have h4 (j k : Fin 3) : frameDeriv e j (fun z => imPart (P t z) k + frameDeriv e k (c t) z) y =
      frameDeriv e j (fun z => imPart (P t z) k) y + frameDeriv e j (frameDeriv e k (c t)) y :=
    frameDeriv_fun_add e j (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
      imVecCLM).differentiableAt.comp_mdifferentiableAt hP2)
      (((hc'.frameDeriv he k).contMDiff t).mdifferentiableAt (by simp))
  have h5 (k : Fin 3) : frameDeriv e k (fun z => (P t z).re + deriv (fun s => c s z) t) y =
      frameDeriv e k (fun z => (P t z).re) y +
        frameDeriv e k (fun z => deriv (fun s => c s z) t) y := by
    have h6 := (innerSL ℝ (1 : ℍ[ℝ])).differentiableAt.comp_mdifferentiableAt hP2
    simp only [Function.comp_def, innerSL_apply_apply, Quaternion.inner_def, one_mul,
      Quaternion.re_star] at h6
    exact frameDeriv_fun_add e k h6 ((hc'.deriv.contMDiff t).mdifferentiableAt (by simp))
  have h6 (k : Fin 3) := frameCurl_frameDeriv he (hc'.contMDiff t) k y
  simp only [frameCurl] at h6
  simp only [pathCurvature, starCurvature_eq_frameCurl_sub, frameCurl, h1, h2, h3, h4, h5, mul_add,
    Finset.sum_add_distrib]
  congr 1
  funext k
  linear_combination h6 k

/-- The curvature for the sum of a one-form and a multiple of a gradient. -/
theorem pathCurvature_add_smul_pathGradient {f : ℝ → Y → ℝ}
    (hP : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => P p.1 p.2) (t, y))
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    pathCurvature he u (fun s z => P s z + f s z • pathGradient e c s z) t y =
      pathCurvature he u P t y - (pathGradient e f t y * star (pathGradient e c t y)).im := by
  have h := pathCurvature_add_smul (he := he) (u := u)
    (Q := fun s z => P s z + pathGradient e c s z) hP
    (hP.add ((contMDiff_pathGradient he hc).mdifferentiableAt (by simp))) hf
  simp only [add_sub_cancel_left, pathCurvature_add_pathGradient hP hc] at h
  rw [h]
  module

end SeibergWitten.VortexSurface
