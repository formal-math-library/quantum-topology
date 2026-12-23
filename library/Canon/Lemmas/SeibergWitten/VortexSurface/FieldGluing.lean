/-
Gluing of fields that nearly solve the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ConvexCombination
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative

/-!
# Gluing of connections and spinors

Two pairs of a connection and a spinor are glued with a cut-off function. Where the function is
constant, the result is one of the pairs, and elsewhere the pairs are close. So the error in the
Seiberg-Witten equations on the product is nearly the convex combination of the errors.

If the time is changed by a function that is slow only where the pair is nearly constant, then the
error changes little.

## Main results

* `SeibergWitten.VortexSurface.norm_pathError_glue_le`: the error after gluing.
* `SeibergWitten.VortexSurface.norm_pathError_comp_le`: the error after a change of time.
-/

open Filter Manifold MonopoleFloer SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Gluing of functions, one of which is smooth only where it is needed. -/
theorem contMDiff_glue {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {χ : ℝ → Y → ℝ}
    {f g : ℝ → Y → W} (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ∀ p : ℝ × Y, (∀ᶠ q : ℝ × Y in 𝓝 p, χ q.1 q.2 = 0) ∨
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => g p.1 p.2) p) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      fun p : ℝ × Y => f p.1 p.2 + χ p.1 p.2 • (g p.1 p.2 - f p.1 p.2) := by
  intro p
  rcases hg p with h | h
  · refine (hf p).congr_of_eventuallyEq ?_
    filter_upwards [h] with q hq
    rw [hq, zero_smul, add_zero]
  · exact (hf p).add ((hχ p).smul (h.sub (hf p)))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {A A' φ φ' : ℝ → Y → ℍ[ℝ]} {t : ℝ}
  {y : Y}

/-- The error depends on the fields near the point. -/
theorem pathError_congr (hA : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), A p.1 p.2 = A' p.1 p.2)
    (hφ : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), φ p.1 p.2 = φ' p.1 p.2) :
    pathError he u w A φ t y = pathError he u w A' φ' t y := by
  have h1 : A t y = A' t y := hA.self_of_nhds
  have h2 : φ t y = φ' t y := hφ.self_of_nhds
  rw [pathError, pathError, pathCurvature_congr hA, h2, pathDirac_eq_sum, pathDirac_eq_sum, h2]
  simp only [spinorDeriv, h1, h2, pathDeriv_congr hφ]

/-- **The error after gluing.** -/
theorem norm_pathError_glue_le (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {χ : ℝ → Y → ℝ}
    (hχ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => χ p.1 p.2) (t, y))
    (h01 : χ t y ∈ Icc 0 1) {L δ : ℝ} (hL : ‖pathGradient e χ t y‖ ≤ L) (hδ : 0 ≤ δ)
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A p.1 p.2) (t, y))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y))
    (h : (∀ᶠ p : ℝ × Y in 𝓝 (t, y), χ p.1 p.2 = 0) ∨ (∀ᶠ p : ℝ × Y in 𝓝 (t, y), χ p.1 p.2 = 1) ∨
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A' p.1 p.2) (t, y) ∧
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ' p.1 p.2) (t, y) ∧
      ‖A' t y - A t y‖ ≤ δ ∧ ‖φ' t y - φ t y‖ ≤ δ) :
    ‖pathError he u w (fun t y => A t y + χ t y • (A' t y - A t y))
        (fun t y => φ t y + χ t y • (φ' t y - φ t y)) t y‖ ≤
      (1 - χ t y) * ‖pathError he u w A φ t y‖ + χ t y * ‖pathError he u w A' φ' t y‖ +
        (8 * L * δ + 4 * δ ^ 2) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  have h0 : 0 ≤ 8 * L * δ + 4 * δ ^ 2 := by positivity
  rcases h with h | h | ⟨hA', hφ', h1, h2⟩
  · have h1 : χ t y = 0 := h.self_of_nhds
    rw [pathError_congr (A' := A) (φ' := φ) (h.mono fun p hp => by rw [hp, zero_smul, add_zero])
      (h.mono fun p hp => by rw [hp, zero_smul, add_zero]), h1]
    linarith
  · have h1 : χ t y = 1 := h.self_of_nhds
    rw [pathError_congr (A' := A') (φ' := φ')
      (h.mono fun p hp => by rw [hp, one_smul, add_sub_cancel])
      (h.mono fun p hp => by rw [hp, one_smul, add_sub_cancel]), h1]
    linarith
  · refine (norm_pathError_add_smul_le hn1 hχ hA hA' hφ hφ' h01 rfl).trans ?_
    have h3 : ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖ ≤ 2 * δ := by linarith
    have h4 : 0 ≤ ‖A' t y - A t y‖ + ‖φ' t y - φ t y‖ := by positivity
    have h5 := mul_le_mul hL h3 h4 hL0
    have h6 := pow_le_pow_left₀ h4 h3 2
    linarith

/-- **The error after a change of time.** -/
theorem norm_pathError_comp_le {b : Y → Fin 3 → ℝ} {ψ : ℝ → ℝ} (hψ : DifferentiableAt ℝ ψ t)
    (hA : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => A p.1 p.2) (ψ t, y))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2)
      (ψ t, y)) :
    ‖pathError he u (fun _ => b) (fun t => A (ψ t)) (fun t => φ (ψ t)) t y‖ ≤
      ‖pathError he u (fun _ => b) A φ (ψ t) y‖ + |deriv ψ t - 1| *
        (‖deriv (fun s => A s y) (ψ t)‖ + ‖deriv (fun s => φ s y) (ψ t)‖) := by
  have hA1 := (differentiableAt_and_mdifferentiableAt hA).1
  have h1 (f : ℝ → Y → ℍ[ℝ]) (hf : DifferentiableAt ℝ (fun s => f s y) (ψ t)) :
      deriv (fun s => f (ψ s) y) t = deriv (fun s => f s y) (ψ t) +
        (deriv ψ t - 1) • deriv (fun s => f s y) (ψ t) :=
    (hf.hasDerivAt.scomp t hψ.hasDerivAt).deriv.trans (by module)
  have h2 (P : ℝ → Y → ℍ[ℝ]) (s : ℝ) (hP : DifferentiableAt ℝ (fun s => P s y) s) (k : Fin 3) :
      deriv (fun s => imPart (P s y) k) s = imPart (deriv (fun s => P s y) s) k :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
      imVecCLM).hasFDerivAt.comp_hasDerivAt s hP.hasDerivAt).deriv
  have h3 : pathCurvature he u (fun t => A (ψ t)) t y = pathCurvature he u A (ψ t) y +
      (deriv ψ t - 1) • (deriv (fun s => A s y) (ψ t)).im := by
    have h4 : (deriv (fun s => A s y) (ψ t)).im = imQ (imPart (deriv (fun s => A s y) (ψ t))) := by
      ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h5 : DifferentiableAt ℝ (fun s => A (ψ s) y) t :=
      (hA1.hasDerivAt.scomp t hψ.hasDerivAt).differentiableAt
    rw [h4, pathCurvature, pathCurvature, ← imQ_smul, ← imQ_add]
    refine congrArg imQ (funext fun k => ?_)
    rw [h2 (fun s => A (ψ s)) t h5, h1 A hA1, Pi.add_apply, Pi.smul_apply, h2 A _ hA1, smul_eq_mul]
    have h6 (a c : ℍ[ℝ]) (r : ℝ) : imPart (a + r • c) k = imPart a k + r * imPart c k := by
      fin_cases k <;> simp [imPart]
    rw [h6]
    ring
  have h4 : pathError he u (fun _ => b) (fun t => A (ψ t)) (fun t => φ (ψ t)) t y =
      pathError he u (fun _ => b) A φ (ψ t) y + (deriv ψ t - 1) • WithLp.toLp 2
        ((1 / 2 : ℝ) • (deriv (fun s => A s y) (ψ t)).im, deriv (fun s => φ s y) (ψ t)) := by
    refine (WithLp.equiv 2 _).injective (Prod.ext ?_ ?_)
    · simp only [pathError, h3]
      simp
      module
    · simp [pathError, pathDirac, h1 φ (differentiableAt_and_mdifferentiableAt hφ).1]
      module
  rw [h4]
  refine norm_add_le_of_le le_rfl ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set a := deriv (fun s => A s y) (ψ t)
  set c := deriv (fun s => φ s y) (ψ t)
  have h5 : ‖(1 / 2 : ℝ) • a.im‖ ≤ ‖a‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_nonneg a.im, norm_im_le a]
  have h6 : WithLp.toLp 2 ((1 / 2 : ℝ) • a.im, c) =
      WithLp.toLp 2 ((1 / 2 : ℝ) • a.im, 0) + WithLp.toLp 2 (0, c) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h6]
  exact norm_add_le_of_le ((WithLp.norm_toLp_fst 2 _ _ _).trans_le h5)
    (WithLp.norm_toLp_snd 2 _ _ _).le

end SeibergWitten.VortexSurface
