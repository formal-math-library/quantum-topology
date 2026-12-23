/-
The divergence of the curvature of a solution with a large perturbation.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.LargeField.Curvature

/-!
# The divergence of the curvature of a solution

Let `a` be a path of connections with `∂ a / ∂ t + ⋆ F = h`, where `F` is the curvature of `a t`.
The identity of Bianchi expresses the divergence of the curvature of the path by the first
derivatives of `h`.

## Main results

* `SeibergWitten.LargeField.sum_pathDeriv_pathCurvature_none`,
  `SeibergWitten.LargeField.sum_pathDeriv_pathCurvature_some`: the divergence.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {a h : ℝ → Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hdir in
/-- The curvature along the frame is smooth. -/
theorem isSmoothFunctionFamily_starCurvature (ha : IsSmoothFunctionFamily a) (k : Fin 3) :
    IsSmoothFunctionFamily fun t y => starCurvature he u (a t) y k :=
  isSmoothFunctionFamily_pathCurvature hdir ha (some (k + 1)) (some (k + 2))

/-- The exterior derivative along the frame commutes with the derivative in the direction of the
time. -/
theorem deriv_frameCurl (ha : IsSmoothFunctionFamily a) (k : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => frameCurl he (fun i y => a s y i) k y) t =
      frameCurl he (fun i y => deriv (fun s => a s y i) t) k y := by
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun t y => a t y k :=
    ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have hd (i j : Fin 3) : HasDerivAt (fun s => frameDeriv e i (fun y => a s y j) y)
      (frameDeriv e i (fun y => deriv (fun s => a s y j) t) y) t := by
    have h1 := (((hi j).frameDeriv he i).differentiableAt y t).hasDerivAt
    rwa [deriv_frameDeriv (hi j)] at h1
  exact (((hd (k + 1) (k + 2)).sub (hd (k + 2) (k + 1))).sub (HasDerivAt.fun_sum fun l _ =>
    (((hi l).differentiableAt y t).hasDerivAt.const_mul
      (structureFunction he (k + 1) (k + 2) l y)))).deriv

/-- The derivative of the curvature along the frame in the direction of the time. -/
theorem deriv_starCurvature (ha : IsSmoothFunctionFamily a) (k : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => starCurvature he u (a s) y k) t =
      frameCurl he (fun i y => deriv (fun s => a s y i) t) k y :=
  (deriv_sub_const _).trans (deriv_frameCurl ha k t y)

variable (ha : IsSmoothFunctionFamily a) (hh : IsSmoothFunctionFamily h)
  (heq : ∀ t y k, deriv (fun s => a s y k) t = h t y k - starCurvature he u (a t) y k)

include hdir ha hh heq in
/-- **The components of the divergence along the frame.** -/
theorem sum_pathDeriv_pathCurvature_some (k : Fin 3) (t : ℝ) (y : Y) :
    ∑ i, pathDeriv e i (pathCurvature he u a i (some k)) t y =
      deriv (fun s => h s y k) t - frameCurl he (fun i y => h t y i) k y -
        ∑ l, structureFunction he (k + 1) (k + 2) l y * starCurvature he u (a t) y l := by
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun t y => h t y k :=
    hh.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have hF (k : Fin 3) := isSmoothFunctionFamily_starCurvature (he := he) hdir ha k
  have h1 : pathDeriv e none (pathCurvature he u a none (some k)) t y =
      deriv (fun s => h s y k) t - frameCurl he (fun i y => h t y i) k y +
        frameCurl he (fun i y => starCurvature he u (a t) y i) k y := by
    have h2 (i j : Fin 3) : frameDeriv e i (fun y => h t y j - starCurvature he u (a t) y j) y =
        frameDeriv e i (fun y => h t y j) y -
          frameDeriv e i (fun y => starCurvature he u (a t) y j) y :=
      congrFun (congrFun (pathDeriv_sub (e := e) (hi j) (hF j) (some i)) t) y
    have h3 : pathDeriv e none (pathCurvature he u a none (some k)) t y =
        deriv (fun s => h s y k - starCurvature he u (a s) y k) t :=
      congrArg (deriv · t) (funext fun s => heq s y k)
    rw [h3, deriv_fun_sub ((hi k).differentiableAt y t) ((hF k).differentiableAt y t),
      deriv_starCurvature ha]
    simp only [frameCurl, heq, h2, mul_sub, Finset.sum_sub_distrib]
    ring
  have h4 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h5 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  have h6 : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl
  have h7 : k + 1 + 2 = k := by fin_cases k <;> rfl
  have h8 : pathCurvature he u a (some k) (some k) = fun _ _ => 0 :=
    funext fun t => funext fun y => pathCurvature_self _ t y
  have h9 : pathCurvature he u a (some (k + 1)) (some k) =
      fun t y => -starCurvature he u (a t) y (k + 2) := funext fun t => funext fun y => by
    rw [pathCurvature_swap, starCurvature, h4, h5]
    rfl
  have h10 : pathCurvature he u a (some (k + 2)) (some k) =
      fun t y => starCurvature he u (a t) y (k + 1) := funext fun t => funext fun y => by
    rw [starCurvature, h6, h7]
    rfl
  have h11 (g : Fin 3 → ℝ) : ∑ i, g i = g k + g (k + 1) + g (k + 2) := by
    fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
  have h12 : pathDeriv e (some k) (fun _ _ => (0 : ℝ)) t y = 0 := frameDeriv_fun_const e k 0 y
  have h13 : pathDeriv e (some (k + 1)) (fun t y => -starCurvature he u (a t) y (k + 2)) t y =
      -frameDeriv e (k + 1) (fun y => starCurvature he u (a t) y (k + 2)) y :=
    frameDeriv_clm_apply e (k + 1) (-.id ℝ ℝ)
      (((hF (k + 2)).contMDiff t).mdifferentiableAt (by simp))
  rw [Fintype.sum_option, h1, h11, h8, h9, h10, h12, h13]
  simp only [frameCurl, pathDeriv]
  ring

variable [CompactSpace Y] [T2Space Y]

include hdir in
/-- The identity of Bianchi for the curvature along the frame. -/
theorem sum_frameDeriv_starCurvature (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (y : Y) :
    ∑ i, (frameDeriv e i (fun y => starCurvature he u a y i) y +
      frameDivergence he i y * starCurvature he u a y i) = 0 := by
  borelize Y
  have h1 := FrameHodge.codifferential_frameCurl he ha y
  have h2 := sum_frameDeriv_areaComponent he hdir (x := y) (.of_forall hn)
  rw [FrameHodge.codifferential, neg_eq_zero] at h1
  have h3 (i : Fin 3) : frameDeriv e i (fun y => starCurvature he u a y i) y =
      frameDeriv e i (fun y => frameCurl he (fun i y => a y i) i y) y -
        frameDeriv e i (areaComponent e (direction he u) (i + 1) (i + 2)) y :=
    congrFun (congrFun (pathDeriv_sub (e := e) (isSmoothFunctionFamily_const (P := ℝ)
      (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi he ha) i))
      (isSmoothFunctionFamily_const (contMDiff_areaComponent he hdir (i + 1) (i + 2)))
        (some i)) 0) y
  rw [← sub_eq_zero.2 (h1.trans h2.symm), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : starCurvature he u a y i = frameCurl he (fun i y => a y i) i y -
      areaComponent e (direction he u) (i + 1) (i + 2) y := rfl
  rw [h3, h4]
  ring

include hdir ha hh heq in
/-- **The component of the divergence in the direction of the time.** -/
theorem sum_pathDeriv_pathCurvature_none (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (t : ℝ) (y : Y) : ∑ i, pathDeriv e i (pathCurvature he u a i none) t y =
      -∑ i, (frameDeriv e i (fun y => h t y i) y +
        frameDivergence he i y * starCurvature he u (a t) y i) := by
  have hi (k : Fin 3) : IsSmoothFunctionFamily fun t y => h t y k :=
    hh.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)
  have h1 (i : Fin 3) : pathDeriv e (some i) (pathCurvature he u a (some i) none) t y =
      frameDeriv e i (fun y => starCurvature he u (a t) y i) y -
        frameDeriv e i (fun y => h t y i) y := by
    have h2 : pathCurvature he u a (some i) none =
        fun t y => starCurvature he u (a t) y i - h t y i := funext fun t => funext fun y => by
      rw [← neg_sub, ← heq]
      rfl
    rw [h2]
    exact congrFun (congrFun (pathDeriv_sub (e := e)
      (isSmoothFunctionFamily_starCurvature hdir ha i) (hi i) (some i)) t) y
  have h2 := sum_frameDeriv_starCurvature hdir hn (IsSmoothFunctionFamily.contMDiff ha t) y
  have h3 : pathDeriv e none (pathCurvature he u a none none) t y = 0 := deriv_const t 0
  rw [Fintype.sum_option, h3, zero_add, ← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib,
    ← h2]
  exact Finset.sum_congr rfl fun i _ => by rw [h1]; ring

end SeibergWitten.LargeField
