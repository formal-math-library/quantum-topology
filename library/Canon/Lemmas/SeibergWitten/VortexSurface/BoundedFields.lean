/-
Functions with bounded derivatives on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs

/-!
# Functions with bounded derivatives on the product

The functions on the product of the line with a framed three-manifold whose derivatives of all
orders are bounded. Smooth functions of such functions are again of this kind.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.comp`: smooth functions of bounded functions.
-/

open Manifold FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth function on the product whose derivatives of all orders are bounded. -/
structure HasBoundedDerivs (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → W) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2
  exists_norm_le (l : List (Fin 4)) : ∃ C, ∀ t y, ‖pathDerivs e f l t y‖ ≤ C

private theorem pathDerivs_append (f : ℝ → Y → W) (l : List (Fin 4)) (k : Fin 4) :
    pathDerivs e f (l ++ [k]) = pathDerivs e (fun t y => pathDeriv e f t y (unit k)) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext t y
    exact congrArg (fun f => pathDeriv e f t y (unit j)) ih

/-- Derivatives of families. -/
theorem pathDeriv_pi {ι : Type*} [Fintype ι] {f : ι → ℝ → Y → W}
    (hf : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f i p.1 p.2) (t : ℝ)
    (y : Y) (h : ℍ[ℝ]) :
    pathDeriv e (fun t y i => f i t y) t y h = fun i => pathDeriv e (f i) t y h := by
  funext i
  have h0 := (contMDiff_pi_space.2 hf).mdifferentiableAt (x := (t, y)) (by simp)
  have h1 := pathDeriv_comp (e := e) (f := fun t y i => f i t y) h0
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => W) i).differentiableAt h
  rw [ContinuousLinearMap.fderiv] at h1
  exact h1.symm

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
include he

/-- The derivatives of a function with bounded derivatives. -/
theorem HasBoundedDerivs.pathDeriv {f : ℝ → Y → W} (hf : HasBoundedDerivs e f) (k : Fin 4) :
    HasBoundedDerivs e fun t y => pathDeriv e f t y (unit k) :=
  ⟨contMDiff_pathDeriv he hf.contMDiff _, fun l => by
    rw [← pathDerivs_append]
    exact hf.exists_norm_le _⟩

/-- Pairs of functions with bounded derivatives. -/
theorem HasBoundedDerivs.prodMk {f : ℝ → Y → V} {g : ℝ → Y → W} (hf : HasBoundedDerivs e f)
    (hg : HasBoundedDerivs e g) : HasBoundedDerivs e fun t y => (f t y, g t y) := by
  refine ⟨hf.contMDiff.prodMk_space hg.contMDiff, fun l => ?_⟩
  obtain ⟨C, hC⟩ := hf.exists_norm_le l
  obtain ⟨D, hD⟩ := hg.exists_norm_le l
  refine ⟨max C D, fun t y => ?_⟩
  rw [pathDerivs_prodMk he hf.contMDiff hg.contMDiff]
  exact max_le_max (hC t y) (hD t y)

/-- Finite families of functions with bounded derivatives. -/
theorem HasBoundedDerivs.pi {ι : Type*} [Fintype ι] {f : ι → ℝ → Y → W}
    (hf : ∀ i, HasBoundedDerivs e (f i)) : HasBoundedDerivs e fun t y i => f i t y := by
  refine ⟨contMDiff_pi_space.2 fun i => (hf i).contMDiff, fun l => ?_⟩
  have h1 : pathDerivs e (fun t y i => f i t y) l = fun t y i => pathDerivs e (f i) l t y := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      funext t y
      rw [pathDerivs, ih]
      exact pathDeriv_pi (fun i => contMDiff_pathDerivs he (hf i).contMDiff l) t y (unit k)
  choose C hC using fun i => (hf i).exists_norm_le l
  refine ⟨∑ i, |C i|, fun t y => ?_⟩
  rw [h1]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hC i t y).trans
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)))

/-- Smooth functions on a closed three-manifold have bounded derivatives. -/
theorem hasBoundedDerivs_const [CompactSpace Y] {f : Y → W} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f) :
    HasBoundedDerivs e fun _ => f :=
  ⟨hf.comp contMDiff_snd, exists_norm_pathDerivs_const_le he hf⟩

/-- **Smooth functions of functions with bounded derivatives** have bounded derivatives. -/
theorem HasBoundedDerivs.comp [FiniteDimensional ℝ V] {f : ℝ → Y → V} (hf : HasBoundedDerivs e f)
    {Φ : V → W} (hΦ : ContDiff ℝ ∞ Φ) : HasBoundedDerivs e fun t y => Φ (f t y) := by
  refine ⟨hΦ.contMDiff.comp hf.contMDiff, fun l => ?_⟩
  induction l using List.reverseRecOn generalizing V with
  | nil =>
    obtain ⟨C, hC⟩ := hf.exists_norm_le []
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : V) C).exists_bound_of_continuousOn
      hΦ.continuous.continuousOn
    exact ⟨D, fun t y => hD _ (mem_closedBall_zero_iff.2 (hC t y))⟩
  | append_singleton l k ih =>
    have h1 : (fun t y => VortexSurface.pathDeriv e (fun t y => Φ (f t y)) t y (unit k)) =
        fun t y => (fun p : V × V => fderiv ℝ Φ p.1 p.2)
          (f t y, VortexSurface.pathDeriv e f t y (unit k)) := by
      funext t y
      exact pathDeriv_comp (hf.contMDiff.mdifferentiableAt (by simp))
        (hΦ.differentiable (by simp) _) _
    rw [pathDerivs_append, h1]
    exact ih (hf.prodMk he (hf.pathDeriv he k))
      (((hΦ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd)

end SeibergWitten.VortexSurface
