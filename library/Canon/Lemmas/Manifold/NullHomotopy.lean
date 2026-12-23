/-
Closed forms pulled back along null-homotopic maps.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy

/-!
# Closed forms pulled back along null-homotopic maps

A smooth map of a manifold without boundary that is smoothly homotopic to a constant pulls closed
forms of positive degree back to exact forms, and closed functions back to constants.

## Main results

* `Manifold.pullback_mem_exactForms_of_nullHomotopy`: the positive degrees.
* `Manifold.apply_eq_of_nullHomotopy`: degree zero.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N} {h : M × ℝ → N} {a b : ℝ} {c : N} {q : ℕ}

/-- A pulled back closed form of a cylinder has cohomologous slices, so a closed form pulled back
along one end of a homotopy differs from that pulled back along the other by an exact form. -/
theorem pullback_sub_mem_exactForms_of_homotopy {g : M → N}
    (hh : ContMDiff (I.prod 𝓘(ℝ)) J ∞ h) (hf : ∀ x, h (x, b) = f x) (hg : ∀ x, h (x, a) = g x)
    {η : (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ} (hη : IsSmoothForm J η)
    (hd : extDeriv J η = 0) :
    pullback I J f η - pullback I J g η ∈ exactForms I M q := by
  have hs : ∀ t : ℝ, MDifferentiable I (I.prod 𝓘(ℝ)) fun y : M => (y, t) := fun t =>
    (contMDiff_slice t).mdifferentiable (by simp)
  have hm : MDifferentiable (I.prod 𝓘(ℝ)) J h := hh.mdifferentiable (by simp)
  have hdσ : extDeriv (I.prod 𝓘(ℝ)) (pullback (I.prod 𝓘(ℝ)) J h η) = 0 := by
    rw [extDeriv_pullback hη hh, hd, pullback_zero]
  rw [show f = h ∘ fun y => (y, b) from funext fun y => (hf y).symm,
    show g = h ∘ fun y => (y, a) from funext fun y => (hg y).symm,
    pullback_comp hm (hs b), pullback_comp hm (hs a)]
  exact pullback_slice_sub_mem_exactForms (hη.pullback hh) hdσ a b

/-- A smoothly null-homotopic map pulls closed forms of positive degree back to exact forms. -/
theorem pullback_mem_exactForms_of_nullHomotopy
    (hh : ContMDiff (I.prod 𝓘(ℝ)) J ∞ h) (hf : ∀ x, h (x, b) = f x) (hc : ∀ x, h (x, a) = c)
    {η : (y : N) → TangentSpace J y [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm J η)
    (hd : extDeriv J η = 0) : pullback I J f η ∈ exactForms I M (q + 1) := by
  have h0 : pullback I J (fun _ : M => c) η = 0 := by
    funext x
    ext v
    rw [pullback_apply, mfderiv_const]
    exact (η c).map_coord_zero 0 rfl
  simpa [h0] using pullback_sub_mem_exactForms_of_homotopy hh hf hc hη hd

/-- A smoothly null-homotopic map pulls closed functions back to constants. -/
theorem apply_eq_of_nullHomotopy
    (hh : ContMDiff (I.prod 𝓘(ℝ)) J ∞ h) (hf : ∀ x, h (x, b) = f x) (hc : ∀ x, h (x, a) = c)
    {η : (y : N) → TangentSpace J y [⋀^Fin 0]→L[ℝ] ℝ} (hη : IsSmoothForm J η)
    (hd : extDeriv J η = 0) (x : M) : η (f x) ![] = η c ![] := by
  have h := pullback_sub_mem_exactForms_of_homotopy hh hf hc hη hd
  change _ ∈ (⊥ : Submodule ℝ _) at h
  rw [Submodule.mem_bot, sub_eq_zero] at h
  have h' := congrArg (fun α => α ![]) (congrFun h x)
  simp only [pullback_apply] at h'
  convert h' using 2

end Manifold
