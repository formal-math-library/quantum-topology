/-
Reflections of an embedded manifold.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.SphereTangent
import Canon.StatementNotions.AngularForm

/-!
# Reflections of an embedded manifold

A map of an embedded manifold to itself that moves the points near `σ` along lines of one direction,
by a multiple of their height in that direction, is smooth at `σ`.

## Main results

* `StatementNotions.contMDiffAt_of_embedding`: the smoothness and the differential.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

variable {n N : ℕ} {P : PolarisedManifold n} {e : P.M → EuclideanSpace ℝ (Fin N)} {r : P.M → P.M}
  {ν : EuclideanSpace ℝ (Fin N)} {c : ℝ} {σ : P.M}

/-- **A map that moves the points of an embedded manifold along lines** is smooth near its fixed
points, and so is its differential. -/
theorem contMDiffAt_of_embedding (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hinj : Injective e) (hde : ∀ x, Injective (differentialAt e x)) (hσ : ⟪ν, e σ⟫ = 0)
    (hr : ∀ᶠ x in 𝓝 σ, e (r x) = e x - (c * ⟪ν, e x⟫) • ν) :
    r σ = σ ∧ ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r σ ∧ ∀ v,
      differentialAt e σ (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) r σ v) =
        differentialAt e σ v - (c * ⟪ν, differentialAt e σ v⟫) • ν := by
  set I := 𝓡∂ (n + 1)
  have hrσ : r σ = σ := hinj (by rw [hr.self_of_nhds, hσ, mul_zero, zero_smul, sub_zero])
  let S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ _ - (c • innerSL ℝ ν).smulRight ν
  have hS : ∀ v, S v = v - (c * ⟪ν, v⟫) • ν := fun v => rfl
  obtain ⟨U, hU, hUo, hσU⟩ := eventually_nhds_iff.1 hr
  let U' : TopologicalSpace.Opens P.M := ⟨U, hUo⟩
  have hs : ContMDiff I I ∞ fun x : U' => r x :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv he hinj hde
      ((S.contMDiff.comp he).comp contMDiff_subtype_val) fun x => hU x x.2
  have hr' : ContMDiffAt I I ∞ r σ := contMDiffAt_subtype_iff.1 (hs ⟨σ, hσU⟩)
  refine ⟨hrσ, hr', fun v => ?_⟩
  have hed : ∀ x, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x := fun x =>
    he.mdifferentiableAt (by simp)
  have h1 := DFunLike.congr_fun (Manifold.mvfderiv_comp_mfderiv (f := r) (hed (r σ))
    (hr'.mdifferentiableAt (by simp))) v
  have h2 := DFunLike.congr_fun (Manifold.mvfderiv_clm_comp S (hed σ)) v
  have h3 : mvfderiv I (e ∘ r) σ v = mvfderiv I (fun x => S (e x)) σ v := by
    have h : e ∘ r =ᶠ[𝓝 σ] fun x => S (e x) := hr
    rw [mvfderiv, h.mfderiv_eq]
    rfl
  have h4 : ∀ x, x = σ → ∀ u, mvfderiv I e x u = differentialAt e σ u := by
    rintro _ rfl u
    rfl
  exact (h4 _ hrσ _).symm.trans (h1.symm.trans (h3.trans h2))

end StatementNotions
