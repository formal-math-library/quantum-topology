/-
Real-analytic diffeomorphisms of positive orthants as diffeomorphisms of manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Teichmuller.PositiveDiffeomorphism
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Diffeomorphisms of positive orthants

## Main results

* `Teichmuller.isPositiveAnalyticDiffeomorphism_iff_exists_diffeomorph`: they are the real-analytic
  diffeomorphisms between the open subsets `{u | ∀ c, 0 < u c}`.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Teichmuller

variable {σ τ : Type*} [iσ : Fintype σ] [iτ : Fintype τ]

/-- The open positive orthant. -/
def orthant (σ : Type*) [Finite σ] : Opens (σ → ℝ) :=
  ⟨{u | ∀ c, 0 < u c}, by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun c => isOpen_lt continuous_const (continuous_apply c)⟩

/-- A map between the open orthants is analytic exactly when it is so as a map of manifolds. -/
theorem isPositiveAnalytic_iff {F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}}
    {e : orthant σ → orthant τ}
    (he : ∀ f : σ → {r : ℝ // 0 < r}, (e ⟨fun c => f c, fun c => (f c).2⟩ : τ → ℝ) =
      fun c => (F f c : ℝ)) :
    IsPositiveAnalytic F ↔ ContMDiff 𝓘(ℝ, σ → ℝ) 𝓘(ℝ, τ → ℝ) ω e := by
  have hO := (orthant σ).isOpen
  rw [Manifold.contMDiff_opens_iff]
  constructor
  · rintro ⟨G, hG, hGF⟩
    have h1 : ∀ u : orthant σ, (e u : τ → ℝ) = G u := fun u =>
      (he fun c => ⟨u.1 c, u.2 c⟩).trans (hGF _).symm
    rw [funext h1]
    exact (hG.contDiffOn hO.uniqueDiffOn).contMDiffOn.comp_contMDiff contMDiff_subtype_val
      fun u => u.2
  · classical
    intro h
    let G : (σ → ℝ) → τ → ℝ := fun u => if hu : u ∈ orthant σ then e ⟨u, hu⟩ else 0
    have h1 : ∀ u : orthant σ, G u = e u := fun u => dif_pos u.2
    refine ⟨G, fun u hu => ?_, fun f => ?_⟩
    · rw [← funext h1] at h
      exact (contMDiffAt_subtype_iff.1 (h ⟨u, hu⟩)).contDiffAt.analyticAt
    · exact (h1 ⟨_, fun c => (f c).2⟩).trans (he f)

/-- **Diffeomorphisms of positive orthants.**  They are the real-analytic diffeomorphisms between
the orthants as open submanifolds of `ℝ^σ` and `ℝ^τ`. -/
theorem isPositiveAnalyticDiffeomorphism_iff_exists_diffeomorph
    {F : (σ → {r : ℝ // 0 < r}) → τ → {r : ℝ // 0 < r}} :
    IsPositiveAnalyticDiffeomorphism F ↔
      ∃ e : Diffeomorph 𝓘(ℝ, σ → ℝ) 𝓘(ℝ, τ → ℝ) (orthant σ) (orthant τ) ω,
        ∀ f c, (e ⟨fun c => f c, fun c => (f c).2⟩ : τ → ℝ) c = F f c := by
  constructor
  · rintro ⟨i, j, F', hl, hr, hF, hF'⟩
    obtain rfl : i = iσ := Subsingleton.elim _ _
    obtain rfl : j = iτ := Subsingleton.elim _ _
    exact ⟨{ toFun := fun u => ⟨fun c => F (fun c => ⟨u.1 c, u.2 c⟩) c, fun c => (F _ c).2⟩
             invFun := fun u => ⟨fun c => F' (fun c => ⟨u.1 c, u.2 c⟩) c, fun c => (F' _ c).2⟩
             left_inv := fun u => Subtype.ext (funext fun c =>
               congrArg Subtype.val (congrFun (hl fun c => ⟨u.1 c, u.2 c⟩) c))
             right_inv := fun u => Subtype.ext (funext fun c =>
               congrArg Subtype.val (congrFun (hr fun c => ⟨u.1 c, u.2 c⟩) c))
             contMDiff_toFun := (isPositiveAnalytic_iff fun _ => rfl).1 hF
             contMDiff_invFun := (isPositiveAnalytic_iff fun _ => rfl).1 hF' }, fun _ _ => rfl⟩
  · rintro ⟨e, he⟩
    have he' : ∀ f, e ⟨fun c => f c, fun c => (f c).2⟩ = ⟨fun c => F f c, fun c => (F f c).2⟩ :=
      fun f => Subtype.ext (funext (he f))
    let F' : (τ → {r : ℝ // 0 < r}) → σ → {r : ℝ // 0 < r} := fun g c =>
      ⟨(e.symm ⟨fun c => g c, fun c => (g c).2⟩).1 c, (e.symm _).2 c⟩
    refine ⟨inferInstance, inferInstance, F', fun f => funext fun c => Subtype.ext ?_,
      fun g => funext fun c => Subtype.ext ?_, (isPositiveAnalytic_iff fun f => funext (he f)).2
        e.contMDiff_toFun, (isPositiveAnalytic_iff fun _ => rfl).2 e.contMDiff_invFun⟩
    · change (e.symm ⟨fun c => F f c, fun c => (F f c).2⟩).1 c = f c
      rw [← he' f, e.symm_apply_apply]
    · rw [← he (F' g) c]
      change (e (e.symm ⟨fun c => g c, fun c => (g c).2⟩)).1 c = g c
      rw [e.apply_symm_apply]

end Teichmuller
