/-
The Reeb field of a contact form is smooth.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold3.ReebField.Basic

/-!
# The Reeb field is smooth

For a contact form `α` the map `u ↦ α(u) α + dα(u, ·)` from vectors to covectors is bijective at
every point, and it sends the Reeb vector to `α`.

## Main results

* `Manifold3.Reeb.contMDiff_reebField`: the Reeb field is smooth.
-/

open Set Module ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.Reeb

universe u

/-- The map `u ↦ a(u) a + η(u, ·)` from vectors to covectors. -/
def formOperator (a : E3 [⋀^Fin 1]→L[ℝ] ℝ) (η : E3 [⋀^Fin 2]→L[ℝ] ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (linearForm a).smulRight (linearForm a) + bilinearForm η

theorem formOperator_apply (a : E3 [⋀^Fin 1]→L[ℝ] ℝ) (η : E3 [⋀^Fin 2]→L[ℝ] ℝ) (u v : E3) :
    formOperator a η u v = a (fun _ => u) * a (fun _ => v) + η ![u, v] :=
  congrArg (a (fun _ => u) * a (fun _ => v) + ·) (bilinearForm_apply η u v)

theorem contDiffAt_formOperator {F : E3 → E3 [⋀^Fin 1]→L[ℝ] ℝ} {G : E3 → E3 [⋀^Fin 2]→L[ℝ] ℝ}
    {z : E3} (hF : ContDiffAt ℝ ∞ F z) (hG : ContDiffAt ℝ ∞ G z) :
    ContDiffAt ℝ ∞ (fun y => formOperator (F y) (G y)) z := by
  have h : ContDiffAt ℝ ∞ (fun y => linearForm (F y)) z :=
    linearForm.contDiff.contDiffAt.comp z hF
  have h' : ContDiff ℝ ∞ bilinearForm :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E3 [⋀^Fin 2]→L[ℝ] ℝ) (F := E3 →L[ℝ] E3 →L[ℝ] ℝ) _
  exact (h.smulRight h).add (h'.contDiffAt.comp z hG)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

theorem isInvertible_formOperator (hα : IsContactForm o α) (x : M) :
    (formOperator (α x) (Manifold.extDeriv (𝓡 3) α x)).IsInvertible := by
  have hi : Function.Injective (formOperator (α x) (Manifold.extDeriv (𝓡 3) α x)) := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    obtain ⟨Ω, b, hb, hΩ⟩ := exists_wedge hα x
    have h (v : E3) : α x (fun _ => u) * α x (fun _ => v) +
        Manifold.extDeriv (𝓡 3) α x ![u, v] = 0 :=
      (formOperator_apply _ _ u v).symm.trans (congrArg (fun f => f v) hu)
    have h₀ : α x (fun _ => u) = 0 := by
      have h₁ : Manifold.extDeriv (𝓡 3) α x ![u, u] = 0 :=
        (Manifold.extDeriv (𝓡 3) α x).map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
      have := h u
      rwa [h₁, add_zero, mul_self_eq_zero] at this
    refine eq_zero_of_wedge_ne_zero _ _ Ω hΩ b hb.ne' u h₀ fun w => ?_
    have := h w
    rwa [h₀, zero_mul, zero_add] at this
  have hf : finrank ℝ E3 = finrank ℝ (E3 →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans LinearMap.toContinuousLinearMap.finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi hf).toContinuousLinearEquiv, rfl⟩

/-- **The Reeb field of a contact form is smooth.** -/
theorem contMDiff_reebField (hα : IsContactForm o α) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, field hα x⟩ : TangentBundle (𝓡 3) M) := by
  intro x₀
  refine (Bundle.contMDiffAt_section x₀).2 ?_
  obtain ⟨z, hz⟩ : ∃ z, extChartAt (𝓡 3) x₀ x₀ = z := ⟨_, rfl⟩
  have hT : (extChartAt (𝓡 3) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds (hz ▸ mem_extChartAt_target x₀)
  let A := Manifold.formInChartB (𝓡 3) x₀ α
  let D := Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α)
  have hA : ContDiffAt ℝ ∞ A z := (hα.1 x₀).contDiffAt hT
  have hL := contDiffAt_formOperator hA ((hα.1.extDeriv x₀).contDiffAt hT)
  have h₀ : (formOperator (A z) (D z)).IsInvertible := by
    have h := isInvertible_formOperator hα x₀
    have e₁ : A z = α x₀ :=
      ContinuousAlternatingMap.ext fun v => hz ▸ Manifold.formInChart_self x₀ α v
    have e₂ : D z = Manifold.extDeriv (𝓡 3) α x₀ :=
      ContinuousAlternatingMap.ext fun v => hz ▸ Manifold.formInChart_self x₀ _ v
    rwa [e₁, e₂]
  have hA' : ContDiffAt ℝ ∞ (fun y => linearForm (A y)) z :=
    linearForm.contDiff.contDiffAt.comp _ hA
  have hI : ContDiffAt ℝ ∞ (fun y => (formOperator (A y) (D y)).inverse) z :=
    ContDiffAt.comp (g := ContinuousLinearMap.inverse) _ h₀.contDiffAt_map_inverse hL
  refine (ContMDiffAt.comp x₀ (hz ▸ (hI.clm_apply hA').contMDiffAt)
    contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  have hn : ∀ᶠ y in 𝓝 z, (formOperator (A y) (D y)).IsInvertible := by
    obtain ⟨e, he⟩ := h₀
    have h := e.nhds
    rw [he] at h
    exact hL.continuousAt.eventually (p := ContinuousLinearMap.IsInvertible) h
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀,
    (continuousAt_extChartAt (I := 𝓡 3) x₀).eventually (hz ▸ hn)] with x hx hy
  have hc (k : ℕ) (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E3) :
      Manifold.formInChartB (𝓡 3) x₀ η (extChartAt (𝓡 3) x₀ x) v =
        η x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i) := by
    rw [Manifold.formInChart_apply, (extChartAt (𝓡 3) x₀).left_inv hx]
  let R : E3 := tangentCoordChange (𝓡 3) x x₀ x (field hα x)
  have hR : tangentCoordChange (𝓡 3) x₀ x x R = field hα x :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source x))
  have hf := (existsUnique_isReebVector hα x).choose_spec.1
  refine (hy.inverse_apply_eq.2 (ContinuousLinearMap.ext fun v => ?_)).symm
  have e₁ : A (extChartAt (𝓡 3) x₀ x) (fun _ => R) = 1 :=
    (hc 1 α _).trans ((congrArg (fun w => α x fun _ => w) hR).trans hf.1)
  have e₂ : D (extChartAt (𝓡 3) x₀ x) ![R, v] = 0 := by
    refine (hc 2 _ _).trans (Eq.trans (congrArg _ (funext fun i => ?_))
      (hf.2 (tangentCoordChange (𝓡 3) x₀ x x v)))
    fin_cases i
    · exact hR
    · rfl
  refine Eq.trans ?_ (formOperator_apply _ _ R v).symm
  rw [e₁, e₂, one_mul, add_zero]
  rfl

end Manifold3.Reeb
