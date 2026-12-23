/-
Charts given by injective parametrisations of a set of points.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Charts from parametrisations

A set of points parametrised injectively by finitely many copies of `ℂ^d` is a space given by
charts as soon as the changes of parameter are holomorphic on open sets and every parametrisation
has a weight on the points, with compact support in it, such that the weights do not all vanish
at any point.  The transitions are the inverse parametrisations, so their laws hold by themselves,
and the weights divided by their sum are the bump functions.

* `HodgeRiemann.Parametrisation`: the parametrisations.
* `HodgeRiemann.Parametrisation.chartAtlas`: the charts they give.
* `HodgeRiemann.Parametrisation.apply_trans`: a transition keeps the point.
-/

open Set
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

/-- Finitely many injective parametrisations of points by `ℂ^d` with weights. -/
structure Parametrisation (ι : Type) [Fintype ι] (d : ℕ) (P : Type*) where
  /-- The point with given parameters. -/
  param : ι → (Fin d → ℂ) → P
  /-- The weight of a parametrisation at a point. -/
  weight : ι → P → ℝ
  injective : ∀ σ, Function.Injective (param σ)
  isOpen_preimage : ∀ σ τ, IsOpen (param σ ⁻¹' range (param τ))
  holomorphic : ∀ σ τ, ∃ g : (Fin d → ℂ) → (Fin d → ℂ),
    ContDiffOn ℂ ∞ g (param σ ⁻¹' range (param τ)) ∧
      ∀ z ∈ param σ ⁻¹' range (param τ), param τ (g z) = param σ z
  weight_nonneg : ∀ σ p, 0 ≤ weight σ p
  weight_smooth : ∀ σ τ, ContDiff ℝ ∞ fun z => weight σ (param τ z)
  exists_weight_pos : ∀ τ z, ∃ σ, 0 < weight σ (param τ z)
  weight_compact : ∀ σ, HasCompactSupport fun z => weight σ (param σ z)
  tsupport_weight : ∀ σ τ, tsupport (fun z => weight σ (param τ z)) ⊆ param τ ⁻¹' range (param σ)

namespace Parametrisation

variable {ι : Type} [Fintype ι] {d : ℕ} {P : Type*} (A : Parametrisation ι d P)

/-- The parameters of the point of `z` in another parametrisation. -/
def change (σ τ : ι) (z : Fin d → ℂ) : Fin d → ℂ :=
  Function.invFun (A.param τ) (A.param σ z)

theorem param_change {σ τ : ι} {z : Fin d → ℂ} (hz : A.param σ z ∈ range (A.param τ)) :
    A.param τ (A.change σ τ z) = A.param σ z :=
  Function.invFun_eq hz

theorem total_weight_pos (τ : ι) (z : Fin d → ℂ) : 0 < ∑ σ, A.weight σ (A.param τ z) :=
  Finset.sum_pos' (fun σ _ => A.weight_nonneg σ _)
    (let ⟨σ, hσ⟩ := A.exists_weight_pos τ z; ⟨σ, Finset.mem_univ σ, hσ⟩)

/-- The charts given by the parametrisations. -/
def chartAtlas : ChartAtlas ι d where
  dom σ τ := A.param σ ⁻¹' range (A.param τ)
  trans := A.change
  bump σ τ z := A.weight σ (A.param τ z) / ∑ υ, A.weight υ (A.param τ z)
  isOpen_dom := A.isOpen_preimage
  dom_self _ := eq_univ_of_forall fun z => mem_range_self z
  trans_self σ z := Function.leftInverse_invFun (A.injective σ) z
  mapsTo σ τ z hz := ⟨z, (A.param_change hz).symm⟩
  inverse σ τ z hz := by
    rw [change, A.param_change hz]
    exact Function.leftInverse_invFun (A.injective σ) z
  cocycle σ τ υ z hτ hυ := by
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, A.param_change hτ]
      exact hυ
    · rw [change, A.param_change hτ, change]
  holomorphic σ τ := by
    obtain ⟨g, hg, hgz⟩ := A.holomorphic σ τ
    refine hg.congr fun z hz => ?_
    rw [change, ← hgz z hz]
    exact Function.leftInverse_invFun (A.injective τ) (g z)
  bump_smooth σ τ := (A.weight_smooth σ τ).div (ContDiff.sum fun υ _ => A.weight_smooth υ τ)
    fun z => (A.total_weight_pos τ z).ne'
  bump_nonneg σ τ z := div_nonneg (A.weight_nonneg _ _) (A.total_weight_pos τ z).le
  bump_trans σ τ υ z hz := by rw [A.param_change hz]
  sum_bump τ z := by rw [← Finset.sum_div, div_self (A.total_weight_pos τ z).ne']
  bump_compact σ := (A.weight_compact σ).mono fun z hz => (div_ne_zero_iff.1 hz).1
  tsupport_bump σ τ :=
    (closure_mono fun z hz => (div_ne_zero_iff.1 hz).1).trans (A.tsupport_weight σ τ)

/-- A transition keeps the point. -/
theorem apply_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ A.chartAtlas.dom σ τ) :
    A.param τ (A.chartAtlas.trans σ τ z) = A.param σ z :=
  A.param_change hz

end Parametrisation

end HodgeRiemann
