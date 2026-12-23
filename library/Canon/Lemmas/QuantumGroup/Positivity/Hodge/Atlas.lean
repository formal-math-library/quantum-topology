/-
Spaces given by charts on `ℂ^d` and their global forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Form
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Charts, global forms and their integrals

A compact complex manifold is given here by finitely many charts, all equal to `ℂ^d`, the
transition maps on open sets, and a partition of unity with compact supports in the charts.  A
global form is a family of smooth fields of forms that the transitions respect; its integral is
the sum over the charts of the integrals of the products with the bump functions.

* `HodgeRiemann.ChartAtlas`: the charts.
* `HodgeRiemann.ChartAtlas.globalForms`: the algebra of global forms.
* `HodgeRiemann.ChartAtlas.extD`: the exterior derivative, chart by chart.
* `HodgeRiemann.ChartAtlas.integral`: the integral.
* `HodgeRiemann.ChartAtlas.IsKahler`: closed positive global forms of degree two.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace HodgeRiemann

/-- Finitely many charts `ℂ^d` with holomorphic transitions and a partition of unity. -/
structure ChartAtlas (ι : Type) [Fintype ι] (d : ℕ) where
  /-- The part of the chart `σ` that lies in the chart `τ`. -/
  dom : ι → ι → Set (Fin d → ℂ)
  /-- The transition from the chart `σ` to the chart `τ`. -/
  trans : ι → ι → (Fin d → ℂ) → (Fin d → ℂ)
  /-- The bump function of the chart `σ`, read in the chart `τ`. -/
  bump : ι → ι → (Fin d → ℂ) → ℝ
  isOpen_dom : ∀ σ τ, IsOpen (dom σ τ)
  dom_self : ∀ σ, dom σ σ = Set.univ
  trans_self : ∀ σ z, trans σ σ z = z
  mapsTo : ∀ σ τ, Set.MapsTo (trans σ τ) (dom σ τ) (dom τ σ)
  inverse : ∀ σ τ, ∀ z ∈ dom σ τ, trans τ σ (trans σ τ z) = z
  cocycle : ∀ σ τ υ, ∀ z ∈ dom σ τ, z ∈ dom σ υ →
    trans σ τ z ∈ dom τ υ ∧ trans τ υ (trans σ τ z) = trans σ υ z
  holomorphic : ∀ σ τ, ContDiffOn ℂ ∞ (trans σ τ) (dom σ τ)
  bump_smooth : ∀ σ τ, ContDiff ℝ ∞ (bump σ τ)
  bump_nonneg : ∀ σ τ z, 0 ≤ bump σ τ z
  bump_trans : ∀ σ τ υ, ∀ z ∈ dom τ υ, bump σ υ (trans τ υ z) = bump σ τ z
  sum_bump : ∀ τ z, ∑ σ, bump σ τ z = 1
  bump_compact : ∀ σ, HasCompactSupport (bump σ σ)
  tsupport_bump : ∀ σ τ, tsupport (bump σ τ) ⊆ dom τ σ

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- A family of fields of forms is global if it is smooth and the transitions respect it. -/
def IsGlobal (f : ι → (Fin d → ℂ) → Form d) : Prop :=
  (∀ σ, ContDiff ℝ ∞ (f σ)) ∧ ∀ σ τ, ∀ z ∈ X.dom σ τ,
    Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (f τ (X.trans σ τ z)) = f σ z

theorem contDiff_mul {n : WithTop ℕ∞} {f g : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n fun z => f z * g z :=
  ((LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Form d →ₗ[ℝ] Form d) ≃ₗ[ℝ] Form d →L[ℝ] Form d).toLinearMap
      ∘ₗ LinearMap.mul ℝ (Form d))).contDiff.comp hf).clm_apply hg

/-- The algebra of global forms. -/
def globalForms : Subalgebra ℝ (ι → (Fin d → ℂ) → Form d) where
  carrier := {f | X.IsGlobal f}
  mul_mem' ha hb := ⟨fun σ => contDiff_mul (ha.1 σ) (hb.1 σ), fun σ τ z hz => by
    change Form.pullback _ (_ * _) = _ * _
    rw [map_mul, ha.2 σ τ z hz, hb.2 σ τ z hz]⟩
  one_mem' := ⟨fun _ => contDiff_const, fun σ τ z hz => map_one _⟩
  add_mem' ha hb := ⟨fun σ => (ha.1 σ).add (hb.1 σ), fun σ τ z hz => by
    change Form.pullback _ (_ + _) = _ + _
    rw [map_add, ha.2 σ τ z hz, hb.2 σ τ z hz]⟩
  zero_mem' := ⟨fun _ => contDiff_const, fun σ τ z hz => map_zero _⟩
  algebraMap_mem' r := ⟨fun _ => contDiff_const, fun σ τ z hz => AlgHom.commutes _ r⟩

/-- The families of fields of forms of degree `k`. -/
def gr (k : ℕ) : Submodule ℝ (ι → (Fin d → ℂ) → Form d) where
  carrier := {f | ∀ σ z, f σ z ∈ Form.gr d k}
  add_mem' ha hb σ z := add_mem (ha σ z) (hb σ z)
  zero_mem' _ _ := zero_mem _
  smul_mem' r _ hf σ z := Submodule.smul_mem _ r (hf σ z)

/-- The exterior derivative, chart by chart. -/
def extD (f : ι → (Fin d → ℂ) → Form d) : ι → (Fin d → ℂ) → Form d :=
  fun σ => Form.extD (f σ)

/-- The integral of a family of fields of forms: that of its part of degree `2 d`. -/
def integral (f : ι → (Fin d → ℂ) → Form d) : ℝ :=
  ∑ σ, ∫ z, X.bump σ σ z * Form.top d (f σ z)

/-- A global form of degree two that is closed, invariant under `i` and positive on every pair
`v, i v`. -/
structure IsKahler (w : ι → (Fin d → ℂ) → Form d) : Prop where
  isGlobal : X.IsGlobal w
  mem_gr : w ∈ gr 2
  closed : extD w = 0
  invariant : ∀ σ z, Form.J d (w σ z) = w σ z
  positive : ∀ σ z (v : Fin d → ℂ), v ≠ 0 →
    0 < Form.top 1 (Form.pullback
      ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (w σ z))

end ChartAtlas

end HodgeRiemann
