/-
The operators of a cobordism without ends in a flat chart.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.TopologicalTheories.Excision.FlatChart
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexField

/-!
# Cobordisms without ends

Without ends there is no perturbation, and the linearised operator is given by its formula on all
1-forms of class `C¹`.  In a flat chart at the product connection it is the divergence and the
self-dual part of the exterior derivative.  With the standard complex structure it is complex
linear once the 2-form is doubled, so that the deformed operators agree with it.

## Main results

* `FarTopology.Excision.ClosedCobordism.linearised_eq`: the formula.
* `FarTopology.Excision.ClosedCobordism.isLinearOn`: the operator is linear on the Sobolev spaces.
* `FarTopology.Excision.ClosedCobordism.linearised_flat`,
  `FarTopology.Excision.ClosedCobordism.deformed_flat`: the operators.
-/

noncomputable section

namespace FarTopology.Excision.ClosedCobordism

open scoped Manifold ContDiff
open Set
open InstantonWeb InstantonWeb.FlatModel
open FlatChart

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ}
  {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
  {φ₄ : AddSubgroup (signClasses W)} (X : CobordismData a b left right S₄ w₄ φ₄)
  [IsEmpty L.Y] [IsEmpty L'.Y] (α : MarkedConnection a.atlas univ L.curve)
  (β : MarkedConnection b.atlas univ L'.curve) (c : MarkedConnection X.atlas univ w₄)

/-- Without ends there is no perturbation. -/
theorem perturb_eq_zero (B : FrameOneForm X.atlas) : X.perturb α β c B = 0 := by
  rw [CobordismData.perturb, CobordismData.endsPerturbation, endsForm_eq_zero]
  split <;> rfl

/-- Without ends the linearised operator is given by its formula on 1-forms of class `C¹`. -/
theorem linearised_eq {u : FrameOneForm X.atlas} (hu : IsC1 c.bundle u) :
    X.linearised α β c u =
      CobordismData.linearised.operator X.metric c.form (fun _ => 0) u := by
  have h0 : X.perturb α β c = fun _ => 0 := funext (perturb_eq_zero X α β c)
  rw [CobordismData.linearised, h0]
  exact extendForms_eq_self (fun φ hφ h => tendsto_operator hφ h c.form) hu

omit [IsEmpty L.Y] [IsEmpty L'.Y] in
/-- Maps that respect the sums `u + r v` are linear. -/
theorem isLinearMap_of_add_smul {U T : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {f : U → T} (h : ∀ (u v : U) (r : ℝ), f (u + r • v) = f u + r • f v) :
    IsLinearMap ℝ f := by
  have h0 : f 0 = 0 := by simpa using h 0 0 1
  exact ⟨fun u v => by simpa using h u v 1, fun r u => by simpa [h0] using h 0 u r⟩

/-- Without ends the linearised operator is linear on the Sobolev spaces. -/
theorem isLinearOn (ε : ℝ) :
    SingularInstanton.IsLinearOn (X.linearised α β c) (X.variations c ε) (X.values c ε) := by
  obtain ⟨E, hE⟩ := exists_submodule_weightedForms X.leftEnd X.rightEnd ε c.bundle
  have hC : ∀ u : E, IsC1 c.bundle u := fun u =>
    isC1_of_mem_weightedForms (hE.subset u.2)
  have key : ∀ (u v : E) (r : ℝ), X.linearised α β c (u + r • v : E) =
      X.linearised α β c u + r • X.linearised α β c v := fun u v r => by
    rw [linearised_eq X α β c (hC _), linearised_eq X α β c (hC u), linearised_eq X α β c (hC v)]
    exact operator_add_smul c.form (hC u).differentiableAt (hC v).differentiableAt r
  exact ⟨⟨E, hE, isLinearMap_of_add_smul key⟩, exists_submodule_weightedValues _ _ ε _⟩

variable {i : X.atlas.Index} {z : Coord 4} (hz : z ∈ X.atlas.domain i)
  (hg : ∀ y, X.metric.gram i y = 1) (hc : c.form i z = 0)
include hz hg hc

/-- In a flat chart the linearised operator gives the divergence and, on `dx₀ ∧ dx₁`, half the sum
of the components `01` and `23` of the exterior derivative. -/
theorem linearised_flat {u : FrameOneForm X.atlas} (hu : IsC1 c.bundle u) :
    (X.linearised α β c u).1 i z = ∑ μ, pderiv μ (fun y => u i y μ) z ∧
      (X.linearised α β c u).2 i z 0 1 = (2 : ℝ)⁻¹ •
        (pderiv 0 (fun y => u i y 1) z - pderiv 1 (fun y => u i y 0) z +
          (pderiv 2 (fun y => u i y 3) z - pderiv 3 (fun y => u i y 2) z)) := by
  have ha : ∀ μ ν, covCurl c.form u i z ν μ = -covCurl c.form u i z μ ν := fun μ ν => by
    rw [covCurl_flat hc, covCurl_flat hc, neg_sub]
  rw [linearised_eq X α β c hu]
  refine ⟨?_, ?_⟩
  · simp [CobordismData.linearised.operator, hz, covAdjoint_flat hg hc]
  · simp only [CobordismData.linearised.operator, if_pos hz, (selfDual_flat (hg z) _ ha).1,
      covCurl_flat hc]
    simp

/-- With the standard complex structure the deformed operator agrees with the linearised one on
the function and, doubled, on `dx₀ ∧ dx₁`, whatever the switch. -/
theorem deformed_flat (hJ : ∀ y, X.complexField.toFun i y = flatJ) (s : W → ℝ)
    {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u) :
    (X.deformed α β c s u).1 i z = (X.linearised α β c u).1 i z ∧
      (X.deformed α β c s u).2 i z 0 1 = (2 : ℝ) • (X.linearised α β c u).2 i z 0 1 := by
  set v := X.complexField.oneFormI u with hv
  have ha : ∀ μ ν, covCurl c.form v i z ν μ = -covCurl c.form v i z μ ν := fun μ ν => by
    rw [covCurl_flat hc, covCurl_flat hc, neg_sub]
  have hvs : IsC1 c.bundle v :=
    .of_isOneForm (GaugeAnalysis.ComplexField.isOneForm_oneFormI X.complexField hu)
  have hs : ∀ μ ν, (CobordismData.deformed.doubled (X.linearised α β c v)).2 i z μ ν =
      (2 : ℝ) • selfDual X.metric (covCurl c.form v) i z μ ν := fun μ ν => by
    rw [linearised_eq X α β c hvs]
    simp [CobordismData.deformed.doubled, CobordismData.linearised.operator, hz]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := selfDual_flat (hg z) _ ha
  obtain ⟨l₁, l₂⟩ := linearised_flat X α β c hz hg hc (.of_isOneForm hu)
  obtain ⟨k₁, -⟩ := linearised_flat X α β c hz hg hc hvs
  have f : ∀ μ, (fun y => v i y μ) =
      ![fun y => -u i y 1, fun y => u i y 0, fun y => -u i y 3, fun y => u i y 2] μ := fun μ =>
    funext fun y => by
      obtain ⟨o₀, o₁, o₂, o₃⟩ := oneFormI_flat (hJ y) u
      fin_cases μ <;> simp [hv, o₀, o₁, o₂, o₃]
  have hn : ∀ (μ ν : Fin 4), pderiv μ (fun y => -u i y ν) z = -pderiv μ (fun y => u i y ν) z :=
    fun μ ν => by simp [pderiv]
  obtain ⟨w₁, w₂⟩ := valueI_flat (hJ z) (hg z)
    (CobordismData.deformed.doubled (X.linearised α β c v))
  have d₁ : ∀ w : FrameZeroForm X.atlas × FrameTwoForm X.atlas,
      (CobordismData.deformed.doubled w).1 i z = w.1 i z := fun _ => rfl
  have d₂ : (CobordismData.deformed.doubled (X.linearised α β c u)).2 i z 0 1 =
      (2 : ℝ) • (X.linearised α β c u).2 i z 0 1 := rfl
  simp only [CobordismData.deformed, ← hv, w₁, w₂, hs, d₁, d₂, e₁, e₂, e₃, e₄, e₅, e₆, k₁, l₁, l₂,
    covCurl_flat hc, f, Fin.sum_univ_four]
  simp [hn]
  constructor <;> module

end FarTopology.Excision.ClosedCobordism

end
