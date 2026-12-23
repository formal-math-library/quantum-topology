/-
What the seam of a gluing contributes depends on the classes of the representatives alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamAction
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported

/-!
# The same bases for other gauge fixings

Bases of the cohomology of two pieces serve for every gauge fixing, with other representatives.
The differentials and the quadratic function of the seam and the fibre integrals over the residual
fields do not change with the representatives.

## Main results

* `StatementNotions.BVBFV.chiDifferential_transportedBases`,
  `StatementNotions.BVBFV.chiDualDifferential_transportedBases`: the differentials of the seam.
* `StatementNotions.BVBFV.seamQuadratic_transportedBases`: its quadratic function.
* `StatementNotions.BVBFV.isCompositeSeamPairing_transportedBases`: the pairing along the seam.
* `StatementNotions.BVBFV.isResidualPushforward_transportedBases`: the fibre integrals.
-/

open Manifold.BoundaryKernel
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}

/-- The integral over the seam sees the classes of the representatives alone. -/
theorem seamProduct_transportedBases (g₁' : GaugeFixing P₁) (g₂' : GaugeFixing P₂)
    (k : c₂.gaugeData.Res) (r : c₁.gaugeData.Res) :
    seamProduct G (transportedBases c₁ g₁') (transportedBases c₂ g₂') k r =
      seamProduct G c₁ c₂ k r :=
  (seamProduct_eq_classSeamPairing G (transportedBases c₁ g₁') (transportedBases c₂ g₂') k r).trans
    (seamProduct_eq_classSeamPairing G c₁ c₂ k r).symm

/-- The differential of the seam sees the classes of the representatives alone. -/
theorem chiDifferential_transportedBases (g₁' : GaugeFixing P₁) (g₂' : GaugeFixing P₂) :
    chiDifferential G (transportedBases c₁ g₁') (transportedBases c₂ g₂') =
      chiDifferential G c₁ c₂ := by
  funext R K
  rcases R with r | r <;> rcases K with k | k
  case inl.inr =>
    exact congrArg (fun x => if c₂.gaugeData.deg k = c₁.gaugeData.deg r + 1 then
      (-1 : ℝ) ^ (n + c₁.gaugeData.deg r + 1) * x else 0)
        (seamProduct_transportedBases (G := G) (c₁ := c₁) (c₂ := c₂) g₁' g₂' k r)
  all_goals rfl

/-- The dual differential of the seam sees the classes of the representatives alone. -/
theorem chiDualDifferential_transportedBases (g₁' : GaugeFixing P₁) (g₂' : GaugeFixing P₂) :
    chiDualDifferential G (transportedBases c₁ g₁') (transportedBases c₂ g₂') =
      chiDualDifferential G c₁ c₂ := by
  funext R K
  rcases R with r | r <;> rcases K with k | k
  case inr.inl =>
    exact congrArg (fun x => if c₁.gaugeData.deg k + 1 = c₂.gaugeData.deg r then x else 0)
      (seamProduct_transportedBases (G := G) (c₁ := c₁) (c₂ := c₂) g₁' g₂' r k)
  all_goals rfl

variable {g : GaugeFixing P} {c : ResidualBases g} {ι : Type}

/-- The basis vectors of the residual fields are classes. -/
theorem pairVector_transportedBases (k₁ : GaugeFixing P₁) (k₂ : GaugeFixing P₂)
    (y : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    pairVector (transportedBases c₁ k₁) (transportedBases c₂ k₂) y = pairVector c₁ c₂ y := by
  rcases y with ⟨_ | _, r | r⟩ <;> rfl

/-- The form of the seam in coordinates depends on the classes alone. -/
theorem seamMatrix_transportedBases (k₁ : GaugeFixing P₁) (k₂ : GaugeFixing P₂)
    (y y' : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    seamMatrix G (transportedBases c₁ k₁) (transportedBases c₂ k₂) y y' =
      seamMatrix G c₁ c₂ y y' := by
  unfold seamMatrix
  split_ifs
  · have h := fun y => pairVector_transportedBases (c₁ := c₁) (c₂ := c₂) k₁ k₂ y
    exact congrArg₂ (fun u v : Σ g, PairResidual P₁ P₂ g => G.seamBilin u.1 v.1 u.2 v.2) (h _) (h _)
  · rfl

/-- The quadratic function of the seam depends on the classes alone. -/
theorem seamQuadratic_transportedBases (k₁ : GaugeFixing P₁) (k₂ : GaugeFixing P₂) :
    seamQuadratic G (transportedBases c₁ k₁) (transportedBases c₂ k₂) (ι := ι) =
      seamQuadratic G c₁ c₂ := by
  funext l
  rcases l with _ | ⟨⟨y | a, x⟩, _ | ⟨⟨y' | a', x'⟩, _ | ⟨_, _⟩⟩⟩
  case cons.inl.cons.inl.nil =>
    exact congrArg (fun s : ℝ => constantCoefficient (Complex.I *
      ((show ℝ from x) * (show ℝ from x') * s : ℝ)) (-1))
        (seamMatrix_transportedBases (G := G) (c₁ := c₁) (c₂ := c₂) k₁ k₂ y y')
  all_goals rfl

variable [Fintype ι]

/-- The pairing along the seam does not see the representatives. -/
theorem isCompositeSeamPairing_transportedBases (k₁ : GaugeFixing P₁) (k₂ : GaugeFixing P₂)
    {Ψ₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {Ψ₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (h : IsCompositeSeamPairing G Ψ₁ Ψ₂ F) :
    IsCompositeSeamPairing (c₁ := transportedBases c₁ k₁) (c₂ := transportedBases c₂ k₂) G Ψ₁ Ψ₂
      F := by
  obtain ⟨hm, r₁, r₂, hr, hl⟩ := h
  refine ⟨hm, r₁, r₂, fun x => ?_, fun l => ?_⟩
  · have h := hr x
    rcases x with ⟨⟨_ | _, i, j | j⟩ | ⟨a, I, q⟩, v⟩ <;> exact h
  · obtain ⟨w, hw, h0, hsum⟩ := hl l
    exact ⟨w, fun s hs hsp => by
      have h := hw s hs hsp
      unfold IsCompositeSeamContraction IsSeamKernelB IsSeamKernelA at h ⊢
      exact h, h0, hsum⟩

/-- Fibre integrals over the residual fields depend on the classes alone. -/
theorem isResidualPushforward_transportedBases (k₁ : GaugeFixing P₁) (k₂ : GaugeFixing P₂)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (h : IsResidualPushforward G c₁ c₂ c F Ψ₀) :
    IsResidualPushforward G (transportedBases c₁ k₁) (transportedBases c₂ k₂) c F Ψ₀ := by
  obtain ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, h⟩ := h
  have hM : identificationMatrix (transportedBases c₁ k₁) (transportedBases c₂ k₂) c ι Φ =
      identificationMatrix c₁ c₂ c ι Φ := by
    funext x y
    rcases x with ⟨_ | _, i, p, j⟩ <;> rcases y with ⟨_ | _, i', ⟨p', j'⟩ | ⟨p', j'⟩⟩ <;> rfl
  refine ⟨b₁, b₂, b, Φ, hb₁, hb₂, hb, hΦ, ?_⟩
  rw [hM]
  exact h

end StatementNotions.BVBFV

end
