/-
The primitive of a change of the propagator by products of forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.StateSymmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.Contraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.StateWindow
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateDegree

/-!
# The contraction of pairs of test coordinates as a primitive

The contraction of pairs of test coordinates is a formal functional, symmetric in the letters of
the composite fields, of degree `-1`, and its powers of `ħ` lie in those of the graphs on the lists
with the two coordinates in front.

## Main definitions

* `QuantisationTheory.BVBFV.contractionWindow`: these powers.

## Main results

* `QuantisationTheory.BVBFV.contraction_properties`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type}

/-- A formal functional with fixed entries in front is one of the variables without test
coordinates. -/
theorem comp_includeResidual_mem_formalFunctionals
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (pre₀ : List ((withTests W inA hp β).variables ι).Point) :
    (fun l => f (pre₀ ++ l.map (includeResidual W inA hp β))) ∈
      formalFunctionals (W.gaugeData.variables ι) StateRing := by
  obtain ⟨h₁, h₂, h₃⟩ := hf
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    simp only [List.map_append, List.map_cons, ← List.append_assoc]
  · rcases i with ⟨d, j, r⟩ | d
    · exact h₁ (pre₀ ++ pre.map (includeResidual W inA hp β))
        (post.map (includeResidual W inA hp β)) (Sum.inl (d, j, Sum.inl r)) v v'
    · exact h₁ (pre₀ ++ pre.map (includeResidual W inA hp β))
        (post.map (includeResidual W inA hp β)) (Sum.inr d) v v'
  · rcases i with ⟨d, j, r⟩ | d
    · exact h₂ (pre₀ ++ pre.map (includeResidual W inA hp β))
        (post.map (includeResidual W inA hp β)) (Sum.inl (d, j, Sum.inl r)) c v
    · exact h₂ (pre₀ ++ pre.map (includeResidual W inA hp β))
        (post.map (includeResidual W inA hp β)) (Sum.inr d) c v
  · rw [h₃ (pre₀ ++ pre.map (includeResidual W inA hp β))
        (post.map (includeResidual W inA hp β)), degree_includeResidual, degree_includeResidual]

/-- The degree of a list is kept with test coordinates. -/
theorem listDegree_map_includeResidual (l : List (W.gaugeData.variables ι).Point) :
    ((withTests W inA hp β).variables ι).listDegree (l.map (includeResidual W inA hp β)) =
      (W.gaugeData.variables ι).listDegree l := by
  simp only [GradedSpace.listDegree, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => degree_includeResidual W x)

variable {S : Type} [Fintype S] {pa pb : S → ℕ} (hpq : ∀ s, pa s + pb s + 1 = n)
  (a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ)
  (b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ)
  [Fintype ι] (V : Interaction n P.M ι)

open Classical in
/-- The powers of `ħ` of the contraction. -/
def contractionWindow (l : List (W.gaugeData.variables ι).Point) (K : ℕ) : Finset ℤ :=
  Finset.univ.biUnion fun js : ι × S =>
    stateWindow V (pairTests W hpq a b)
      (pairList (liftList W hpq a b l) js.1 (leftTest W hpq a b js.2 false)
        (rightTest W hpq a b js.2 false)) K

variable {a b} (ha : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s))
  (hb : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s))

include ha hb

/-- **The contraction is a primitive**: formal, symmetric in the letters, of degree `-1`, with its
powers of `ħ` in its window. -/
theorem contraction_properties :
    contraction W hpq a b V ∈ formalFunctionals (W.gaugeData.variables ι) StateRing ∧
      IsWordSymmetric W.gaugeData (contraction W hpq a b V) ∧
      HasDegree (-1) (contraction W hpq a b V) ∧
      HasWindow (contractionWindow W hpq a b V) (contraction W hpq a b V) := by
  have hG := isStokesGaugeData_withTests W (inA := Sum.isRight) (hp := pairBound hpq)
    (isSmoothForm_pairTestForms a b ha hb)
  have hψ : feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation ∈
      formalFunctionals ((pairTests W hpq a b).variables ι) StateRing :=
    feynmanState_mem_formalFunctionals hG.deg_le (hG.feynmanStateConverges V)
  refine ⟨?_, fun pre post c u v x y q α => ?_, fun l hl => ?_, fun l K e he => ?_⟩
  · rw [show contraction W hpq a b V = ∑ j, ∑ s, ((((pa s : ℤ) + 1).negOnePow : ℤ) : StateRing) •
        fun l => feynmanState V (pairTests W hpq a b) P.orientation P.boundaryOrientation
          (pairList (liftList W hpq a b l) j (leftTest W hpq a b s false)
            (rightTest W hpq a b s false)) by
      funext l; simp [contraction, Finset.sum_apply]]
    exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (comp_includeResidual_mem_formalFunctionals W hψ
        [residualPoint _ false j (rightTest W hpq a b s false),
          residualPoint _ true j (leftTest W hpq a b s false)])
  · simp only [contraction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_left_comm]
    refine congrArg (_ * ·) ?_
    simp only [pairList, liftList, List.map_append, List.map_cons]
    exact isWordSymmetric_feynmanState V (pairTests W hpq a b) hG.deg_le P.orientation
      P.boundaryOrientation (residualPoint _ false j (rightTest W hpq a b s false) ::
        residualPoint _ true j (leftTest W hpq a b s false) :: pre.map _) (post.map _) c u v x y q α
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_
    refine hasDegree_feynmanState P.orientation P.boundaryOrientation hG.deg_le _ fun h => hl ?_
    simp only [pairList, GradedSpace.listDegree, List.map_cons, List.sum_cons] at h
    rw [degree_rightTest W hpq a b j s, degree_leftTest W hpq a b j s] at h
    have := listDegree_map_includeResidual (inA := Sum.isRight) (hp := pairBound hpq)
      (β := pairTestForms a b) W l
    simp only [GradedSpace.listDegree] at this h ⊢
    rw [← this]
    linarith [h]
  · show IsLinearMap.mk' _ (isLinearMap_seriesCoefficient K e) (contraction W hpq a b V l) = 0
    simp only [contraction, map_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
    rw [← zsmul_eq_mul, map_zsmul, IsLinearMap.mk'_apply,
      seriesCoefficient_feynmanState_eq_zero fun h => he
        (Finset.mem_biUnion.2 ⟨(j, s), Finset.mem_univ _, h⟩), smul_zero]

end QuantisationTheory.BVBFV
