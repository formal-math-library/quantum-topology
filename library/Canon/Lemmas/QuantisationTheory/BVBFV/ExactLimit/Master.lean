/-
The equations of primitives are finite linear.
-/
import Canon.FieldTheory.BVBFV.GaugeEquivalence
import Canon.Lemmas.QuantisationTheory.BVBFV.ExactLimit.Coefficientwise

/-!
# The equations for a primitive

Every coefficient of `(ħ² Δ + Ω) ξ` uses finitely many coefficients of `ξ`, and so do the
conditions of a formal functional, of symmetry in the letters and of homogeneity.  So the equations
for a primitive pass to coefficientwise limits, although the primitives need not converge.

## Main definitions

* `QuantisationTheory.BVBFV.primitiveExpression`: the left sides of the equations.

## Main results

* `QuantisationTheory.BVBFV.isFiniteLinear_masterOperator`
* `QuantisationTheory.BVBFV.isFiniteLinear_primitiveExpression`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The derivation by the de Rham differential of the boundary fields is finite linear. -/
theorem isFiniteLinear_boundaryDeRhamAux (pre l : List (G.variables ι).Point) :
    IsFiniteLinear fun F => boundaryDeRhamAux G F pre l := by
  induction l generalizing pre with
  | nil => exact IsFiniteLinear.zero
  | cons x l ih =>
    exact ((IsFiniteLinear.listSum _ fun y _ => IsFiniteLinear.eval (pre ++ y :: l)).constMul _).add
      (ih (pre ++ [x]))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The unperturbed boundary operator is finite linear. -/
theorem isFiniteLinear_boundaryDeRhamOperator (l : List (G.variables ι).Point) :
    IsFiniteLinear fun F => boundaryDeRhamOperator G F l :=
  (isFiniteLinear_boundaryDeRhamAux G [] l).constMul _

variable [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The BV Laplacian is finite linear. -/
theorem isFiniteLinear_residualLaplacian (l : List (G.variables ι).Point) :
    IsFiniteLinear fun F => residualLaplacian G F l :=
  IsFiniteLinear.sum _ fun i _ => IsFiniteLinear.sum _ fun r _ =>
    (IsFiniteLinear.eval (residualPoint G false i r :: residualPoint G true i r :: l)).constMul _

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- The value after a collapse is finite linear; in dimension zero the finsum over points is not
treated. -/
theorem isFiniteLinear_collapsedValue (hn : n ≠ 0) (inA : Bool) (J : List ι) (q : ℕ)
    (σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (rest : List (G.variables ι).Point) :
    IsFiniteLinear fun F => collapsedValue G oN inA J q σ F rest := by
  by_cases hJ : J ≠ []
  · by_cases hσ : σ ∈ sideForms n N (bif inA then G.aPart else G.aPartᶜ) q
    · simp only [collapsedValue, dif_pos hJ, dif_pos hσ]
      exact IsFiniteLinear.eval _
    · simp only [collapsedValue, dif_pos hJ, dif_neg hσ]
      exact IsFiniteLinear.zero
  · simp only [collapsedValue, dif_neg hJ, if_neg hn]
    exact (IsFiniteLinear.eval rest).constMul _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- A term of the perturbed boundary operator is finite linear. -/
theorem isFiniteLinear_collapseTerm (hn : n ≠ 0) (k' : ℕ) (l : List (G.variables ι).Point) :
    IsFiniteLinear fun F => collapseTerm V G oN k' F l := by
  unfold collapseTerm
  exact IsFiniteLinear.sum _ fun inA _ => IsFiniteLinear.sum _ fun A _ =>
    IsFiniteLinear.sum _ fun τ _ => IsFiniteLinear.sum _ fun P _ =>
      (isFiniteLinear_collapsedValue G oN hn _ _ _ _ _).constMul _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The operator of the master equation is finite linear.** -/
theorem isFiniteLinear_masterOperator (hn : n ≠ 0) (l : List (G.variables ι).Point) :
    IsFiniteLinear fun F => masterOperator V G oN F l :=
  ((isFiniteLinear_residualLaplacian G l).constMul _).add
    ((isFiniteLinear_boundaryDeRhamOperator G l).add
      (IsFiniteLinear.mkSum (fun k => isFiniteLinear_collapseTerm V G oN hn k l) Finset.range
        fun K k => K - (k + 1)))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] [T2Space N] [CompactSpace N] in
/-- An equation between two finite linear expressions, as a difference equal to zero. -/
theorem isFiniteLinear_eval_sub_constMul (a b : List (G.variables ι).Point) (c : StateRing) :
    IsFiniteLinear fun F : List (G.variables ι).Point → StateRing => F a - c * F b :=
  (IsFiniteLinear.eval a).sub ((IsFiniteLinear.eval b).constMul c)

/-- The indices of the equations for a primitive: master equation, additivity, homogeneity in real
multiples, exchange of neighbours, exchange of letters, degree. -/
abbrev PrimitiveEquation : Type :=
  List (G.variables ι).Point ⊕
  (List (G.variables ι).Point × List (G.variables ι).Point ×
    (Σ i : (G.variables ι).Index, (G.variables ι).space i × (G.variables ι).space i)) ⊕
  (List (G.variables ι).Point × List (G.variables ι).Point × ℝ × (G.variables ι).Point) ⊕
  (List (G.variables ι).Point × List (G.variables ι).Point ×
    (G.variables ι).Point × (G.variables ι).Point) ⊕
  (List (G.variables ι).Point × List (G.variables ι).Point ×
    (List ι × List ι × ι × ι) × Σ p : Bool × ℕ,
      sideForms n N (bif p.1 then G.aPart else G.aPartᶜ) p.2) ⊕
  {l : List (G.variables ι).Point // (G.variables ι).listDegree l ≠ -1}

/-- The left side of an equation for a primitive.  Letters of a word are exchanged as in
`IsWordSymmetric`, with the sign of the fields inserted there, of degree `n - 1` for words of `𝔸` and
`1` for words of `𝔹`; this is not the sign of the letters, see `negOnePow_letters` in
`LetterExchange`. -/
def primitiveExpression : PrimitiveEquation (ι := ι) G →
    (List (G.variables ι).Point → StateRing) → StateRing
  | .inl l => fun F => masterOperator V G oN F l
  | .inr (.inl (pre, post, ⟨i, v, v'⟩)) => fun F =>
      F (pre ++ ⟨i, v + v'⟩ :: post) - (F (pre ++ ⟨i, v⟩ :: post) + F (pre ++ ⟨i, v'⟩ :: post))
  | .inr (.inr (.inl (pre, post, c, x))) => fun F =>
      F (pre ++ ⟨x.1, c • x.2⟩ :: post) - c • F (pre ++ x :: post)
  | .inr (.inr (.inr (.inl (pre, post, x, y)))) => fun F =>
      F (pre ++ x :: y :: post) -
        koszulSign StateRing ((G.variables ι).degree x.1) ((G.variables ι).degree y.1) *
          F (pre ++ y :: x :: post)
  | .inr (.inr (.inr (.inr (.inl (pre, post, (u, v, a, b), ⟨(inA, q), α⟩))))) => fun F =>
      F (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post) -
        koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
          F (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post)
  | .inr (.inr (.inr (.inr (.inr l)))) => fun F => F l.1

/-- Each left side is finite linear. -/
theorem isFiniteLinear_primitiveExpression (hn : n ≠ 0) :
    ∀ o, IsFiniteLinear (primitiveExpression V G oN o)
  | .inl l => isFiniteLinear_masterOperator V G oN hn l
  | .inr (.inl (_, _, ⟨_, _, _⟩)) =>
      (IsFiniteLinear.eval _).sub ((IsFiniteLinear.eval _).add (IsFiniteLinear.eval _))
  | .inr (.inr (.inl (_, _, c, _))) =>
      (IsFiniteLinear.eval _).sub ((IsFiniteLinear.eval _).realSMul c)
  | .inr (.inr (.inr (.inl (_, _, _, _)))) => isFiniteLinear_eval_sub_constMul G _ _ _
  | .inr (.inr (.inr (.inr (.inl (_, _, (_, _, _, _), ⟨(_, _), _⟩))))) =>
      isFiniteLinear_eval_sub_constMul G _ _ _
  | .inr (.inr (.inr (.inr (.inr l)))) => IsFiniteLinear.eval l.1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The side equations hold for a formal functional, symmetric in the letters, of degree `-1`. -/
theorem primitiveExpression_inr_eq_zero {ξ : List (G.variables ι).Point → StateRing}
    (hf : ξ ∈ formalFunctionals (G.variables ι) StateRing) (hw : IsWordSymmetric G ξ)
    (hd : HasDegree (-1) ξ) (o) : primitiveExpression V G oN (.inr o) ξ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := hf
  rcases o with ⟨pre, post, i, v, v'⟩ | ⟨pre, post, c, ⟨i, v⟩⟩ | ⟨pre, post, x, z⟩ |
    ⟨pre, post, ⟨u, v, a', b'⟩, ⟨inA, q⟩, β⟩ | ⟨l, hl⟩
  · exact sub_eq_zero.2 (h₁ pre post i v v')
  · exact sub_eq_zero.2 (h₂ pre post i c v)
  · exact sub_eq_zero.2 (h₃ pre post x z)
  · exact sub_eq_zero.2 (hw pre post inA u v a' b' q β)
  · exact hd l hl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A functional solving the side equations is formal, symmetric in the letters, of degree `-1`. -/
theorem primitive_of_primitiveExpression_inr_eq_zero
    {ζ : List (G.variables ι).Point → StateRing}
    (h : ∀ o, primitiveExpression V G oN (.inr o) ζ = 0) :
    ζ ∈ formalFunctionals (G.variables ι) StateRing ∧ IsWordSymmetric G ζ ∧ HasDegree (-1) ζ :=
  ⟨⟨fun pre post i v v' => sub_eq_zero.1 (h (.inl (pre, post, ⟨i, v, v'⟩))),
    fun pre post i c v => sub_eq_zero.1 (h (.inr (.inl (pre, post, c, ⟨i, v⟩)))),
    fun pre post x z => sub_eq_zero.1 (h (.inr (.inr (.inl (pre, post, x, z)))))⟩,
    fun pre post inA u v a b q β => sub_eq_zero.1
      (h (.inr (.inr (.inr (.inl (pre, post, (u, v, a, b), ⟨(inA, q), β⟩)))))),
    fun l hl => h (.inr (.inr (.inr (.inr ⟨l, hl⟩))))⟩

end QuantisationTheory.BVBFV
