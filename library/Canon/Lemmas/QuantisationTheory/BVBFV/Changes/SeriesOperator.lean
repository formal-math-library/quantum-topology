/-
Series of simple operators of degree zero, given by families of coefficient forms.
-/
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# Series of simple operators

The corrections of a change of data come in families: for each part of the boundary, each word of a
derivative, all words of absorbed composite fields and each power of `ħ` there is a form, whose
degree makes the operator of degree zero.  The sum of the operators without the diagonal terms of
multiplications is given here directly; it is a series of simple operators.

## Main definitions

* `QuantisationTheory.BVBFV.OperatorCoefficients`: the families of coefficients.
* `QuantisationTheory.BVBFV.seriesOperator`: the operator of a family.
* `QuantisationTheory.BVBFV.IsSimpleGenerator`: families that raise the order.

This file contains auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable (n : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] (ι : Type)

/-- The form degree of the coefficient with which the composite fields of the words `Is` become
that of the word `J`, so that the operator has degree zero; cut off at zero. -/
def coefficientDegree (inA : Bool) (J : List ι) (Is : List (List ι)) : ℕ :=
  (compositeDegree n inA J.length - (Is.map fun I => compositeDegree n inA I.length).sum).toNat

/-- A family of coefficients of simple operators: for a part of the boundary, the word of the
derivative, the words of the multiplied composite fields and a power of `ħ`, the real and the
imaginary part of a form. -/
abbrev OperatorCoefficients : Type :=
  (inA : Bool) → (J : List ι) → (Is : List (List ι)) → ℤ → Bool →
    (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin (coefficientDegree n ι inA J Is)]→L[ℝ] ℝ

variable {n N ι} [T2Space N] [CompactSpace N] {ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The form degree and the field of a boundary variable, at a point; the constant zero for a
residual one. -/
def variableForm (x : (compositeSpace n N ι ρ aPart deg).Point) (y : N) :
    HomForm (EuclideanSpace ℝ (Fin n)) :=
  match x with
  | ⟨Sum.inl _, _⟩ => ⟨0, 0⟩
  | ⟨Sum.inr (inA, _, q), α⟩ =>
      ⟨q, show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
        (show sideForms n N (bif inA then aPart else aPartᶜ) q from α).1 y⟩

/-- The exponent of the sign of moving the parameters to the left of a product of forms, each
given by form degree and parameter degree. -/
def formParity : List (ℕ × ℤ) → ℤ
  | [] => 0
  | f :: fs => (f.1 : ℤ) * (fs.map Prod.snd).sum + formParity fs

/-- The value of `F` with the collapsed variables `S` replaced by the composite field of the word
`J` with the form `L ∧ α₁ ∧ ⋯` followed by `rest`; for the empty word the integral of this form
times the value on `rest`. -/
def substitutedValue (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (J : List ι) {k : ℕ}
    (L : (y : N) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (S : List (compositeSpace n N ι ρ aPart deg).Point) (q : ℕ)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (rest : List (compositeSpace n N ι ρ aPart deg).Point) : LaurentSeries ℂ :=
  let σ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ := fun y =>
    show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from
      formOfValues fun v => wedgeValue (⟨k, L y⟩ :: S.map fun x => variableForm x y) v
  if hJ : J ≠ [] then
    if hσ : σ ∈ sideForms n N (bif inA then aPart else aPartᶜ) q then
      F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), (⟨σ, hσ⟩ :
        sideForms n N (bif inA then aPart else aPartᶜ) q)⟩ :: rest)
    else 0
  else ((Manifold.integral (𝓡 n) oN σ : ℝ) : ℂ) • F rest

/-- **The operator of a family of coefficients**: the sum, over the parts of the boundary, the
sets of composite fields on that part, the words `J` and the powers of `ħ`, of the coefficient
times the derivative by the composite field of `J`, with the Koszul signs. -/
def seriesOperator (oN : Manifold.Orientation (𝓡 n) N) (L : OperatorCoefficients n N ι)
    (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (e : ℤ) : ℂ :=
  ∑ inA : Bool,
    ∑ A ∈ (Finset.univ : Finset (Fin l.length)).powerset.filter (fun A =>
        ∀ a ∈ A, ∃ I, CompositeIndex.block? (l.get a).1 = some (inA, I)),
      let inside := (List.finRange l.length).filter fun a => a ∈ A
      let outside := (List.finRange l.length).filter fun a => a ∉ A
      let S := inside.map l.get
      let order := (inside ++ outside).map fun a =>
        ((compositeSpace n N ι ρ aPart deg).degree (l.get a).1, a.1)
      let Is : List (List ι) :=
        inside.map fun a => ((CompositeIndex.block? (l.get a).1).getD (inA, [])).2
      let qs : List ℕ := inside.map fun a => (l.get a).1.elim (fun _ => 0) fun c => c.2.2
      ∑ᶠ Je : List ι × ℤ,
        let k := coefficientDegree n ι inA Je.1 Is
        let sign : ℤˣ := sortingSign order *
          (formParity ((k, 0) :: qs.zip (S.map fun x =>
            (compositeSpace n N ι ρ aPart deg).degree x.1))).negOnePow
        ((sign : ℤ) : ℂ) *
          ((substitutedValue oN inA Je.1 (L inA Je.1 Is Je.2 true) S (k + qs.sum) F
              (outside.map l.get)).coeff (e - Je.2) +
            Complex.I * (substitutedValue oN inA Je.1 (L inA Je.1 Is Je.2 false) S (k + qs.sum) F
              (outside.map l.get)).coeff (e - Je.2))

/-- The functional with the values `f` as coefficients, zero on the lists on which they are no
Laurent series. -/
def functionalOfValues {X : Type} (f : X → ℤ → ℂ) : X → LaurentSeries ℂ := fun x =>
  if h : BddBelow (Function.support (f x)) then HahnSeries.ofSuppBddBelow (f x) h else 0

/-- The coefficients `L` are smooth forms on their part, of the degree that makes the operator of
degree zero, raise the order `2 e + (letters)` of perturbation theory, allow for given multiplied
fields finitely many words of derivatives, and have no constant term. -/
def IsSimpleGenerator (aPart : Set N) (L : OperatorCoefficients n N ι) : Prop :=
  ∀ (inA : Bool) (Is : List (List ι)),
    {J : List ι | ∃ e b, L inA J Is e b ≠ 0}.Finite ∧
    ∀ (J : List ι) (e : ℤ) (b : Bool),
      (show (y : N) → TangentSpace (𝓡 n) y [⋀^Fin (coefficientDegree n ι inA J Is)]→L[ℝ] ℝ
          from L inA J Is e b) ∈
        sideForms n N (bif inA then aPart else aPartᶜ) (coefficientDegree n ι inA J Is) ∧
      (L inA J Is e b ≠ 0 →
        (coefficientDegree n ι inA J Is : ℤ) =
          compositeDegree n inA J.length - (Is.map fun I => compositeDegree n inA I.length).sum ∧
        0 < 2 * e + ((Is.map List.length).sum : ℕ) - (J.length : ℕ) ∧
        ¬ (J = [] ∧ Is = []))

/-- A formal functional whose perturbative order is bounded below. -/
def IsBoundedFormal (F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ) : Prop :=
  F ∈ formalFunctionals (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ) ∧
    ∃ c : ℤ, ∀ l e, 2 * e + listWeight l < c → (F l).coeff e = 0

end QuantisationTheory.BVBFV
