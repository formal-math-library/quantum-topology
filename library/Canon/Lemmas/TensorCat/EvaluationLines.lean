/-
Lines over rational polynomials mapped by evaluation at zero to the centre of rational lines.
-/
import Canon.Lemmas.TensorCat.UnitTwistFunctor
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Evaluation at zero on polynomial lines

The one-object category of lines over `ℚ[X]` is a `ℚ`-linear braided category, and evaluation at
zero gives a functor of two copies of it to the centre of the rational lines that is linear in
each variable, monoidal and braided for the product braiding. Multiplication by `X` is an
epimorphism that this functor sends to zero, so the functor is right exact in neither variable.

* `TensorCat.EvaluationLines.functor`: the functor.
* `TensorCat.EvaluationLines.epi_ofX`, `TensorCat.EvaluationLines.not_epi_map_left`,
  `TensorCat.EvaluationLines.not_epi_map_right`: an epimorphism that is not preserved.
-/

noncomputable section

namespace TensorCat.EvaluationLines

open CategoryTheory MonoidalCategory Polynomial

/-- The lines over rational polynomials. -/
abbrev PolyLine := Pointed (Pointed.trivialBichar PUnit.{1} ℚ[X])

/-- The rational lines. -/
abbrev RatLine := Pointed (Pointed.trivialBichar PUnit.{1} ℚ)

/-- The polynomial lines are linear over the rational numbers. -/
@[instance_reducible]
def linear : Linear ℚ PolyLine where
  homModule x y := (Pointed.scalar_injective x y).module ℚ
    { toFun := Pointed.scalar, map_zero' := rfl, map_add' := fun _ _ => rfl } (fun _ _ => rfl)
  smul_comp _ _ _ r _ _ := Pointed.hom_ext (smul_mul_assoc r _ _)
  comp_smul _ _ _ _ r _ := Pointed.hom_ext (mul_smul_comm r _ _)

attribute [local instance] linear

/-- Evaluation of a polynomial at zero, as a map preserving products, one and zero. -/
def evalZero : ℚ[X] →*₀ ℚ :=
  (Polynomial.evalRingHom (0 : ℚ)).toMonoidWithZeroHom

/-- The map is evaluation at zero. -/
@[simp] theorem evalZero_apply (p : ℚ[X]) : evalZero p = p.eval 0 := rfl

/-- The functor of two variables: evaluation at zero in each variable, followed by the unit
functor to the centre. -/
def functor : PolyLine × PolyLine ⥤ DrinfeldCenter RatLine :=
  (Pointed.changeScalars evalZero).prod (Pointed.changeScalars evalZero) ⋙
    UnitTwist.functor (UnitTwist.Pairing.one PUnit.{1} PUnit.{1} ℚ)

/-- The monoidal structure of the functor. -/
@[instance_reducible]
def monoidal : functor.Monoidal :=
  letI := Pointed.changeScalarsMonoidal (G := PUnit.{1}) evalZero
  letI := UnitTwist.monoidal (UnitTwist.Pairing.one PUnit.{1} PUnit.{1} ℚ)
  inferInstanceAs ((Pointed.changeScalars evalZero).prod (Pointed.changeScalars evalZero) ⋙
    UnitTwist.functor (UnitTwist.Pairing.one PUnit.{1} PUnit.{1} ℚ)).Monoidal

attribute [local instance] monoidal

/-- The scalar of the image of a pair of morphisms is the product of the values at zero. -/
theorem scalar_map {x y : PolyLine × PolyLine} (f : x ⟶ y) :
    Pointed.scalar ((DrinfeldCenter.forget RatLine).map (functor.map f)) =
      (Pointed.scalar f.1).eval 0 * (Pointed.scalar f.2).eval 0 :=
  rfl

/-- The functor is braided for the reversed braiding on the first factor. -/
theorem isProdBraided_reverse :
    letI := reverseBraiding PolyLine
    IsProdBraided functor :=
  fun X X' Y Y' => UnitTwist.hom_ext (by
    change ((1 : ℚ) * (1 * 1)) *
        ((((1 : ℚ[X]ˣ)⁻¹ : ℚ[X]ˣ) : ℚ[X]).eval 0 * ((1 : ℚ[X]ˣ) : ℚ[X]).eval 0) =
      1 * (1 * (1 * 1))
    simp)

/-- The functor is additive in the first variable. -/
theorem additive_left (b : PolyLine) : (Prod.sectL PolyLine b ⋙ functor).Additive :=
  ⟨fun {_ _ f g} => UnitTwist.hom_ext (by
    change (Pointed.scalar f + Pointed.scalar g).eval 0 * (1 : ℚ[X]).eval 0 =
      (Pointed.scalar f).eval 0 * (1 : ℚ[X]).eval 0 + (Pointed.scalar g).eval 0 * (1 : ℚ[X]).eval 0
    rw [eval_add, add_mul])⟩

/-- The functor is linear in the first variable. -/
theorem linear_left (b : PolyLine) : (Prod.sectL PolyLine b ⋙ functor).Linear ℚ :=
  { map_smul := fun f r => UnitTwist.hom_ext (by
      change (r • Pointed.scalar f).eval 0 * (1 : ℚ[X]).eval 0 =
        r * ((Pointed.scalar f).eval 0 * (1 : ℚ[X]).eval 0)
      rw [eval_smul, smul_eq_mul, mul_assoc]) }

/-- The functor is additive in the second variable. -/
theorem additive_right (a : PolyLine) : (Prod.sectR a PolyLine ⋙ functor).Additive :=
  ⟨fun {_ _ f g} => UnitTwist.hom_ext (by
    change (1 : ℚ[X]).eval 0 * (Pointed.scalar f + Pointed.scalar g).eval 0 =
      (1 : ℚ[X]).eval 0 * (Pointed.scalar f).eval 0 + (1 : ℚ[X]).eval 0 * (Pointed.scalar g).eval 0
    rw [eval_add, mul_add])⟩

/-- The functor is linear in the second variable. -/
theorem linear_right (a : PolyLine) : (Prod.sectR a PolyLine ⋙ functor).Linear ℚ :=
  { map_smul := fun f r => UnitTwist.hom_ext (by
      change (1 : ℚ[X]).eval 0 * (r • Pointed.scalar f).eval 0 =
        r * ((1 : ℚ[X]).eval 0 * (Pointed.scalar f).eval 0)
      rw [eval_smul, smul_eq_mul, mul_left_comm]) }

/-- The line. -/
def line : PolyLine := ⟨PUnit.unit⟩

/-- Multiplication by `X`. -/
def ofX : line ⟶ line := Pointed.ofScalar X rfl

/-- Multiplication by `X` is an epimorphism. -/
theorem epi_ofX : Epi ofX :=
  ⟨fun g h hgh => Pointed.hom_ext
    (mul_left_cancel₀ X_ne_zero (congrArg Pointed.scalar hgh : X * Pointed.scalar g = X * Pointed.scalar h))⟩

/-- A pair of morphisms one of whose values at zero vanishes is not sent to an epimorphism. -/
theorem not_epi_map {x y : PolyLine × PolyLine} (f : x ⟶ y)
    (hf : (Pointed.scalar f.1).eval 0 * (Pointed.scalar f.2).eval 0 = 0) :
    ¬ Epi (functor.map f) := fun h => by
  have h0 := h.left_cancellation (𝟙 _) 0 (UnitTwist.hom_ext (by
    change _ * (1 : ℚ) = _ * 0
    rw [mul_one, mul_zero]
    exact hf))
  exact one_ne_zero (α := ℚ)
    (congrArg (fun m => Pointed.scalar ((DrinfeldCenter.forget RatLine).map m)) h0)

/-- The epimorphism is not preserved in the first variable. -/
theorem not_epi_map_left :
    ¬ Epi (functor.map (X := (line, line)) (Y := (line, line)) (Prod.mkHom ofX (𝟙 line))) :=
  not_epi_map _ (by
    change (X : ℚ[X]).eval 0 * (1 : ℚ[X]).eval 0 = 0
    rw [eval_X, zero_mul])

/-- The epimorphism is not preserved in the second variable. -/
theorem not_epi_map_right :
    ¬ Epi (functor.map (X := (line, line)) (Y := (line, line)) (Prod.mkHom (𝟙 line) ofX)) :=
  not_epi_map _ (by
    change (1 : ℚ[X]).eval 0 * (X : ℚ[X]).eval 0 = 0
    rw [eval_X, mul_zero])

end TensorCat.EvaluationLines
