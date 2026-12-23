/-
The shadow symbols in the pointed category of a bicharacter.
-/
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.TensorCat.Shadow.TetrahedralSymbol

/-!
# The shadow symbols of a pointed category

Every morphism of the pointed category of a bicharacter `b` is a scalar, and a cap is the scalar
`t x * b x (-x)` for the twist `t` in one order and `1` in the other.

* `TensorCat.Pointed.capFactor`: the scalar of a cap.
* `TensorCat.Pointed.multiplicityPairing_eq`, `TensorCat.Pointed.normalisedSixJ_eq`: the pairing
  and the 6j-symbol as products of scalars.
* `TensorCat.Pointed.scalar_swapFirst`, `TensorCat.Pointed.scalar_swapLast`: the transpositions.
-/

noncomputable section

namespace TensorCat.Pointed

open CategoryTheory MonoidalCategory

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k} {ι : Type*}
  (V : ι → Pointed b)

/-- The scalar of the cap of a leg and its opposite. -/
def capFactor (t : G → kˣ) (ℓ : ι × Bool) : k :=
  if ℓ.2 then (t (V ℓ.1).deg : k) * b.toFun (V ℓ.1).deg (-(V ℓ.1).deg) else 1

/-- A cap has the scalar `capFactor`. -/
theorem scalar_legPairing (t : G → kˣ) (ℓ : ι × Bool) :
    scalar (legPairing (autOfUnits (b := b) t) V ℓ) = capFactor V t ℓ := by
  obtain ⟨i, _ | _⟩ := ℓ
  · simp [legPairing, capFactor]
    rfl
  · show scalar ((autOfUnits (b := b) t).hom.app (V i) ▷ ((V i)ᘁ : Pointed b) ≫
      (β_ (V i) ((V i)ᘁ : Pointed b)).hom ≫ ε_ (V i) ((V i)ᘁ : Pointed b)) = _
    rw [scalar_comp, scalar_comp, scalar_whiskerRight, scalar_autOfUnits_hom_app,
      scalar_braiding_hom, scalar_evaluation, mul_one, capFactor, if_pos rfl, deg_rightDual]

/-- Bending a leg down multiplies by the scalar of its cap. -/
theorem scalar_bendLeg (t : G → kˣ) {x y z : ι × Bool}
    (g : multiplicitySpace V (negLeg x) y z) :
    scalar (bendLeg (autOfUnits (b := b) t) V g) = scalar g * capFactor V t x := by
  simp [bendLeg, scalar_legPairing]

/-- A cap next to further legs has the scalar of the cap. -/
theorem scalar_capLeg (t : G → kˣ) (x : ι × Bool) (T : Pointed b) :
    scalar (capLeg (autOfUnits (b := b) t) V x T) = capFactor V t x := by
  simp [capLeg, scalar_legPairing]

/-- The pairing is the product of the two scalars and of the three caps. -/
theorem multiplicityPairing_eq (t : G → kˣ) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k (autOfUnits (b := b) t) V f g =
      scalar f * scalar g * (capFactor V t x * capFactor V t y * capFactor V t z) := by
  rw [multiplicityPairing, endScalar_eq_scalar]
  simp [scalar_bendLeg, scalar_capLeg, scalar_legPairing]
  ring

/-- The 6j-symbol is the product of the four scalars and of the six caps. -/
theorem normalisedSixJ_eq (t : G → kˣ) {x₁ x₂ x₃ x₄ x₅ x₆ : ι × Bool}
    (f₀ : multiplicitySpace V x₁ x₂ x₃) (f₁ : multiplicitySpace V (negLeg x₃) x₄ x₅)
    (f₂ : multiplicitySpace V (negLeg x₅) x₆ (negLeg x₁))
    (f₃ : multiplicitySpace V (negLeg x₆) (negLeg x₄) (negLeg x₂)) :
    normalisedSixJ k (autOfUnits (b := b) t) V f₀ f₁ f₂ f₃ =
      scalar f₀ * scalar f₁ * scalar f₂ * scalar f₃ *
        (capFactor V t x₁ * capFactor V t x₂ * capFactor V t x₃ *
          capFactor V t x₄ * capFactor V t x₅ * capFactor V t x₆) := by
  rw [normalisedSixJ, endScalar_eq_scalar]
  simp [scalar_bendLeg, scalar_capLeg, scalar_legPairing]
  ring

/-- The normalised transposition of the first two legs multiplies by a braiding scalar. -/
theorem scalar_swapFirst (r : ι → k) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    scalar (swapFirst k V r f) =
      r x.1 * r y.1 / r z.1 * (b.toFun (legObj V x).deg (legObj V y).deg * scalar f) := by
  simp [swapFirst, mul_comm]

/-- The normalised transposition of the last two legs multiplies by a braiding scalar. -/
theorem scalar_swapLast (r : ι → k) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    scalar (swapLast k V r f) =
      r y.1 * r z.1 / r x.1 * (b.toFun (legObj V y).deg (legObj V z).deg * scalar f) := by
  simp [swapLast, mul_comm]

end TensorCat.Pointed
