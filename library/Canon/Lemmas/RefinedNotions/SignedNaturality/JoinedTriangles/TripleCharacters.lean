/-
Signs of the classes of discs and triangles of three tori.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice

/-!
# Characters of three tori

Signs of the classes of discs of the three pairs of tori and of the classes of triangles, such that
they multiply where a disc is spliced at a corner.

## Main definitions

* `RefinedNotions.SignedNaturality.TripleCharacter`: the characters.
* `RefinedNotions.SignedNaturality.TripleCharacter.mul`: products of characters.
* `RefinedNotions.SignedNaturality.TripleCharacter.ofSigns`: the character of signs at the corners.
-/

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A *character of three tori*: signs of the classes of discs and triangles that multiply where a
disc is spliced at a corner of a triangle. -/
structure TripleCharacter {X : Type*} [TopologicalSpace X] (Ta Tb Tc : Set X) where
  /-- The signs of the discs at the first corner. -/
  ab ⦃x' x : ↥(Ta ∩ Tb)⦄ : WhitneyClass Ta Tb (x' : X) x → ℤˣ
  /-- The signs of the discs at the middle corner. -/
  bc ⦃y' y : ↥(Tb ∩ Tc)⦄ : WhitneyClass Tb Tc (y' : X) y → ℤˣ
  /-- The signs of the discs at the last corner. -/
  ac ⦃v v' : ↥(Ta ∩ Tc)⦄ : WhitneyClass Ta Tc (v : X) v' → ℤˣ
  /-- The signs of the triangles. -/
  triangle ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄ :
    TriangleClass Ta Tb Tc (x : X) y v → ℤˣ
  first ⦃x' x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄ (φ : WhitneyClass Ta Tb (x' : X) x)
    (ψ : TriangleClass Ta Tb Tc (x : X) y v) :
      triangle (x := x') (y := y) (v := v) (spliceFirst φ ψ) = ab φ * triangle ψ
  second ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y' y : ↥(Tb ∩ Tc)⦄ ⦃v : ↥(Ta ∩ Tc)⦄ (φ : WhitneyClass Tb Tc (y' : X) y)
    (ψ : TriangleClass Ta Tb Tc (x : X) y v) :
      triangle (x := x) (y := y') (v := v) (spliceSecond φ ψ) = bc φ * triangle ψ
  third ⦃x : ↥(Ta ∩ Tb)⦄ ⦃y : ↥(Tb ∩ Tc)⦄ ⦃v v' : ↥(Ta ∩ Tc)⦄
    (ψ : TriangleClass Ta Tb Tc (x : X) y v) (φ : WhitneyClass Ta Tc (v : X) v') :
      triangle (x := x) (y := y) (v := v') (spliceThird ψ φ) = triangle ψ * ac φ

/-- The product of two characters. -/
@[simps ab bc ac triangle] def TripleCharacter.mul {X : Type*} [TopologicalSpace X]
    {Ta Tb Tc : Set X} (χ χ' : TripleCharacter Ta Tb Tc) : TripleCharacter Ta Tb Tc where
  ab _ _ φ := χ.ab φ * χ'.ab φ
  bc _ _ φ := χ.bc φ * χ'.bc φ
  ac _ _ φ := χ.ac φ * χ'.ac φ
  triangle _ _ _ ψ := χ.triangle ψ * χ'.triangle ψ
  first _ _ _ _ φ ψ := by rw [χ.first, χ'.first, mul_mul_mul_comm]
  second _ _ _ _ φ ψ := by rw [χ.second, χ'.second, mul_mul_mul_comm]
  third _ _ _ _ ψ φ := by rw [χ.third, χ'.third, mul_mul_mul_comm]

/-- Signs at the corners make a character. -/
def TripleCharacter.ofSigns {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X}
    (p : ↥(Ta ∩ Tb) → ℤˣ) (q : ↥(Tb ∩ Tc) → ℤˣ) (r : ↥(Ta ∩ Tc) → ℤˣ) :
    TripleCharacter Ta Tb Tc where
  ab x' x _ := p x' * p x
  bc y' y _ := q y' * q y
  ac v v' _ := r v * r v'
  triangle x y v _ := p x * q y * r v
  first _ _ _ _ _ _ := (by decide : ∀ p p' q r : ℤˣ, p' * q * r = p' * p * (p * q * r)) _ _ _ _
  second _ _ _ _ _ _ := (by decide : ∀ p q q' r : ℤˣ, p * q' * r = q' * q * (p * q * r)) _ _ _ _
  third _ _ _ _ _ _ := (by decide : ∀ p q r r' : ℤˣ, p * q * r' = p * q * r * (r * r')) _ _ _ _

end RefinedNotions.SignedNaturality

end
