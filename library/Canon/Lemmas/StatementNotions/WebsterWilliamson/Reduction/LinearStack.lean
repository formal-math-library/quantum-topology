import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap
import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant

/-!
# Linear stacks

A split torus acts on an affine space by characters. The quotient stack has open parts, where the
coordinates of certain sets have no common zero.

## Main definitions

* `WebsterWilliamson.linearStack χ C k`: the open part for the sets in `C`.
* `WebsterWilliamson.linearStack.coordinate`: the coordinates, as semi-invariant functions.
* `WebsterWilliamson.linearStack.inclusion`: the inclusion of a smaller open part.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

/-- The composite of a semi-invariant function with a map of quotient stacks. -/
def QuotientStack.SemiInvariant.pullback {k : Type} [CommRing k] {S T : QuotientStack k}
    (c : SemiInvariant T) (φ : Map S T) : SemiInvariant S :=
  ⟨fun _ _ _ x ↦ c.value (φ.onPoints x),
    fun _ _ _ _ _ _ f x ↦ (c.map_value _ _).trans (congrArg _ (φ.onPoints_mapPoint f x).symm),
    fun _ _ _ g x ↦ (Associated.of_eq (congrArg _ (φ.onPoints_smul g x))).trans
      (c.associated_value_smul _ _)⟩

variable {ι κ : Type} [Fintype κ] (χ : ι → κ → ℤ) (C : Set (Finset ι)) (k : Type) [CommRing k]

/-- The character with the exponents `χ i` of a split torus. -/
def torusCharacter (A : Type*) [CommRing A] (i : ι) : (κ → Aˣ) →* Aˣ :=
  ∏ j, (zpowGroupHom (χ i j)).comp (Pi.evalMonoidHom _ j)

theorem torusCharacter_apply {A : Type*} [CommRing A] (i : ι) (t : κ → Aˣ) :
    torusCharacter χ A i t = ∏ j, t j ^ χ i j := by
  simp [torusCharacter]

theorem map_torusCharacter {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (i : ι)
    (t : κ → Aˣ) : Units.map f.toMonoidHom (torusCharacter χ A i t) =
      torusCharacter χ B i fun j ↦ Units.map f.toMonoidHom (t j) := by
  simp [torusCharacter_apply]

/-- The points of an affine space where the coordinates of no set in `C` have a common zero. -/
def openPoints (A : Type*) [CommRing A] : Type _ :=
  {v : ι → A // ∀ J ∈ C, Ideal.span (v '' J) = ⊤}

variable {C} in
/-- The map of points that a map of rings induces. -/
def openPoints.map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (v : openPoints C A) :
    openPoints C B :=
  ⟨fun i ↦ f (v.1 i), fun J hJ ↦ by
    rw [← Set.image_image f v.1, ← Ideal.map_span, v.2 J hJ, Ideal.map_top]⟩

/-- The action of the torus on the points. -/
abbrev openPoints.mulAction (A : Type*) [CommRing A] : MulAction (κ → Aˣ) (openPoints C A) where
  smul t v := ⟨fun i ↦ torusCharacter χ A i t * v.1 i, fun J hJ ↦ top_le_iff.1 <|
    (v.2 J hJ).symm.trans_le <| Ideal.span_le.2 <| by
      rintro _ ⟨i, hi, rfl⟩
      rw [← (torusCharacter χ A i t).inv_mul_cancel_left (v.1 i)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)⟩
  one_smul v := Subtype.ext <| funext fun i ↦ by
    change (torusCharacter χ A i 1 : A) * _ = _
    simp
  mul_smul t t' v := Subtype.ext <| funext fun i ↦ by
    change (torusCharacter χ A i (t * t') : A) * _ = _ * (_ * _)
    rw [map_mul, Units.val_mul, mul_assoc]

/-- The quotient stack of an affine space by a split torus that acts by characters, or of its open
part where the coordinates of no set in `C` have a common zero. -/
def linearStack : QuotientStack k :=
  QuotientStack.mk (splitTorus k κ)
    { obj A := openPoints C A
      map f := ↾openPoints.map f.hom.toRingHom }
    (fun A ↦ openPoints.mulAction χ C A)
    (fun {A B} f t v ↦ Subtype.ext <| funext fun i ↦ by
      let x : openPoints C A := v
      change f.hom (torusCharacter χ A i t * x.1 i) = _ * f.hom (x.1 i)
      rw [map_mul]
      exact congr(($(map_torusCharacter χ f.hom.toRingHom i t)).1 * _))

namespace linearStack

/-- A coordinate, as a semi-invariant function. -/
def coordinate (i : ι) : SemiInvariant (linearStack χ C k) :=
  ⟨fun A _ _ x ↦ (x : openPoints C A).1 i, fun _ _ _ _ _ _ _ _ ↦ rfl, fun A _ _ t x ↦
    ⟨(torusCharacter χ A i t)⁻¹, by
      let v : openPoints C A := x
      change torusCharacter χ A i t * v.1 i * _ = v.1 i
      rw [mul_right_comm]
      simp⟩⟩

variable {C} {C' : Set (Finset ι)} (h : C ⊆ C')

/-- The inclusion of a smaller open part. -/
def inclusion : Map (linearStack χ C' k) (linearStack χ C k) where
  onGroup _ _ _ := .id _
  onPoints {A} _ _ x := (⟨(x : openPoints C' A).1, fun J hJ ↦ x.2 J (h hJ)⟩ : openPoints C A)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

end linearStack

end WebsterWilliamson
