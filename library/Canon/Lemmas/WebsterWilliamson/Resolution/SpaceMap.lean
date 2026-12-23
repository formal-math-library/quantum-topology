import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space

/-!
# The map of the spaces of quotient stacks

A map of quotient stacks gives a map of the spaces. If the map of the groups is injective, then the
fibres over the points of the space are the fibres over their images in the quotient stack.

## Main definition

* `WebsterWilliamson.QuotientStack.Map.onSpace φ`: the map of the spaces.

## Main result

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.onSpace`
-/

noncomputable section

namespace WebsterWilliamson.QuotientStack.Map

variable {k : Type} [CommRing k] {S T : QuotientStack k} (φ : Map S T)

/-- The map of the spaces that a map of quotient stacks gives. -/
def onSpace : Map S.spaceStack T.spaceStack where
  onGroup _ _ _ := 1
  onPoints x := φ.onPoints (S := S) x
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f x := φ.onPoints_mapPoint f x
  onPoints_smul _ _ := rfl

variable {φ}

/-- If the map of the groups is injective, then the fibres of the map of the spaces are those of the
map of the quotient stacks. -/
theorem IsUniversal.onSpace (hφ : ∀ (C : Type) [CommRing C] [Algebra k C],
    Function.Injective (φ.onGroup C)) {A B : Type} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] {y : T.Points A} {x : S.Points B}
    (hx : φ.IsUniversal y x 1) : φ.onSpace.IsUniversal (A := A) (B := B) y x 1 where
  smul_onPoints := (one_smul (T.Group B) (φ.onPoints x)).symm.trans hx.smul_onPoints
  existsUnique {C} _ _ f x' h' hx' := by
    let z : S.Points C := x'
    obtain ⟨⟨σ, g⟩, ⟨h₁, h₂, h₃⟩, h₄⟩ := hx.existsUnique f z 1 ((one_smul (T.Group C) _).trans hx')
    obtain rfl : g = 1 := hφ C (by rwa [map_one, one_mul, ← map_one (φ.onGroup C)] at h₃)
    refine ⟨(σ, 1), ⟨h₁, (one_smul _ z).symm.trans h₂, Subsingleton.elim _ _⟩,
      fun ⟨σ', g'⟩ ⟨e₁, e₂, _⟩ ↦ Prod.ext ?_ (Subsingleton.elim _ _)⟩
    exact congr($(h₄ (σ', 1) ⟨e₁, (one_smul _ z).trans e₂, by simp⟩).1)

end WebsterWilliamson.QuotientStack.Map
