import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Representation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat

/-!
# Adjunctions in representations of presented 2-categories

A unit and a counit given by diagrams whose zigzags are congruent to the identity make two
1-arrows adjoint, and a representation carries them to adjoint functors.

## Main definitions

* `Canon.TwoPresentation.Objects.adjunctionOfDiagrams`: the adjunction of two 1-arrows.
* `Canon.TwoPresentation.Representation.adjunctionOfDiagrams`: the adjunction of their functors.
* `Canon.TwoPresentation.Representation.functorHcompIso`: the functor of a composite 1-arrow.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.TwoPresentation

universe v u w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace Objects

variable {x y : X} (f : S.ShiftedPath x y) (g : S.ShiftedPath y x)
  {η ε : S.quiver.DiagramAlgebra k}

/-- Diagrams with congruent zigzags make the 1-arrow `f` left adjoint to `g`. -/
def adjunctionOfDiagrams
    (hη : η ∈ S.quiver.homogeneousDiagrams k x [] (g.path ++ f.path) (-(g.shift + f.shift)))
    (hε : ε ∈ S.quiver.homogeneousDiagrams k y (f.path ++ g.path) [] (f.shift + g.shift))
    (hleft : S.Congr x f.path f.path
      (S.quiver.whisker k f.path [] η * S.quiver.whisker k [] f.path ε) 1)
    (hright : S.Congr y g.path g.path
      (S.quiver.whisker k [] g.path η * S.quiver.whisker k g.path [] ε) 1) :
    Bicategory.Adjunction (B := S.Objects) (a := ⟨x⟩) (b := ⟨y⟩) f g where
  unit := ShiftedPath.homMk η (by
    show η ∈ S.quiver.homogeneousDiagrams k x [] (g.path ++ f.path) (0 - (g.shift + f.shift))
    rwa [zero_sub])
  counit := ShiftedPath.homMk ε (by
    show ε ∈ S.quiver.homogeneousDiagrams k y (f.path ++ g.path) [] (f.shift + g.shift - 0)
    rwa [sub_zero])
  left_triangle := by
    refine (Submodule.Quotient.eq _).2 ?_
    show _ - _ ∈ S.relations _ _ _
    simpa [TwoPresentation.Congr, ShiftedPath.hcomp, ShiftedPath.identity] using hleft
  right_triangle := by
    refine (Submodule.Quotient.eq _).2 ?_
    show _ - _ ∈ S.relations _ _ _
    simpa [TwoPresentation.Congr, ShiftedPath.hcomp, ShiftedPath.identity] using hright

end Objects

namespace Representation

variable (ρ : Representation.{v, u} S) {x y z : X}

/-- A representation carries such 1-arrows to adjoint functors. -/
def adjunctionOfDiagrams (f : S.ShiftedPath x y) (g : S.ShiftedPath y x)
    {η ε : S.quiver.DiagramAlgebra k}
    (hη : η ∈ S.quiver.homogeneousDiagrams k x [] (g.path ++ f.path) (-(g.shift + f.shift)))
    (hε : ε ∈ S.quiver.homogeneousDiagrams k y (f.path ++ g.path) [] (f.shift + g.shift))
    (hleft : S.Congr x f.path f.path
      (S.quiver.whisker k f.path [] η * S.quiver.whisker k [] f.path ε) 1)
    (hright : S.Congr y g.path g.path
      (S.quiver.whisker k [] g.path η * S.quiver.whisker k g.path [] ε) 1) :
    ρ.functor f ⊣ ρ.functor g :=
  CategoryTheory.Adjunction.ofCat
    (ρ.toPseudofunctor.mapAdjunction (Objects.adjunctionOfDiagrams f g hη hε hleft hright))

/-- The functor of a composite of 1-arrows is the composite of their functors. -/
def functorHcompIso (g : S.ShiftedPath y z) (f : S.ShiftedPath x y) :
    ρ.functor (g.hcomp f) ≅ ρ.functor f ⋙ ρ.functor g :=
  Cat.Hom.toNatIso (ρ.mapComp (a := ⟨x⟩) (b := ⟨y⟩) (c := ⟨z⟩) f g)

end Representation

end Canon.TwoPresentation

end
