/-
Two categories of finite-dimensional Hilbert spaces.
-/
import Canon.Other.Proofs.Lemmas.Category.Unitary.Hilbert
import Canon.Published3.TensorCat.Hilb

/-!
# The category of finite-dimensional Hilbert spaces

In the proofs the category of finite-dimensional Hilbert spaces has the linear maps of complex
vector spaces as its morphisms. It is isomorphic to the official one, with the same tensor products,
braidings and adjoints.

* `Published3.Links.HilbertSpaces.toHilb`: the isomorphism, a braided functor.
* `Published3.Links.HilbertSpaces.bijective_toHilb`: it is bijective on objects and on maps.
* `Published3.Links.HilbertSpaces.toHilb_dagger`: it keeps adjoints.
-/

open CategoryTheory MonoidalCategory Canon.Witness
open scoped TensorProduct

noncomputable section

namespace Published3.Links.HilbertSpaces

/-- The isomorphism between the two categories of finite-dimensional Hilbert spaces. -/
def toHilb : HilbertSpace.Hilb ⥤ Hilb where
  obj H := ⟨H.carrier⟩
  map f := HilbertSpace.lin f

/-- **The two categories of finite-dimensional Hilbert spaces are isomorphic**: the functor between
them is bijective on objects and on maps. -/
theorem bijective_toHilb : Function.Bijective toHilb.obj ∧
    ∀ H K : HilbertSpace.Hilb, Function.Bijective fun f : H ⟶ K => toHilb.map f :=
  ⟨⟨fun H K h => by cases H; cases K; cases h; rfl, fun X => ⟨⟨X.space⟩, rfl⟩⟩, fun _ _ =>
    ⟨fun _ _ h => HilbertSpace.hom_ext h, fun f => ⟨HilbertSpace.ofLin f, rfl⟩⟩⟩

/-- The two categories have the same tensor products. -/
instance : toHilb.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      associativity := fun _ _ _ => TensorProduct.ext_threefold fun _ _ _ => rfl
      left_unitality := fun _ => TensorProduct.ext' fun _ _ => rfl
      right_unitality := fun _ => TensorProduct.ext' fun _ _ => rfl }

/-- The two categories have the same braidings. -/
instance : toHilb.Braided where
  braided _ _ := TensorProduct.ext' fun _ _ => rfl

/-- The two categories have the same adjoints. -/
theorem toHilb_dagger {H K : HilbertSpace.Hilb} (f : H ⟶ K) :
    toHilb.map (HilbertSpace.unitaryStructure.dagger f) = Hilb.adjoint.dagger (toHilb.map f) :=
  rfl

end Published3.Links.HilbertSpaces

end
