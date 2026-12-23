/-
The choices in the state space of a labelled extended surface.
-/
import Canon.Lemmas.StringNet.ExtendedLabelledStateSpace

/-!
# The choices in the state space of a labelled extended surface

The state space of a coloured extended surface with objects on its edges is written with a first
side of every face and an orientation of the edges.  In a pivotal category both are immaterial: the
state space depends only on the objects that the sides of the faces carry.

## Main result

* `StringNet.nonempty_extendedLabelledStateSpace_equiv`: independence of the choices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory CombinatorialMapB

/-- **The starting points and the orientations do not matter.**  If two labellings of the edges, for
two orientations of them, put isomorphic objects on all sides of the faces, the state spaces are
isomorphic, for any first sides of the faces. -/
theorem nonempty_extendedLabelledStateSpace_equiv (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) {o o' : Orientation M}
    (base base' : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) {l l' : E → C}
    (h : ∀ d, Nonempty (leg M o l d ≅ leg M o' l' d)) :
    Nonempty (extendedLabelledStateSpace k M o base Y l ≃ₗ[k]
      extendedLabelledStateSpace k M o' base' Y l') :=
  nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o' base' Y l l' fun f => by
    obtain ⟨r⟩ := nonempty_linearEquiv_hom_discWord k M o Y l f
      ((base'.2 f).trans (base.2 f).symm)
    obtain ⟨e⟩ := nonempty_discWord_iso_of_iso (Y f) _ _ h (walk M (base'.1 f))
    exact ⟨r.trans (Linear.homCongr k (Iso.refl (𝟙_ C)) e)⟩

end StringNet
