import Canon.Lemmas.ModularExtension.ChargedTruncation.Truncation
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Charged truncations

The truncations met in the construction of minimal non-degenerate extensions: `D` is slightly
degenerate with fermion `f`, the objects of `X` are charged for `f`, are connected by `D` and
are closed under duals.

* `HigherFusion.Truncation.IsCharged`: these conditions.
* `HigherFusion.Truncation.Slides`: the families of endomorphisms of products of three objects
  of `X` that commute with morphisms and with the action of `D` in each place.
-/

universe w v u

namespace HigherFusion

open CategoryTheory MonoidalCategory

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [BraidedCategory Z] (T : Truncation Z)

/-- The objects of `D`, those on which the projector to `D` is the identity. -/
def inD : ObjectProperty Z := fun a => T.d.app a = 𝟙 a

/-- The objects of `X`, those on which the projector to `X` is the identity. -/
def inX : ObjectProperty Z := fun a => T.x.app a = 𝟙 a

/-- A truncation is charged for `f` when `f` is a fermion of `D` and the only non-trivial simple
object of `D` centralizing `D`, every object of `X` has double braiding `-1` with `f`, and `X`
is connected by `D`, is closed under duals and has a simple object. -/
structure IsCharged [RightRigidCategory Z] (f : Z) : Prop where
  fermion_inD : T.inD f
  simple_fermion : Simple f
  braiding_fermion : (β_ f f).hom = -𝟙 (f ⊗ f)
  fermion_tensor : Nonempty (f ⊗ f ≅ 𝟙_ Z)
  eq_unit_or_fermion (c : Z) : Simple c → T.inD c → (∀ e, T.inD e → TensorCat.Centralize c e) →
    Nonempty (c ≅ 𝟙_ Z) ∨ Nonempty (c ≅ f)
  monodromy_fermion (a : Z) : T.inX a → (β_ f a).hom ≫ (β_ a f).hom = -𝟙 (f ⊗ a)
  connected (a b : Z) : Simple a → Simple b → T.inX a → T.inX b →
    ∃ c, T.inD c ∧ ∃ g : c ⊗ a ⟶ b, g ≠ 0
  inX_dual (a : Z) : T.inX a → T.inX (aᘁ : Z)
  exists_simple : ∃ a, Simple a ∧ T.inX a

/-- A family of endomorphisms of products of three objects slides when it commutes with
morphisms of objects of `X` and with the action of `D` on the first object, between the first
two and on the last object, the latter taken across the first two by the braiding. -/
structure Slides (K : ∀ a b c : Z, (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c) : Prop where
  naturality {a a' b b' c c' : Z} (g : a ⟶ a') (h : b ⟶ b') (l : c ⟶ c') :
    T.inX a → T.inX a' → T.inX b → T.inX b' → T.inX c → T.inX c' →
      ((g ⊗ₘ h) ⊗ₘ l) ≫ K a' b' c' = K a b c ≫ ((g ⊗ₘ h) ⊗ₘ l)
  slide_left (e a b c : Z) : T.inD e → T.inX a → T.inX b → T.inX c →
    ((α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom) ≫ e ◁ K a b c =
      K (e ⊗ a) b c ≫ (α_ e a b).hom ▷ c ≫ (α_ e (a ⊗ b) c).hom
  slide_middle (e a b c : Z) : T.inD e → T.inX a → T.inX b → T.inX c →
    (α_ a e b).hom ▷ c ≫ K a (e ⊗ b) c = K (a ⊗ e) b c ≫ (α_ a e b).hom ▷ c
  slide_right (e a b c : Z) : T.inD e → T.inX a → T.inX b → T.inX c →
    ((β_ e (a ⊗ b)).hom ▷ c ≫ (α_ (a ⊗ b) e c).hom) ≫ K a b (e ⊗ c) =
      ((α_ e (a ⊗ b) c).hom ≫ e ◁ K a b c ≫ (α_ e (a ⊗ b) c).inv) ≫
        (β_ e (a ⊗ b)).hom ▷ c ≫ (α_ (a ⊗ b) e c).hom

end Truncation

end HigherFusion
