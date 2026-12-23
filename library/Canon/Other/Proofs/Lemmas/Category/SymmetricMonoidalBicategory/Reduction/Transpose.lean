import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Transposing 2-morphisms to a 2-morphism out of an identity

For an adjunction `g ⊣ g'`, a 2-morphism `g ⟶ f` is the same as a 2-morphism `𝟙 ⟶ f ≫ g'`, and a
pseudofunctor respects this. So a pseudofunctor is fully faithful on a category of 1-morphisms all
of which have right adjoints as soon as it is bijective on the 2-morphisms out of an identity.
-/

namespace Canon

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

namespace BicatAdjunction

variable {a b : B} {g : a ⟶ b} {g' : b ⟶ a}

/-- For `g ⊣ g'`, the 2-morphisms `g ⟶ f` are those from the identity to `f ≫ g'`. -/
def transpose (adj : g ⊣ g') (f : a ⟶ b) : (g ⟶ f) ≃ (𝟙 a ⟶ f ≫ g') :=
  ((λ_ g).symm.homCongr (Iso.refl f)).trans adj.homEquiv₂

/-- The transpose of a 2-morphism is the unit followed by it. -/
theorem transpose_apply (adj : g ⊣ g') {f : a ⟶ b} (η : g ⟶ f) :
    transpose adj f η = adj.unit ≫ η ▷ g' := by
  simp only [transpose, Equiv.trans_apply, Iso.homCongr_apply, Adjunction.homEquiv₂_apply,
    Iso.refl_hom, Iso.symm_inv]
  bicategory

end BicatAdjunction

namespace Reduction

variable (F : B ⥤ᵖ C) {a b : B}

/-- A pseudofunctor takes the transpose of a 2-morphism to the transpose of its image. -/
theorem map₂_transpose {g : a ⟶ b} {g' : b ⟶ a} (adj : g ⊣ g') {f : a ⟶ b} (η : g ⟶ f) :
    F.map₂ (BicatAdjunction.transpose adj f η) =
      (F.mapId a).hom ≫ BicatAdjunction.transpose (F.mapAdjunction adj) (F.map f) (F.map₂ η) ≫
        (F.mapComp f g').inv := by
  simp [BicatAdjunction.transpose_apply, F.map₂_whisker_right]

/-- A pseudofunctor is bijective on the 2-morphisms `g ⟶ f`, `g` having a right adjoint `g'`, if
it is bijective on those from the identity to `f ≫ g'`. -/
theorem bijective_map₂_of_adjunction {g : a ⟶ b} {g' : b ⟶ a} (adj : g ⊣ g') (f : a ⟶ b)
    (h : Function.Bijective (F.map₂ : (𝟙 a ⟶ f ≫ g') → _)) :
    Function.Bijective (F.map₂ : (g ⟶ f) → _) := by
  let e := BicatAdjunction.transpose adj f
  let e' := BicatAdjunction.transpose (F.mapAdjunction adj) (F.map f)
  let c := (F.mapId a).symm.homCongr (F.mapComp f g').symm
  have key : (F.map₂ : (g ⟶ f) → _) = e'.symm ∘ c.symm ∘ F.map₂ ∘ e := by
    funext η
    simp [e, e', c, map₂_transpose]
  rw [key]
  exact e'.symm.bijective.comp (c.symm.bijective.comp (h.comp e.bijective))

/-- A pseudofunctor is fully faithful on the 1-morphisms from `a` to `b` if they have right
adjoints and it is bijective on the 2-morphisms from the identity of `a`. -/
theorem full_and_faithful_mapFunctor (hadj : ∀ g : a ⟶ b, IsLeftAdjoint g)
    (h : ∀ x : a ⟶ a, Function.Bijective (F.map₂ : (𝟙 a ⟶ x) → _)) :
    (F.mapFunctor a b).Full ∧ (F.mapFunctor a b).Faithful := by
  have hb : ∀ g f : a ⟶ b, Function.Bijective (F.map₂ : (g ⟶ f) → _) := fun g f =>
    let ⟨⟨r⟩⟩ := hadj g
    bijective_map₂_of_adjunction F r.adj f (h _)
  exact ⟨⟨fun η => (hb _ _).2 η⟩, ⟨fun e => (hb _ _).1 e⟩⟩

end Reduction

end Canon
