/-
Composition and identities of the tricategory of a Segal diagram.
-/
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.StatementNotions.SegalTricategory.Strings

/-!
# Composition and identities of a Segal diagram

In a diagram of bicategories with the Segal condition, two composable arrows have a composite, the
third arrow of a string with these two arrows, and every object has an identity, the degenerate
arrow of the string on this object.

* `CategoryTheory.Pseudofunctor.IsBiequivalence.exists_extension`: homomorphisms extend along
  biequivalences.
* `StatementNotions.SegalTricategory.exists_composition`: composition.
* `StatementNotions.SegalTricategory.exists_identity`: identities.
-/

universe w v u uO w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory Opposite CobordismLurie LabelledSimplex
open AlgebraicTricategory (pt)
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Homomorphisms extend along biequivalences, up to equivalence. -/
theorem IsBiequivalence.exists_extension {L : A ⥤ᵖ B} (hL : L.IsBiequivalence) (F : A ⥤ᵖ C) :
    ∃ (G : B ⥤ᵖ C) (χ : L.comp G ⟶ F), ∀ a, Bicategory.IsEquivalence (χ.app a) := by
  choose g e using hL.1
  have := hL.2
  let e' : ∀ b, L.obj (g b) ≌ b := fun b => (e b).some
  suffices ∃ χ : (L.comp (Whitehead.inverse L g e')).comp F ⟶ (Pseudofunctor.id A).comp F,
      ∀ a, Bicategory.IsEquivalence (χ.app a) by
    rw [comp_assoc, id_comp] at this
    exact ⟨_, this⟩
  refine ⟨StrongTrans.postWhisker (Whitehead.unitTrans L g e') F, fun a => ?_⟩
  obtain ⟨f, ⟨u⟩, ⟨c⟩⟩ := Whitehead.isEquivalence_unitApp L g e' a
  exact ⟨F.map f, ⟨(F.mapId _).symm ≪≫ F.map₂Iso u ≪≫ F.mapComp _ f⟩,
    ⟨(F.mapComp f _).symm ≪≫ F.map₂Iso c ≪≫ F.mapId _⟩⟩

end CategoryTheory.Pseudofunctor

namespace StatementNotions.SegalTricategory

open Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}

/-- Composable arrows in a Segal diagram have composites, which on strings of two arrows are
equivalent to the third arrow of the string. -/
theorem exists_composition (hD : IsSegal D) :
    ∃ (comp : ∀ a b c : O, Arrow D a b × Arrow D b c ⥤ᵖ Arrow D a c)
      (χ : ∀ a b c, (diag (D.obj (op (triple a b c)))).toPseudofunctor.comp
        (((arrow D (triple a b c) 0 1).prod (arrow D (triple a b c) 1 2)).comp (comp a b c)) ⟶
        arrow D (triple a b c) 0 2),
      ∀ a b c τ, Bicategory.IsEquivalence ((χ a b c).app τ) := by
  choose comp h using fun a b c =>
    (isBiequivalence_legs₂ hD a b c).exists_extension (arrow D (triple a b c) 0 2)
  choose χ hχ using fun a b c => by
    have h := h a b c
    rw [legs₂, Pseudofunctor.comp_assoc] at h
    exact h
  exact ⟨comp, χ, hχ⟩

/-- The projection to the terminal bicategory is a biequivalence on the strings on one object. -/
theorem isBiequivalence_point (hD : IsSegal D) (a : O) :
    ((Bicategory.Prod.sectL (D.obj (op (point a))) pt).toPseudofunctor.comp
      (Bicategory.Prod.snd _ _).toPseudofunctor).IsBiequivalence := by
  refine ⟨fun b => ?_, fun X Y => ?_⟩
  · obtain ⟨⟨⟨⟩⟩⟩ := b
    exact ⟨((hD (point a)).2 fun i => i.elim0).choose, ⟨Bicategory.Equivalence.id _⟩⟩
  · have h := (hD (point a)).1 X Y
    exact {
      faithful := ⟨fun _ => h.faithful.map_injective (funext fun i => i.elim0)⟩
      full := ⟨fun _ => ⟨(h.full.map_surjective fun i => i.elim0).choose, Subsingleton.elim _ _⟩⟩
      essSurj := ⟨fun _ => ⟨(h.essSurj.mem_essImage fun i => i.elim0).choose,
        ⟨eqToIso (Discrete.ext (Subsingleton.elim _ _))⟩⟩⟩ }

/-- Objects of a Segal diagram have identities, which on strings on one object are equivalent to the
degenerate arrow of the string. -/
theorem exists_identity (hD : IsSegal D) :
    ∃ (id : ∀ a : O, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Arrow D a a)
      (ι : ∀ a, ((Bicategory.Prod.sectL (D.obj (op (point a))) pt).toPseudofunctor.comp
        (Bicategory.Prod.snd _ _).toPseudofunctor).comp (id a) ⟶ arrow D (point a) 0 0),
      ∀ a τ, Bicategory.IsEquivalence ((ι a).app τ) := by
  choose id ι hι using fun a =>
    (isBiequivalence_point hD a).exists_extension (arrow D (point a) 0 0)
  exact ⟨id, ι, hι⟩

end StatementNotions.SegalTricategory
