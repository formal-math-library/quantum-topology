/-
2-morphisms read along isomorphisms of their sources and targets.
-/
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Readings of 2-morphisms

A 2-morphism `η` reads as `η'` along isomorphisms of its source and target when it is carried to
`η'` by them. Readings pass through composition, inverses, whiskering and associators, so that an
equation of pastings follows from the equation of the read cells.

* `FarTopology.Fusion.readComp`: the isomorphism of a composite of two read 1-morphisms.
* `FarTopology.Fusion.Reads`: the relation.
* `FarTopology.Fusion.Reads.eq`: equal readings give equal 2-morphisms.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q] {a b c d : Q}

/-- The isomorphism of a composite from those of its factors. -/
abbrev readComp {f f' : a ⟶ b} {g g' : b ⟶ c} (e : f ≅ f') (e' : g ≅ g') : f ≫ g ≅ f' ≫ g' :=
  whiskerRightIso e g ≪≫ whiskerLeftIso f' e'

/-- The 2-morphism `η` reads as `η'` along the two isomorphisms. -/
def Reads {f g f' g' : a ⟶ b} (η : f ⟶ g) (ef : f ≅ f') (eg : g ≅ g') (η' : f' ⟶ g') : Prop :=
  η ≫ eg.hom = ef.hom ≫ η'

namespace Reads

section Basic

variable {f g h f' g' h' : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} {ef : f ≅ f'} {eg : g ≅ g'}
  {eh : h ≅ h'} {η' : f' ⟶ g'} {θ' : g' ⟶ h'}

/-- Every 2-morphism reads as its conjugate. -/
theorem mk (η : f ⟶ g) (ef : f ≅ f') (eg : g ≅ g') :
    Reads η ef eg (ef.inv ≫ η ≫ eg.hom) := by
  simp [Reads]

/-- Identities read as identities. -/
theorem id : Reads (𝟙 f) ef ef (𝟙 f') := by simp [Reads]

/-- Composites read as composites. -/
theorem comp (hη : Reads η ef eg η') (hθ : Reads θ eg eh θ') :
    Reads (η ≫ θ) ef eh (η' ≫ θ') := by
  unfold Reads at *
  rw [Category.assoc, hθ, ← Category.assoc, hη, Category.assoc]

/-- Inverses read as inverses. -/
theorem inv {η : f ≅ g} {η' : f' ≅ g'} (h : Reads η.hom ef eg η'.hom) :
    Reads η.inv eg ef η'.inv := by
  unfold Reads at *
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h.symm

/-- A reading may be rewritten. -/
theorem of_eq {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : Reads η ef eg η') (e : θ = η) (e' : η' = θ') :
    Reads θ ef eg θ' :=
  e ▸ e' ▸ h

/-- Equal readings give equal 2-morphisms. -/
theorem eq {θ : f ⟶ g} {θ' : f' ⟶ g'} (hη : Reads η ef eg η') (hθ : Reads θ ef eg θ')
    (e : η' = θ') : η = θ := by
  unfold Reads at *
  rw [← cancel_mono eg.hom, hη, hθ, e]

end Basic

/-- Left whiskerings read as left whiskerings. -/
theorem whiskerLeft {p p' : a ⟶ b} {f g f' g' : b ⟶ c} {ep : p ≅ p'} {η : f ⟶ g} {ef : f ≅ f'}
    {eg : g ≅ g'} {η' : f' ⟶ g'} (h : Reads η ef eg η') :
    Reads (p ◁ η) (readComp ep ef) (readComp ep eg) (p' ◁ η') := by
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, h, Bicategory.whiskerLeft_comp]

/-- Right whiskerings read as right whiskerings. -/
theorem whiskerRight {f g f' g' : a ⟶ b} {p p' : b ⟶ c} {ep : p ≅ p'} {η : f ⟶ g} {ef : f ≅ f'}
    {eg : g ≅ g'} {η' : f' ⟶ g'} (h : Reads η ef eg η') :
    Reads (η ▷ p) (readComp ef ep) (readComp eg ep) (η' ▷ p') := by
  unfold Reads at *
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, whisker_exchange]

/-- Associators read as associators. -/
theorem associator {f f' : a ⟶ b} {g g' : b ⟶ c} {k k' : c ⟶ d} {ef : f ≅ f'} {eg : g ≅ g'}
    {ek : k ≅ k'} :
    Reads (α_ f g k).hom (readComp (readComp ef eg) ek) (readComp ef (readComp eg ek))
      (α_ f' g' k').hom := by
  simp [Reads, readComp]

/-- Inverse associators read as inverse associators. -/
theorem associator_inv {f f' : a ⟶ b} {g g' : b ⟶ c} {k k' : c ⟶ d} {ef : f ≅ f'}
    {eg : g ≅ g'} {ek : k ≅ k'} :
    Reads (α_ f g k).inv (readComp ef (readComp eg ek)) (readComp (readComp ef eg) ek)
      (α_ f' g' k').inv :=
  associator.inv

end Reads

end FarTopology.Fusion
