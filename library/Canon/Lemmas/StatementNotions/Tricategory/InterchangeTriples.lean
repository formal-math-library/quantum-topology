/-
Interchanges under pseudofunctors, after isomorphisms and of three composites.
-/
import Canon.Lemmas.StatementNotions.Interchange
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Interchanges and composites of identities

Pseudofunctors preserve the interchange of two composites along a square, and the composite of two
1-morphisms that are isomorphic to identities. Three composites may be interchanged in two orders.

## Main definitions

* `StatementNotions.unitPair`: a composite of two 1-morphisms that are identities.

## Main results

* `StatementNotions.map_interchange`, `StatementNotions.map_unitPair`: pseudofunctors preserve both.
* `StatementNotions.interchange_interchange`: interchanges of three composites.
-/

universe w v u w' v' u'

noncomputable section

open CategoryTheory Bicategory

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {E : Type u'} [Bicategory.{w', v'} E]

/-- A pseudofunctor at the inverse of an associator. -/
theorem map₂_associator_inv (R : B ⥤ᵖ E) {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    R.map₂ (α_ f g h).inv = (R.mapComp f (g ≫ h)).hom ≫ R.map f ◁ (R.mapComp g h).hom ≫
      (α_ (R.map f) (R.map g) (R.map h)).inv ≫ (R.mapComp f g).inv ▷ R.map h ≫
        (R.mapComp (f ≫ g) h).inv := by
  rw [← cancel_epi (R.map₂ (α_ f g h).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
    PrelaxFunctor.map₂_id, R.map₂_associator]
  simp

/-- A pseudofunctor preserves interchanges. -/
theorem map_interchange (R : B ⥤ᵖ E) {x₀ x₁ x₂ y₁ y₂ z : B} {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂}
    {w : x₀ ⟶ x₂} {r : x₂ ⟶ y₂} {s : y₂ ⟶ z} {v : x₂ ⟶ z} {t : x₁ ⟶ y₁} {u : y₁ ⟶ y₂}
    (c : w ≅ p ≫ q) (d : v ≅ r ≫ s) (S : q ≫ r ≅ t ≫ u) :
    R.map₂ (interchange c d S).hom ≫ (R.mapComp (p ≫ t) (u ≫ s)).hom ≫
        (R.mapComp p t).hom ▷ R.map (u ≫ s) ≫ (R.map p ≫ R.map t) ◁ (R.mapComp u s).hom =
      (R.mapComp w v).hom ≫ (interchange (R.map₂Iso c ≪≫ R.mapComp p q)
        (R.map₂Iso d ≪≫ R.mapComp r s)
          ((R.mapComp q r).symm ≪≫ R.map₂Iso S ≪≫ R.mapComp t u)).hom := by
  simp only [interchange_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_associator, map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    whiskerLeft_comp, comp_whiskerRight, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc,
    associator_inv_naturality_right_assoc]
  rw [← whisker_exchange_assoc (R.mapComp p q).hom]
  simp

/-- An interchange after an isomorphism with the first composite. -/
theorem interchange_trans_left {x₀ x₁ x₂ y₁ y₂ z : B} {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {w w' : x₀ ⟶ x₂}
    {r : x₂ ⟶ y₂} {s : y₂ ⟶ z} {v : x₂ ⟶ z} {t : x₁ ⟶ y₁} {u : y₁ ⟶ y₂} (x : w' ≅ w)
    (c : w ≅ p ≫ q) (d : v ≅ r ≫ s) (S : q ≫ r ≅ t ≫ u) :
    x.hom ▷ v ≫ (interchange c d S).hom = (interchange (x ≪≫ c) d S).hom := by
  simp [interchange_hom]

/-- An interchange after an isomorphism with the second composite. -/
theorem interchange_trans_right {x₀ x₁ x₂ y₁ y₂ z : B} {p : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {w : x₀ ⟶ x₂}
    {r : x₂ ⟶ y₂} {s : y₂ ⟶ z} {v v' : x₂ ⟶ z} {t : x₁ ⟶ y₁} {u : y₁ ⟶ y₂} (x : v' ≅ v)
    (c : w ≅ p ≫ q) (d : v ≅ r ≫ s) (S : q ≫ r ≅ t ≫ u) :
    w ◁ x.hom ≫ (interchange c d S).hom = (interchange c (x ≪≫ d) S).hom := by
  simp only [interchange_hom, Iso.trans_hom, whiskerLeft_comp]
  rw [whisker_exchange_assoc]
  simp

/-- The composite of two 1-morphisms that are identities is one. -/
def unitPair {x : B} {p q : x ⟶ x} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 x) : p ≫ q ≅ 𝟙 x :=
  whiskerRightIso e q ≪≫ λ_ q ≪≫ e'

/-- A composite of three identities. -/
theorem unitPair_unitPair {x : B} {p q r : x ⟶ x} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 x) (e'' : r ≅ 𝟙 x) :
    (unitPair (unitPair e e') e'').hom = (α_ p q r).hom ≫ (unitPair e (unitPair e' e'')).hom := by
  simp [unitPair]

/-- An isomorphism before the second of two identities. -/
theorem unitPair_trans_right {x : B} {p q q' : x ⟶ x} (e : p ≅ 𝟙 x) (y : q' ≅ q) (e' : q ≅ 𝟙 x) :
    p ◁ y.hom ≫ (unitPair e e').hom = (unitPair e (y ≪≫ e')).hom := by
  simp only [unitPair, Iso.trans_hom, whiskerRightIso_hom]
  rw [whisker_exchange_assoc]
  simp

/-- An isomorphism before the first of two identities. -/
theorem unitPair_trans_left {x : B} {p p' q : x ⟶ x} (y : p' ≅ p) (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 x) :
    y.hom ▷ q ≫ (unitPair e e').hom = (unitPair (y ≪≫ e) e').hom := by
  simp [unitPair]

/-- A pseudofunctor preserves composites of identities. -/
theorem map_unitPair (R : B ⥤ᵖ E) {x : B} {p q : x ⟶ x} (e : p ≅ 𝟙 x) (e' : q ≅ 𝟙 x) :
    R.map₂ (unitPair e e').hom ≫ (R.mapId x).hom = (R.mapComp p q).hom ≫
      (unitPair (R.map₂Iso e ≪≫ R.mapId x) (R.map₂Iso e' ≪≫ R.mapId x)).hom := by
  simp [unitPair]

/-- The associator before a composite of the last two 1-morphisms is natural. -/
theorem associator_comp_naturality {x₀ x₁ x₂ x₃ : B} {p p' : x₀ ⟶ x₁} {q q' : x₁ ⟶ x₂}
    {r r' : x₂ ⟶ x₃} {s s' : x₁ ⟶ x₃} (d : s ≅ q ≫ r) (d' : s' ≅ q' ≫ r') (x : p ⟶ p')
    (y : q ⟶ q') (z : r ⟶ r') (w : s ⟶ s') (h : w ≫ d'.hom = d.hom ≫ y ▷ r ≫ q' ◁ z) :
    ((x ▷ q ≫ p' ◁ y) ▷ r ≫ (p' ≫ q') ◁ z) ≫ (α_ p' q' r' ≪≫ whiskerLeftIso p' d'.symm).hom =
      (α_ p q r ≪≫ whiskerLeftIso p d.symm).hom ≫ x ▷ s ≫ p' ◁ w := by
  have h' : d.inv ≫ w = (y ▷ r ≫ q' ◁ z) ≫ d'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, h']
  simp

/-- Interchanges of three composites, the last one moved first or last. -/
theorem interchange_interchange {x₀ x₁ x₂ x₃ x₄ x₅ x₆ y₁ y₂ y₃ : B} {p₁ : x₀ ⟶ x₁} {p₂ : x₁ ⟶ x₂}
    {q₁ : x₂ ⟶ x₃} {q₂ : x₃ ⟶ x₄} {r₁ : x₄ ⟶ x₅} {r₂ : x₅ ⟶ x₆} {q₁' : x₁ ⟶ y₁} {p₂' : y₁ ⟶ x₃}
    {r₁' : x₃ ⟶ y₂} {q₂' : y₂ ⟶ x₅} {r₁'' : y₁ ⟶ y₃} {p₂'' : y₃ ⟶ y₂} {wp : x₀ ⟶ x₂} {wq : x₂ ⟶ x₄}
    {wr : x₄ ⟶ x₆} (c : wp ≅ p₁ ≫ p₂) (d : wq ≅ q₁ ≫ q₂) (e : wr ≅ r₁ ≫ r₂)
    (S₁₂ : p₂ ≫ q₁ ≅ q₁' ≫ p₂') (S₂₃ : q₂ ≫ r₁ ≅ r₁' ≫ q₂') (S₁₃ : p₂' ≫ r₁' ≅ r₁'' ≫ p₂'') :
    (interchange (interchange c d S₁₂) e
        (α_ _ _ _ ≪≫ whiskerLeftIso p₂' S₂₃ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S₁₃ q₂' ≪≫
          α_ _ _ _)).hom ≫ (α_ p₁ q₁' r₁'').hom ▷ ((p₂'' ≫ q₂') ≫ r₂) ≫
            (p₁ ≫ q₁' ≫ r₁'') ◁ (α_ p₂'' q₂' r₂).hom =
      (α_ wp wq wr).hom ≫ (interchange c (interchange d e S₂₃)
        ((α_ _ _ _).symm ≪≫ whiskerRightIso S₁₂ r₁' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso q₁' S₁₃ ≪≫
          (α_ _ _ _).symm)).hom := by
  simp only [interchange_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ c.hom ▷ (wq ≫ wr) ⊗≫ (p₁ ≫ p₂) ◁ d.hom ▷ wr ⊗≫
          p₁ ◁ (S₁₂.hom ▷ (q₂ ≫ wr) ≫ (q₁' ≫ p₂') ◁ (q₂ ◁ e.hom ⊗≫ S₂₃.hom ▷ r₂)) ⊗≫
            (p₁ ≫ q₁') ◁ S₁₃.hom ▷ (q₂' ≫ r₂) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by
        rw [← whisker_exchange]
        bicategory

end StatementNotions
