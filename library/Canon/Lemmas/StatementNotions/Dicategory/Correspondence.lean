/-
Classes of 2-morphisms of a dicategory object along isomorphisms of 1-cells.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Squares

/-!
# Corresponding classes of 2-morphisms

Isomorphisms of the source and of the target of a 2-morphism of a dicategory object, with the same
values on 0-cells, move the 2-morphism to another one, which is unique up to isomorphism. This is
compatible with all operations and constraints of the homotopy 2-category.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.Corresponds`: classes of 2-morphisms that correspond along
  isomorphisms of 1-cells.
* `StatementNotions.HomotopyTwoCategory.IsCompanionClass`: the class of the 2-morphisms that an
  isomorphism of 1-cells gives.

## Main results

* `StatementNotions.HomotopyTwoCategory.exists_iso_corresponds`,
  `StatementNotions.HomotopyTwoCategory.Corresponds.unique`: there is one corresponding class.
* `StatementNotions.HomotopyTwoCategory.corresponds_associator`,
  `StatementNotions.HomotopyTwoCategory.corresponds_leftUnitor`,
  `StatementNotions.HomotopyTwoCategory.corresponds_rightUnitor`: the constraints correspond.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K}
  {a b c d a' b' c' d' : HomotopyTwoCategory C}

/-- The classes `x` and `y` of 2-morphisms correspond along the isomorphisms `p` and `q` of 1-cells:
an isomorphism of 2-cells leads from `x` to `y`, over `p` and `q`. -/
def Corresponds {D E : a ⟶ b} {D' E' : a' ⟶ b'} (p : D.as.1 ⟶ D'.as.1) (q : E.as.1 ⟶ E'.as.1)
    (x : D ⟶ E) (y : D' ⟶ E') : Prop :=
  ∃ (h : D.as ⟶ E.as) (k : D'.as ⟶ E'.as),
    homMk h = x ∧ homMk k = y ∧ Joins C.toCells p q h.1 k.1

section Vertical

variable {D E F : a ⟶ b} {D' E' F' : a' ⟶ b'} {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1}
  {r : F.as.1 ⟶ F'.as.1} {x : D ⟶ E} {y : D' ⟶ E'}

/-- The corresponding class is unique. -/
theorem Corresponds.unique {y' : D' ⟶ E'} (h : Corresponds p q x y) (h' : Corresponds p q x y') :
    y = y' := by
  obtain ⟨h, k, rfl, rfl, j⟩ := h
  obtain ⟨h', k', e, rfl, j'⟩ := h'
  have := C.isIso₁ p
  have := C.isIso₁ q
  have s := nonempty_iso_iff.1 (homMk_eq_iff.1 e.symm)
  refine homMk_eq_of_sameClass (((Joins.symm (φ := asIso p) (ψ := asIso q) j).trans
    ((s.joinsOf h.2.1 h.2.2).trans j')).sameClass ?_ ?_)
  · simpa using IsEqToHom.refl _
  · simpa using IsEqToHom.refl _

/-- Equal isomorphisms and classes may be exchanged. -/
theorem Corresponds.congr {p' : D.as.1 ⟶ D'.as.1} {q' : E.as.1 ⟶ E'.as.1} {x' : D ⟶ E}
    (h : Corresponds p q x y) (hp : p = p') (hq : q = q') (hx : x = x') : Corresponds p' q' x' y :=
  hp ▸ hq ▸ hx ▸ h

/-- Identities correspond. -/
theorem corresponds_id (p : D.as.1 ⟶ D'.as.1) : Corresponds p p (𝟙 D) (𝟙 D') :=
  have := C.isIso₁ p
  ⟨𝟙 D.as, 𝟙 D'.as, rfl, rfl, joins_idCell₂ (asIso p)⟩

/-- Composites of corresponding classes correspond. -/
theorem Corresponds.comp (h : Corresponds p q x y) {x' : E ⟶ F} {y' : E' ⟶ F'}
    (h' : Corresponds q r x' y') : Corresponds p r (x ≫ x') (y ≫ y') := by
  obtain ⟨h, k, rfl, rfl, j⟩ := h
  obtain ⟨h', k', rfl, rfl, j'⟩ := h'
  exact ⟨h ≫ h', k ≫ k', rfl, rfl, j.compV j' (isEqUpTo_refl q) _ _⟩

/-- Classes correspond along identities when they are equal. -/
theorem corresponds_self (x : D ⟶ E) : Corresponds (𝟙 D.as.1) (𝟙 E.as.1) x x := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep x
  exact ⟨h, h, rfl, rfl, (SameClass.refl h.1).joinsOf h.2.1 h.2.2⟩

/-- A class can be moved along isomorphisms of its source and of its target. -/
theorem exists_corresponds (p : D.as.1 ⟶ D'.as.1) (q : E.as.1 ⟶ E'.as.1)
    (hs : IsEqUpTo (C.s₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (ht : IsEqUpTo (C.t₀.toFunctor.map p) (C.t₀.toFunctor.map q)) (x : D ⟶ E) :
    ∃ y : D' ⟶ E', Corresponds p q x y := by
  obtain ⟨⟨h, h₁, h₂⟩, rfl⟩ := Quotient.exists_rep x
  have := C.isIso₁ p
  have := C.isIso₁ q
  have w (F : C.C₁.carrier ⥤ C.C₀.carrier) (hF : IsEqUpTo (F.map p) (F.map q)) :
      IsEqUpTo (F.map (eqToIso h₁ ≪≫ asIso p).hom) (F.map (eqToIso h₂ ≪≫ asIso q).hom) := by
    refine (IsEqUpTo.map ?_ F).trans (hF.trans (IsEqUpTo.map ?_ F))
    · exact ⟨h₁, rfl, by simp⟩
    · exact ⟨h₂.symm, rfl, by simp⟩
  obtain ⟨k, e, k₁, k₂, es, et⟩ := C.fibration₂ h (eqToIso h₁ ≪≫ asIso p) (eqToIso h₂ ≪≫ asIso q)
    (w _ hs) (w _ ht)
  refine ⟨homMk ⟨k, k₁, k₂⟩, ⟨h, h₁, h₂⟩, ⟨k, k₁, k₂⟩, rfl, rfl, e, ⟨h₁, k₁.symm, ?_⟩,
    ⟨h₂, k₂.symm, ?_⟩⟩
  · rw [← cancel_mono (eqToHom k₁)]
    simpa using es
  · rw [← cancel_mono (eqToHom k₂)]
    simpa using et

/-- Inverses of corresponding classes correspond. -/
theorem Corresponds.symm {x : D ≅ E} {y : D' ≅ E'} (h : Corresponds p q x.hom y.hom)
    (hs : IsEqUpTo (C.s₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (ht : IsEqUpTo (C.t₀.toFunctor.map p) (C.t₀.toFunctor.map q)) :
    Corresponds q p x.inv y.inv := by
  obtain ⟨z, hz⟩ := exists_corresponds q p hs.symm ht.symm x.inv
  have e : y.hom ≫ z = 𝟙 D' := by
    refine (h.comp hz).unique ?_
    rw [x.hom_inv_id]
    exact corresponds_id p
  obtain rfl : z = y.inv := ((Iso.eq_inv_comp y).2 e).trans (Category.comp_id _)
  exact hz

/-- An isomorphism can be moved along isomorphisms of its source and of its target. -/
theorem exists_iso_corresponds (p : D.as.1 ⟶ D'.as.1) (q : E.as.1 ⟶ E'.as.1)
    (hs : IsEqUpTo (C.s₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (ht : IsEqUpTo (C.t₀.toFunctor.map p) (C.t₀.toFunctor.map q)) (x : D ≅ E) :
    ∃ y : D' ≅ E', Corresponds p q x.hom y.hom := by
  obtain ⟨y, hy⟩ := exists_corresponds p q hs ht x.hom
  obtain ⟨z, hz⟩ := exists_corresponds q p hs.symm ht.symm x.inv
  refine ⟨⟨y, z, (hy.comp hz).unique ?_, (hz.comp hy).unique ?_⟩, hy⟩
  · exact x.hom_inv_id ▸ corresponds_id p
  · exact x.inv_hom_id ▸ corresponds_id q

end Vertical

section Composites

variable {a'' b'' : HomotopyTwoCategory C} {D E : a ⟶ b} {D' E' : a' ⟶ b'} {D'' E'' : a'' ⟶ b''}
  {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1} {p' : D'.as.1 ⟶ D''.as.1} {q' : E'.as.1 ⟶ E''.as.1}
  {x : D ⟶ E} {y : D' ⟶ E'} {z : D'' ⟶ E''}

/-- Isomorphisms along which classes correspond agree on sources. -/
theorem Corresponds.source (h : Corresponds p q x y) :
    IsEqUpTo (C.s₀.toFunctor.map p) (C.s₀.toFunctor.map q) := by
  obtain ⟨_, _, _, _, e, hs, ht⟩ := h
  exact (hs.map C.s₀.toFunctor).symm.trans ((isEqUpTo_map
    (congrArg Hom.toFunctor C.target_source) e.hom).symm.trans (ht.map C.s₀.toFunctor))

/-- Isomorphisms along which classes correspond agree on targets. -/
theorem Corresponds.target (h : Corresponds p q x y) :
    IsEqUpTo (C.t₀.toFunctor.map p) (C.t₀.toFunctor.map q) := by
  obtain ⟨_, _, _, _, e, hs, ht⟩ := h
  exact (hs.map C.t₀.toFunctor).symm.trans ((isEqUpTo_map
    (congrArg Hom.toFunctor C.target_target) e.hom).symm.trans (ht.map C.t₀.toFunctor))

/-- Classes that correspond to one class along isomorphisms correspond. -/
theorem Corresponds.trans (h : Corresponds p q x y) (h' : Corresponds p' q' y z) :
    Corresponds (p ≫ p') (q ≫ q') x z := by
  obtain ⟨h, k, rfl, rfl, j⟩ := h
  obtain ⟨k', l, e, rfl, j'⟩ := h'
  have s := nonempty_iso_iff.1 (homMk_eq_iff.1 e.symm)
  exact ⟨h, l, rfl, rfl, ((j.trans (s.joinsOf k.2.1 k.2.2)).trans j').congr
    (isEqUpTo_of_eq (by simp)) (isEqUpTo_of_eq (by simp))⟩

end Composites

section Horizontal

/-- Corresponding classes with isomorphic 1-morphisms on their left correspond. -/
theorem Corresponds.whiskerLeft {D : a ⟶ b} {D' : a' ⟶ b'} {E F : b ⟶ c} {E' F' : b' ⟶ c'}
    {d : D.as.1 ⟶ D'.as.1} {p : E.as.1 ⟶ E'.as.1} {q : F.as.1 ⟶ F'.as.1} {x : E ⟶ F} {y : E' ⟶ F'}
    (h : Corresponds p q x y) (w : IsEqUpTo (C.t₀.toFunctor.map d) (C.s₀.toFunctor.map p))
    (w' : IsEqUpTo (C.t₀.toFunctor.map d) (C.s₀.toFunctor.map q)) :
    Corresponds (D := D ≫ E) (E := D ≫ F) (D' := D' ≫ E') (E' := D' ≫ F') (mapH d p w) (mapH d q w')
      (D ◁ x) (D' ◁ y) := by
  obtain ⟨h, k, rfl, rfl, j⟩ := h
  have := C.isIso₁ d
  exact ⟨whiskerL D.as h, whiskerL D'.as k, rfl, rfl, j.whL (θ := asIso d) w w' _ _⟩

/-- Corresponding classes with isomorphic 1-morphisms on their right correspond. -/
theorem Corresponds.whiskerRight {D E : a ⟶ b} {D' E' : a' ⟶ b'} {F : b ⟶ c} {F' : b' ⟶ c'}
    {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1} {d : F.as.1 ⟶ F'.as.1} {x : D ⟶ E} {y : D' ⟶ E'}
    (h : Corresponds p q x y) (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map d))
    (w' : IsEqUpTo (C.t₀.toFunctor.map q) (C.s₀.toFunctor.map d)) :
    Corresponds (D := D ≫ F) (E := E ≫ F) (D' := D' ≫ F') (E' := E' ≫ F') (mapH p d w) (mapH q d w')
      (x ▷ F) (y ▷ F') := by
  obtain ⟨h, k, rfl, rfl, j⟩ := h
  have := C.isIso₁ d
  exact ⟨whiskerR h F.as, whiskerR k F'.as, rfl, rfl,
    j.whR (θ := asIso d) w w' (composableR h F.as) (composableR k F'.as)⟩

/-- Companions of isomorphisms in a commutative square are joined over the other two sides. -/
theorem joins_of_isCompanion {D D' E E' : C.C₁.carrier} {p : D ⟶ D'} {q : E ⟶ E'} {φ : D ⟶ E}
    {φ' : D' ⟶ E'} {k k' : C.C₂.carrier} (hk : IsCompanion C.toOperations φ k)
    (hk' : IsCompanion C.toOperations φ' k') (h : φ ≫ q = p ≫ φ') : Joins C.toCells p q k k' := by
  have := C.isIso₁ p
  have := C.isIso₁ φ
  refine (((Joins.symm (φ := Iso.refl D) (ψ := asIso φ) hk).trans
    (joins_idCell₂ (asIso p))).trans hk').congr (isEqUpTo_of_eq (by simp)) (isEqUpTo_of_eq ?_)
  simp [← h]

/-- Associators correspond. -/
theorem corresponds_associator {D : a ⟶ b} {E : b ⟶ c} {F : c ⟶ d} {D' : a' ⟶ b'} {E' : b' ⟶ c'}
    {F' : c' ⟶ d'} (p : D.as.1 ⟶ D'.as.1) (q : E.as.1 ⟶ E'.as.1) (r : F.as.1 ⟶ F'.as.1)
    (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (w' : IsEqUpTo (C.t₀.toFunctor.map q) (C.s₀.toFunctor.map r))
    (v : IsEqUpTo (C.t₀.toFunctor.map (mapH p q w)) (C.s₀.toFunctor.map r))
    (v' : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map (mapH q r w'))) :
    Corresponds (D := (D ≫ E) ≫ F) (E := D ≫ E ≫ F) (D' := (D' ≫ E') ≫ F') (E' := D' ≫ E' ≫ F')
      (mapH (mapH p q w) r v) (mapH p (mapH q r w') v') (α_ D E F).hom (α_ D' E' F').hom :=
  ⟨_, _, rfl, rfl, joins_of_isCompanion (isCompanion_assocOne D.as E.as F.as rfl rfl rfl _ _)
    (isCompanion_assocOne D'.as E'.as F'.as rfl rfl rfl _ _)
    (naturality_of_isTwoIso C.hassoc_isTwoIso
      (x := ⟨⟨D.as.1, E.as.1, w.left⟩, F.as.1, w'.left⟩)
      (y := ⟨⟨D'.as.1, E'.as.1, w.right⟩, F'.as.1, w'.right⟩)
      ⟨⟨p, q, w.comm _ _⟩, r, w'.comm _ _⟩).symm⟩

/-- The class `x` of 2-morphisms is that of a companion of the isomorphism `φ` of 1-cells. -/
def IsCompanionClass {D E : a ⟶ b} (φ : D.as.1 ⟶ E.as.1) (x : D ⟶ E) : Prop :=
  ∃ h : D.as ⟶ E.as, homMk h = x ∧ IsCompanion C.toOperations φ h.1

/-- An isomorphism over identities gives the class of a companion. -/
theorem isCompanionClass_companionIso {D E : a ⟶ b} (φ : D.as.1 ≅ E.as.1)
    (hs : IsEqToHom (C.s₀.toFunctor.map φ.hom)) (ht : IsEqToHom (C.t₀.toFunctor.map φ.hom)) :
    IsCompanionClass (D := D) (E := E) φ.hom (companionIso φ hs ht).hom :=
  ⟨_, rfl, isCompanion_companion φ hs ht⟩

/-- An identity is a companion of an identity. -/
theorem isCompanionClass_id (D : a ⟶ b) : IsCompanionClass (𝟙 D.as.1) (𝟙 D) :=
  ⟨𝟙 D.as, rfl, isCompanion_id D.as.1⟩

/-- Classes of companions compose. -/
theorem IsCompanionClass.comp {D E F : a ⟶ b} {φ : D.as.1 ⟶ E.as.1} {ψ : E.as.1 ⟶ F.as.1}
    {x : D ⟶ E} {y : E ⟶ F} (hx : IsCompanionClass φ x) (hy : IsCompanionClass ψ y) :
    IsCompanionClass (φ ≫ ψ) (x ≫ y) := by
  obtain ⟨h, rfl, hh⟩ := hx
  obtain ⟨k, rfl, hk⟩ := hy
  exact ⟨h ≫ k, rfl, hh.compV hk _⟩

/-- Classes of companions of isomorphisms in a commutative square correspond. -/
theorem IsCompanionClass.corresponds {D E : a ⟶ b} {D' E' : a' ⟶ b'} {φ : D.as.1 ⟶ E.as.1}
    {φ' : D'.as.1 ⟶ E'.as.1} {x : D ⟶ E} {y : D' ⟶ E'} (hx : IsCompanionClass φ x)
    (hy : IsCompanionClass φ' y) {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1}
    (h : φ ≫ q = p ≫ φ') : Corresponds p q x y := by
  obtain ⟨k, rfl, hk⟩ := hx
  obtain ⟨k', rfl, hk'⟩ := hy
  exact ⟨k, k', rfl, rfl, joins_of_isCompanion hk hk' h⟩

variable {D : a ⟶ b} {D' : a' ⟶ b'} (p : D.as.1 ⟶ D'.as.1)

/-- Left unitors correspond. -/
theorem corresponds_leftUnitor {φ : a.cell ⟶ a'.cell} (h : IsEqUpTo (C.s₀.toFunctor.map p) φ)
    (w : IsEqUpTo (C.t₀.toFunctor.map (C.id₁.toFunctor.map φ)) (C.s₀.toFunctor.map p)) :
    Corresponds (D := 𝟙 a ≫ D) (D' := 𝟙 a' ≫ D') (mapH (C.id₁.toFunctor.map φ) p w) p (λ_ D).hom
      (λ_ D').hom := by
  have := C.isIso₁ p
  have e : IsEqUpTo (C.t₀.toFunctor.map (C.id₁.toFunctor.map (C.s₀.toFunctor.map p)))
      (C.s₀.toFunctor.map p) := isEqUpTo_map (congrArg Hom.toFunctor C.id₁_target) _
  exact ⟨_, _, rfl, rfl, C.leftId.toFunctor.mapIso (asIso p),
    (isEqUpTo_map (congrArg Hom.toFunctor C.leftId_source) p).trans
      (isEqUpTo_mapH (h.map C.id₁.toFunctor) (isEqUpTo_refl p) e w),
    isEqUpTo_map (congrArg Hom.toFunctor C.leftId_target) p⟩

/-- Right unitors correspond. -/
theorem corresponds_rightUnitor {φ : b.cell ⟶ b'.cell} (h : IsEqUpTo (C.t₀.toFunctor.map p) φ)
    (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map (C.id₁.toFunctor.map φ))) :
    Corresponds (D := D ≫ 𝟙 b) (D' := D' ≫ 𝟙 b') (mapH p (C.id₁.toFunctor.map φ) w) p (ρ_ D).hom
      (ρ_ D').hom := by
  have := C.isIso₁ p
  have e : IsEqUpTo (C.t₀.toFunctor.map p)
      (C.s₀.toFunctor.map (C.id₁.toFunctor.map (C.t₀.toFunctor.map p))) :=
    (isEqUpTo_map (congrArg Hom.toFunctor C.id₁_source) _).symm
  exact ⟨_, _, rfl, rfl, C.rightId.toFunctor.mapIso (asIso p),
    (isEqUpTo_map (congrArg Hom.toFunctor C.rightId_source) p).trans
      (isEqUpTo_mapH (isEqUpTo_refl p) (h.map C.id₁.toFunctor) e w),
    isEqUpTo_map (congrArg Hom.toFunctor C.rightId_target) p⟩

end Horizontal

end StatementNotions.HomotopyTwoCategory
