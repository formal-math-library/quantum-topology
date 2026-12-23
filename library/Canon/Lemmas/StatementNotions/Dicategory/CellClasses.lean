/-
Classes of 2-cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.EqualEnds

/-!
# Classes of 2-cells of a dicategory object

An isomorphism of 2-cells of a dicategory object lies over two isomorphisms of 1-cells, of the
sources and of the targets. Two 2-cells with the same ends are in one class when an isomorphism
over identities joins them. Classes compose vertically, are whiskered by 1-cells and satisfy the
laws of a bicategory on the nose, with the 2-data of the dicategory object as witnesses.

## Main definitions

* `StatementNotions.CellClasses.Joins`: two 2-cells joined by an isomorphism over given ones.
* `StatementNotions.CellClasses.SameClass`: two 2-cells of one class.
* `StatementNotions.CellClasses.IsCompanion`: the 2-cells that an isomorphism of 1-cells gives.

## Main results

* `StatementNotions.CellClasses.Joins.sameClass_square`: naturality of companions.
* `StatementNotions.CellClasses.sameClass_triangle`, `StatementNotions.CellClasses.sameClass_pentagon`:
  coherence of the companions of associators with identities.
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

noncomputable section

namespace StatementNotions.CellClasses

section Equalities

variable {A : Type*} [Category A] {x y z x' y' : A}

/-- Two identities of equal objects are equal up to equalities of their ends. -/
theorem isEqUpTo_of_isEqToHom {f : x ⟶ y} {g : x' ⟶ y'} (hf : IsEqToHom f) (hg : IsEqToHom g)
    (h : x = x') : IsEqUpTo f g :=
  (hf.isEqUpTo h).trans (hg.isEqUpTo rfl).symm

/-- The identity of two equal objects is one. -/
theorem isEqToHom_eqToHom (h : x = y) : IsEqToHom (eqToHom h) := ⟨h, rfl⟩

end Equalities

variable {K : ConcreteTwoCategory.{u, v}}

section Joins

variable {C : Cells K} {D D' D'' E E' E'' : C.C₁.carrier} {h k l : C.C₂.carrier}

variable (C) in
/-- An isomorphism of 2-cells from `h` to `k` whose source is `φ` and whose target is `ψ`. -/
def Joins {D D' E E' : C.C₁.carrier} (φ : D ⟶ D') (ψ : E ⟶ E') (h k : C.C₂.carrier) : Prop :=
  ∃ e : h ≅ k, IsEqUpTo (C.s₁.toFunctor.map e.hom) φ ∧ IsEqUpTo (C.t₁.toFunctor.map e.hom) ψ

variable (C) in
/-- Two 2-cells of one class: an isomorphism over identities of the two ends joins them. -/
def SameClass (h k : C.C₂.carrier) : Prop :=
  ∃ e : h ≅ k, IsEqToHom (C.s₁.toFunctor.map e.hom) ∧ IsEqToHom (C.t₁.toFunctor.map e.hom)

/-- Isomorphisms of 2-cells compose. -/
theorem Joins.trans {φ : D ⟶ D'} {ψ : E ⟶ E'} {φ' : D' ⟶ D''} {ψ' : E' ⟶ E''}
    (a : Joins C φ ψ h k) (b : Joins C φ' ψ' k l) : Joins C (φ ≫ φ') (ψ ≫ ψ') h l := by
  obtain ⟨e, hs, ht⟩ := a
  obtain ⟨e', hs', ht'⟩ := b
  refine ⟨e ≪≫ e', ?_, ?_⟩
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqUpTo_comp hs hs'
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqUpTo_comp ht ht'

/-- Isomorphisms of 2-cells are inverted. -/
theorem Joins.symm {φ : D ≅ D'} {ψ : E ≅ E'} (a : Joins C φ.hom ψ.hom h k) :
    Joins C φ.inv ψ.inv k h := by
  obtain ⟨e, hs, ht⟩ := a
  exact ⟨e.symm, IsEqUpTo.isoInv (i := C.s₁.toFunctor.mapIso e) (j := φ) hs,
    IsEqUpTo.isoInv (i := C.t₁.toFunctor.mapIso e) (j := ψ) ht⟩

/-- The isomorphisms of the ends may be replaced by equal ones. -/
theorem Joins.congr {D₁ D₁' E₁ E₁' : C.C₁.carrier} {φ : D ⟶ D'} {ψ : E ⟶ E'} {φ₁ : D₁ ⟶ D₁'}
    {ψ₁ : E₁ ⟶ E₁'} (a : Joins C φ ψ h k) (hφ : IsEqUpTo φ φ₁) (hψ : IsEqUpTo ψ ψ₁) :
    Joins C φ₁ ψ₁ h k := by
  obtain ⟨e, hs, ht⟩ := a
  exact ⟨e, hs.trans hφ, ht.trans hψ⟩

/-- An isomorphism over identities makes one class. -/
theorem Joins.sameClass {φ : D ⟶ D'} {ψ : E ⟶ E'} (a : Joins C φ ψ h k) (hφ : IsEqToHom φ)
    (hψ : IsEqToHom ψ) : SameClass C h k := by
  obtain ⟨e, hs, ht⟩ := a
  exact ⟨e, hs.isEqToHom hφ, ht.isEqToHom hψ⟩

/-- One class is an isomorphism over identities. -/
theorem SameClass.joins (a : SameClass C h k) :
    Joins C (𝟙 (C.s₁.toFunctor.obj h)) (𝟙 (C.t₁.toFunctor.obj h)) h k := by
  obtain ⟨e, hs, ht⟩ := a
  exact ⟨e, hs.isEqUpTo rfl |>.trans (isEqUpTo_refl _), ht.isEqUpTo rfl⟩

/-- One class is an isomorphism over identities of the given ends. -/
theorem SameClass.joinsOf (a : SameClass C h k) (hD : C.s₁.toFunctor.obj h = D)
    (hE : C.t₁.toFunctor.obj h = E) : Joins C (𝟙 D) (𝟙 E) h k := by
  subst hD hE
  exact a.joins

theorem SameClass.refl (h : C.C₂.carrier) : SameClass C h h :=
  ⟨Iso.refl h, by simpa using IsEqToHom.refl _, by simpa using IsEqToHom.refl _⟩

theorem SameClass.symm (a : SameClass C h k) : SameClass C k h := by
  obtain ⟨e, hs, ht⟩ := a
  exact ⟨e.symm, IsEqToHom.isoInv (i := C.s₁.toFunctor.mapIso e) hs,
    IsEqToHom.isoInv (i := C.t₁.toFunctor.mapIso e) ht⟩

theorem SameClass.trans (a : SameClass C h k) (b : SameClass C k l) : SameClass C h l := by
  obtain ⟨e, hs, ht⟩ := a
  obtain ⟨e', hs', ht'⟩ := b
  refine ⟨e ≪≫ e', ?_, ?_⟩
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqToHom_comp hs hs'
  · rw [Iso.trans_hom, Functor.map_comp]
    exact isEqToHom_comp ht ht'

theorem SameClass.of_eq (a : h = k) : SameClass C h k := a ▸ SameClass.refl h

end Joins

section Operations

variable {C : Operations K} {D D' E E' F F' G G' : C.C₁.carrier} {h h' k k' : C.C₂.carrier}

/-- The morphism between composites of 1-cells that two matching morphisms make. -/
abbrev mapH (φ : D ⟶ D') (ψ : E ⟶ E')
    (w : IsEqUpTo (C.t₀.toFunctor.map φ) (C.s₀.toFunctor.map ψ)) :
    C.compH D E w.left ⟶ C.compH D' E' w.right :=
  C.hcomp.toFunctor.map (X := ⟨D, E, w.left⟩) (Y := ⟨D', E', w.right⟩) ⟨φ, ψ, w.comm _ _⟩

/-- It depends only on the two morphisms up to equalities of their ends. -/
theorem isEqUpTo_mapH {D₁ D₁' E₁ E₁' : C.C₁.carrier} {φ : D ⟶ D'} {ψ : E ⟶ E'} {φ₁ : D₁ ⟶ D₁'}
    {ψ₁ : E₁ ⟶ E₁'} (hφ : IsEqUpTo φ φ₁) (hψ : IsEqUpTo ψ ψ₁)
    (w : IsEqUpTo (C.t₀.toFunctor.map φ) (C.s₀.toFunctor.map ψ))
    (w₁ : IsEqUpTo (C.t₀.toFunctor.map φ₁) (C.s₀.toFunctor.map ψ₁)) :
    IsEqUpTo (mapH φ ψ w) (mapH φ₁ ψ₁ w₁) := by
  obtain ⟨rfl, rfl, h⟩ := hφ
  obtain ⟨rfl, rfl, h'⟩ := hψ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h'
  subst h h'
  exact isEqUpTo_refl _

/-- Isomorphisms of 2-cells with one isomorphism in the middle compose vertically. -/
theorem Joins.compV {φ : D ⟶ D'} {ψ : E ⟶ E'} {ψ' : G ⟶ G'} {χ : F ⟶ F'}
    (a : Joins C.toCells φ ψ h h') (b : Joins C.toCells ψ' χ k k') (hm : IsEqUpTo ψ ψ')
    (e : C.tgt₁ h = C.src₁ k) (e' : C.tgt₁ h' = C.src₁ k') :
    Joins C.toCells φ χ (C.compV h k e) (C.compV h' k' e') := by
  obtain ⟨i, hs, ht⟩ := a
  obtain ⟨j, hs', ht'⟩ := b
  have w : IsEqUpTo (C.t₁.toFunctor.map i.hom) (C.s₁.toFunctor.map j.hom) :=
    ht.trans (hm.trans hs'.symm)
  refine ⟨C.vcomp.toFunctor.mapIso (StrictPullback.isoMk (x := ⟨h, k, e⟩) (y := ⟨h', k', e'⟩) i j
    (w.comm _ _)), ?_, ?_⟩
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.vcomp_source) _).trans hs
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.vcomp_target) _).trans ht'

/-- Isomorphisms of a 2-cell and of a 1-cell on its right make one of the whiskers. -/
theorem Joins.whR {φ : D ⟶ D'} {ψ : E ⟶ E'} {θ : F ≅ F'} (a : Joins C.toCells φ ψ h h')
    (w : IsEqUpTo (C.t₀.toFunctor.map φ) (C.s₀.toFunctor.map θ.hom))
    (w' : IsEqUpTo (C.t₀.toFunctor.map ψ) (C.s₀.toFunctor.map θ.hom))
    (e : C.tgt₀ (C.src₁ h) = C.src₀ F) (e' : C.tgt₀ (C.src₁ h') = C.src₀ F') :
    Joins C.toCells (mapH φ θ.hom w) (mapH ψ θ.hom w') (C.whR h F e) (C.whR h' F' e') := by
  obtain ⟨i, hs, ht⟩ := a
  have v : IsEqUpTo ((C.t₁ ≫ C.t₀).toFunctor.map i.hom) (C.s₀.toFunctor.map θ.hom) :=
    (ht.map C.t₀.toFunctor).trans w'
  refine ⟨C.whiskerR.toFunctor.mapIso (StrictPullback.isoMk
    (x := ⟨h, F, (C.tgt₀_tgt₁ h).trans e⟩) (y := ⟨h', F', (C.tgt₀_tgt₁ h').trans e'⟩) i θ
    (v.comm _ _)), ?_, ?_⟩
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerR_source) _).trans
      (isEqUpTo_mapH hs (isEqUpTo_refl _) ((hs.map C.t₀.toFunctor).trans w) w)
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerR_target) _).trans
      (isEqUpTo_mapH ht (isEqUpTo_refl _) v w')

/-- Isomorphisms of a 1-cell and of a 2-cell on its right make one of the whiskers. -/
theorem Joins.whL {φ : D ⟶ D'} {ψ : E ⟶ E'} {θ : F ≅ F'} (a : Joins C.toCells φ ψ h h')
    (w : IsEqUpTo (C.t₀.toFunctor.map θ.hom) (C.s₀.toFunctor.map φ))
    (w' : IsEqUpTo (C.t₀.toFunctor.map θ.hom) (C.s₀.toFunctor.map ψ))
    (e : C.tgt₀ F = C.src₀ (C.src₁ h)) (e' : C.tgt₀ F' = C.src₀ (C.src₁ h')) :
    Joins C.toCells (mapH θ.hom φ w) (mapH θ.hom ψ w') (C.whL F h e) (C.whL F' h' e') := by
  obtain ⟨i, hs, ht⟩ := a
  have v : IsEqUpTo (C.t₀.toFunctor.map θ.hom) ((C.s₁ ≫ C.s₀).toFunctor.map i.hom) :=
    w.trans (hs.map C.s₀.toFunctor).symm
  refine ⟨C.whiskerL.toFunctor.mapIso (StrictPullback.isoMk
    (x := ⟨F, h, e⟩) (y := ⟨F', h', e'⟩) θ i (v.comm _ _)), ?_, ?_⟩
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerL_source) _).trans
      (isEqUpTo_mapH (isEqUpTo_refl _) hs v w)
  · exact (isEqUpTo_map (congrArg Hom.toFunctor C.whiskerL_target) _).trans
      (isEqUpTo_mapH (isEqUpTo_refl _) ht (w'.trans (ht.map C.s₀.toFunctor).symm) w')

/-- Identities of equal 1-cells compose to one. -/
theorem isEqToHom_mapH {φ : D ⟶ D'} {ψ : E ⟶ E'} (hφ : IsEqToHom φ) (hψ : IsEqToHom ψ)
    (w : IsEqUpTo (C.t₀.toFunctor.map φ) (C.s₀.toFunctor.map ψ)) : IsEqToHom (mapH φ ψ w) := by
  obtain ⟨rfl, rfl⟩ := hφ
  obtain ⟨rfl, rfl⟩ := hψ
  exact ⟨rfl, C.hcomp.toFunctor.map_id _⟩

/-- Classes are whiskered on the right. -/
theorem SameClass.whR (a : SameClass C.toCells h h') (e : C.tgt₀ (C.src₁ h) = C.src₀ F)
    (e' : C.tgt₀ (C.src₁ h') = C.src₀ F) :
    SameClass C.toCells (C.whR h F e) (C.whR h' F e') := by
  have w : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (C.src₁ h))) (C.s₀.toFunctor.map (𝟙 F)) := by
    simpa using (IsEqToHom.refl _).isEqUpTo e
  have w' : IsEqUpTo (C.t₀.toFunctor.map (𝟙 (C.tgt₁ h))) (C.s₀.toFunctor.map (𝟙 F)) := by
    simpa using (IsEqToHom.refl _).isEqUpTo ((C.tgt₀_tgt₁ h).trans e)
  exact (a.joins.whR (θ := Iso.refl F) w w' e e').sameClass
    (isEqToHom_mapH (IsEqToHom.refl _) (IsEqToHom.refl _) _)
    (isEqToHom_mapH (IsEqToHom.refl _) (IsEqToHom.refl _) _)

/-- Classes are whiskered on the left. -/
theorem SameClass.whL (a : SameClass C.toCells h h') (e : C.tgt₀ F = C.src₀ (C.src₁ h))
    (e' : C.tgt₀ F = C.src₀ (C.src₁ h')) :
    SameClass C.toCells (C.whL F h e) (C.whL F h' e') := by
  have w : IsEqUpTo (C.t₀.toFunctor.map (𝟙 F)) (C.s₀.toFunctor.map (𝟙 (C.src₁ h))) := by
    simpa using (IsEqToHom.refl _).isEqUpTo e
  have w' : IsEqUpTo (C.t₀.toFunctor.map (𝟙 F)) (C.s₀.toFunctor.map (𝟙 (C.tgt₁ h))) := by
    simpa using (IsEqToHom.refl _).isEqUpTo (e.trans (C.src₀_tgt₁ h).symm)
  exact (a.joins.whL (θ := Iso.refl F) w w' e e').sameClass
    (isEqToHom_mapH (IsEqToHom.refl _) (IsEqToHom.refl _) _)
    (isEqToHom_mapH (IsEqToHom.refl _) (IsEqToHom.refl _) _)

variable (C) in
/-- A companion of an isomorphism of 1-cells: a 2-cell joined to the identity of its source by an
isomorphism over it and an identity. -/
def IsCompanion (φ : D ⟶ D') (c : C.C₂.carrier) : Prop :=
  Joins C.toCells (𝟙 D) φ (C.idCell₂ D) c

/-- The source of a companion. -/
theorem IsCompanion.source_eq {φ : D ⟶ D'} {c : C.C₂.carrier} (a : IsCompanion C φ c) :
    C.src₁ c = D := a.elim fun _ w => w.1.right

/-- The target of a companion. -/
theorem IsCompanion.target_eq {φ : D ⟶ D'} {c : C.C₂.carrier} (a : IsCompanion C φ c) :
    C.tgt₁ c = D' := a.elim fun _ w => w.2.right

/-- An isomorphism of 1-cells over identities has a companion. -/
theorem exists_isCompanion (φ : D ≅ D') (hs : IsEqToHom (C.s₀.toFunctor.map φ.hom))
    (ht : IsEqToHom (C.t₀.toFunctor.map φ.hom)) : ∃ c, IsCompanion C φ.hom c := by
  have w (F : C.C₁.carrier ⥤ C.C₀.carrier) (hF : IsEqToHom (F.map φ.hom)) :
      IsEqUpTo (F.map (eqToIso (C.src₁_idCell₂ D)).hom)
        (F.map (eqToIso (C.tgt₁_idCell₂ D) ≪≫ φ).hom) := by
    refine isEqUpTo_of_isEqToHom (IsEqToHom.map F (h := isEqToHom_eqToHom (C.src₁_idCell₂ D))) ?_
      (congrArg F.obj ((C.src₁_idCell₂ D).trans (C.tgt₁_idCell₂ D).symm))
    rw [Iso.trans_hom, F.map_comp]
    exact isEqToHom_comp (IsEqToHom.map F (h := isEqToHom_eqToHom (C.tgt₁_idCell₂ D))) hF
  obtain ⟨c, e, hc, hc', he, he'⟩ := C.fibration₂ (C.idCell₂ D) (eqToIso (C.src₁_idCell₂ D))
    (eqToIso (C.tgt₁_idCell₂ D) ≪≫ φ) (w _ hs) (w _ ht)
  refine ⟨c, e, ⟨C.src₁_idCell₂ D, hc.symm, ?_⟩, ⟨C.tgt₁_idCell₂ D, hc'.symm, ?_⟩⟩
  · rw [← cancel_mono (eqToHom hc)]
    simpa using he
  · rw [← cancel_mono (eqToHom hc')]
    simpa using he'

/-- Two companions of one isomorphism are in one class. -/
theorem IsCompanion.sameClass {φ : D ⟶ D'} {ψ : E ⟶ E'} {c d : C.C₂.carrier}
    (a : IsCompanion C φ c) (b : IsCompanion C ψ d) (w : IsEqUpTo φ ψ) :
    SameClass C.toCells c d := by
  obtain ⟨rfl, rfl, h⟩ := w
  obtain rfl : φ = ψ := by simpa using h
  have := C.isIso₁ φ
  exact ((Joins.symm (φ := Iso.refl _) (ψ := asIso φ) a).trans b).sameClass
    (by simpa using IsEqToHom.refl _) (by simpa using IsEqToHom.refl _)

/-- An isomorphism of 1-cells joins their identities. -/
theorem joins_idCell₂ (φ : D ≅ D') :
    Joins C.toCells φ.hom φ.hom (C.idCell₂ D) (C.idCell₂ D') :=
  ⟨C.id₂.toFunctor.mapIso φ, isEqUpTo_map (congrArg Hom.toFunctor C.id₂_source) φ.hom,
    isEqUpTo_map (congrArg Hom.toFunctor C.id₂_target) φ.hom⟩

/-- A companion read from the identity of its target. -/
theorem IsCompanion.joins_target {φ : D ≅ D'} {c : C.C₂.carrier} (a : IsCompanion C φ.hom c) :
    Joins C.toCells φ.inv (𝟙 D') (C.idCell₂ D') c :=
  ((joins_idCell₂ φ).symm.trans a).congr (by simpa using isEqUpTo_refl φ.inv)
    (by simpa using isEqUpTo_refl (𝟙 D'))

end Operations

section Transformations

variable {C : Transformations K} {D D' E E' F F' G G' : C.C₁.carrier} {h h' k k' : C.C₂.carrier}

/-- An identity on top does not change the class. -/
theorem sameClass_topId (h : C.C₂.carrier) (e : C.tgt₁ (C.idCell₂ D) = C.src₁ h) :
    SameClass C.toCells (C.compV (C.idCell₂ D) h e) h := by
  obtain rfl : D = C.src₁ h := (C.tgt₁_idCell₂ D).symm.trans e
  exact ⟨C.topId h, C.topId_source h, C.topId_target h⟩

/-- An identity below does not change the class. -/
theorem sameClass_bottomId (h : C.C₂.carrier) (e : C.tgt₁ h = C.src₁ (C.idCell₂ D)) :
    SameClass C.toCells (C.compV h (C.idCell₂ D) e) h := by
  obtain rfl : C.tgt₁ h = D := e.trans (C.src₁_idCell₂ D)
  exact ⟨C.bottomId h, C.bottomId_source h, C.bottomId_target h⟩

/-- **The square of an isomorphism of 2-cells.** An isomorphism of 2-cells over two isomorphisms
makes the square with their companions commute up to class. -/
theorem Joins.sameClass_square {φ : D ≅ D'} {ψ : E ≅ E'} (a : Joins C.toCells φ.hom ψ.hom h k)
    {c d : C.C₂.carrier} (hc : IsCompanion C.toOperations φ.hom c)
    (hd : IsCompanion C.toOperations ψ.hom d) (e : C.tgt₁ h = C.src₁ d)
    (e' : C.tgt₁ c = C.src₁ k) : SameClass C.toCells (C.compV h d e) (C.compV c k e') := by
  have hs : C.src₁ h = D := a.elim fun _ w => w.1.left
  have ht : C.tgt₁ h = E := a.elim fun _ w => w.2.left
  have hs' : C.src₁ k = D' := a.elim fun _ w => w.1.right
  have ht' : C.tgt₁ k = E' := a.elim fun _ w => w.2.right
  have e₁ : C.tgt₁ h = C.src₁ (C.idCell₂ E) := ht.trans (C.src₁_idCell₂ E).symm
  have e₂ : C.tgt₁ (C.idCell₂ D') = C.src₁ k := (C.tgt₁_idCell₂ D').trans hs'.symm
  have j₁ : Joins C.toCells (𝟙 D) ψ.hom (C.compV h (C.idCell₂ E) e₁) (C.compV h d e) :=
    ((SameClass.refl h).joinsOf hs ht).compV hd (isEqUpTo_refl _) e₁ e
  have j₂ : Joins C.toCells (𝟙 D) (𝟙 E) (C.compV h (C.idCell₂ E) e₁) h :=
    (sameClass_bottomId h e₁).joinsOf ((C.src₁_compV _ _ _).trans hs)
      ((C.tgt₁_compV _ _ _).trans (C.tgt₁_idCell₂ E))
  have j₃ : Joins C.toCells (𝟙 D') (𝟙 E') k (C.compV (C.idCell₂ D') k e₂) :=
    (sameClass_topId k e₂).symm.joinsOf hs' ht'
  have j₄ : Joins C.toCells φ.inv (𝟙 E') (C.compV (C.idCell₂ D') k e₂) (C.compV c k e') :=
    hc.joins_target.compV ((SameClass.refl k).joinsOf hs' ht') (isEqUpTo_refl _) e₂ e'
  exact ((((Joins.symm (φ := Iso.refl D) j₁).trans j₂).trans a).trans (j₃.trans j₄)).sameClass
    (by simpa using IsEqToHom.refl D) (by simpa using IsEqToHom.refl E')

/-- Companions compose. -/
theorem IsCompanion.compV {φ : D ⟶ D'} {ψ : D' ⟶ E} {c d : C.C₂.carrier}
    (a : IsCompanion C.toOperations φ c) (b : IsCompanion C.toOperations ψ d)
    (e : C.tgt₁ c = C.src₁ d) : IsCompanion C.toOperations (φ ≫ ψ) (C.compV c d e) := by
  have e₁ : C.tgt₁ c = C.src₁ (C.idCell₂ D') := a.target_eq.trans (C.src₁_idCell₂ D').symm
  have j₁ : Joins C.toCells (𝟙 D) (𝟙 D') c (C.compV c (C.idCell₂ D') e₁) :=
    (sameClass_bottomId c e₁).symm.joinsOf a.source_eq a.target_eq
  have j₂ : Joins C.toCells (𝟙 D) ψ (C.compV c (C.idCell₂ D') e₁) (C.compV c d e) :=
    ((SameClass.refl c).joinsOf a.source_eq a.target_eq).compV b (isEqUpTo_refl _) e₁ e
  exact (Joins.trans a (j₁.trans j₂)).congr (by simpa using isEqUpTo_refl (𝟙 D))
    (by simpa using isEqUpTo_refl (φ ≫ ψ))

/-- An identity is a companion of itself. -/
theorem isCompanion_id (D : C.C₁.carrier) : IsCompanion C.toOperations (𝟙 D) (C.idCell₂ D) :=
  (SameClass.refl _).joinsOf (C.src₁_idCell₂ D) (C.tgt₁_idCell₂ D)

/-- The whisker of an identity with a 1-cell on its right is one. -/
theorem sameClass_expandR (D F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ F)
    (e' : C.tgt₀ (C.src₁ (C.idCell₂ D)) = C.src₀ F) :
    SameClass C.toCells (C.whR (C.idCell₂ D) F e') (C.idCell₂ (C.compH D F e)) :=
  ⟨C.expandR D F e, C.expandR_source D F e, C.expandR_target D F e⟩

/-- The whisker of an identity with a 1-cell on its left is one. -/
theorem sameClass_expandL (D F : C.C₁.carrier) (e : C.tgt₀ D = C.src₀ F)
    (e' : C.tgt₀ D = C.src₀ (C.src₁ (C.idCell₂ F))) :
    SameClass C.toCells (C.whL D (C.idCell₂ F) e') (C.idCell₂ (C.compH D F e)) :=
  ⟨C.expandL D F e, C.expandL_source D F e, C.expandL_target D F e⟩

/-- The whisker of a companion with a 1-cell on its right is a companion. -/
theorem IsCompanion.whR {φ : D ⟶ D'} {c : C.C₂.carrier} (a : IsCompanion C.toOperations φ c)
    (w : IsEqUpTo (C.t₀.toFunctor.map φ) (C.s₀.toFunctor.map (𝟙 F)))
    (e : C.tgt₀ (C.src₁ c) = C.src₀ F) :
    IsCompanion C.toOperations (mapH φ (𝟙 F) w) (C.whR c F e) := by
  have e₀ : C.tgt₀ D = C.src₀ F := w.left
  have e₁ : C.tgt₀ (C.src₁ (C.idCell₂ D)) = C.src₀ F := by rw [C.src₁_idCell₂]; exact e₀
  have v : IsEqUpTo (C.t₀.toFunctor.map (𝟙 D)) (C.s₀.toFunctor.map (𝟙 F)) := by
    simpa using (IsEqToHom.refl _).isEqUpTo e₀
  have j₁ : Joins C.toCells (𝟙 (C.compH D F e₀)) (𝟙 (C.compH D F e₀)) (C.idCell₂ (C.compH D F e₀))
      (C.whR (C.idCell₂ D) F e₁) :=
    (sameClass_expandR D F e₀ e₁).symm.joinsOf (C.src₁_idCell₂ _) (C.tgt₁_idCell₂ _)
  have j₂ := Joins.whR (θ := Iso.refl F) a v w e₁ e
  exact (j₁.trans j₂).congr ((IsEqToHom.isEqUpTo (by
    rw [Category.id_comp]
    exact isEqToHom_mapH (IsEqToHom.refl _) (IsEqToHom.refl _) _) rfl))
    (by rw [Category.id_comp]; exact isEqUpTo_refl _)

/-- The whisker of a companion with a 1-cell on its left is a companion. -/
theorem IsCompanion.whL {φ : D ⟶ D'} {c : C.C₂.carrier} (a : IsCompanion C.toOperations φ c)
    (w : IsEqUpTo (C.t₀.toFunctor.map (𝟙 F)) (C.s₀.toFunctor.map φ))
    (e : C.tgt₀ F = C.src₀ (C.src₁ c)) :
    IsCompanion C.toOperations (mapH (𝟙 F) φ w) (C.whL F c e) := by
  have e₀ : C.tgt₀ F = C.src₀ D := w.left
  have e₁ : C.tgt₀ F = C.src₀ (C.src₁ (C.idCell₂ D)) := by rw [C.src₁_idCell₂]; exact e₀
  have v : IsEqUpTo (C.t₀.toFunctor.map (𝟙 F)) (C.s₀.toFunctor.map (𝟙 D)) := by
    simpa using (IsEqToHom.refl _).isEqUpTo e₀
  have j₁ : Joins C.toCells (𝟙 (C.compH F D e₀)) (𝟙 (C.compH F D e₀)) (C.idCell₂ (C.compH F D e₀))
      (C.whL F (C.idCell₂ D) e₁) :=
    (sameClass_expandL F D e₀ e₁).symm.joinsOf (C.src₁_idCell₂ _) (C.tgt₁_idCell₂ _)
  have j₂ := Joins.whL (θ := Iso.refl F) a v w e₁ e
  exact (j₁.trans j₂).congr ((IsEqToHom.isEqUpTo (by
    rw [Category.id_comp]
    exact isEqToHom_mapH (IsEqToHom.refl _) (IsEqToHom.refl _) _) rfl))
    (by rw [Category.id_comp]; exact isEqUpTo_refl _)

/-- The associator of two right whiskers joins them over the associators. -/
theorem joins_whiskerAssocR (h : C.C₂.carrier) (E F : C.C₁.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F)
    (et : C.tgt₀ (C.tgt₁ h) = C.src₀ E) (e₁ : C.tgt₀ (C.src₁ (C.whR h E e)) = C.src₀ F)
    (e₂ : C.tgt₀ (C.src₁ h) = C.src₀ (C.compH E F e')) :
    Joins C.toCells (C.hassoc (C.src₁ h) E F e e').hom (C.hassoc (C.tgt₁ h) E F et e').hom
      (C.whR (C.whR h E e) F e₁) (C.whR h (C.compH E F e') e₂) :=
  ⟨C.whiskerAssocR h E F e e', C.whiskerAssocR_source .., C.whiskerAssocR_target ..⟩

/-- The associator of two left whiskers joins them over the associators. -/
theorem joins_whiskerAssocL (D E : C.C₁.carrier) (k : C.C₂.carrier)
    (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ (C.src₁ k))
    (et : C.tgt₀ E = C.src₀ (C.tgt₁ k)) (e₁ : C.tgt₀ (C.compH D E e) = C.src₀ (C.src₁ k))
    (e₂ : C.tgt₀ D = C.src₀ (C.src₁ (C.whL E k e'))) :
    Joins C.toCells (C.hassoc D E (C.src₁ k) e e').hom (C.hassoc D E (C.tgt₁ k) e et).hom
      (C.whL (C.compH D E e) k e₁) (C.whL D (C.whL E k e') e₂) :=
  ⟨C.whiskerAssocL D E k e e', C.whiskerAssocL_source .., C.whiskerAssocL_target ..⟩

/-- The associator of a left and a right whisker joins them over the associators. -/
theorem joins_whiskerAssocM (D : C.C₁.carrier) (h : C.C₂.carrier) (F : C.C₁.carrier)
    (e : C.tgt₀ D = C.src₀ (C.src₁ h)) (e' : C.tgt₀ (C.src₁ h) = C.src₀ F)
    (et : C.tgt₀ D = C.src₀ (C.tgt₁ h)) (et' : C.tgt₀ (C.tgt₁ h) = C.src₀ F)
    (e₁ : C.tgt₀ (C.src₁ (C.whL D h e)) = C.src₀ F)
    (e₂ : C.tgt₀ D = C.src₀ (C.src₁ (C.whR h F e'))) :
    Joins C.toCells (C.hassoc D (C.src₁ h) F e e').hom (C.hassoc D (C.tgt₁ h) F et et').hom
      (C.whR (C.whL D h e) F e₁) (C.whL D (C.whR h F e') e₂) :=
  ⟨C.whiskerAssocM D h F e e', C.whiskerAssocM_source .., C.whiskerAssocM_target ..⟩

/-- A 2-cell passes the left identity. -/
theorem sameClass_passL (h : C.C₂.carrier) (a : C.C₀.carrier)
    (e : C.tgt₀ (C.idCell₁ a) = C.src₀ (C.src₁ h))
    (e₁ : C.tgt₁ (C.whL (C.idCell₁ a) h e) = C.src₁ (C.leftIdCell (C.tgt₁ h)))
    (e₂ : C.tgt₁ (C.leftIdCell (C.src₁ h)) = C.src₁ h) :
    SameClass C.toCells (C.compV (C.whL (C.idCell₁ a) h e) (C.leftIdCell (C.tgt₁ h)) e₁)
      (C.compV (C.leftIdCell (C.src₁ h)) h e₂) := by
  obtain rfl : a = C.src₀ (C.src₁ h) := (C.tgt₀_idCell₁ a).symm.trans e
  exact ⟨C.passL h, C.passL_source h, C.passL_target h⟩

/-- A 2-cell passes the right identity. -/
theorem sameClass_passR (h : C.C₂.carrier) (a : C.C₀.carrier)
    (e : C.tgt₀ (C.src₁ h) = C.src₀ (C.idCell₁ a))
    (e₁ : C.tgt₁ (C.whR h (C.idCell₁ a) e) = C.src₁ (C.rightIdCell (C.tgt₁ h)))
    (e₂ : C.tgt₁ (C.rightIdCell (C.src₁ h)) = C.src₁ h) :
    SameClass C.toCells (C.compV (C.whR h (C.idCell₁ a) e) (C.rightIdCell (C.tgt₁ h)) e₁)
      (C.compV (C.rightIdCell (C.src₁ h)) h e₂) := by
  obtain rfl : a = C.tgt₀ (C.tgt₁ h) :=
    (C.src₀_idCell₁ a).symm.trans (e.symm.trans (C.tgt₀_tgt₁ h).symm)
  exact ⟨C.passR h, C.passR_source h, C.passR_target h⟩

/-- A member of an invertible family is invertible up to class. -/
theorem exists_inverse {u : C.C₁ ⟶ C.C₂} (hu : IsInvertibleFamily C u) (D : C.C₁.carrier) :
    ∃ (l : C.C₂.carrier) (e : C.tgt₁ (u.toFunctor.obj D) = C.src₁ l)
      (e' : C.tgt₁ l = C.src₁ (u.toFunctor.obj D)),
      SameClass C.toCells (C.compV (u.toFunctor.obj D) l e)
          (C.idCell₂ (C.src₁ (u.toFunctor.obj D))) ∧
        SameClass C.toCells (C.compV l (u.toFunctor.obj D) e')
          (C.idCell₂ (C.tgt₁ (u.toFunctor.obj D))) := by
  obtain ⟨l, hs, ht, η, θ, -, -, hη, hθ, hη', hθ', -⟩ := hu
  exact ⟨l.toFunctor.obj D, Hom.congr_obj hs.symm D, Hom.congr_obj ht D, ⟨η D, hη D, hη' D⟩,
    ⟨θ D, hθ D, hθ' D⟩⟩

/-- **The triangle.** The right identity of one 1-cell, whiskered on the right, is the associator
followed by the left identity of the other, whiskered on the left. -/
theorem sameClass_triangle {b : C.C₀.carrier} (D E : C.C₁.carrier)
    (e : C.tgt₀ D = C.src₀ (C.idCell₁ b)) (e' : C.tgt₀ (C.idCell₁ b) = C.src₀ E)
    {c : C.C₂.carrier}
    (hc : IsCompanion C.toOperations (C.hassoc D (C.idCell₁ b) E e e').hom c)
    (e₁ : C.tgt₀ D = C.src₀ (C.src₁ (C.leftIdCell E)))
    (e₂ : C.tgt₁ c = C.src₁ (C.whL D (C.leftIdCell E) e₁))
    (e₃ : C.tgt₀ (C.src₁ (C.rightIdCell D)) = C.src₀ E) :
    SameClass C.toCells (C.compV c (C.whL D (C.leftIdCell E) e₁) e₂)
      (C.whR (C.rightIdCell D) E e₃) := by
  obtain rfl : b = C.tgt₀ D := (C.src₀_idCell₁ b).symm.trans e.symm
  have e₀ : C.tgt₀ D = C.src₀ E := (C.tgt₀_idCell₁ _).symm.trans e'
  have ht : C.tgt₁ (C.whR (C.rightIdCell D) E e₃) = C.compH D E e₀ := by grind
  have j : Joins C.toCells (C.hassoc D (C.idCell₁ (C.tgt₀ D)) E e e').hom (𝟙 (C.compH D E e₀))
      (C.whR (C.rightIdCell D) E e₃) (C.whL D (C.leftIdCell E) e₁) :=
    ⟨C.flip D E e₀, C.flip_source D E e₀, (C.flip_target D E e₀).isEqUpTo ht⟩
  have e₄ : C.tgt₁ (C.whR (C.rightIdCell D) E e₃) = C.src₁ (C.idCell₂ (C.compH D E e₀)) :=
    ht.trans (C.src₁_idCell₂ _).symm
  exact (Joins.sameClass_square (ψ := Iso.refl _) j hc (isCompanion_id _) e₄ e₂).symm.trans
    (sameClass_bottomId _ e₄)

/-- **The pentagon.** Companions of the five associators of four 1-cells compose to one class. -/
theorem sameClass_pentagon (hp : Diagram.HassocPentagon C) {D E F G : C.C₁.carrier}
    (e : C.tgt₀ D = C.src₀ E) (e' : C.tgt₀ E = C.src₀ F) (e'' : C.tgt₀ F = C.src₀ G)
    {a b c d f : C.C₂.carrier}
    (ha : IsCompanion C.toOperations (C.hassoc D E F e e').hom a)
    (hb : IsCompanion C.toOperations (C.hassoc D (C.compH E F e') G (by grind) (by grind)).hom b)
    (hc : IsCompanion C.toOperations (C.hassoc E F G e' e'').hom c)
    (hd : IsCompanion C.toOperations (C.hassoc (C.compH D E e) F G (by grind) (by grind)).hom d)
    (hf : IsCompanion C.toOperations (C.hassoc D E (C.compH F G e'') e (by grind)).hom f)
    (ea : C.tgt₀ (C.src₁ a) = C.src₀ G) (ec : C.tgt₀ D = C.src₀ (C.src₁ c))
    (e₁ : C.tgt₁ b = C.src₁ (C.whL D c ec))
    (e₂ : C.tgt₁ (C.whR a G ea) = C.src₁ (C.compV b (C.whL D c ec) e₁))
    (e₃ : C.tgt₁ d = C.src₁ f) :
    SameClass C.toCells (C.compV (C.whR a G ea) (C.compV b (C.whL D c ec) e₁) e₂)
      (C.compV d f e₃) := by
  have wa : IsEqUpTo (C.t₀.toFunctor.map (C.hassoc D E F e e').hom)
      (C.s₀.toFunctor.map (𝟙 G)) := by
    rw [Functor.map_id]
    exact (C.hassoc_target D E F e e').isEqUpTo (by grind)
  have wc : IsEqUpTo (C.t₀.toFunctor.map (𝟙 D))
      (C.s₀.toFunctor.map (C.hassoc E F G e' e'').hom) := by
    rw [Functor.map_id]
    exact (C.hassoc_source E F G e' e'').isEqUpTo' (by grind)
  have h₁ := ha.whR wa ea
  have h₂ := hc.whL wc ec
  refine (h₁.compV (hb.compV h₂ e₁) e₂).sameClass (hd.compV hf e₃) ?_
  have := isEqUpTo_of_agree (hp D E F G e e' e'')
  simp only [glue, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp] at this
  exact this.symm

end Transformations

end StatementNotions.CellClasses
