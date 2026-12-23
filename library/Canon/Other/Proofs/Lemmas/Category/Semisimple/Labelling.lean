import Canon.Other.Proofs.Lemmas.Category.Semisimple.Presentation
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Coherent 2-cells between labelled linear functors

A labelling of a linear functor by presentations says which label the value at a label is
isomorphic to. A 2-cell is coherent if on labels it is the composite of the two labelling
isomorphisms. Such 2-cells are unique, exist whenever the maps of labels agree, and are closed
under composition, inversion and whiskering; so equations between them hold automatically.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Bicategory

variable {k : Type u} [Field k]
variable {A B C : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- A labelling of a functor: a functor of labels and a natural isomorphism on the values at the
labels. -/
class Labelled (F : A ⟶ B) (P : Presentation A) (Q : outParam (Presentation B)) where
  /-- The functor of labels. -/
  map : P.Label ⥤ Q.Label
  /-- The value at a label is presented by the new label. -/
  iso : P.functor ⋙ F.functor ≅ map ⋙ Q.functor

/-- The identity is labelled by the identity. -/
@[simps]
instance Labelled.id (P : Presentation A) : Labelled (𝟙 A) P P where
  map := 𝟭 P.Label
  iso := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

/-- A composite is labelled by the composite. -/
@[simps]
instance Labelled.comp (F : A ⟶ B) (G : B ⟶ C) (P : Presentation A) {Q : Presentation B}
    {R : Presentation C} [Labelled F P Q] [Labelled G Q R] : Labelled (F ≫ G) P R where
  map := (Labelled.map F (P := P)) ⋙ (Labelled.map G (P := Q))
  iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Labelled.iso (F := F)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Labelled.iso (F := G)) ≪≫
    (Functor.associator _ _ _).symm

/-- A linear functor labels itself in the presentations of categories by themselves. -/
@[simps, instance_reducible]
def Labelled.self (F : A ⟶ B) : Labelled F (.self A) (.self B) where
  map := F.functor
  iso := Iso.refl _

/-- The labelling of a composite at a label. -/
theorem Labelled.comp_iso_hom_app (F : A ⟶ B) (G : B ⟶ C) (P : Presentation A) {Q : Presentation B}
    {R : Presentation C} [Labelled F P Q] [Labelled G Q R] (x : P.Label) :
    (Labelled.iso (F := F ≫ G) (P := P)).hom.app x =
      G.functor.map ((Labelled.iso (F := F) (P := P)).hom.app x) ≫
        (Labelled.iso (F := G) (P := Q)).hom.app ((Labelled.map F (P := P)).obj x) := by
  simp

/-- The inverse labelling of a composite at a label. -/
theorem Labelled.comp_iso_inv_app (F : A ⟶ B) (G : B ⟶ C) (P : Presentation A) {Q : Presentation B}
    {R : Presentation C} [Labelled F P Q] [Labelled G Q R] (x : P.Label) :
    (Labelled.iso (F := F ≫ G) (P := P)).inv.app x =
      (Labelled.iso (F := G) (P := Q)).inv.app ((Labelled.map F (P := P)).obj x) ≫
        G.functor.map ((Labelled.iso (F := F) (P := P)).inv.app x) := by
  simp

/-- The labelling of an identity at a label is an identity. -/
theorem Labelled.id_iso_hom_app (P : Presentation A) (x : P.Label) :
    (Labelled.iso (F := 𝟙 A) (P := P)).hom.app x = 𝟙 (P.functor.obj x) := by
  simp

/-- A 2-cell is coherent if the two functors of labels agree on objects and on labels it is the
composite of the two labelling isomorphisms. -/
class LabelCoherent {F G : A ⟶ B} (η : F ⟶ G) (P : Presentation A) {Q : Presentation B}
    [Labelled F P Q] [Labelled G P Q] : Prop where
  obj_eq : ∀ x, ((Labelled.map F (P := P))).obj x = ((Labelled.map G (P := P))).obj x
  app_label : ∀ x, η.app (P.functor.obj x) =
    (Labelled.iso (F := F) (P := P)).hom.app x ≫
      eqToHom (congrArg Q.functor.obj (obj_eq x)) ≫
      (Labelled.iso (F := G) (P := P)).inv.app x

namespace LabelCoherent

variable {F G H : A ⟶ B} {P : Presentation A} {Q : Presentation B}

/-- Two parallel coherent 2-cells are equal. -/
theorem ext (η η' : F ⟶ G) (P : Presentation A) {Q : Presentation B} [Labelled F P Q]
    [Labelled G P Q] [LabelCoherent η P] [LabelCoherent η' P] : η = η' :=
  P.natTrans_ext fun x => by
    rw [LabelCoherent.app_label (η := η) (P := P) (Q := Q) x,
        LabelCoherent.app_label (η := η') (P := P) (Q := Q) x]

instance id (F : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q] :
    LabelCoherent (𝟙 F) P where
  obj_eq _ := rfl
  app_label x := by simp

instance comp (η : F ⟶ G) (θ : G ⟶ H) (P : Presentation A) {Q : Presentation B}
    [Labelled F P Q] [Labelled G P Q] [Labelled H P Q] [LabelCoherent η P] [LabelCoherent θ P] :
    LabelCoherent (η ≫ θ) P where
  obj_eq x := (LabelCoherent.obj_eq (η := η) (P := P) (Q := Q) x).trans
      (LabelCoherent.obj_eq (η := θ) (P := P) (Q := Q) x)
  app_label x := by
    rw [comp_app, LabelCoherent.app_label (η := η) (P := P) (Q := Q) x,
        LabelCoherent.app_label (η := θ) (P := P) (Q := Q) x]
    simp

instance inv (e : F ≅ G) (P : Presentation A) {Q : Presentation B} [Labelled F P Q]
    [Labelled G P Q] [LabelCoherent e.hom P] : LabelCoherent e.inv P where
  obj_eq x := (LabelCoherent.obj_eq (η := e.hom) (P := P) (Q := Q) x).symm
  app_label x := by
    have hi : e.hom.app (P.functor.obj x) ≫ e.inv.app (P.functor.obj x) = 𝟙 _ :=
      congrArg (fun η : F ⟶ F => η.app (P.functor.obj x)) e.hom_inv_id
    have hj : e.inv.app (P.functor.obj x) ≫ e.hom.app (P.functor.obj x) = 𝟙 _ :=
      congrArg (fun η : G ⟶ G => η.app (P.functor.obj x)) e.inv_hom_id
    have : IsIso (e.hom.app (P.functor.obj x)) := ⟨_, hi, hj⟩
    rw [← cancel_epi (e.hom.app (P.functor.obj x)), hi,
      LabelCoherent.app_label (η := e.hom) (P := P) (Q := Q) x]
    simp

instance whiskerLeft {D : SemisimpleLinearCategory.{u, u, u + 1} k} (F : A ⟶ B) {G H : B ⟶ D}
    (η : G ⟶ H) (P : Presentation A) {Q : Presentation B} {R : Presentation D} [Labelled F P Q]
    [Labelled G Q R] [Labelled H Q R] [LabelCoherent η Q] : LabelCoherent (F ◁ η) P where
  obj_eq x := LabelCoherent.obj_eq (η := η) (P := Q) (Q := R) (((Labelled.map F (P := P))).obj x)
  app_label x := by
    have h := η.naturality ((Labelled.iso (F := F) (P := P)).hom.app x)
    change η.app (F.functor.obj (P.functor.obj x)) = _
    simp only [Functor.comp_obj] at h
    rw [← cancel_mono (H.functor.map ((Labelled.iso (F := F) (P := P)).hom.app x)), ← h,
      LabelCoherent.app_label (η := η) (P := Q) (Q := R) (((Labelled.map F (P := P))).obj x)]
    simp [← Functor.map_comp]

instance whiskerRight {D : SemisimpleLinearCategory.{u, u, u + 1} k} (η : F ⟶ G) (K : B ⟶ D)
    (P : Presentation A) {Q : Presentation B} {R : Presentation D} [Labelled F P Q]
    [Labelled G P Q] [Labelled K Q R] [LabelCoherent η P] : LabelCoherent (η ▷ K) P where
  obj_eq x :=
      congrArg ((Labelled.map K (P := Q))).obj (LabelCoherent.obj_eq (η := η) (P := P) (Q := Q) x)
  app_label x := by
    change K.functor.map (η.app (P.functor.obj x)) = _
    rw [LabelCoherent.app_label (η := η) (P := P) (Q := Q) x]
    have := (Labelled.iso (F := K) (P := Q)).hom.naturality
      (eqToHom (LabelCoherent.obj_eq (η := η) (P := P) (Q := Q) x))
    simp only [Functor.comp_map, eqToHom_map] at this
    simp [reassoc_of% this.symm, eqToHom_map]

instance associator {D E : SemisimpleLinearCategory.{u, u, u + 1} k} (F : A ⟶ B) (G : B ⟶ D)
    (H : D ⟶ E) (P : Presentation A) {Q : Presentation B} {R : Presentation D}
    {S : Presentation E} [Labelled F P Q] [Labelled G Q R] [Labelled H R S] :
    LabelCoherent (α_ F G H).hom P where
  obj_eq _ := rfl
  app_label x := by
    change 𝟙 _ = _
    simp only [Labelled.comp_iso, Labelled.comp_map, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.id_comp, Category.comp_id, eqToHom_refl, Category.assoc, Functor.map_comp,
      Functor.comp_obj, Functor.comp_map, comp_functor]
    simp only [← Functor.map_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
    simp

instance leftUnitor (F : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q] :
    LabelCoherent (λ_ F).hom P where
  obj_eq _ := rfl
  app_label x := by
    change 𝟙 _ = _
    simp

instance rightUnitor (F : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q] :
    LabelCoherent (ρ_ F).hom P where
  obj_eq _ := rfl
  app_label x := by
    change 𝟙 _ = _
    simp

instance iso_refl (F : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q] :
    LabelCoherent (Iso.refl F).hom P :=
  LabelCoherent.id F P

instance iso_trans (e : F ≅ G) (e' : G ≅ H) (P : Presentation A) {Q : Presentation B}
    [Labelled F P Q] [Labelled G P Q] [Labelled H P Q] [LabelCoherent e.hom P]
    [LabelCoherent e'.hom P] : LabelCoherent (e ≪≫ e').hom P :=
  LabelCoherent.comp e.hom e'.hom P

instance iso_symm (e : F ≅ G) (P : Presentation A) {Q : Presentation B} [Labelled F P Q]
    [Labelled G P Q] [LabelCoherent e.hom P] : LabelCoherent e.symm.hom P :=
  LabelCoherent.inv e P

instance whiskerLeftIso {D : SemisimpleLinearCategory.{u, u, u + 1} k} (F : A ⟶ B) {G H : B ⟶ D}
    (e : G ≅ H) (P : Presentation A) {Q : Presentation B} {R : Presentation D} [Labelled F P Q]
    [Labelled G Q R] [Labelled H Q R] [LabelCoherent e.hom Q] :
    LabelCoherent (Bicategory.whiskerLeftIso F e).hom P :=
  LabelCoherent.whiskerLeft F e.hom P

instance whiskerRightIso {D : SemisimpleLinearCategory.{u, u, u + 1} k} (e : F ≅ G) (K : B ⟶ D)
    (P : Presentation A) {Q : Presentation B} {R : Presentation D} [Labelled F P Q]
    [Labelled G P Q] [Labelled K Q R] [LabelCoherent e.hom P] :
    LabelCoherent (Bicategory.whiskerRightIso e K).hom P :=
  LabelCoherent.whiskerRight e.hom K P

/-- Coherent units and counits satisfy the triangle equation. -/
theorem leftZigzagIso_eq {f : A ⟶ B} {g : B ⟶ A} (η : 𝟙 A ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 B)
    (P : Presentation A) {Q : Presentation B} [Labelled f P Q] [Labelled g Q P]
    [LabelCoherent η.hom P] [LabelCoherent ε.hom Q] :
    leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm := by
  ext1
  simp only [leftZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso]
  exact LabelCoherent.ext _ _ P

end LabelCoherent

/-- A natural transformation prescribed on the labels by a natural transformation of the
functors of labels. -/
def extendHom (F G : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q]
    [Labelled G P Q] (h : (Labelled.map F (P := P)) ⟶ (Labelled.map G (P := P))) : F ⟶ G :=
  (P.exists_natTrans F G ((Labelled.iso (F := F) (P := P)).hom ≫
    Functor.whiskerRight h Q.functor ≫ (Labelled.iso (F := G) (P := P)).inv)).choose

/-- The value of a prescribed natural transformation at a label. -/
theorem extendHom_app (F G : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q]
    [Labelled G P Q] (h : (Labelled.map F (P := P)) ⟶ (Labelled.map G (P := P))) (x : P.Label) :
    (extendHom F G P h).app (P.functor.obj x) = (Labelled.iso (F := F) (P := P)).hom.app x ≫
      Q.functor.map (h.app x) ≫ (Labelled.iso (F := G) (P := P)).inv.app x :=
  (P.exists_natTrans F G _).choose_spec x

/-- The coherent isomorphism of two functors with equal functors of labels. -/
def coherentIso (F G : A ⟶ B) (P : Presentation A) {Q : Presentation B} [Labelled F P Q]
    [Labelled G P Q]
    (h : (Labelled.map F (P := P)) = (Labelled.map G (P := P))) : F ≅ G where
  hom := extendHom F G P (eqToHom h)
  inv := extendHom G F P (eqToHom h.symm)
  hom_inv_id := P.natTrans_ext fun x => by
    rw [comp_app, extendHom_app, extendHom_app]
    simp [eqToHom_app, eqToHom_map]
  inv_hom_id := P.natTrans_ext fun x => by
    rw [comp_app, extendHom_app, extendHom_app]
    simp [eqToHom_app, eqToHom_map]

/-- The coherent isomorphism is coherent for the presentations by which it was made. -/
instance coherentIso_hom (F G : A ⟶ B) (P : Presentation A) {Q : Presentation B}
    [Labelled F P Q] [Labelled G P Q] (h : (Labelled.map F (P := P)) = (Labelled.map G (P := P))) :
    LabelCoherent (coherentIso F G P h).hom P where
  obj_eq x := Functor.congr_obj h x
  app_label x := by simp [coherentIso, extendHom_app, eqToHom_app, eqToHom_map]

end Canon.SemisimpleLinearCategory
