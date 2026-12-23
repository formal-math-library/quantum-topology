import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Associator
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The monoidal structure on the target of a base

The bifunctor on the target of a base makes it a monoidal category in which tensoring with an
object is admissible, and the base becomes a monoidal functor: each axiom holds on values of the
base, hence everywhere.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {P : Type u₂} [Category.{v₂} P] {Adm : (P ⥤ P) → Prop} {b : E ⥤ P}

namespace TensorExtension

variable {W : ∀ ⦃x y : E⦄, (b.obj x ⟶ b.obj y) → Prop} (hb : IsTensorBase Adm b W)
  (X : TensorExtension Adm b) (hX : X.Respects W)
include hb hX

/-- The associator. -/
noncomputable def assocIso (A B C : P) :
    (X.T.obj ((X.T.obj A).obj B)).obj C ≅ (X.T.obj A).obj ((X.T.obj B).obj C) :=
  (X.exists_associator hb hX).choose A B C

/-- The unit acts trivially from the left. -/
theorem exists_leftUnit : ∃ l : X.T.obj (b.obj (𝟙_ E)) ≅ 𝟭 P,
    ∀ y, l.hom.app (b.obj y) = (X.e (𝟙_ E) y).hom ≫ b.map (λ_ y).hom :=
  hb.exists_natIso (X.adm _) hb.id
    (NatIso.ofComponents (fun y ↦ X.e (𝟙_ E) y ≪≫ b.mapIso (λ_ y)) fun {y y'} g ↦ by
      change (X.T.obj (b.obj (𝟙_ E))).map (b.map g) ≫ (X.e _ y').hom ≫ b.map (λ_ y').hom =
        ((X.e _ y).hom ≫ b.map (λ_ y).hom) ≫ b.map g
      rw [reassoc_of% X.e_right, Category.assoc, ← b.map_comp, ← b.map_comp,
        leftUnitor_naturality])
    fun _ _ w hw ↦ hX.leftUnit w hw

/-- The unit acts trivially from the right. -/
theorem exists_rightUnit : ∃ r : X.T.flip.obj (b.obj (𝟙_ E)) ≅ 𝟭 P,
    ∀ x, r.hom.app (b.obj x) = (X.e x (𝟙_ E)).hom ≫ b.map (ρ_ x).hom :=
  hb.exists_natIso (X.adm_flip _) hb.id
    (NatIso.ofComponents (fun x ↦ X.e x (𝟙_ E) ≪≫ b.mapIso (ρ_ x)) fun {x x'} f ↦ by
      change (X.T.map (b.map f)).app (b.obj (𝟙_ E)) ≫ (X.e x' _).hom ≫ b.map (ρ_ x').hom =
        ((X.e x _).hom ≫ b.map (ρ_ x).hom) ≫ b.map f
      rw [reassoc_of% X.e_left, Category.assoc, ← b.map_comp, ← b.map_comp,
        rightUnitor_naturality])
    fun _ _ w hw ↦ hX.rightUnit w hw

/-- Tensor product, unit and structural isomorphisms on the target of a base. -/
@[implicit_reducible]
noncomputable def monoidalStruct : MonoidalCategoryStruct P where
  tensorObj A B := (X.T.obj A).obj B
  whiskerLeft A _ _ g := (X.T.obj A).map g
  whiskerRight f B := (X.T.map f).app B
  tensorUnit := b.obj (𝟙_ E)
  associator := X.assocIso hb hX
  leftUnitor A := (X.exists_leftUnit hb hX).choose.app A
  rightUnitor A := (X.exists_rightUnit hb hX).choose.app A

/-- The associator is natural in the first variable. -/
theorem assocIso_left {A A' : P} (f : A ⟶ A') (B C : P) :
    (X.T.map ((X.T.map f).app B)).app C ≫ (X.assocIso hb hX A' B C).hom =
      (X.assocIso hb hX A B C).hom ≫ (X.T.map f).app ((X.T.obj B).obj C) :=
  (X.exists_associator hb hX).choose_spec.1 f B C

/-- The associator is natural in the second variable. -/
theorem assocIso_middle (A : P) {B B' : P} (g : B ⟶ B') (C : P) :
    (X.T.map ((X.T.obj A).map g)).app C ≫ (X.assocIso hb hX A B' C).hom =
      (X.assocIso hb hX A B C).hom ≫ (X.T.obj A).map ((X.T.map g).app C) :=
  (X.exists_associator hb hX).choose_spec.2.1 A g C

/-- The associator is natural in the third variable. -/
theorem assocIso_right (A B : P) {C C' : P} (h : C ⟶ C') :
    (X.T.obj ((X.T.obj A).obj B)).map h ≫ (X.assocIso hb hX A B C').hom =
      (X.assocIso hb hX A B C).hom ≫ (X.T.obj A).map ((X.T.obj B).map h) :=
  (X.exists_associator hb hX).choose_spec.2.2.1 A B h

/-- On values of the base the associator is that of the source. -/
theorem assocIso_base (x y z : E) :
    (X.assocIso hb hX (b.obj x) (b.obj y) (b.obj z)).hom =
      (X.T.map (X.e x y).hom).app (b.obj z) ≫ (X.e (x ⊗ y) z).hom ≫ b.map (α_ x y z).hom ≫
        (X.e x (y ⊗ z)).inv ≫ (X.T.obj (b.obj x)).map (X.e y z).inv :=
  (X.exists_associator hb hX).choose_spec.2.2.2 x y z

/-- The triangle identity. -/
theorem triangle (A B : P) :
    (X.assocIso hb hX A (b.obj (𝟙_ E)) B).hom ≫
        (X.T.obj A).map ((X.exists_leftUnit hb hX).choose.hom.app B) =
      (X.T.map ((X.exists_rightUnit hb hX).choose.hom.app A)).app B := by
  refine hb.app_eq
    (hb.comp (X.adm_flip _) (X.adm_flip B))
    (X.adm_flip B)
    (fun A ↦ (X.assocIso hb hX A (b.obj (𝟙_ E)) B).hom ≫
      (X.T.obj A).map ((X.exists_leftUnit hb hX).choose.hom.app B))
    (fun A ↦ (X.T.map ((X.exists_rightUnit hb hX).choose.hom.app A)).app B)
    (fun {A A'} u ↦ ?_) (fun {A A'} u ↦ ?_) (fun x ↦ ?_) A
  · change (X.T.map ((X.T.map u).app _)).app B ≫ _ ≫ _ = (_ ≫ _) ≫ (X.T.map u).app B
    rw [reassoc_of% X.assocIso_left hb hX, Category.assoc]
    exact congrArg (_ ≫ ·) ((X.T.map u).naturality _).symm
  · change (X.T.map ((X.T.map u).app _)).app B ≫ _ = _ ≫ (X.T.map u).app B
    rw [← NatTrans.comp_app, ← X.T.map_comp, ← NatTrans.comp_app, ← X.T.map_comp]
    exact congrArg (fun t ↦ (X.T.map t).app B)
      ((X.exists_rightUnit hb hX).choose.hom.naturality u)
  refine hb.app_eq (X.adm ((X.T.obj (b.obj x)).obj (b.obj (𝟙_ E))))
    (X.adm (b.obj x))
    (fun B ↦ (X.assocIso hb hX (b.obj x) (b.obj (𝟙_ E)) B).hom ≫
      (X.T.obj (b.obj x)).map ((X.exists_leftUnit hb hX).choose.hom.app B))
    (fun B ↦ (X.T.map ((X.exists_rightUnit hb hX).choose.hom.app (b.obj x))).app B)
    (fun {B B'} v ↦ ?_) (fun {B B'} v ↦ NatTrans.naturality _ v) (fun z ↦ ?_) B
  · rw [reassoc_of% X.assocIso_right hb hX, ← Functor.map_comp, Category.assoc,
      ← Functor.map_comp]
    exact congrArg (fun t ↦ _ ≫ (X.T.obj (b.obj x)).map t)
      ((X.exists_leftUnit hb hX).choose.hom.naturality v)
  change _ ≫ (X.T.obj (b.obj x)).map ((X.exists_leftUnit hb hX).choose.hom.app (b.obj z)) =
    (X.T.map ((X.exists_rightUnit hb hX).choose.hom.app (b.obj x))).app (b.obj z)
  rw [(X.exists_leftUnit hb hX).choose_spec, (X.exists_rightUnit hb hX).choose_spec, assocIso_base,
    X.T.map_comp, NatTrans.comp_app]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono (X.e x z).hom]
  simp only [Category.assoc, X.e_right, X.e_left, Iso.inv_hom_id_assoc]
  rw [← b.map_comp, MonoidalCategory.triangle]

/-- The pentagon on values of the base. -/
theorem pentagon_base (a c d e : E) :
    (X.T.map (X.assocIso hb hX (b.obj a) (b.obj c) (b.obj d)).hom).app (b.obj e) ≫
        (X.assocIso hb hX (b.obj a) ((X.T.obj (b.obj c)).obj (b.obj d)) (b.obj e)).hom ≫
          (X.T.obj (b.obj a)).map (X.assocIso hb hX (b.obj c) (b.obj d) (b.obj e)).hom =
      (X.assocIso hb hX ((X.T.obj (b.obj a)).obj (b.obj c)) (b.obj d) (b.obj e)).hom ≫
        (X.assocIso hb hX (b.obj a) (b.obj c) ((X.T.obj (b.obj d)).obj (b.obj e))).hom := by
  have hm : (X.assocIso hb hX (b.obj a) ((X.T.obj (b.obj c)).obj (b.obj d)) (b.obj e)).hom =
      (X.T.map ((X.T.obj (b.obj a)).map (X.e c d).hom)).app (b.obj e) ≫
        (X.assocIso hb hX (b.obj a) (b.obj (c ⊗ d)) (b.obj e)).hom ≫
          (X.T.obj (b.obj a)).map ((X.T.map (X.e c d).inv).app (b.obj e)) := by
    rw [reassoc_of% X.assocIso_middle hb hX, ← Functor.map_comp, ← NatTrans.comp_app,
      ← X.T.map_comp, Iso.hom_inv_id, X.T.map_id, NatTrans.id_app, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have hl : (X.assocIso hb hX ((X.T.obj (b.obj a)).obj (b.obj c)) (b.obj d) (b.obj e)).hom =
      (X.T.map ((X.T.map (X.e a c).hom).app (b.obj d))).app (b.obj e) ≫
        (X.assocIso hb hX (b.obj (a ⊗ c)) (b.obj d) (b.obj e)).hom ≫
          (X.T.map (X.e a c).inv).app ((X.T.obj (b.obj d)).obj (b.obj e)) := by
    rw [reassoc_of% X.assocIso_left hb hX, ← NatTrans.comp_app, ← X.T.map_comp, Iso.hom_inv_id,
      X.T.map_id, NatTrans.id_app, Category.comp_id]
  have hr : (X.assocIso hb hX (b.obj a) (b.obj c) ((X.T.obj (b.obj d)).obj (b.obj e))).hom =
      (X.T.obj ((X.T.obj (b.obj a)).obj (b.obj c))).map (X.e d e).hom ≫
        (X.assocIso hb hX (b.obj a) (b.obj c) (b.obj (d ⊗ e))).hom ≫
          (X.T.obj (b.obj a)).map ((X.T.obj (b.obj c)).map (X.e d e).inv) := by
    rw [reassoc_of% X.assocIso_right hb hX, ← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hm, hl, hr]
  simp only [assocIso_base, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  simp only [NatTrans.naturality_assoc]
  have h₁ : ∀ {Z : P} {p q : P} (i : p ≅ q) {W : P} (h : (X.T.obj q).obj Z ⟶ W),
      (X.T.map i.inv).app Z ≫ (X.T.map i.hom).app Z ≫ h = h := fun {Z p q} i {W} h ↦ by
    rw [← NatTrans.comp_app_assoc, ← X.T.map_comp, i.inv_hom_id, X.T.map_id, NatTrans.id_app,
      Category.id_comp]
  have h₂ : ∀ {A : P} {p q : P} (i : p ≅ q) {W : P} (h : (X.T.obj A).obj q ⟶ W),
      (X.T.obj A).map i.inv ≫ (X.T.obj A).map i.hom ≫ h = h := fun {A p q} i {W} h ↦ by
    rw [← Functor.map_comp_assoc, i.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have h₃ : ∀ {Z : P} {A : P} {p q : P} (i : p ≅ q) {W : P}
      (h : (X.T.obj ((X.T.obj A).obj q)).obj Z ⟶ W),
      (X.T.map ((X.T.obj A).map i.inv)).app Z ≫ (X.T.map ((X.T.obj A).map i.hom)).app Z ≫ h = h :=
    fun {Z A p q} i {W} h ↦ h₁ ((X.T.obj A).mapIso i) h
  have h₄ : ∀ {Z : P} {A : P} {p q : P} (i : p ≅ q) {W : P}
      (h : (X.T.obj A).obj ((X.T.obj q).obj Z) ⟶ W),
      (X.T.obj A).map ((X.T.map i.inv).app Z) ≫ (X.T.obj A).map ((X.T.map i.hom).app Z) ≫ h = h :=
    fun {Z A p q} i {W} h ↦ h₂ ((X.T.mapIso i).app Z) h
  rw [h₃, h₁ (X.e a (c ⊗ d)), h₄, h₂ (X.e (c ⊗ d) e), h₁ (X.e a c), h₂ (X.e d e)]
  rw [reassoc_of% X.e_left, Iso.inv_hom_id_assoc, ← cancel_mono ((X.T.obj (b.obj a)).map
    ((X.T.obj (b.obj c)).map (X.e d e).hom))]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  have h₅ : (X.e a ((c ⊗ d) ⊗ e)).inv ≫ (X.T.obj (b.obj a)).map (b.map (α_ c d e).hom) =
      b.map (a ◁ (α_ c d e).hom) ≫ (X.e a (c ⊗ d ⊗ e)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, X.e_right]
  rw [Functor.map_comp, reassoc_of% h₅, ← b.map_comp_assoc, ← b.map_comp_assoc,
    ← b.map_comp_assoc, Category.assoc, MonoidalCategory.pentagon]

/-- The pentagon. -/
theorem pentagon (A B C D : P) :
    (X.T.map (X.assocIso hb hX A B C).hom).app D ≫ (X.assocIso hb hX A ((X.T.obj B).obj C) D).hom ≫
        (X.T.obj A).map (X.assocIso hb hX B C D).hom =
      (X.assocIso hb hX ((X.T.obj A).obj B) C D).hom ≫
        (X.assocIso hb hX A B ((X.T.obj C).obj D)).hom := by
  let := X.monoidalStruct hb hX
  have hl := X.adm
  have hr := X.adm_flip
  have aL : ∀ {A A' : P} (f : A ⟶ A') (B C : P),
      (f ▷ B) ▷ C ≫ (α_ A' B C).hom = (α_ A B C).hom ≫ f ▷ (B ⊗ C) := X.assocIso_left hb hX
  have aM : ∀ (A : P) {B B' : P} (g : B ⟶ B') (C : P),
      (A ◁ g) ▷ C ≫ (α_ A B' C).hom = (α_ A B C).hom ≫ A ◁ (g ▷ C) := X.assocIso_middle hb hX
  have aR : ∀ (A B : P) {C C' : P} (h : C ⟶ C'),
      (A ⊗ B) ◁ h ≫ (α_ A B C').hom = (α_ A B C).hom ≫ A ◁ (B ◁ h) := X.assocIso_right hb hX
  have cR : ∀ {A A' A'' : P} (f : A ⟶ A') (g : A' ⟶ A'') (B : P),
      (f ≫ g) ▷ B = f ▷ B ≫ g ▷ B := fun f g B ↦
    (congrArg (fun t ↦ NatTrans.app t B) (X.T.map_comp f g)).trans (NatTrans.comp_app _ _ B)
  have cL : ∀ (A : P) {B B' B'' : P} (f : B ⟶ B') (g : B' ⟶ B''),
      A ◁ (f ≫ g) = A ◁ f ≫ A ◁ g := fun A _ _ _ f g ↦ (X.T.obj A).map_comp f g
  have ex : ∀ {A A' B B' : P} (f : A ⟶ A') (g : B ⟶ B'),
      A ◁ g ≫ f ▷ B' = f ▷ B ≫ A' ◁ g := fun f g ↦ (X.T.map f).naturality g
  let L := fun A B C D : P ↦ (α_ A B C).hom ▷ D ≫ (α_ A (B ⊗ C) D).hom ≫ A ◁ (α_ B C D).hom
  have n₂ : ∀ (A : P) {B B' : P} (u : B ⟶ B') (C D : P),
      ((A ◁ u) ▷ C) ▷ D ≫ L A B' C D = L A B C D ≫ A ◁ (u ▷ (C ⊗ D)) := fun A _ _ u C D ↦ by
    simp only [L, Category.assoc]
    rw [← Category.assoc, ← cR, aM, cR, Category.assoc, reassoc_of% aM, ← cL, aL, cL]
  have n₃ : ∀ (A B : P) {C C' : P} (u : C ⟶ C') (D : P),
      ((A ⊗ B) ◁ u) ▷ D ≫ L A B C' D = L A B C D ≫ A ◁ (B ◁ (u ▷ D)) := fun A B _ _ u D ↦ by
    simp only [L, Category.assoc]
    rw [← Category.assoc, ← cR, aR, cR, Category.assoc, reassoc_of% aM, ← cL, aM, cL]
  have n₄ : ∀ (A B C : P) {D D' : P} (u : D ⟶ D'),
      ((A ⊗ B) ⊗ C) ◁ u ≫ L A B C D' = L A B C D ≫ A ◁ (B ◁ (C ◁ u)) := fun A B C _ _ u ↦ by
    simp only [L, Category.assoc]
    rw [reassoc_of% ex, reassoc_of% aR, ← cL, aR, cL]
  change (α_ A B C).hom ▷ D ≫ (α_ A (B ⊗ C) D).hom ≫ A ◁ (α_ B C D).hom =
    (α_ (A ⊗ B) C D).hom ≫ (α_ A B (C ⊗ D)).hom
  -- the first variable
  refine hb.app_eq (hb.comp (hb.comp (hr B) (hr C)) (hr D))
    (hr (B ⊗ C ⊗ D))
    (fun A ↦ (α_ A B C).hom ▷ D ≫ (α_ A (B ⊗ C) D).hom ≫ A ◁ (α_ B C D).hom)
    (fun A ↦ (α_ (A ⊗ B) C D).hom ≫ (α_ A B (C ⊗ D)).hom)
    (fun {A A'} u ↦ ?_) (fun {A A'} u ↦ ?_) (fun a ↦ ?_) A
  · change ((u ▷ B) ▷ C) ▷ D ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ u ▷ _
    rw [← Category.assoc, ← cR, aL, cR, Category.assoc, reassoc_of% aL, ← ex]
    simp only [Category.assoc]
  · change ((u ▷ B) ▷ C) ▷ D ≫ _ ≫ _ = (_ ≫ _) ≫ u ▷ _
    rw [reassoc_of% aL, aL, Category.assoc]
  -- the second variable
  refine hb.app_eq (hb.comp (hb.comp (hl (b.obj a)) (hr C)) (hr D))
    (hb.comp (hr (C ⊗ D)) (hl (b.obj a)))
    (fun B ↦ (α_ (b.obj a) B C).hom ▷ D ≫ (α_ (b.obj a) (B ⊗ C) D).hom ≫
      b.obj a ◁ (α_ B C D).hom)
    (fun B ↦ (α_ (b.obj a ⊗ B) C D).hom ≫ (α_ (b.obj a) B (C ⊗ D)).hom)
    (fun {B B'} u ↦ ?_) (fun {B B'} u ↦ ?_) (fun c ↦ ?_) B
  · exact n₂ (b.obj a) u C D
  · change ((b.obj a ◁ u) ▷ C) ▷ D ≫ _ ≫ _ = (_ ≫ _) ≫ b.obj a ◁ (u ▷ _)
    rw [reassoc_of% aL, aM, Category.assoc]
  -- the third variable
  refine hb.app_eq (hb.comp (hl (b.obj a ⊗ b.obj c)) (hr D))
    (hb.comp (hb.comp (hr D) (hl (b.obj c))) (hl (b.obj a)))
    (fun C ↦ (α_ (b.obj a) (b.obj c) C).hom ▷ D ≫ (α_ (b.obj a) (b.obj c ⊗ C) D).hom ≫
      b.obj a ◁ (α_ (b.obj c) C D).hom)
    (fun C ↦ (α_ (b.obj a ⊗ b.obj c) C D).hom ≫ (α_ (b.obj a) (b.obj c) (C ⊗ D)).hom)
    (fun {C C'} u ↦ ?_) (fun {C C'} u ↦ ?_) (fun d ↦ ?_) C
  · exact n₃ (b.obj a) (b.obj c) u D
  · change ((b.obj a ⊗ b.obj c) ◁ u) ▷ D ≫ _ ≫ _ =
      (_ ≫ _) ≫ b.obj a ◁ (b.obj c ◁ (u ▷ D))
    rw [reassoc_of% aM, aR, Category.assoc]
  -- the fourth variable
  refine hb.app_eq (hl ((b.obj a ⊗ b.obj c) ⊗ b.obj d))
    (hb.comp (hb.comp (hl (b.obj d)) (hl (b.obj c)))
      (hl (b.obj a)))
    (fun D ↦ (α_ (b.obj a) (b.obj c) (b.obj d)).hom ▷ D ≫
      (α_ (b.obj a) (b.obj c ⊗ b.obj d) D).hom ≫ b.obj a ◁ (α_ (b.obj c) (b.obj d) D).hom)
    (fun D ↦ (α_ (b.obj a ⊗ b.obj c) (b.obj d) D).hom ≫
      (α_ (b.obj a) (b.obj c) (b.obj d ⊗ D)).hom)
    (fun {D D'} u ↦ ?_) (fun {D D'} u ↦ ?_) (fun e ↦ X.pentagon_base hb hX a c d e) D
  · exact n₄ (b.obj a) (b.obj c) (b.obj d) u
  · change ((b.obj a ⊗ b.obj c) ⊗ b.obj d) ◁ u ≫ _ ≫ _ =
      (_ ≫ _) ≫ b.obj a ◁ (b.obj c ◁ (b.obj d ◁ u))
    rw [reassoc_of% aR, aR, Category.assoc]

/-- The monoidal category on the target of a base. -/
@[implicit_reducible]
noncomputable def monoidalCategory : MonoidalCategory P where
  toMonoidalCategoryStruct := X.monoidalStruct hb hX
  tensorHom_def _ _ := rfl
  id_tensorHom_id A B := by
    change (X.T.map (𝟙 A)).app B ≫ (X.T.obj A).map (𝟙 B) = 𝟙 _
    rw [X.T.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    change ((X.T.map f₁).app X₂ ≫ (X.T.obj Y₁).map f₂) ≫
        (X.T.map g₁).app Y₂ ≫ (X.T.obj Z₁).map g₂ =
      (X.T.map (f₁ ≫ g₁)).app X₂ ≫ (X.T.obj Z₁).map (f₂ ≫ g₂)
    rw [X.T.map_comp, NatTrans.comp_app, Functor.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((X.T.obj Y₁).map f₂), (X.T.map g₁).naturality, Category.assoc]
  whiskerLeft_id A B := (X.T.obj A).map_id B
  id_whiskerRight A B := (congrArg (fun t ↦ NatTrans.app t B) (X.T.map_id A)).trans rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    change ((X.T.map ((X.T.map f₁).app X₂ ≫ (X.T.obj Y₁).map f₂)).app X₃ ≫
        (X.T.obj ((X.T.obj Y₁).obj Y₂)).map f₃) ≫ (X.assocIso hb hX Y₁ Y₂ Y₃).hom =
      (X.assocIso hb hX X₁ X₂ X₃).hom ≫ (X.T.map f₁).app ((X.T.obj X₂).obj X₃) ≫
        (X.T.obj Y₁).map ((X.T.map f₂).app X₃ ≫ (X.T.obj Y₂).map f₃)
    rw [X.T.map_comp, NatTrans.comp_app, Functor.map_comp]
    simp only [Category.assoc]
    rw [X.assocIso_right hb hX, reassoc_of% X.assocIso_middle hb hX,
      reassoc_of% X.assocIso_left hb hX]
  leftUnitor_naturality f := (X.exists_leftUnit hb hX).choose.hom.naturality f
  rightUnitor_naturality f := (X.exists_rightUnit hb hX).choose.hom.naturality f
  pentagon := X.pentagon hb hX
  triangle := X.triangle hb hX

/-- The base is a monoidal functor. -/
@[implicit_reducible]
noncomputable def monoidalFunctor :
    letI := X.monoidalCategory hb hX
    b.Monoidal :=
  letI := X.monoidalCategory hb hX
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun x y ↦ X.e x y
      μIso_hom_natural_left := fun f y ↦ X.e_left f y
      μIso_hom_natural_right := fun x g ↦ X.e_right x g
      associativity := fun x y z ↦ by
        change (X.T.map (X.e x y).hom).app (b.obj z) ≫ (X.e (x ⊗ y) z).hom ≫ b.map (α_ x y z).hom =
          (X.assocIso hb hX (b.obj x) (b.obj y) (b.obj z)).hom ≫
            (X.T.obj (b.obj x)).map (X.e y z).hom ≫ (X.e x (y ⊗ z)).hom
        rw [X.assocIso_base hb hX]
        simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      left_unitality := fun y ↦ by
        change (X.exists_leftUnit hb hX).choose.hom.app (b.obj y) =
          (X.T.map (𝟙 _)).app (b.obj y) ≫ (X.e (𝟙_ E) y).hom ≫ b.map (λ_ y).hom
        rw [(X.exists_leftUnit hb hX).choose_spec, X.T.map_id, NatTrans.id_app, Category.id_comp]
      right_unitality := fun x ↦ by
        change (X.exists_rightUnit hb hX).choose.hom.app (b.obj x) =
          (X.T.obj (b.obj x)).map (𝟙 _) ≫ (X.e x (𝟙_ E)).hom ≫ b.map (ρ_ x).hom
        rw [(X.exists_rightUnit hb hX).choose_spec, CategoryTheory.Functor.map_id,
          Category.id_comp] }

section Linear

variable [Preadditive P] (hadd : ∀ F, Adm F → Functor.Additive F)
include hadd

/-- If admissible functors are additive, the monoidal structure is additive in each variable. -/
theorem monoidalPreadditive :
    letI := X.monoidalCategory hb hX
    MonoidalPreadditive P := by
  let := X.monoidalCategory hb hX
  have h₁ := fun A ↦ hadd _ (X.adm A)
  have h₂ := fun A ↦ hadd _ (X.adm_flip A)
  exact
    { whiskerLeft_zero := fun {A B C} ↦ haveI := h₁ A; (X.T.obj A).map_zero B C
      zero_whiskerRight := fun {A B C} ↦ haveI := h₂ A; (X.T.flip.obj A).map_zero B C
      whiskerLeft_add := fun {A B C} _ _ ↦ (h₁ A).map_add
      add_whiskerRight := fun {A B C} _ _ ↦ (h₂ A).map_add }

/-- If admissible functors are linear, the monoidal structure is linear in each variable. -/
theorem monoidalLinear {k : Type w} [Semiring k] [Linear k P]
    (hlin : ∀ F, Adm F → Functor.Linear k F) :
    letI := X.monoidalCategory hb hX
    haveI := X.monoidalPreadditive hb hX hadd
    MonoidalLinear k P := by
  let := X.monoidalCategory hb hX
  have := X.monoidalPreadditive hb hX hadd
  have h₁ := fun A ↦ hlin _ (X.adm A)
  have h₂ := fun A ↦ hlin _ (X.adm_flip A)
  exact
    { whiskerLeft_smul := fun A {B C} r f ↦ haveI := h₁ A; (X.T.obj A).map_smul r f
      smul_whiskerRight := fun r {B C} f A ↦ haveI := h₂ A; (X.T.flip.obj A).map_smul r f }

end Linear

end TensorExtension

end Canon
