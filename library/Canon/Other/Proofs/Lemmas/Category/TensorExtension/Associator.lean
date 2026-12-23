import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.MonoidalExtension
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The tensor product on the target of a base

Let `b : E ⥤ P` be a functor out of a monoidal category along which natural transformations
between admissible endofunctors of `P` are determined, and isomorphisms exist for the families on
the base that respect a family `W` of morphisms between values of the base, such as balancings;
admissible endofunctors are closed under composition. A bifunctor on `P`, admissible in each
variable, which agrees with the tensor product on values of the base and treats `W` accordingly is
associative up to an isomorphism natural in the three variables.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.16.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v₁ v₂ u₁ u₂

variable {E : Type u₁} [Category.{v₁} E] {P : Type u₂} [Category.{v₂} P]

/-- Natural transformations between admissible endofunctors of the target of `b` are determined
by their restrictions along `b`, and isomorphisms of restrictions respecting the morphisms in `W`
extend; the admissible endofunctors are closed under composition and contain the identity. -/
structure IsTensorBase (Adm : (P ⥤ P) → Prop) (b : E ⥤ P)
    (W : ∀ ⦃x y : E⦄, (b.obj x ⟶ b.obj y) → Prop) : Prop where
  /-- Transformations which agree on the base are equal. -/
  natTrans_ext {G G' : P ⥤ P} (hG : Adm G) (hG' : Adm G') {η θ : G ⟶ G'}
    (h : ∀ x, η.app (b.obj x) = θ.app (b.obj x)) : η = θ
  /-- An isomorphism on the base respecting `W` extends. -/
  exists_natIso {G G' : P ⥤ P} (hG : Adm G) (hG' : Adm G') (θ : b ⋙ G ≅ b ⋙ G')
    (hθ : ∀ ⦃x y⦄ (w : b.obj x ⟶ b.obj y), W w →
      G.map w ≫ θ.hom.app y = θ.hom.app x ≫ G'.map w) :
    ∃ η : G ≅ G', ∀ x, η.hom.app (b.obj x) = θ.hom.app x
  /-- Composites of admissible functors are admissible. -/
  comp : ∀ {F G : P ⥤ P}, Adm F → Adm G → Adm (F ⋙ G)
  /-- The identity is admissible. -/
  id : Adm (𝟭 P)

namespace IsTensorBase

variable {Adm : (P ⥤ P) → Prop} {b : E ⥤ P}

/-- A base along which all transformations between admissible endofunctors extend uniquely. -/
theorem of_bijective (hb : ∀ F G : P ⥤ P, Adm F → Adm G →
      Function.Bijective fun η : F ⟶ G ↦ Functor.whiskerLeft b η)
    (hcomp : ∀ {F G : P ⥤ P}, Adm F → Adm G → Adm (F ⋙ G)) (hid : Adm (𝟭 P)) :
    IsTensorBase Adm b fun _ _ _ ↦ False where
  natTrans_ext {_ _} hG hG' {_ _} h := (hb _ _ hG hG').1 (NatTrans.ext (funext h))
  exists_natIso {_ _} hG hG' θ _ :=
    exists_natIso_of_bijective hb hG hG' (fun x ↦ θ.app x) fun f ↦ θ.hom.naturality f
  comp := hcomp
  id := hid

variable {W : ∀ ⦃x y : E⦄, (b.obj x ⟶ b.obj y) → Prop} (hb : IsTensorBase Adm b W)
  {G G' : P ⥤ P}
include hb

/-- Natural families which agree on the base are equal. -/
theorem app_eq (hG : Adm G) (hG' : Adm G') (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p q} (u : p ⟶ q), G.map u ≫ f q = f p ≫ G'.map u)
    (hg : ∀ {p q} (u : p ⟶ q), G.map u ≫ g q = g p ≫ G'.map u)
    (h : ∀ x, f (b.obj x) = g (b.obj x)) (p : P) : f p = g p :=
  congr_app (hb.natTrans_ext hG hG' (η := ⟨f, fun _ _ u ↦ hf u⟩) (θ := ⟨g, fun _ _ u ↦ hg u⟩) h) p

end IsTensorBase

variable [MonoidalCategory E]

/-- A bifunctor on the target of a base, admissible in each variable, with comparisons to the
tensor product of the source. -/
structure TensorExtension (Adm : (P ⥤ P) → Prop) (b : E ⥤ P) where
  /-- The bifunctor. -/
  T : P ⥤ P ⥤ P
  adm : ∀ X, Adm (T.obj X)
  adm_flip : ∀ Y, Adm (T.flip.obj Y)
  /-- The comparison with the tensor product. -/
  e : ∀ x y, (T.obj (b.obj x)).obj (b.obj y) ≅ b.obj (x ⊗ y)
  e_left : ∀ {x x'} (f : x ⟶ x') y,
    (T.map (b.map f)).app (b.obj y) ≫ (e x' y).hom = (e x y).hom ≫ b.map (f ▷ y)
  e_right : ∀ x {y y'} (g : y ⟶ y'),
    (T.obj (b.obj x)).map (b.map g) ≫ (e x y').hom = (e x y).hom ≫ b.map (x ◁ g)

variable {Adm : (P ⥤ P) → Prop} {b : E ⥤ P} (X : TensorExtension Adm b)

/-- The associativity comparison on values of the base. -/
def TensorExtension.baseAssoc (x y z : E) :
    (X.T.obj ((X.T.obj (b.obj x)).obj (b.obj y))).obj (b.obj z) ≅
      (X.T.obj (b.obj x)).obj ((X.T.obj (b.obj y)).obj (b.obj z)) :=
  (X.T.mapIso (X.e x y)).app (b.obj z) ≪≫ X.e (x ⊗ y) z ≪≫ b.mapIso (α_ x y z) ≪≫
    (X.e x (y ⊗ z)).symm ≪≫ (X.T.obj (b.obj x)).mapIso (X.e y z).symm

/-- The comparison on the base is natural in the first variable. -/
theorem TensorExtension.baseAssoc_left {x x' : E} (f : x ⟶ x') (y z : E) :
    (X.T.map ((X.T.map (b.map f)).app (b.obj y))).app (b.obj z) ≫ (X.baseAssoc x' y z).hom =
      (X.baseAssoc x y z).hom ≫ (X.T.map (b.map f)).app ((X.T.obj (b.obj y)).obj (b.obj z)) := by
  have h₁ : (X.T.map ((X.T.map (b.map f)).app (b.obj y))).app (b.obj z) ≫
      (X.T.map (X.e x' y).hom).app (b.obj z) =
        (X.T.map (X.e x y).hom).app (b.obj z) ≫ (X.T.map (b.map (f ▷ y))).app (b.obj z) := by
    rw [← NatTrans.comp_app, ← X.T.map_comp, X.e_left, X.T.map_comp, NatTrans.comp_app]
  simp only [TensorExtension.baseAssoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% X.e_left, ← b.map_comp_assoc, associator_naturality_left,
    b.map_comp_assoc, ← Category.assoc (b.map (f ▷ (y ⊗ z))), show b.map (f ▷ (y ⊗ z)) ≫
      (X.e x' (y ⊗ z)).inv = (X.e x (y ⊗ z)).inv ≫ (X.T.map (b.map f)).app (b.obj (y ⊗ z)) by
      rw [Iso.comp_inv_eq, Category.assoc, X.e_left, Iso.inv_hom_id_assoc],
    Category.assoc, NatTrans.naturality]

/-- The comparison on the base is natural in the second variable. -/
theorem TensorExtension.baseAssoc_middle (x : E) {y y' : E} (g : y ⟶ y') (z : E) :
    (X.T.map ((X.T.obj (b.obj x)).map (b.map g))).app (b.obj z) ≫ (X.baseAssoc x y' z).hom =
      (X.baseAssoc x y z).hom ≫
        (X.T.obj (b.obj x)).map ((X.T.map (b.map g)).app (b.obj z)) := by
  have h₁ : (X.T.map ((X.T.obj (b.obj x)).map (b.map g))).app (b.obj z) ≫
      (X.T.map (X.e x y').hom).app (b.obj z) =
        (X.T.map (X.e x y).hom).app (b.obj z) ≫ (X.T.map (b.map (x ◁ g))).app (b.obj z) := by
    rw [← NatTrans.comp_app, ← X.T.map_comp, X.e_right, X.T.map_comp, NatTrans.comp_app]
  simp only [TensorExtension.baseAssoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% X.e_left, ← b.map_comp_assoc, associator_naturality_middle,
    b.map_comp_assoc, ← Category.assoc (b.map (x ◁ (g ▷ z))), show b.map (x ◁ (g ▷ z)) ≫
      (X.e x (y' ⊗ z)).inv = (X.e x (y ⊗ z)).inv ≫ (X.T.obj (b.obj x)).map (b.map (g ▷ z)) by
      rw [Iso.comp_inv_eq, Category.assoc, X.e_right, Iso.inv_hom_id_assoc],
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 5
  rw [Iso.comp_inv_eq, Category.assoc, X.e_left, Iso.inv_hom_id_assoc]

/-- The comparison on the base is natural in the third variable. -/
theorem TensorExtension.baseAssoc_right (x y : E) {z z' : E} (h : z ⟶ z') :
    (X.T.obj ((X.T.obj (b.obj x)).obj (b.obj y))).map (b.map h) ≫ (X.baseAssoc x y z').hom =
      (X.baseAssoc x y z).hom ≫
        (X.T.obj (b.obj x)).map ((X.T.obj (b.obj y)).map (b.map h)) := by
  simp only [TensorExtension.baseAssoc, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  rw [NatTrans.naturality_assoc, reassoc_of% X.e_right, ← b.map_comp_assoc,
    associator_naturality_right, b.map_comp_assoc, ← Category.assoc (b.map (x ◁ (y ◁ h))),
    show b.map (x ◁ (y ◁ h)) ≫ (X.e x (y ⊗ z')).inv =
      (X.e x (y ⊗ z)).inv ≫ (X.T.obj (b.obj x)).map (b.map (y ◁ h)) by
      rw [Iso.comp_inv_eq, Category.assoc, X.e_right, Iso.inv_hom_id_assoc],
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 5
  rw [Iso.comp_inv_eq, Category.assoc, X.e_right, Iso.inv_hom_id_assoc]

/-- The comparisons treat the morphisms in `W` as the tensor product of the source does: the
associativity and unit comparisons on values of the base are natural for them in each variable. -/
structure TensorExtension.Respects (W : ∀ ⦃x y : E⦄, (b.obj x ⟶ b.obj y) → Prop) : Prop where
  /-- The associativity comparison respects `W` in the first variable. -/
  assoc_left ⦃x x' : E⦄ (w : b.obj x ⟶ b.obj x') (hw : W w) (y z : E) :
    (X.T.map ((X.T.map w).app (b.obj y))).app (b.obj z) ≫ (X.baseAssoc x' y z).hom =
      (X.baseAssoc x y z).hom ≫ (X.T.map w).app ((X.T.obj (b.obj y)).obj (b.obj z))
  /-- The associativity comparison respects `W` in the second variable. -/
  assoc_middle (x : E) ⦃y y' : E⦄ (w : b.obj y ⟶ b.obj y') (hw : W w) (z : E) :
    (X.T.map ((X.T.obj (b.obj x)).map w)).app (b.obj z) ≫ (X.baseAssoc x y' z).hom =
      (X.baseAssoc x y z).hom ≫ (X.T.obj (b.obj x)).map ((X.T.map w).app (b.obj z))
  /-- The associativity comparison respects `W` in the third variable. -/
  assoc_right (x y : E) ⦃z z' : E⦄ (w : b.obj z ⟶ b.obj z') (hw : W w) :
    (X.T.obj ((X.T.obj (b.obj x)).obj (b.obj y))).map w ≫ (X.baseAssoc x y z').hom =
      (X.baseAssoc x y z).hom ≫ (X.T.obj (b.obj x)).map ((X.T.obj (b.obj y)).map w)
  /-- The left unit comparison respects `W`. -/
  leftUnit ⦃y y' : E⦄ (w : b.obj y ⟶ b.obj y') (hw : W w) :
    (X.T.obj (b.obj (𝟙_ E))).map w ≫ (X.e (𝟙_ E) y').hom ≫ b.map (λ_ y').hom =
      ((X.e (𝟙_ E) y).hom ≫ b.map (λ_ y).hom) ≫ w
  /-- The right unit comparison respects `W`. -/
  rightUnit ⦃x x' : E⦄ (w : b.obj x ⟶ b.obj x') (hw : W w) :
    (X.T.map w).app (b.obj (𝟙_ E)) ≫ (X.e x' (𝟙_ E)).hom ≫ b.map (ρ_ x').hom =
      ((X.e x (𝟙_ E)).hom ≫ b.map (ρ_ x).hom) ≫ w

/-- Every extension respects the empty family. -/
theorem TensorExtension.respects_none : X.Respects fun _ _ _ ↦ False :=
  ⟨fun _ _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ h ↦ h.elim, fun _ _ _ h ↦ h.elim,
    fun _ _ _ h ↦ h.elim⟩

variable {W : ∀ ⦃x y : E⦄, (b.obj x ⟶ b.obj y) → Prop} (hb : IsTensorBase Adm b W)
  (hX : X.Respects W)
include hb hX

/-- The bifunctor is associative up to an isomorphism natural in the three variables which is the
comparison on values of the base. -/
theorem TensorExtension.exists_associator :
    ∃ a : ∀ A B C : P, (X.T.obj ((X.T.obj A).obj B)).obj C ≅ (X.T.obj A).obj ((X.T.obj B).obj C),
      (∀ {A A'} (f : A ⟶ A') (B C : P),
        (X.T.map ((X.T.map f).app B)).app C ≫ (a A' B C).hom =
          (a A B C).hom ≫ (X.T.map f).app ((X.T.obj B).obj C)) ∧
      (∀ (A : P) {B B'} (g : B ⟶ B') (C : P),
        (X.T.map ((X.T.obj A).map g)).app C ≫ (a A B' C).hom =
          (a A B C).hom ≫ (X.T.obj A).map ((X.T.map g).app C)) ∧
      (∀ (A B : P) {C C'} (h : C ⟶ C'),
        (X.T.obj ((X.T.obj A).obj B)).map h ≫ (a A B C').hom =
          (a A B C).hom ≫ (X.T.obj A).map ((X.T.obj B).map h)) ∧
      ∀ x y z, (a (b.obj x) (b.obj y) (b.obj z)).hom = (X.baseAssoc x y z).hom := by
  have hl := X.adm
  have hr := X.adm_flip
  -- the third variable
  choose η₁ hη₁ using fun x y ↦ hb.exists_natIso (hl ((X.T.obj (b.obj x)).obj (b.obj y)))
    (hb.comp (hl (b.obj y)) (hl (b.obj x)))
    (NatIso.ofComponents (fun z ↦ X.baseAssoc x y z) fun h ↦ X.baseAssoc_right x y h)
    fun _ _ w hw ↦ hX.assoc_right x y w hw
  have nat₁ : ∀ {x x'} (u : b.obj x ⟶ b.obj x') y,
      (∀ z, (X.T.map ((X.T.map u).app (b.obj y))).app (b.obj z) ≫ (X.baseAssoc x' y z).hom =
        (X.baseAssoc x y z).hom ≫ (X.T.map u).app ((X.T.obj (b.obj y)).obj (b.obj z))) →
      X.T.map ((X.T.map u).app (b.obj y)) ≫ (η₁ x' y).hom =
        (η₁ x y).hom ≫ Functor.whiskerLeft (X.T.obj (b.obj y)) (X.T.map u) :=
    fun {x x'} u y hu ↦ hb.natTrans_ext (hl _) (hb.comp (hl _) (hl _)) fun z ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη₁, hη₁]
      exact hu z
  have nat₁' : ∀ x {y y'} (u : b.obj y ⟶ b.obj y'),
      (∀ z, (X.T.map ((X.T.obj (b.obj x)).map u)).app (b.obj z) ≫ (X.baseAssoc x y' z).hom =
        (X.baseAssoc x y z).hom ≫ (X.T.obj (b.obj x)).map ((X.T.map u).app (b.obj z))) →
      X.T.map ((X.T.obj (b.obj x)).map u) ≫ (η₁ x y').hom =
        (η₁ x y).hom ≫ Functor.whiskerRight (X.T.map u) (X.T.obj (b.obj x)) :=
    fun x {y y'} u hu ↦ hb.natTrans_ext (hl _) (hb.comp (hl _) (hl _)) fun z ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη₁, hη₁]
      exact hu z
  -- the second variable
  choose η₂ hη₂ using fun x C ↦ hb.exists_natIso
    (hb.comp (hl (b.obj x)) (hr C)) (hb.comp (hr C) (hl (b.obj x)))
    (NatIso.ofComponents (fun y ↦ (η₁ x y).app C)
      fun g ↦ congr_app (nat₁' x (b.map g) (X.baseAssoc_middle x g)) C)
    fun _ _ w hw ↦ congr_app (nat₁' x w (hX.assoc_middle x w hw)) C
  have nat₂ : ∀ {x x'} (u : b.obj x ⟶ b.obj x'),
      (∀ y z, (X.T.map ((X.T.map u).app (b.obj y))).app (b.obj z) ≫ (X.baseAssoc x' y z).hom =
        (X.baseAssoc x y z).hom ≫ (X.T.map u).app ((X.T.obj (b.obj y)).obj (b.obj z))) → ∀ C,
      Functor.whiskerRight (X.T.map u) (X.T.flip.obj C) ≫ (η₂ x' C).hom =
        (η₂ x C).hom ≫ Functor.whiskerLeft (X.T.flip.obj C) (X.T.map u) :=
    fun {x x'} u hu C ↦ hb.natTrans_ext (hb.comp (hl _) (hr C))
      (hb.comp (hr C) (hl _)) fun y ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη₂, hη₂]
      exact congr_app (nat₁ u y (hu y)) C
  have nat₂' : ∀ x {C C'} (h : C ⟶ C'),
      Functor.whiskerLeft (X.T.obj (b.obj x)) (X.T.flip.map h) ≫ (η₂ x C').hom =
        (η₂ x C).hom ≫ Functor.whiskerRight (X.T.flip.map h) (X.T.obj (b.obj x)) :=
    fun x {C C'} h ↦ hb.natTrans_ext (hb.comp (hl _) (hr C))
      (hb.comp (hr C') (hl _)) fun y ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη₂, hη₂]
      exact (η₁ x y).hom.naturality h
  -- the first variable
  choose η₃ hη₃ using fun B C ↦ hb.exists_natIso
    (hb.comp (hr B) (hr C)) (hr ((X.T.obj B).obj C))
    (NatIso.ofComponents (fun x ↦ (η₂ x C).app B)
      fun f ↦ congr_app (nat₂ (b.map f) (X.baseAssoc_left f) C) B)
    fun _ _ w hw ↦ congr_app (nat₂ w (hX.assoc_left w hw) C) B
  have nat₃ : ∀ {B B'} (g : B ⟶ B') C,
      Functor.whiskerRight (X.T.flip.map g) (X.T.flip.obj C) ≫ (η₃ B' C).hom =
        (η₃ B C).hom ≫ X.T.flip.map ((X.T.map g).app C) :=
    fun {B B'} g C ↦ hb.natTrans_ext (hb.comp (hr B) (hr C)) (hr _) fun x ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη₃, hη₃]
      exact (η₂ x C).hom.naturality g
  have nat₃' : ∀ B {C C'} (h : C ⟶ C'),
      Functor.whiskerLeft (X.T.flip.obj B) (X.T.flip.map h) ≫ (η₃ B C').hom =
        (η₃ B C).hom ≫ X.T.flip.map ((X.T.obj B).map h) :=
    fun B {C C'} h ↦ hb.natTrans_ext (hb.comp (hr B) (hr C)) (hr _) fun x ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, hη₃, hη₃]
      exact congr_app (nat₂' x h) B
  refine ⟨fun A B C ↦ (η₃ B C).app A, fun {A A'} f B C ↦ (η₃ B C).hom.naturality f,
    fun A {B B'} g C ↦ congr_app (nat₃ g C) A, fun A B {C C'} h ↦ congr_app (nat₃' B h) A,
    fun x y z ↦ ?_⟩
  change (η₃ (b.obj y) (b.obj z)).hom.app (b.obj x) = _
  rw [hη₃]
  change (η₂ x (b.obj z)).hom.app (b.obj y) = _
  rw [hη₂]
  change (η₁ x y).hom.app (b.obj z) = _
  rw [hη₁]
  rfl

end Canon
