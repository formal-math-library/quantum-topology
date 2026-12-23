import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageProductHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelBases
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHom

/-!
# Comparisons of products under a family of morphisms

Morphisms of collages at all colours of two level diagrams are compared along a splitting by a
product of morphisms. Comparisons are carried along the symmetry, and along associativity three of
them determine the fourth.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}
  {hom : ∀ S : Fin m → Bool, CollageHom (L.collage S) (L'.collage S)}
  {T U V TU UV W : Fin m → Bool}

variable (hom) in
/-- A comparison of the products of a splitting under a family of morphisms. -/
abbrev LevelHom.Comparison (s : IsColourSum T U W) :=
  CollageProductHom (L.prod s) (L'.prod s) (hom T) (hom U) (hom W)

/-- A product of cells on a morphism of the first factor. -/
theorem CollageProduct.map_app {A B C : Collage k P} (Φ : CollageProduct A B C) {i j : P}
    (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') (Y : B.Cell i j h) :
    ((Φ.functor i j h).map f).app Y = Φ.map h f (𝟙 Y) := by
  simp [bimap]

namespace CollageProductHom

@[reassoc]
theorem iso_naturality_left {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
    {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
    {H : CollageHom C C'} (e : CollageProductHom Φ Φ' F G H) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h} (f : X ⟶ X') (Y : B.Cell i j h) :
    Φ'.map h ((F.app i j h).map f) (𝟙 _) ≫ (e.iso h X' Y).hom =
      (e.iso h X Y).hom ≫ (H.app i j h).map (Φ.map h f (𝟙 Y)) := by
  rw [← (G.app i j h).map_id, e.iso_naturality]

/-- A natural family of comparisons of products commutes with composition as soon as it does on
cells which detect transformations of the first factor. -/
theorem comp_ext {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
    {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
    {H : CollageHom C C'}
    (e : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      Φ'.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y) ≅ (H.app i j h).obj (Φ.obj h X Y))
    (he : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell i j h}
      (g : Y ⟶ Y'), Φ'.map h ((F.app i j h).map f) ((G.app i j h).map g) ≫ (e h X' Y').hom =
        (e h X Y).hom ≫ (H.app i j h).map (Φ.map h f g))
    {E : ∀ i j : P, i ≤ j → Type w} (p : ∀ i j h, E i j h → A.Cell i j h)
    (hp : ∀ i j h {i' j' : P} {h' : i' ≤ j'} {S S' : A.Cell i j h ⥤ C'.Cell i' j' h'},
      IsRightExactLinear k S → IsRightExactLinear k S' → ∀ (f g : ∀ X, S.obj X ⟶ S'.obj X),
        (∀ {X X'} (u : X ⟶ X'), S.map u ≫ f X' = f X ≫ S'.map u) →
        (∀ {X X'} (u : X ⟶ X'), S.map u ≫ g X' = g X ≫ S'.map u) →
          (∀ x, f (p i j h x) = g (p i j h x)) → ∀ X, f X = g X)
    (hgen : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : E i j h) (Z : B.Cell i j h)
      (y : E j l h') (Z' : B.Cell j l h'),
      (Φ'.interchange h h' _ _ _ _).hom ≫ Φ'.map (h.trans h')
          (F.μ h h' (p i j h x) (p j l h' y)).hom (G.μ h h' Z Z').hom ≫ (e (h.trans h') _ _).hom =
        C'.mulHom h h' (e h (p i j h x) Z).hom (e h' (p j l h' y) Z').hom ≫
          (H.μ h h' _ _).hom ≫
            (H.app i l (h.trans h')).map (Φ.interchange h h' _ Z _ Z').hom)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Z : B.Cell i j h)
    (X' : A.Cell j l h') (Z' : B.Cell j l h') :
    (Φ'.interchange h h' _ _ _ _).hom ≫
        Φ'.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Z Z').hom ≫ (e (h.trans h') _ _).hom =
      C'.mulHom h h' (e h X Z).hom (e h' X' Z').hom ≫ (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (Φ.interchange h h' X Z X' Z').hom := by
  refine hp i j h
    ((F.rightExactLinear i j h).comp
      ((Φ'.rightExactLinear_right i j h ((G.app i j h).obj Z)).comp
        (C'.rightExactLinear_right h h'
          (Φ'.obj h' ((F.app j l h').obj X') ((G.app j l h').obj Z')))))
    ((A.rightExactLinear_right h h' X').comp
      ((Φ.rightExactLinear_right i l _ (B.mul h h' Z Z')).comp
        (H.rightExactLinear i l _)))
    (fun X => (Φ'.interchange h h' _ _ _ _).hom ≫
      Φ'.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Z Z').hom ≫
        (e (h.trans h') (A.mul h h' X X') _).hom)
    (fun X => C'.mulHom h h' (e h X Z).hom (e h' X' Z').hom ≫
      (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (Φ.interchange h h' X Z X' Z').hom)
    (fun {X X₁} f => ?_) (fun {X X₁} f => ?_) (fun x => ?_) X
  · change C'.mulRight h h'
        ((Φ'.functor i j h).map ((F.app i j h).map f) |>.app _) _ ≫ _ =
      (_ ≫ _ ≫ _) ≫ (H.app i l (h.trans h')).map
        ((Φ.functor i l (h.trans h')).map
          (A.mulRight h h' f X') |>.app _)
    simp only [CollageProduct.map_app, Category.assoc, ← Collage.mulHom_id_right]
    rw [← CollageProduct.map_id Φ',
      reassoc_of% Φ'.interchange_naturality h h', Collage.mulHom_id,
      CollageProduct.map_comp_assoc, Category.id_comp, Collage.mulHom_id_right,
      F.μ_naturality_left, ← Category.comp_id (G.μ h h' Z Z').hom,
      ← CategoryTheory.Functor.map_id (G.app i l (h.trans h')),
      ← CollageProduct.map_comp_assoc, he, CategoryTheory.Functor.map_id, Category.comp_id,
      Collage.mulHom_id_right]
  · change C'.mulRight h h'
        ((Φ'.functor i j h).map ((F.app i j h).map f) |>.app _) _ ≫ _ =
      (_ ≫ _ ≫ _) ≫ (H.app i l (h.trans h')).map
        ((Φ.functor i l (h.trans h')).map
          (A.mulRight h h' f X') |>.app _)
    simp only [CollageProduct.map_app, Category.assoc, ← Collage.mulHom_id_right]
    rw [← CategoryTheory.Functor.map_id (G.app i j h), Collage.mulHom_comp_assoc, he,
      Category.id_comp, ← Category.comp_id (e h' X' Z').hom,
      ← CategoryTheory.Functor.map_id (H.app j l h'), ← Collage.mulHom_comp_assoc,
      H.μ_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← CollageProduct.map_id Φ h' X' Z', Φ.interchange_naturality,
      Collage.mulHom_id, CollageProduct.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine hp j l h'
    ((F.rightExactLinear j l h').comp
      ((Φ'.rightExactLinear_right j l h' ((G.app j l h').obj Z')).comp
        (C'.rightExactLinear_left h h' (Φ'.obj h
          ((F.app i j h).obj (p i j h x))
          ((G.app i j h).obj Z)))))
    ((A.rightExactLinear_left h h' (p i j h x)).comp
      ((Φ.rightExactLinear_right i l _ (B.mul h h' Z Z')).comp
        (H.rightExactLinear i l _)))
    (fun X' => (Φ'.interchange h h' _ _ _ _).hom ≫
      Φ'.map (h.trans h') (F.μ h h' (p i j h x) X').hom
          (G.μ h h' Z Z').hom ≫
        (e (h.trans h') (A.mul h h' (p i j h x) X') _).hom)
    (fun X' => C'.mulHom h h' (e h _ Z).hom (e h' X' Z').hom ≫
      (H.μ h h' _ _).hom ≫ (H.app i l (h.trans h')).map
        (Φ.interchange h h' (p i j h x) Z X' Z').hom)
    (fun {X X₁} f => ?_) (fun {X X₁} f => ?_) (fun y => hgen h h' x Z y Z') X'
  · change C'.mulLeft h h' _
        ((Φ'.functor j l h').map ((F.app j l h').map f) |>.app _) ≫ _ =
      (_ ≫ _ ≫ _) ≫ (H.app i l (h.trans h')).map
        ((Φ.functor i l (h.trans h')).map
          (A.mulLeft h h' _ f) |>.app _)
    simp only [CollageProduct.map_app, Category.assoc, ← Collage.mulHom_id_left]
    rw [← CollageProduct.map_id Φ',
      reassoc_of% Φ'.interchange_naturality h h', Collage.mulHom_id,
      CollageProduct.map_comp_assoc, Category.id_comp, Collage.mulHom_id_left,
      F.μ_naturality_right, ← Category.comp_id (G.μ h h' Z Z').hom,
      ← CategoryTheory.Functor.map_id (G.app i l (h.trans h')),
      ← CollageProduct.map_comp_assoc, he, CategoryTheory.Functor.map_id, Category.comp_id,
      Collage.mulHom_id_left]
  · change C'.mulLeft h h' _
        ((Φ'.functor j l h').map ((F.app j l h').map f) |>.app _) ≫ _ =
      (_ ≫ _ ≫ _) ≫ (H.app i l (h.trans h')).map
        ((Φ.functor i l (h.trans h')).map
          (A.mulLeft h h' _ f) |>.app _)
    simp only [CollageProduct.map_app, Category.assoc, ← Collage.mulHom_id_left]
    rw [← CategoryTheory.Functor.map_id (G.app j l h'), Collage.mulHom_comp_assoc, he,
      Category.id_comp, ← Category.comp_id (e h _ Z).hom,
      ← CategoryTheory.Functor.map_id (H.app i j h), ← Collage.mulHom_comp_assoc,
      H.μ_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← CollageProduct.map_id Φ h (p i j h x) Z,
      Φ.interchange_naturality, Collage.mulHom_id, CollageProduct.map_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

end CollageProductHom

namespace LevelHom.Comparison

/-- A comparison carried along the symmetry. -/
def symm {s₁ : IsColourSum T U W} (e : Comparison hom s₁) (s₂ : IsColourSum U T W) :
    Comparison hom s₂ where
  iso {i j} h X Y := L'.σ s₂ s₁ h _ _ ≪≫ e.iso h Y X ≪≫
    ((hom W).app i j h).mapIso (L.σ s₁ s₂ h Y X)
  iso_naturality {i j} h {X X'} f {Y Y'} g := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% L'.σ_naturality s₂ s₁, reassoc_of% e.iso_naturality, ← Functor.map_comp,
      L.σ_naturality s₁ s₂, Functor.map_comp]
  iso_comp {i j l} h h' X Y X' Y' := by
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [reassoc_of% L'.σ_naturality s₂ s₁, reassoc_of% L'.σ_comp s₂ s₁, reassoc_of% e.iso_comp,
      ← Functor.map_comp, L.σ_comp, Functor.map_comp, ← Collage.mulHom_comp,
      ← Collage.mulHom_comp, Category.assoc, Category.assoc, (hom W).μ_naturality_assoc]
  iso_unit i := by
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [reassoc_of% L'.σ_naturality s₂ s₁, reassoc_of% L'.σ_unit s₂ s₁, reassoc_of% e.iso_unit,
      ← Functor.map_comp, L.σ_unit]

/-- A comparison carried along the symmetry twice is itself. -/
theorem symm_symm {s₁ : IsColourSum T U W} (e : Comparison hom s₁) (s₂ : IsColourSum U T W)
    {i j : P} (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) :
    (((e.symm s₂).symm s₁).iso h X Y).hom = (e.iso h X Y).hom := by
  simp only [symm, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% L'.σ_σ s₁ s₂, ← Functor.map_comp, L.σ_σ, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- Four comparisons respect associativity. -/
def RespectsAssoc {h₁ : IsColourSum T U TU} {h₂ : IsColourSum TU V W} {h₃ : IsColourSum U V UV}
    {h₄ : IsColourSum T UV W} (e₁ : Comparison hom h₁) (e₂ : Comparison hom h₂)
    (e₃ : Comparison hom h₃) (e₄ : Comparison hom h₄) : Prop :=
  ∀ ⦃i j : P⦄ (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h)
    (Z : (L.collage V).Cell i j h),
    (L'.prod h₂).map h (e₁.iso h X Y).hom (𝟙 (((hom V).app i j h).obj Z)) ≫
        (e₂.iso h _ Z).hom ≫ ((hom W).app i j h).map (L.α h₁ h₂ h₃ h₄ h X Y Z).hom =
      (L'.α h₁ h₂ h₃ h₄ h _ _ _).hom ≫
        (L'.prod h₄).map h (𝟙 (((hom T).app i j h).obj X)) (e₃.iso h Y Z).hom ≫
          (e₄.iso h X _).hom

variable {h₁ : IsColourSum T U TU} {h₂ : IsColourSum TU V W} {h₃ : IsColourSum U V UV}
  {h₄ : IsColourSum T UV W}

/-- Along associativity three comparisons determine the fourth. -/
theorem exists_respectsAssoc (hb : ∀ i j h, IsExtensionBase k ((L.prod h₁).pairs i j h))
    (e₁ : Comparison hom h₁) (e₃ : Comparison hom h₃) (e₄ : Comparison hom h₄) :
    ∃ e₂ : Comparison hom h₂, RespectsAssoc e₁ e₂ e₃ e₄ := by
  let θ : ∀ {i j : P} (h : i ≤ j) (x : (L.collage T).Cell i j h × (L.collage U).Cell i j h)
      (Z : (L.collage V).Cell i j h),
      L'.times h₂ h (((hom TU).app i j h).obj (((L.prod h₁).pairs i j h).obj x))
          (((hom V).app i j h).obj Z) ≅
        ((hom W).app i j h).obj (L.times h₂ h (((L.prod h₁).pairs i j h).obj x) Z) :=
    fun {i j} h x Z =>
      ((L'.prod h₂).pairs i j h).mapIso (Iso.prod (e₁.iso h x.1 x.2).symm (Iso.refl _)) ≪≫
        L'.α h₁ h₂ h₃ h₄ h _ _ _ ≪≫
          ((L'.prod h₄).pairs i j h).mapIso (Iso.prod (Iso.refl _) (e₃.iso h x.2 Z)) ≪≫
            e₄.iso h x.1 _ ≪≫ ((hom W).app i j h).mapIso (L.α h₁ h₂ h₃ h₄ h x.1 x.2 Z).symm
  have hθ : ∀ {i j : P} (h : i ≤ j) (x : (L.collage T).Cell i j h × (L.collage U).Cell i j h)
      (Z : (L.collage V).Cell i j h),
      (L'.prod h₂).map h (e₁.iso h x.1 x.2).hom (𝟙 (((hom V).app i j h).obj Z)) ≫ (θ h x Z).hom =
        (L'.α h₁ h₂ h₃ h₄ h _ _ _).hom ≫
          (L'.prod h₄).map h (𝟙 (((hom T).app i j h).obj x.1)) (e₃.iso h x.2 Z).hom ≫
            (e₄.iso h x.1 _).hom ≫
              ((hom W).app i j h).map (L.α h₁ h₂ h₃ h₄ h x.1 x.2 Z).inv := fun {i j} h x Z => by
    change _ ≫ (L'.prod h₂).map h (e₁.iso h x.1 x.2).inv (𝟙 _) ≫ _ = _
    rw [← Category.assoc]
    have h0 : (L'.prod h₂).map h (e₁.iso h x.1 x.2).hom (𝟙 (((hom V).app i j h).obj Z)) ≫
        (L'.prod h₂).map h (e₁.iso h x.1 x.2).inv (𝟙 (((hom V).app i j h).obj Z)) = 𝟙 _ := by
      rw [CollageProduct.map_comp, Iso.hom_inv_id, Category.id_comp, CollageProduct.map_id]
    rw [h0, Category.id_comp]
    rfl
  have θnat : ∀ {i j : P} (h : i ≤ j)
      {x x' : (L.collage T).Cell i j h × (L.collage U).Cell i j h} (f : x ⟶ x')
      {Z Z' : (L.collage V).Cell i j h} (g : Z ⟶ Z'),
      (L'.prod h₂).map h (((hom TU).app i j h).map ((L.prod h₁).map h f.1 f.2))
          (((hom V).app i j h).map g) ≫ (θ h x' Z').hom =
        (θ h x Z).hom ≫ ((hom W).app i j h).map
          ((L.prod h₂).map h ((L.prod h₁).map h f.1 f.2) g) := by
    intro i j h x x' f Z Z' g
    have : IsIso ((L'.prod h₂).map h (e₁.iso h x.1 x.2).hom
        (𝟙 (((hom V).app i j h).obj Z))) :=
      inferInstanceAs (IsIso (((L'.prod h₂).pairs i j h).map
        ((Iso.prod (e₁.iso h x.1 x.2) (Iso.refl _)).hom)))
    rw [← cancel_epi ((L'.prod h₂).map h (e₁.iso h x.1 x.2).hom
        (𝟙 (((hom V).app i j h).obj Z)))]
    have hl : (L'.prod h₂).map h (e₁.iso h x.1 x.2).hom (𝟙 (((hom V).app i j h).obj Z)) ≫
        (L'.prod h₂).map h (((hom TU).app i j h).map ((L.prod h₁).map h f.1 f.2))
          (((hom V).app i j h).map g) =
        (L'.prod h₂).map h ((L'.prod h₁).map h (((hom T).app i j h).map f.1)
            (((hom U).app i j h).map f.2)) (((hom V).app i j h).map g) ≫
          (L'.prod h₂).map h (e₁.iso h x'.1 x'.2).hom (𝟙 (((hom V).app i j h).obj Z')) := by
      rw [CollageProduct.map_comp, CollageProduct.map_comp, e₁.iso_naturality, Category.id_comp,
        Category.comp_id]
    rw [reassoc_of% hl, hθ, reassoc_of% hθ, reassoc_of% L'.α_naturality h₁ h₂ h₃ h₄]
    congr 1
    rw [CollageProduct.map_comp_assoc, Category.comp_id, e₃.iso_naturality,
      ← Category.id_comp (((hom T).app i j h).map f.1), ← CollageProduct.map_comp_assoc,
      reassoc_of% e₄.iso_naturality, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun t => _ ≫ _ ≫ ((hom W).app i j h).map t) ?_
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (L.α_naturality h₁ h₂ h₃ h₄ h f.1 f.2 g).symm
  choose ν hν using fun (i j : P) (h : i ≤ j) =>
    exists_restrictBoth_natIso (hb i j h).toIsTransformationBase
      (isExtensionBase_id (k := k)).toIsTransformationBase
      (T := (hom TU).app i j h ⋙ (L'.prod h₂).functor i j h ⋙
        (Functor.whiskeringLeft _ _ _).obj ((hom V).app i j h))
      (T' := (L.prod h₂).functor i j h ⋙
        (Functor.whiskeringRight _ _ _).obj ((hom W).app i j h))
      (fun Z => ((hom V).rightExactLinear i j h).comp ((L'.prod h₂).rightExactLinear_left i j h _))
      (fun X => ((hom TU).rightExactLinear i j h).comp
        ((L'.prod h₂).rightExactLinear_right i j h (((hom V).app i j h).obj X)))
      (fun Z => ((L.prod h₂).rightExactLinear_left i j h Z).comp ((hom W).rightExactLinear i j h))
      (fun X => ((L.prod h₂).rightExactLinear_right i j h X).comp
        ((hom W).rightExactLinear i j h))
      (NatIso.ofComponents (fun x => NatIso.ofComponents (θ h x)
        fun {Z Z'} g => by
          have e := θnat h (𝟙 x) g
          rw [show (L.prod h₁).map h ((𝟙 x : x ⟶ x)).1 ((𝟙 x : x ⟶ x)).2 = 𝟙 _ from
            (L.prod h₁).map_id h x.1 x.2, CategoryTheory.Functor.map_id] at e
          simpa [bimap] using e)
        fun {x x'} f => NatTrans.ext (funext fun Z => by
          have e := θnat h f (𝟙 Z)
          rw [CategoryTheory.Functor.map_id] at e
          simpa [bimap] using e))
  let e : ∀ {i j : P} (h : i ≤ j) (X : (L.collage TU).Cell i j h)
      (Z : (L.collage V).Cell i j h),
      L'.times h₂ h (((hom TU).app i j h).obj X) (((hom V).app i j h).obj Z) ≅
        ((hom W).app i j h).obj (L.times h₂ h X Z) := fun {i j} h X Z => ((ν i j h).app X).app Z
  have he : ∀ {i j : P} (h : i ≤ j) {X X' : (L.collage TU).Cell i j h} (f : X ⟶ X')
      {Z Z' : (L.collage V).Cell i j h} (g : Z ⟶ Z'),
      (L'.prod h₂).map h (((hom TU).app i j h).map f) (((hom V).app i j h).map g) ≫
          (e h X' Z').hom =
        (e h X Z).hom ≫ ((hom W).app i j h).map ((L.prod h₂).map h f g) := by
    intro i j h X X' f Z Z' g
    have a₁ := congr_app ((ν i j h).hom.naturality f) Z
    have a₂ := ((ν i j h).hom.app X').naturality g
    change (_ ≫ _) ≫ ((ν i j h).hom.app X').app Z' = ((ν i j h).hom.app X).app Z ≫ _
    rw [Category.assoc]
    refine ((congrArg (_ ≫ ·) a₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) a₁).trans (Category.assoc _ _ _)))).trans ?_
    exact congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm
  have hα : ∀ {i j : P} (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h)
      (Z : (L.collage V).Cell i j h),
      (L'.prod h₂).map h (e₁.iso h X Y).hom (𝟙 (((hom V).app i j h).obj Z)) ≫ (e h _ Z).hom =
        (L'.α h₁ h₂ h₃ h₄ h _ _ _).hom ≫
          (L'.prod h₄).map h (𝟙 (((hom T).app i j h).obj X)) (e₃.iso h Y Z).hom ≫
            (e₄.iso h X _).hom ≫
              ((hom W).app i j h).map (L.α h₁ h₂ h₃ h₄ h X Y Z).inv := fun {i j} h X Y Z =>
    (congrArg (_ ≫ ·) (hν i j h (X, Y) Z)).trans (hθ h (X, Y) Z)
  have hpure : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (L.collage T).Cell i j h)
      (Y : (L.collage U).Cell i j h) (Z : (L.collage V).Cell i j h)
      (X' : (L.collage T).Cell j l h') (Y' : (L.collage U).Cell j l h')
      (Z' : (L.collage V).Cell j l h'),
      ((L'.prod h₂).interchange h h' (((hom TU).app i j h).obj (L.times h₁ h X Y))
            (((hom V).app i j h).obj Z) _ _).hom ≫
          (L'.prod h₂).map (h.trans h')
            ((hom TU).μ h h' (L.times h₁ h X Y) (L.times h₁ h' X' Y')).hom
            ((hom V).μ h h' Z Z').hom ≫ (e (h.trans h') _ _).hom =
        (L'.collage W).mulHom h h' (e h (L.times h₁ h X Y) Z).hom
            (e h' (L.times h₁ h' X' Y') Z').hom ≫
          ((hom W).μ h h' _ _).hom ≫
            ((hom W).app i l (h.trans h')).map ((L.prod h₂).interchange h h' _ _ _ _).hom := by
    intro i j l h h' X Y Z X' Y' Z'
    have : IsIso ((L'.collage W).mulHom h h'
        ((L'.prod h₂).map h (e₁.iso h X Y).hom (𝟙 (((hom V).app i j h).obj Z)))
        ((L'.prod h₂).map h' (e₁.iso h' X' Y').hom (𝟙 (((hom V).app j l h').obj Z')))) := by
      refine ⟨(L'.collage W).mulHom h h'
        ((L'.prod h₂).map h (e₁.iso h X Y).inv (𝟙 _))
        ((L'.prod h₂).map h' (e₁.iso h' X' Y').inv (𝟙 _)), ?_, ?_⟩ <;>
      simp [Collage.mulHom_comp, CollageProduct.map_comp]
    rw [← cancel_epi ((L'.collage W).mulHom h h'
        ((L'.prod h₂).map h (e₁.iso h X Y).hom (𝟙 (((hom V).app i j h).obj Z)))
        ((L'.prod h₂).map h' (e₁.iso h' X' Y').hom (𝟙 (((hom V).app j l h').obj Z'))))]
    rw [reassoc_of% (L'.prod h₂).interchange_naturality h h', CollageProduct.map_comp_assoc,
      Collage.mulHom_id, Category.id_comp]
    have e₁c : (L'.collage TU).mulHom h h' (e₁.iso h X Y).hom (e₁.iso h' X' Y').hom ≫
          ((hom TU).μ h h' _ _).hom =
        ((L'.prod h₁).interchange h h' _ _ _ _).hom ≫
          (L'.prod h₁).map (h.trans h') ((hom T).μ h h' X X').hom ((hom U).μ h h' Y Y').hom ≫
            (e₁.iso (h.trans h') _ _).hom ≫
              ((hom TU).app i l (h.trans h')).map
                ((L.prod h₁).interchange h h' X Y X' Y').inv := by
      rw [reassoc_of% e₁.iso_comp, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [e₁c]
    have hsplit : (L'.prod h₂).map (h.trans h')
        (((L'.prod h₁).interchange h h' (((hom T).app i j h).obj X) (((hom U).app i j h).obj Y)
            (((hom T).app j l h').obj X') (((hom U).app j l h').obj Y')).hom ≫
          (L'.prod h₁).map (h.trans h') ((hom T).μ h h' X X').hom ((hom U).μ h h' Y Y').hom ≫
            (e₁.iso (h.trans h') _ _).hom ≫
              ((hom TU).app i l (h.trans h')).map ((L.prod h₁).interchange h h' X Y X' Y').inv)
          ((hom V).μ h h' Z Z').hom =
        (L'.prod h₂).map (h.trans h') ((L'.prod h₁).interchange h h' _ _ _ _).hom (𝟙 _) ≫
          (L'.prod h₂).map (h.trans h')
              ((L'.prod h₁).map (h.trans h') ((hom T).μ h h' X X').hom ((hom U).μ h h' Y Y').hom)
              ((hom V).μ h h' Z Z').hom ≫
            (L'.prod h₂).map (h.trans h') (e₁.iso (h.trans h') _ _).hom (𝟙 _) ≫
              (L'.prod h₂).map (h.trans h') (((hom TU).app i l (h.trans h')).map
                ((L.prod h₁).interchange h h' X Y X' Y').inv)
                (((hom V).app i l (h.trans h')).map (𝟙 _)) := by
      simp [CollageProduct.map_comp]
    rw [hsplit]
    simp only [Category.assoc]
    rw [he, reassoc_of% hα, reassoc_of% L'.α_naturality h₁ h₂ h₃ h₄,
      reassoc_of% L'.α_comp h₁ h₂ h₃ h₄]
    have e₃c : (L'.prod h₄).map (h.trans h') (𝟙 _)
          ((L'.prod h₃).interchange h h' _ _ _ _).hom ≫
        (L'.prod h₄).map (h.trans h') ((hom T).μ h h' X X').hom
            ((L'.prod h₃).map (h.trans h') ((hom U).μ h h' Y Y').hom ((hom V).μ h h' Z Z').hom) ≫
          (L'.prod h₄).map (h.trans h') (𝟙 _) (e₃.iso (h.trans h') _ _).hom =
        (L'.prod h₄).map (h.trans h') (𝟙 _)
            ((L'.collage UV).mulHom h h' (e₃.iso h Y Z).hom (e₃.iso h' Y' Z').hom) ≫
          (L'.prod h₄).map (h.trans h') ((hom T).μ h h' X X').hom ((hom UV).μ h h' _ _).hom ≫
            (L'.prod h₄).map (h.trans h') (((hom T).app i l (h.trans h')).map (𝟙 _))
              (((hom UV).app i l (h.trans h')).map
                ((L.prod h₃).interchange h h' Y Z Y' Z').hom) := by
      simp only [CollageProduct.map_comp, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, e₃.iso_comp]
    rw [reassoc_of% e₃c, reassoc_of% e₄.iso_naturality]
    have hid : ((L'.collage T).mulHom h h' (𝟙 (((hom T).app i j h).obj X))
        (𝟙 (((hom T).app j l h').obj X'))) = 𝟙 _ := Collage.mulHom_id _ _ _ _ _
    rw [← hid, ← reassoc_of% (L'.prod h₄).interchange_naturality h h', reassoc_of% e₄.iso_comp,
      Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc]
    -- the right hand side
    rw [Collage.mulHom_comp_assoc, hα, hα]
    simp only [← Collage.mulHom_comp_assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    rw [(hom W).μ_naturality_assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [← Functor.map_comp]
    refine congrArg _ ?_
    have : IsIso ((L.collage W).mulHom h h' (L.α h₁ h₂ h₃ h₄ h X Y Z).hom
        (L.α h₁ h₂ h₃ h₄ h' X' Y' Z').hom) :=
      ⟨(L.collage W).mulHom h h' (L.α h₁ h₂ h₃ h₄ h X Y Z).inv
        (L.α h₁ h₂ h₃ h₄ h' X' Y' Z').inv, by simp [Collage.mulHom_comp],
        by simp [Collage.mulHom_comp]⟩
    rw [← cancel_epi ((L.collage W).mulHom h h' (L.α h₁ h₂ h₃ h₄ h X Y Z).hom
        (L.α h₁ h₂ h₃ h₄ h' X' Y' Z').hom), Collage.mulHom_comp_assoc, Iso.hom_inv_id,
      Iso.hom_inv_id, Collage.mulHom_id, Category.id_comp,
      ← reassoc_of% L.α_comp h₁ h₂ h₃ h₄, Iso.hom_inv_id_assoc, CollageProduct.map_comp,
      Iso.hom_inv_id, Category.id_comp, CollageProduct.map_id, Category.comp_id]
  have hcomp := fun {i j l : P} (h : i ≤ j) (h' : j ≤ l) =>
    CollageProductHom.comp_ext (Φ := L.prod h₂) (Φ' := L'.prod h₂) (F := hom TU) (G := hom V)
      (H := hom W) e he (fun i j h => ((L.prod h₁).pairs i j h).obj)
      (fun i j h {_ _ _ _ _} hS hS' f g hf hg w X => (hb i j h).app_eq hS hS' f g hf hg w X)
      (fun h h' x Z y Z' => hpure h h' x.1 x.2 Z y.1 y.2 Z') h h'
  refine ⟨{
    iso := fun h X Z => e h X Z
    iso_naturality := fun h => he h
    iso_comp := fun h h' => hcomp h h'
    iso_unit := fun i => ?_ }, fun i j h X Y Z => ?_⟩
  · have hε : ((hom TU).ε i).hom = ((L'.prod h₁).unitIso i).hom ≫
        (L'.prod h₁).map le_rfl ((hom T).ε i).hom ((hom U).ε i).hom ≫
          (e₁.iso le_rfl _ _).hom ≫
            ((hom TU).app i i le_rfl).map ((L.prod h₁).unitIso i).inv := by
      rw [reassoc_of% e₁.iso_unit, ← Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have hsplit : (L'.prod h₂).map le_rfl ((hom TU).ε i).hom ((hom V).ε i).hom =
        (L'.prod h₂).map le_rfl ((L'.prod h₁).unitIso i).hom (𝟙 _) ≫
          (L'.prod h₂).map le_rfl
              ((L'.prod h₁).map le_rfl ((hom T).ε i).hom ((hom U).ε i).hom) ((hom V).ε i).hom ≫
            (L'.prod h₂).map le_rfl (e₁.iso le_rfl _ _).hom (𝟙 _) ≫
              (L'.prod h₂).map le_rfl (((hom TU).app i i le_rfl).map
                ((L.prod h₁).unitIso i).inv) (((hom V).app i i le_rfl).map (𝟙 _)) := by
      rw [hε]
      simp [CollageProduct.map_comp]
    rw [hsplit]
    simp only [Category.assoc]
    rw [he, reassoc_of% hα, reassoc_of% L'.α_naturality h₁ h₂ h₃ h₄,
      reassoc_of% L'.α_unit h₁ h₂ h₃ h₄]
    have e₃u : (L'.prod h₄).map le_rfl (𝟙 _) ((L'.prod h₃).unitIso i).hom ≫
        (L'.prod h₄).map le_rfl ((hom T).ε i).hom
            ((L'.prod h₃).map le_rfl ((hom U).ε i).hom ((hom V).ε i).hom) ≫
          (L'.prod h₄).map le_rfl (𝟙 _) (e₃.iso le_rfl _ _).hom =
        (L'.prod h₄).map le_rfl ((hom T).ε i).hom ((hom UV).ε i).hom ≫
          (L'.prod h₄).map le_rfl (((hom T).app i i le_rfl).map (𝟙 _))
            (((hom UV).app i i le_rfl).map ((L.prod h₃).unitIso i).hom) := by
      simp only [CollageProduct.map_comp, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, e₃.iso_unit]
    rw [reassoc_of% e₃u, reassoc_of% e₄.iso_naturality, reassoc_of% e₄.iso_unit]
    simp only [← Functor.map_comp]
    refine congrArg (fun t => _ ≫ ((hom W).app i i le_rfl).map t) ?_
    rw [← reassoc_of% L.α_unit h₁ h₂ h₃ h₄, Iso.hom_inv_id_assoc, CollageProduct.map_comp,
      Iso.hom_inv_id, Category.id_comp, CollageProduct.map_id, Category.comp_id]
  · rw [reassoc_of% hα, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

end LevelHom.Comparison

end Canon

end
