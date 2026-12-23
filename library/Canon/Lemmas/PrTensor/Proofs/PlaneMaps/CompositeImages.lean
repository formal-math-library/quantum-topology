import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Morphisms of collages from images of composites

Functors between the cells of two collages become a morphism of collages when the isomorphisms of
composites of cells with cells have images, compatibly with morphisms, associators and unitors.

## Main definitions and results

* `BraidedDualizability.TensModel.CompositeImages`: images of the isomorphisms of composites with
  cells.
* `BraidedDualizability.TensModel.CompositeImages.toHom`: the morphism of collages.
* `BraidedDualizability.TensModel.CompositeImages.mu_comp`: its comparisons for composites are those
  of the images.
-/

universe u

open CategoryTheory

noncomputable section

namespace BraidedDualizability.TensModel

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

/-- *Images of composites* under functors on the cells of a collage: a relation between the
isomorphisms of composites of cells with cells and the isomorphisms of composites of images with
images.  Every composite occurs, and images respect morphisms, associators and unitors. -/
structure CompositeImages (F : ∀ (i j : P) (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h) where
  /-- An isomorphism is an image of the isomorphism of a composite with a cell. -/
  IsImage {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X : B.Cell i j h} {Y : B.Cell j l h'}
    {Z : B.Cell i l (h.trans h')} (c : B.mul h h' X Y ≅ Z)
    (c' : B'.mul h h' ((F i j h).obj X) ((F j l h').obj Y) ≅ (F i l (h.trans h')).obj Z) : Prop
  /-- An isomorphism is an image of the isomorphism of a unit with a cell. -/
  IsUnitImage {i : P} {Z : B.Cell i i le_rfl} (c : B.unit i ≅ Z)
    (c' : B'.unit i ≅ (F i i le_rfl).obj Z) : Prop
  /-- Every composite is isomorphic to a cell by an isomorphism that has an image. -/
  exists_image {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    ∃ (Z : _) (c : B.mul h h' X Y ≅ Z) (c' : _), IsImage h h' c c'
  /-- Every unit is isomorphic to a cell by an isomorphism that has an image. -/
  exists_unitImage (i : P) : ∃ (Z : _) (c : B.unit i ≅ Z) (c' : _), IsUnitImage c c'
  /-- Images respect morphisms of cells. -/
  naturality {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ X₂ : B.Cell i j h} {Y₁ Y₂ : B.Cell j l h'}
    {Z₁ Z₂ : B.Cell i l (h.trans h')} {c₁ : B.mul h h' X₁ Y₁ ≅ Z₁} {c₂ : B.mul h h' X₂ Y₂ ≅ Z₂}
    {c₁' : _} {c₂' : _} (_ : IsImage h h' c₁ c₁') (_ : IsImage h h' c₂ c₂') (f : X₁ ⟶ X₂)
    (g : Y₁ ⟶ Y₂) : B'.mulHom h h' ((F i j h).map f) ((F j l h').map g) ≫ c₂'.hom =
      c₁'.hom ≫ (F i l (h.trans h')).map (c₁.inv ≫ B.mulHom h h' f g ≫ c₂.hom)
  /-- The images of two isomorphisms of the unit with cells are compatible. -/
  unit_naturality {i : P} {Z₁ Z₂ : B.Cell i i le_rfl} {c₁ : B.unit i ≅ Z₁} {c₂ : B.unit i ≅ Z₂}
    {c₁' : _} {c₂' : _} (_ : IsUnitImage c₁ c₁') (_ : IsUnitImage c₂ c₂') :
    c₁'.hom ≫ (F i i le_rfl).map (c₁.inv ≫ c₂.hom) = c₂'.hom
  /-- Images are compatible with associators. -/
  exists_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (X : B.Cell i j h)
    (Y : B.Cell j l h') (Z : B.Cell l p h'') :
    ∃ (V : B.Cell i l (h.trans h')) (W : B.Cell j p (h'.trans h''))
      (U : B.Cell i p ((h.trans h').trans h'')) (c₁ : B.mul h h' X Y ≅ V)
      (c₂ : B.mul h' h'' Y Z ≅ W) (c₃ : B.mul (h.trans h') h'' V Z ≅ U)
      (c₄ : B.mul h (h'.trans h'') X W ≅ U) (c₁' : _) (c₂' : _) (c₃' : _) (c₄' : _),
      IsImage h h' c₁ c₁' ∧ IsImage h' h'' c₂ c₂' ∧ IsImage (h.trans h') h'' c₃ c₃' ∧
      IsImage h (h'.trans h'') c₄ c₄' ∧
      B.mulRight (h.trans h') h'' c₁.hom Z ≫ c₃.hom =
        (B.assoc h h' h'' X Y Z).hom ≫ B.mulLeft h (h'.trans h'') X c₂.hom ≫ c₄.hom ∧
      B'.mulRight (h.trans h') h'' c₁'.hom ((F l p h'').obj Z) ≫ c₃'.hom =
        (B'.assoc h h' h'' _ _ _).hom ≫
          B'.mulLeft h (h'.trans h'') ((F i j h).obj X) c₂'.hom ≫ c₄'.hom
  /-- Images are compatible with left unitors. -/
  exists_lu {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    ∃ (U : B.Cell i i le_rfl) (c : B.unit i ≅ U) (m : B.mul le_rfl h U X ≅ X) (c' : _) (m' : _),
      IsUnitImage c c' ∧ IsImage le_rfl h m m' ∧
      B.mulRight le_rfl h c.hom X ≫ m.hom = (B.lu h X).hom ∧
      B'.mulRight le_rfl h c'.hom ((F i j h).obj X) ≫ m'.hom = (B'.lu h ((F i j h).obj X)).hom
  /-- Images are compatible with right unitors. -/
  exists_ru {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    ∃ (U : B.Cell j j le_rfl) (c : B.unit j ≅ U) (m : B.mul h le_rfl X U ≅ X) (c' : _) (m' : _),
      IsUnitImage c c' ∧ IsImage h le_rfl m m' ∧
      B.mulLeft h le_rfl X c.hom ≫ m.hom = (B.ru h X).hom ∧
      B'.mulLeft h le_rfl ((F i j h).obj X) c'.hom ≫ m'.hom = (B'.ru h ((F i j h).obj X)).hom

namespace CompositeImages

variable {F : ∀ (i j : P) (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h} (S : CompositeImages F)

/-- There is a comparison for composites that gives all images. -/
theorem exists_mu {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    ∃ m : B'.mul h h' ((F i j h).obj X) ((F j l h').obj Y) ≅
        (F i l (h.trans h')).obj (B.mul h h' X Y),
      ∀ {Z : B.Cell i l (h.trans h')} {c : B.mul h h' X Y ≅ Z} {c' : _}, S.IsImage h h' c c' →
        m.hom ≫ (F i l (h.trans h')).map c.hom = c'.hom := by
  obtain ⟨Z₁, c₁, c₁', h₁⟩ := S.exists_image h h' X Y
  refine ⟨c₁' ≪≫ (F _ _ _).mapIso c₁.symm, fun {Z c c'} hc => ?_⟩
  have e := S.naturality h h' h₁ hc (𝟙 X) (𝟙 Y)
  simp only [CategoryTheory.Functor.map_id, Collage.mulHom_id, Category.id_comp,
    Functor.map_comp] at e
  simp [e]

/-- The comparison for composites. -/
def mu {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    B'.mul h h' ((F i j h).obj X) ((F j l h').obj Y) ≅ (F i l (h.trans h')).obj (B.mul h h' X Y) :=
  (S.exists_mu h h' X Y).choose

/-- The comparison for composites gives all images. -/
theorem mu_comp {i j l : P} {h : i ≤ j} {h' : j ≤ l} {X : B.Cell i j h} {Y : B.Cell j l h'}
    {Z : B.Cell i l (h.trans h')} {c : B.mul h h' X Y ≅ Z} {c' : _} (hc : S.IsImage h h' c c') :
    (S.mu h h' X Y).hom ≫ (F i l (h.trans h')).map c.hom = c'.hom :=
  (S.exists_mu h h' X Y).choose_spec hc

/-- The comparison for composites is natural. -/
theorem mu_naturality {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B'.mulHom h h' ((F i j h).map f) ((F j l h').map g) ≫ (S.mu h h' X' Y').hom =
      (S.mu h h' X Y).hom ≫ (F i l (h.trans h')).map (B.mulHom h h' f g) := by
  obtain ⟨Z₁, c₁, c₁', h₁⟩ := S.exists_image h h' X Y
  obtain ⟨Z₂, c₂, c₂', h₂⟩ := S.exists_image h h' X' Y'
  have e := S.naturality h h' h₁ h₂ f g
  rw [← S.mu_comp h₁, ← S.mu_comp h₂, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc,
    Functor.map_comp, ← Category.assoc, ← Category.assoc, cancel_mono] at e
  exact e

/-- There is a comparison for units that gives all images. -/
theorem exists_eps (i : P) : ∃ m : B'.unit i ≅ (F i i le_rfl).obj (B.unit i),
    ∀ {Z : B.Cell i i le_rfl} {c : B.unit i ≅ Z} {c' : _}, S.IsUnitImage c c' →
      m.hom ≫ (F i i le_rfl).map c.hom = c'.hom := by
  obtain ⟨Z₁, c₁, c₁', h₁⟩ := S.exists_unitImage i
  refine ⟨c₁' ≪≫ (F _ _ _).mapIso c₁.symm, fun {Z c c'} hc => ?_⟩
  rw [← S.unit_naturality h₁ hc]
  simp

/-- The comparison for units. -/
def eps (i : P) : B'.unit i ≅ (F i i le_rfl).obj (B.unit i) :=
  (S.exists_eps i).choose

/-- The comparison for units gives all images. -/
theorem eps_comp {i : P} {Z : B.Cell i i le_rfl} {c : B.unit i ≅ Z} {c' : _}
    (hc : S.IsUnitImage c c') : (S.eps i).hom ≫ (F i i le_rfl).map c.hom = c'.hom :=
  (S.exists_eps i).choose_spec hc

/-- The comparison for composites is natural in the first cell. -/
theorem mu_naturality_left {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h} (f : X ⟶ X')
    (Y : B.Cell j l h') :
    B'.mulRight h h' ((F i j h).map f) ((F j l h').obj Y) ≫ (S.mu h h' X' Y).hom =
      (S.mu h h' X Y).hom ≫ (F i l (h.trans h')).map (B.mulRight h h' f Y) := by
  rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_right, ← CategoryTheory.Functor.map_id,
    mu_naturality]

/-- The comparison for composites is natural in the second cell. -/
theorem mu_naturality_right {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B'.mulLeft h h' ((F i j h).obj X) ((F j l h').map g) ≫ (S.mu h h' X Y').hom =
      (S.mu h h' X Y).hom ≫ (F i l (h.trans h')).map (B.mulLeft h h' X g) := by
  rw [← Collage.mulHom_id_left, ← Collage.mulHom_id_left, ← CategoryTheory.Functor.map_id,
    mu_naturality]

/-- The morphism of collages given by images of composites. -/
def toHom (hF : ∀ i j h, Canon.IsCocontinuousLinear k (F i j h))
    (hF' : ∀ i, (F i i le_rfl).IsEquivalence) : CollageHom B B' where
  app := F
  cocontinuous := hF
  isEquivalence := hF'
  μ := S.mu
  ε := S.eps
  μ_naturality_left := S.mu_naturality_left
  μ_naturality_right := S.mu_naturality_right
  μ_assoc {i j l p} h h' h'' X Y Z := by
    obtain ⟨V, W, U, c₁, c₂, c₃, c₄, c₁', c₂', c₃', c₄', h₁, h₂, h₃, h₄, hc, hc'⟩ :=
      S.exists_assoc h h' h'' X Y Z
    have e₁ := S.mu_naturality_left (h.trans h') h'' c₁.hom Z
    have e₂ := S.mu_naturality_right h (h'.trans h'') X c₂.hom
    rw [← S.mu_comp h₁, ← S.mu_comp h₂, ← S.mu_comp h₃, ← S.mu_comp h₄, Collage.mulRight_comp,
      Collage.mulLeft_comp, Category.assoc, Category.assoc, reassoc_of% e₁, reassoc_of% e₂,
      ← Functor.map_comp, hc, ← Functor.map_comp, Functor.map_comp] at hc'
    rw [← cancel_mono ((F i p ((h.trans h').trans h'')).map
      (B.mulLeft h (h'.trans h'') X c₂.hom ≫ c₄.hom))]
    simpa only [Category.assoc] using hc'
  μ_lu h X := by
    obtain ⟨U, c, m, c', m', h₁, h₂, hc, hc'⟩ := S.exists_lu h X
    have e₁ := S.mu_naturality_left le_rfl h c.hom X
    rw [← hc, ← hc', ← S.eps_comp h₁, ← S.mu_comp h₂, Functor.map_comp, Collage.mulRight_comp,
      Category.assoc, reassoc_of% e₁]
  μ_ru h X := by
    obtain ⟨U, c, m, c', m', h₁, h₂, hc, hc'⟩ := S.exists_ru h X
    have e₁ := S.mu_naturality_right h le_rfl X c.hom
    rw [← hc, ← hc', ← S.eps_comp h₁, ← S.mu_comp h₂, Functor.map_comp, Collage.mulLeft_comp,
      Category.assoc, reassoc_of% e₁]

end CompositeImages

end BraidedDualizability.TensModel
