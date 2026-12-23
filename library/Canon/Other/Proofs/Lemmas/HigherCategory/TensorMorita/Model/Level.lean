import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageHom

/-!
# Diagrams of the Morita 3-category over finite pointed sets

A level-`m` diagram on a preorder assigns a collage to every subset of `m` points, a product to
every splitting of a subset into two parts, exhibited as a pseudofunctor of two variables, and a
unit to every empty subset, with coherent associativity, symmetry and unit isomorphisms. Subsets are
functions to `Bool` and diagrams are pulled back along maps of subsets that respect splittings, so
that pullback is strictly functorial.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974);
Blumberg, Cohen, Schlichtkrull, Topological Hochschild homology of Thom spectra and the free loop
space, arXiv:0811.0553.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Composition of a pair of morphisms of cells. -/
def Collage.mulHom (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' : B.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B.mul h h' X Y ⟶ B.mul h h' X' Y' :=
  B.mulRight h h' f Y ≫ B.mulLeft h h' X' g

@[simp]
theorem Collage.mulHom_id (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : B.Cell i j h) (Y : B.Cell j l h') : B.mulHom h h' (𝟙 X) (𝟙 Y) = 𝟙 (B.mul h h' X Y) := by
  simp [Collage.mulHom, Collage.mulLeft, Collage.mulRight]

@[reassoc]
theorem Collage.mulHom_comp (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' X'' : B.Cell i j h} (f : X ⟶ X') (f' : X' ⟶ X'') {Y Y' Y'' : B.Cell j l h'} (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    B.mulHom h h' f g ≫ B.mulHom h h' f' g' = B.mulHom h h' (f ≫ f') (g ≫ g') := by
  simp [Collage.mulHom, Collage.mulLeft, Collage.mulRight]

@[reassoc]
theorem Collage.mulRight_comp (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' X'' : B.Cell i j h} (f : X ⟶ X') (f' : X' ⟶ X'') (Y : B.Cell j l h') :
    B.mulRight h h' (f ≫ f') Y = B.mulRight h h' f Y ≫ B.mulRight h h' f' Y := by
  simp [Collage.mulRight]

@[reassoc]
theorem Collage.mulLeft_comp (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : B.Cell i j h) {Y Y' Y'' : B.Cell j l h'} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    B.mulLeft h h' X (g ≫ g') = B.mulLeft h h' X g ≫ B.mulLeft h h' X g' :=
  Functor.map_comp _ _ _

theorem Collage.mulHom_id_right (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' : B.Cell i j h} (f : X ⟶ X') (Y : B.Cell j l h') :
    B.mulHom h h' f (𝟙 Y) = B.mulRight h h' f Y := by
  simp [Collage.mulHom, Collage.mulLeft]

theorem Collage.mulHom_id_left (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : B.Cell i j h) {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B.mulHom h h' (𝟙 X) g = B.mulLeft h h' X g := by
  simp [Collage.mulHom, Collage.mulRight]

/-- The associator is natural in all three variables. -/
@[reassoc]
theorem Collage.assoc_naturality (B : Collage k P) {i j l p : P} (h : i ≤ j) (h' : j ≤ l)
    (h'' : l ≤ p) {X X' : B.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell j l h'} (g : Y ⟶ Y')
    {Z Z' : B.Cell l p h''} (e : Z ⟶ Z') :
    B.mulHom (h.trans h') h'' (B.mulHom h h' f g) e ≫ (B.assoc h h' h'' X' Y' Z').hom =
      (B.assoc h h' h'' X Y Z).hom ≫ B.mulHom h (h'.trans h'') f (B.mulHom h' h'' g e) := by
  simp only [Collage.mulHom, Collage.mulRight_comp, Collage.mulLeft_comp, Category.assoc]
  erw [B.assoc_naturality_right, reassoc_of% (B.assoc_naturality_middle h h' h'' X' g Z),
    reassoc_of% (B.assoc_naturality_left h h' h'' f Y Z)]

/-- The composite of two isomorphisms of cells. -/
def Collage.mulIso (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' : B.Cell i j h} (f : X ≅ X') {Y Y' : B.Cell j l h'} (g : Y ≅ Y') :
    B.mul h h' X Y ≅ B.mul h h' X' Y' where
  hom := B.mulHom h h' f.hom g.hom
  inv := B.mulHom h h' f.inv g.inv
  hom_inv_id := by rw [Collage.mulHom_comp, f.hom_inv_id, g.hom_inv_id, Collage.mulHom_id]
  inv_hom_id := by rw [Collage.mulHom_comp, f.inv_hom_id, g.inv_hom_id, Collage.mulHom_id]

theorem Collage.mulIso_hom (B : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' : B.Cell i j h} (f : X ≅ X') {Y Y' : B.Cell j l h'} (g : Y ≅ Y') :
    (B.mulIso h h' f g).hom = B.mulHom h h' f.hom g.hom :=
  rfl

/-- A morphism of collages carries composites of morphisms of cells to composites. -/
@[reassoc]
theorem CollageHom.μ_naturality {B B' : Collage k P} (F : CollageHom B B') {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) {X X' : B.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B'.mulHom h h' ((F.app i j h).map f) ((F.app j l h').map g) ≫ (F.μ h h' X' Y').hom =
      (F.μ h h' X Y).hom ≫ (F.app i l (h.trans h')).map (B.mulHom h h' f g) := by
  unfold Collage.mulHom
  rw [Category.assoc, F.μ_naturality_right, ← Category.assoc, F.μ_naturality_left, Category.assoc,
    ← Functor.map_comp]

/-- Evaluation of a bifunctor on a pair of morphisms. -/
def bimap {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D ⥤ E) {X X' : C}
    (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') : (Φ.obj X).obj Y ⟶ (Φ.obj X').obj Y' :=
  (Φ.map f).app Y ≫ (Φ.obj X').map g

@[simp]
theorem bimap_id {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D ⥤ E) (X : C)
    (Y : D) : bimap Φ (𝟙 X) (𝟙 Y) = 𝟙 ((Φ.obj X).obj Y) := by
  simp [bimap]

@[reassoc]
theorem bimap_comp {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D ⥤ E)
    {X X' X'' : C} (f : X ⟶ X') (f' : X' ⟶ X'') {Y Y' Y'' : D} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    bimap Φ f g ≫ bimap Φ f' g' = bimap Φ (f ≫ f') (g ≫ g') := by
  simp [bimap]

/-- A pseudofunctor of two variables between collages on the same points, right exact linear in
each variable. -/
structure CollageProduct (A B C : Collage k P) where
  /-- The bifunctor on cells. -/
  functor : ∀ (i j : P) (h : i ≤ j),
    A.Cell i j h ⥤ B.Cell i j h ⥤ C.Cell i j h
  /-- It is right exact linear in the second variable. -/
  rightExactLinear_left : ∀ i j h (X : A.Cell i j h),
    IsRightExactLinear k ((functor i j h).obj X)
  /-- It is right exact linear in the first variable. -/
  rightExactLinear_right : ∀ i j h (Y : B.Cell i j h),
    IsRightExactLinear k ((functor i j h).flip.obj Y)
  /-- The exchange of products with composition. -/
  interchange : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h)
    (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h'),
    C.mul h h' (((functor i j h).obj X).obj Y) (((functor j l h').obj X').obj Y') ≅
      ((functor i l (h.trans h')).obj (A.mul h h' X X')).obj (B.mul h h' Y Y')
  /-- The product of units. -/
  unitIso : ∀ i, C.unit i ≅ ((functor i i le_rfl).obj (A.unit i)).obj (B.unit i)
  /-- The exchange is natural. -/
  interchange_naturality : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X₁ X₂ : A.Cell i j h} (f : X₁ ⟶ X₂) {Y₁ Y₂ : B.Cell i j h} (g : Y₁ ⟶ Y₂)
    {X₁' X₂' : A.Cell j l h'} (f' : X₁' ⟶ X₂') {Y₁' Y₂' : B.Cell j l h'} (g' : Y₁' ⟶ Y₂'),
    C.mulHom h h' (bimap (functor i j h) f g) (bimap (functor j l h') f' g') ≫
        (interchange h h' X₂ Y₂ X₂' Y₂').hom =
      (interchange h h' X₁ Y₁ X₁' Y₁').hom ≫
        bimap (functor i l (h.trans h')) (A.mulHom h h' f f') (B.mulHom h h' g g')
  /-- The exchange respects associators. -/
  interchange_assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h''),
    C.mulRight (h.trans h') h'' (interchange h h' X Y X' Y').hom
          (((functor l p h'').obj X'').obj Y'') ≫
        (interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom ≫
          bimap (functor i p ((h.trans h').trans h'')) (A.assoc h h' h'' X X' X'').hom
            (B.assoc h h' h'' Y Y' Y'').hom =
      (C.assoc h h' h'' _ _ _).hom ≫
        C.mulLeft h (h'.trans h'') (((functor i j h).obj X).obj Y)
            (interchange h' h'' X' Y' X'' Y'').hom ≫
          (interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).hom
  /-- The exchange respects left unitors. -/
  interchange_lu : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
    C.mulRight le_rfl h (unitIso i).hom (((functor i j h).obj X).obj Y) ≫
        (interchange le_rfl h (A.unit i) (B.unit i) X Y).hom ≫
          bimap (functor i j h) (A.lu h X).hom (B.lu h Y).hom =
      (C.lu h (((functor i j h).obj X).obj Y)).hom
  /-- The exchange respects right unitors. -/
  interchange_ru : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
    C.mulLeft h le_rfl (((functor i j h).obj X).obj Y) (unitIso j).hom ≫
        (interchange h le_rfl X Y (A.unit j) (B.unit j)).hom ≫
          bimap (functor i j h) (A.ru h X).hom (B.ru h Y).hom =
      (C.ru h (((functor i j h).obj X).obj Y)).hom

namespace CollageProduct

variable {A B C : Collage k P} (Φ : CollageProduct A B C)

/-- The product of two cells. -/
abbrev obj {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C.Cell i j h :=
  ((Φ.functor i j h).obj X).obj Y

/-- The product of two morphisms of cells. -/
abbrev map {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') : Φ.obj h X Y ⟶ Φ.obj h X' Y' :=
  bimap (Φ.functor i j h) f g

@[simp]
theorem map_id {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    Φ.map h (𝟙 X) (𝟙 Y) = 𝟙 (Φ.obj h X Y) :=
  bimap_id _ X Y

@[reassoc]
theorem map_comp {i j : P} (h : i ≤ j) {X X' X'' : A.Cell i j h} (f : X ⟶ X') (f' : X' ⟶ X'')
    {Y Y' Y'' : B.Cell i j h} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Φ.map h f g ≫ Φ.map h f' g' = Φ.map h (f ≫ f') (g ≫ g') :=
  bimap_comp _ f f' g g'

/-- The product of two isomorphisms of cells. -/
def mapIso {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h} (f : X ≅ X') {Y Y' : B.Cell i j h} (g : Y ≅ Y') :
    Φ.obj h X Y ≅ Φ.obj h X' Y' where
  hom := Φ.map h f.hom g.hom
  inv := Φ.map h f.inv g.inv
  hom_inv_id := by rw [map_comp, f.hom_inv_id, g.hom_inv_id, map_id]
  inv_hom_id := by rw [map_comp, f.inv_hom_id, g.inv_hom_id, map_id]

theorem mapIso_hom {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ≅ X')
    {Y Y' : B.Cell i j h} (g : Y ≅ Y') :
    (Φ.mapIso h f g).hom = Φ.map h f.hom g.hom :=
  rfl

/-- Restriction along a monotone map of points. -/
def restrict (f : Q →o P) : CollageProduct (A.restrict f) (B.restrict f) (C.restrict f) where
  functor i j h := Φ.functor (f i) (f j) (f.monotone h)
  rightExactLinear_left _ _ _ := Φ.rightExactLinear_left _ _ _
  rightExactLinear_right _ _ _ := Φ.rightExactLinear_right _ _ _
  interchange h h' := Φ.interchange (f.monotone h) (f.monotone h')
  unitIso i := Φ.unitIso (f i)
  interchange_naturality h h' :=
    Φ.interchange_naturality (f.monotone h) (f.monotone h')
  interchange_assoc h h' h'' := Φ.interchange_assoc (f.monotone h)
    (f.monotone h') (f.monotone h'')
  interchange_lu h := Φ.interchange_lu (f.monotone h)
  interchange_ru h := Φ.interchange_ru (f.monotone h)

end CollageProduct

/-- A pseudofunctor from the collage with one cell in every place: a distinguished cell for every
pair of points, multiplicative and equal to the units over the points. -/
structure CollagePoint (B : Collage k P) where
  /-- The distinguished cells. -/
  cell : ∀ (i j : P) (h : i ≤ j), B.Cell i j h
  /-- Their composites. -/
  compIso : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    B.mul h h' (cell i j h) (cell j l h') ≅ cell i l (h.trans h')
  /-- Over a point it is the unit. -/
  unitIso : ∀ i, B.unit i ≅ cell i i le_rfl
  /-- Composites are associative. -/
  compIso_assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p),
    B.mulRight (h.trans h') h'' (compIso h h').hom (cell l p h'') ≫
        (compIso (h.trans h') h'').hom =
      (B.assoc h h' h'' _ _ _).hom ≫
        B.mulLeft h (h'.trans h'') (cell i j h) (compIso h' h'').hom ≫
          (compIso h (h'.trans h'')).hom
  /-- Composites are unital on the left. -/
  compIso_lu : ∀ {i j : P} (h : i ≤ j),
    B.mulRight le_rfl h (unitIso i).hom (cell i j h) ≫ (compIso le_rfl h).hom =
      (B.lu h (cell i j h)).hom
  /-- Composites are unital on the right. -/
  compIso_ru : ∀ {i j : P} (h : i ≤ j),
    B.mulLeft h le_rfl (cell i j h) (unitIso j).hom ≫ (compIso h le_rfl).hom =
      (B.ru h (cell i j h)).hom

/-- Restriction of a point along a map of simplices. -/
def CollagePoint.restrict {B : Collage k P} (e : CollagePoint B) (f : Q →o P) :
    CollagePoint (B.restrict f) where
  cell i j h := e.cell (f i) (f j) (f.monotone h)
  compIso h h' := e.compIso (f.monotone h) (f.monotone h')
  unitIso i := e.unitIso (f i)
  compIso_assoc h h' h'' := e.compIso_assoc (f.monotone h) (f.monotone h')
    (f.monotone h'')
  compIso_lu h := e.compIso_lu (f.monotone h)
  compIso_ru h := e.compIso_ru (f.monotone h)

/-- `W` is the disjoint union of `T` and `U`. -/
def IsColourSum {m : ℕ} (T U W : Fin m → Bool) : Prop :=
  ∀ i, (T i && U i) = false ∧ W i = (T i || U i)

theorem IsColourSum.symm {m : ℕ} {T U W : Fin m → Bool} (h : IsColourSum T U W) :
    IsColourSum U T W := fun i ↦ by
  obtain ⟨h₁, h₂⟩ := h i
  exact ⟨by rw [Bool.and_comm]; exact h₁, by rw [Bool.or_comm]; exact h₂⟩

/-- The colour of no point. -/
def IsColourEmpty {m : ℕ} (S : Fin m → Bool) : Prop := ∀ i, S i = false

theorem IsColourEmpty.sum {m : ℕ} {E : Fin m → Bool} (hE : IsColourEmpty E) (S : Fin m → Bool) :
    IsColourSum E S S := fun i ↦ by simp [hE i]

/-- A map of sets of subsets that respects splittings and empty subsets, such as the preimage
along a map of finite pointed sets. -/
structure ColourMap (m m' : ℕ) where
  /-- The image of a subset. -/
  toFun : (Fin m → Bool) → (Fin m' → Bool)
  /-- Splittings go to splittings. -/
  map_sum : ∀ {T U W}, IsColourSum T U W → IsColourSum (toFun T) (toFun U) (toFun W)
  /-- An empty subset goes to an empty subset. -/
  map_empty : ∀ {S}, IsColourEmpty S → IsColourEmpty (toFun S)

/-- A level-`m` diagram on a preorder. -/
structure LevelData (k : Type w) [Field k] (m : ℕ) (P : Type) [Preorder P] where
  /-- The collage of a subset. -/
  collage : (Fin m → Bool) → Collage k P
  /-- The product of a splitting. -/
  prod : ∀ {T U W : Fin m → Bool}, IsColourSum T U W →
    CollageProduct (collage T) (collage U) (collage W)
  /-- The unit at an empty subset. -/
  one : ∀ {S : Fin m → Bool}, IsColourEmpty S → CollagePoint (collage S)
  /-- Products are associative. -/
  α : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
    (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) {i j : P} (h : i ≤ j)
    (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h) (Z : (collage V).Cell i j h),
    (prod h₂).obj h ((prod h₁).obj h X Y) Z ≅ (prod h₄).obj h X ((prod h₃).obj h Y Z)
  /-- Products are symmetric. -/
  σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {i j : P} (h : i ≤ j) (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h),
    (prod h₁).obj h X Y ≅ (prod h₂).obj h Y X
  /-- The unit is a unit on the left. -/
  υ : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {i j : P} (h : i ≤ j) (X : (collage S).Cell i j h),
    (prod h₁).obj h ((one hE).cell i j h) X ≅ X
  /-- Associativity is natural. -/
  α_naturality : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    {i j : P} (h : i ≤ j) {X X' : (collage T).Cell i j h} (f : X ⟶ X')
    {Y Y' : (collage U).Cell i j h} (g : Y ⟶ Y') {Z Z' : (collage V).Cell i j h} (e : Z ⟶ Z'),
    (prod h₂).map h ((prod h₁).map h f g) e ≫ (α h₁ h₂ h₃ h₄ h X' Y' Z').hom =
      (α h₁ h₂ h₃ h₄ h X Y Z).hom ≫ (prod h₄).map h f ((prod h₃).map h g e)
  /-- Symmetry is natural. -/
  σ_naturality : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {i j : P} (h : i ≤ j) {X X' : (collage T).Cell i j h} (f : X ⟶ X')
    {Y Y' : (collage U).Cell i j h} (g : Y ⟶ Y'),
    (prod h₁).map h f g ≫ (σ h₁ h₂ h X' Y').hom = (σ h₁ h₂ h X Y).hom ≫ (prod h₂).map h g f
  /-- The unit isomorphism is natural. -/
  υ_naturality : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {i j : P} (h : i ≤ j) {X X' : (collage S).Cell i j h} (f : X ⟶ X'),
    (prod h₁).map h (𝟙 ((one hE).cell i j h)) f ≫ (υ hE h₁ h X').hom = (υ hE h₁ h X).hom ≫ f
  /-- Associativity commutes with composition. -/
  α_comp : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h) (Z : (collage V).Cell i j h)
    (X' : (collage T).Cell j l h') (Y' : (collage U).Cell j l h')
    (Z' : (collage V).Cell j l h'),
    ((prod h₂).interchange h h' _ _ _ _).hom ≫
        (prod h₂).map (h.trans h') ((prod h₁).interchange h h' X Y X' Y').hom (𝟙 _) ≫
          (α h₁ h₂ h₃ h₄ (h.trans h') _ _ _).hom =
      (collage W).mulHom h h' (α h₁ h₂ h₃ h₄ h X Y Z).hom (α h₁ h₂ h₃ h₄ h' X' Y' Z').hom ≫
        ((prod h₄).interchange h h' _ _ _ _).hom ≫
          (prod h₄).map (h.trans h') (𝟙 _) ((prod h₃).interchange h h' Y Z Y' Z').hom
  /-- Associativity respects units. -/
  α_unit : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU)
    (h₂ : IsColourSum TU V W) (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W)
    (i : P),
    ((prod h₂).unitIso i).hom ≫ (prod h₂).map le_rfl ((prod h₁).unitIso i).hom (𝟙 _) ≫
        (α h₁ h₂ h₃ h₄ le_rfl _ _ _).hom =
      ((prod h₄).unitIso i).hom ≫ (prod h₄).map le_rfl (𝟙 _) ((prod h₃).unitIso i).hom
  /-- Symmetry commutes with composition. -/
  σ_comp : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (collage T).Cell i j h)
    (Y : (collage U).Cell i j h) (X' : (collage T).Cell j l h') (Y' : (collage U).Cell j l h'),
    ((prod h₁).interchange h h' X Y X' Y').hom ≫ (σ h₁ h₂ (h.trans h') _ _).hom =
      (collage W).mulHom h h' (σ h₁ h₂ h X Y).hom (σ h₁ h₂ h' X' Y').hom ≫
        ((prod h₂).interchange h h' Y X Y' X').hom
  /-- Symmetry respects units. -/
  σ_unit : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    (i : P),
    ((prod h₁).unitIso i).hom ≫ (σ h₁ h₂ le_rfl _ _).hom = ((prod h₂).unitIso i).hom
  /-- The unit isomorphism commutes with composition. -/
  υ_comp : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : (collage S).Cell i j h)
    (X' : (collage S).Cell j l h'),
    ((prod h₁).interchange h h' _ X _ X').hom ≫
        (prod h₁).map (h.trans h') ((one hE).compIso h h').hom (𝟙 _) ≫
          (υ hE h₁ (h.trans h') _).hom =
      (collage S).mulHom h h' (υ hE h₁ h X).hom (υ hE h₁ h' X').hom
  /-- The unit isomorphism respects units. -/
  υ_unit : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S)
    (i : P),
    ((prod h₁).unitIso i).hom ≫ (prod h₁).map le_rfl ((one hE).unitIso i).hom (𝟙 _) ≫
        (υ hE h₁ le_rfl _).hom = 𝟙 _
  /-- The pentagon. -/
  α_pentagon : ∀ {T U V R TU UV VR TUV UVR W : Fin m → Bool} (a : IsColourSum T U TU)
    (b : IsColourSum TU V TUV) (c : IsColourSum TUV R W) (d : IsColourSum U V UV)
    (e : IsColourSum T UV TUV) (f : IsColourSum UV R UVR) (g : IsColourSum T UVR W)
    (p : IsColourSum V R VR) (q : IsColourSum U VR UVR) (r : IsColourSum TU VR W)
    {i j : P} (h : i ≤ j) (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h)
    (Z : (collage V).Cell i j h) (O : (collage R).Cell i j h),
    (prod c).map h (α a b d e h X Y Z).hom (𝟙 O) ≫ (α e c f g h X _ O).hom ≫
        (prod g).map h (𝟙 X) (α d f p q h Y Z O).hom =
      (α b c p r h _ Z O).hom ≫ (α a r q g h X Y _).hom
  /-- The hexagon. -/
  σ_hexagon : ∀ {T U V TU UV TV W : Fin m → Bool} (a : IsColourSum T U TU)
    (b : IsColourSum TU V W) (c : IsColourSum U V UV) (d : IsColourSum T UV W)
    (e : IsColourSum UV T W) (f : IsColourSum U T TU) (g : IsColourSum T V TV)
    (p : IsColourSum U TV W) (q : IsColourSum V T TV)
    {i j : P} (h : i ≤ j) (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h)
    (Z : (collage V).Cell i j h),
    (α a b c d h X Y Z).hom ≫ (σ d e h X _).hom ≫ (α c e q p h Y Z X).hom =
      (prod b).map h (σ a f h X Y).hom (𝟙 Z) ≫ (α f b g p h Y X Z).hom ≫
        (prod p).map h (𝟙 Y) (σ g q h X Z).hom
  /-- Symmetry is an involution. -/
  σ_σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W)
    {i j : P} (h : i ≤ j) (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h),
    (σ h₁ h₂ h X Y).hom ≫ (σ h₂ h₁ h Y X).hom = 𝟙 _
  /-- The triangle. -/
  α_υ : ∀ {E T U W : Fin m → Bool} (hE : IsColourEmpty E) (a : IsColourSum E T T)
    (b : IsColourSum T U W) (c : IsColourSum E W W)
    {i j : P} (h : i ≤ j) (X : (collage T).Cell i j h) (Y : (collage U).Cell i j h),
    (α a b b c h _ X Y).hom ≫ (υ hE c h _).hom = (prod b).map h (υ hE a h X).hom (𝟙 Y)

namespace LevelData

variable {m m' : ℕ} (L : LevelData k m P)

/-- The product of two cells. -/
abbrev times {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h) : (L.collage W).Cell i j h :=
  (L.prod s).obj h X Y

/-- Restriction along a map of subsets and a map of simplices. -/
def pullback (φ : ColourMap m' m) (f : Q →o P) : LevelData k m' Q where
  collage S := (L.collage (φ.toFun S)).restrict f
  prod s := (L.prod (φ.map_sum s)).restrict f
  one hS := (L.one (φ.map_empty hS)).restrict f
  α h₁ h₂ h₃ h₄ _ _ h := L.α (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃) (φ.map_sum h₄)
    (f.monotone h)
  σ h₁ h₂ _ _ h := L.σ (φ.map_sum h₁) (φ.map_sum h₂) (f.monotone h)
  υ hE h₁ _ _ h := L.υ (φ.map_empty hE) (φ.map_sum h₁) (f.monotone h)
  α_naturality h₁ h₂ h₃ h₄ _ _ h := L.α_naturality (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (f.monotone h)
  σ_naturality h₁ h₂ _ _ h :=
    L.σ_naturality (φ.map_sum h₁) (φ.map_sum h₂) (f.monotone h)
  υ_naturality hE h₁ _ _ h :=
    L.υ_naturality (φ.map_empty hE) (φ.map_sum h₁) (f.monotone h)
  α_comp h₁ h₂ h₃ h₄ _ _ _ h h' := L.α_comp (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (f.monotone h) (f.monotone h')
  α_unit h₁ h₂ h₃ h₄ i := L.α_unit (φ.map_sum h₁) (φ.map_sum h₂) (φ.map_sum h₃)
    (φ.map_sum h₄) (f i)
  σ_comp h₁ h₂ _ _ _ h h' := L.σ_comp (φ.map_sum h₁) (φ.map_sum h₂) (f.monotone h)
    (f.monotone h')
  σ_unit h₁ h₂ i := L.σ_unit (φ.map_sum h₁) (φ.map_sum h₂) (f i)
  υ_comp hE h₁ _ _ _ h h' := L.υ_comp (φ.map_empty hE) (φ.map_sum h₁)
    (f.monotone h) (f.monotone h')
  υ_unit hE h₁ i := L.υ_unit (φ.map_empty hE) (φ.map_sum h₁) (f i)
  α_pentagon a b c d e g g' p q r _ _ h := L.α_pentagon (φ.map_sum a) (φ.map_sum b) (φ.map_sum c)
    (φ.map_sum d) (φ.map_sum e) (φ.map_sum g) (φ.map_sum g') (φ.map_sum p) (φ.map_sum q)
    (φ.map_sum r) (f.monotone h)
  σ_hexagon a b c d e g g' p q _ _ h := L.σ_hexagon (φ.map_sum a) (φ.map_sum b) (φ.map_sum c)
    (φ.map_sum d) (φ.map_sum e) (φ.map_sum g) (φ.map_sum g') (φ.map_sum p) (φ.map_sum q)
    (f.monotone h)
  σ_σ h₁ h₂ _ _ h := L.σ_σ (φ.map_sum h₁) (φ.map_sum h₂) (f.monotone h)
  α_υ hE a b c _ _ h := L.α_υ (φ.map_empty hE) (φ.map_sum a) (φ.map_sum b) (φ.map_sum c)
    (f.monotone h)

/-- The identity map of subsets. -/
def _root_.Canon.ColourMap.id (m : ℕ) : ColourMap m m := ⟨fun S ↦ S, fun h ↦ h, fun h ↦ h⟩

/-- The composite of two maps of subsets, the first applied first. -/
def _root_.Canon.ColourMap.comp {m'' : ℕ} (ψ : ColourMap m'' m') (φ : ColourMap m' m) :
    ColourMap m'' m :=
  ⟨fun S ↦ φ.toFun (ψ.toFun S), fun h ↦ φ.map_sum (ψ.map_sum h),
    fun h ↦ φ.map_empty (ψ.map_empty h)⟩

theorem pullback_id : L.pullback (ColourMap.id m) OrderHom.id = L := rfl

theorem pullback_comp {m'' : ℕ} {R : Type} [Preorder R] (φ : ColourMap m' m) (f : Q →o P)
    (ψ : ColourMap m'' m') (g : R →o Q) :
    L.pullback (ψ.comp φ) (f.comp g) = (L.pullback φ f).pullback ψ g := rfl

/-- The unit cells generate freely: only scalar endomorphisms, and every object is a sum of copies
of the distinguished one. -/
def IsUnitCollage : Prop :=
  ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) (i j : P) (h : i ≤ j),
    Function.Bijective (fun c : k ↦ c • 𝟙 ((L.one hS).cell i j h)) ∧
      ∀ X : (L.collage S).Cell i j h, ∃ (r : ℕ)
        (ι : Fin r → ((L.one hS).cell i j h ⟶ X))
        (π : Fin r → (X ⟶ (L.one hS).cell i j h)), ∑ s, π s ≫ ι s = 𝟙 X

/-- A level diagram is one of the Morita 3-category: its collages are, every product is a Deligne
product on each category of cells and the unit is freely generated by one cell. -/
structure IsMoritaLevel : Prop where
  /-- The collages are diagrams of the Morita 3-category. -/
  isMoritaDiagram : ∀ S, (L.collage S).IsMoritaDiagram
  /-- Products are Deligne products. -/
  isDeligneProduct : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) (i j : P)
    (h : i ≤ j), IsDeligneProduct k ((L.prod s).functor i j h)
  /-- The unit is freely generated by its cell. -/
  isUnitCollage : L.IsUnitCollage

variable {L} in
theorem IsMoritaLevel.pullback (hL : L.IsMoritaLevel) (φ : ColourMap m' m) (f : Q →o P) :
    (L.pullback φ f).IsMoritaLevel where
  isMoritaDiagram S := (hL.isMoritaDiagram (φ.toFun S)).restrict (L.collage (φ.toFun S)) f
  isDeligneProduct s i j h :=
    hL.isDeligneProduct (φ.map_sum s) (f i) (f j) (f.monotone h)
  isUnitCollage hS i j h :=
    hL.isUnitCollage (φ.map_empty hS) (f i) (f j) (f.monotone h)

end LevelData

end Canon

end
