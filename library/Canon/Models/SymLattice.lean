import Canon.CategoryTheory.Dagger.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.Ring

namespace CategoryTheory.SymLattice

open MonoidalCategory

/-- The objects: points of `ℤ²`. -/
@[ext] structure LObj where
  /-- The first coordinate. -/
  a : ℤ
  /-- The second coordinate. -/
  b : ℤ

/-- A morphism `X ⟶ Y` exists only for `X = Y` and is an integer. -/
structure LHom (X Y : LObj) where
  /-- Source and target agree. -/
  eq : X = Y
  /-- The value. -/
  v : ℤ

/-- Scoped: the category structure; composition adds values. -/
scoped instance category : Category LObj where
  Hom := LHom
  id _ := LHom.mk rfl 0
  comp f g := LHom.mk (f.eq.trans g.eq) (f.v + g.v)
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [add_assoc]

/-- The value of a morphism. -/
abbrev val {X Y : LObj} (f : X ⟶ Y) : ℤ := LHom.v f

/-- Morphisms with the same value agree. -/
theorem hom_ext {X Y : LObj} {f g : X ⟶ Y} (h : val f = val g) : f = g := by
  obtain ⟨_, _⟩ := f; obtain ⟨_, _⟩ := g; cases h; rfl

/-- The identity has value `0`. -/
@[simp] theorem val_id (X : LObj) : val (𝟙 X) = 0 := rfl
/-- Composition adds values. -/
@[simp] theorem val_comp {X Y Z : LObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    val (f ≫ g) = val f + val g := rfl

/-- The isomorphism `X ≅ Y` (for `X = Y`) with value `m`. -/
def mkIso {X Y : LObj} (h : X = Y) (m : ℤ) : X ≅ Y where
  hom := LHom.mk h m
  inv := LHom.mk h.symm (-m)
  hom_inv_id := hom_ext (add_neg_cancel m)
  inv_hom_id := hom_ext (neg_add_cancel m)

/-- Value of `mkIso`. -/
@[simp] theorem val_mkIso_hom {X Y : LObj} (h : X = Y) (m : ℤ) : val (mkIso h m).hom = m := rfl
/-- Value of the inverse of `mkIso`. -/
@[simp] theorem val_mkIso_inv {X Y : LObj} (h : X = Y) (m : ℤ) : val (mkIso h m).inv = -m := rfl

/-- Scoped: tensor adds points and values; coherence isomorphisms have value `0`. -/
scoped instance tensorStruct : MonoidalCategoryStruct LObj where
  tensorObj X Y := ⟨X.a + Y.a, X.b + Y.b⟩
  whiskerLeft X _ _ f := LHom.mk (by rw [LHom.eq f]) (LHom.v f)
  whiskerRight f _ := LHom.mk (by rw [LHom.eq f]) (LHom.v f)
  tensorHom f g := LHom.mk (by rw [LHom.eq f, LHom.eq g]) (LHom.v f + LHom.v g)
  tensorUnit := ⟨0, 0⟩
  associator X Y Z := mkIso (LObj.ext (add_assoc X.a Y.a Z.a) (add_assoc X.b Y.b Z.b)) 0
  leftUnitor X := mkIso (LObj.ext (zero_add X.a) (zero_add X.b)) 0
  rightUnitor X := mkIso (LObj.ext (add_zero X.a) (add_zero X.b)) 0

/-- First coordinate of a tensor product. -/
@[simp] theorem a_tensorObj (X Y : LObj) : (X ⊗ Y).a = X.a + Y.a := rfl
/-- Second coordinate of a tensor product. -/
@[simp] theorem b_tensorObj (X Y : LObj) : (X ⊗ Y).b = X.b + Y.b := rfl
/-- Left whiskering keeps the value. -/
@[simp] theorem val_whiskerLeft (X : LObj) {Y Z : LObj} (f : Y ⟶ Z) : val (X ◁ f) = val f := rfl
/-- Right whiskering keeps the value. -/
@[simp] theorem val_whiskerRight {X Y : LObj} (f : X ⟶ Y) (Z : LObj) : val (f ▷ Z) = val f := rfl
/-- `f ⊗ g` has value `f + g`. -/
@[simp] theorem val_tensorHom {X₁ Y₁ X₂ Y₂ : LObj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    val (f ⊗ₘ g) = val f + val g := rfl
/-- The associator has value `0`. -/
@[simp] theorem val_associator_hom (X Y Z : LObj) : val (α_ X Y Z).hom = 0 := rfl
/-- The inverse associator has value `0`. -/
@[simp] theorem val_associator_inv (X Y Z : LObj) : val (α_ X Y Z).inv = 0 := neg_zero
/-- The left unitor has value `0`. -/
@[simp] theorem val_leftUnitor_hom (X : LObj) : val (λ_ X).hom = 0 := rfl
/-- The inverse left unitor has value `0`. -/
@[simp] theorem val_leftUnitor_inv (X : LObj) : val (λ_ X).inv = 0 := neg_zero
/-- The right unitor has value `0`. -/
@[simp] theorem val_rightUnitor_hom (X : LObj) : val (ρ_ X).hom = 0 := rfl
/-- The inverse right unitor has value `0`. -/
@[simp] theorem val_rightUnitor_inv (X : LObj) : val (ρ_ X).inv = 0 := neg_zero

/-- Scoped: the monoidal structure, a strict monoidal category. -/
scoped instance monoidal : MonoidalCategory LObj where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The standard symplectic form `ω(X, Y) = X₁ Y₂ - X₂ Y₁` on `ℤ²`. -/
def omega (X Y : LObj) : ℤ := X.a * Y.b - X.b * Y.a

/-- Scoped: the symmetry `c_{X,Y}` of value `ω(X, Y)`. -/
scoped instance symmetric : SymmetricCategory LObj where
  braiding X Y := mkIso (LObj.ext (add_comm X.a Y.a) (add_comm X.b Y.b)) (omega X Y)
  braiding_naturality_right X _ _ f := hom_ext (by
    obtain ⟨rfl, _⟩ := f; exact add_comm _ _)
  braiding_naturality_left f _ := hom_ext (by
    obtain ⟨rfl, _⟩ := f; exact add_comm _ _)
  hexagon_forward _ _ _ := hom_ext (by simp [omega]; ring)
  hexagon_reverse _ _ _ := hom_ext (by simp [omega]; ring)
  symmetry _ _ := hom_ext (by simp [omega]; ring)

/-- The symmetry has value `ω(X, Y)`. -/
@[simp] theorem val_braiding_hom (X Y : LObj) : val (β_ X Y).hom = omega X Y := rfl

/-- Scoped: the identity dagger `f† = f`. -/
scoped instance dagger : DaggerCategory LObj where
  dagger f := LHom.mk (LHom.eq f).symm (LHom.v f)
  dagger_id _ := rfl
  dagger_comp _ _ := hom_ext (add_comm _ _)
  dagger_dagger _ := rfl

/-- The dagger keeps the value. -/
@[simp] theorem val_dagger {X Y : LObj} (f : X ⟶ Y) : val f† = val f := rfl

/-- Axiom (a) holds: `(f ⊗ g)† = f† ⊗ g†`. -/
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : LObj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† := hom_ext (by simp)

/-- Axiom (b): the associator is unitary. -/
theorem isUnitary_associator (X Y Z : LObj) : IsUnitary (α_ X Y Z).hom :=
  ⟨hom_ext (by simp), hom_ext (by simp)⟩

/-- Axiom (b): the left unitor is unitary. -/
theorem isUnitary_leftUnitor (X : LObj) : IsUnitary (λ_ X).hom :=
  ⟨hom_ext (by simp), hom_ext (by simp)⟩

/-- Axiom (b): the right unitor is unitary. -/
theorem isUnitary_rightUnitor (X : LObj) : IsUnitary (ρ_ X).hom :=
  ⟨hom_ext (by simp), hom_ext (by simp)⟩

/-- The symmetry `c_{(1,0),(0,1)}` is not unitary: `c ≫ c†` has value `2`. -/
theorem not_isUnitary_braiding : ¬ IsUnitary (β_ (⟨1, 0⟩ : LObj) ⟨0, 1⟩).hom := fun h => by
  have e := congrArg val h.hom_dagger_id
  simp [omega] at e

end CategoryTheory.SymLattice
