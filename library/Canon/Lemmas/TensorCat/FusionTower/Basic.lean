import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.Complex.Basic

/-!
# The tower of an object of a linear monoidal category and its limit category

For an object `A` of a `ℂ`-linear monoidal category `C` the tower is `W₀ = 𝟙`, `W_{n+1} = A ⊗ W_n`.
A morphism `W_n ⊗ c ⟶ W_n ⊗ d` is amplified to a morphism `W_{n+1} ⊗ c ⟶ W_{n+1} ⊗ d` by tensoring
with the identity of `A` on the left. The limit category `TowerLimit A` has the objects of `C`, and
its morphisms from `c` to `d` are the direct limit of the spaces of morphisms
`W_n ⊗ c ⟶ W_n ⊗ d` along the amplifications.

## Main definitions

* `TensorCat.towerObj A n`: the object `W_n`.
* `TensorCat.towerAmp A n c d`, `TensorCat.towerAmpLE A c d h`: the amplification maps.
* `TensorCat.TowerLimit A`: the limit category, with `TowerLimit.homMk n f`, the class of a
  morphism of level `n`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tower of an object `A`: `W₀ = 𝟙` and `W_{n+1} = A ⊗ W_n`. -/
def towerObj (A : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => A ⊗ towerObj A n

/-- The morphisms of level `n` from `c` to `d`: the morphisms `W_n ⊗ c ⟶ W_n ⊗ d`. -/
abbrev TowerHom (A : C) (n : ℕ) (c d : C) : Type v :=
  towerObj A n ⊗ c ⟶ towerObj A n ⊗ d

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Amplification: a morphism `f` of level `n` gives the morphism `𝟙_A ⊗ f` of level `n + 1`,
conjugated by the associator. -/
def towerAmp (A : C) (n : ℕ) (c d : C) : TowerHom A n c d →ₗ[ℂ] TowerHom A (n + 1) c d :=
  show (towerObj A n ⊗ c ⟶ towerObj A n ⊗ d) →ₗ[ℂ]
      ((A ⊗ towerObj A n) ⊗ c ⟶ (A ⊗ towerObj A n) ⊗ d) from
    { toFun := fun f => (α_ A (towerObj A n) c).hom ≫ A ◁ f ≫ (α_ A (towerObj A n) d).inv
      map_add' := fun f g => by
        simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
          Preadditive.comp_add]
      map_smul' := fun r f => by
        simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          RingHom.id_apply] }

/-- The amplification of `f` is `𝟙_A ⊗ f` conjugated by the associators. -/
theorem towerAmp_apply (A : C) (n : ℕ) (c d : C) (f : TowerHom A n c d) :
    towerAmp A n c d f =
      ((α_ A (towerObj A n) c).hom ≫ A ◁ f ≫ (α_ A (towerObj A n) d).inv :
        (A ⊗ towerObj A n) ⊗ c ⟶ (A ⊗ towerObj A n) ⊗ d) :=
  rfl

/-- The amplification of an identity is an identity. -/
@[simp] theorem towerAmp_id (A : C) (n : ℕ) (c : C) :
    towerAmp A n c c (𝟙 _) = 𝟙 _ := by
  rw [towerAmp_apply, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  rfl

/-- Amplification commutes with composition. -/
@[simp] theorem towerAmp_comp (A : C) (n : ℕ) {c d e : C} (f : TowerHom A n c d)
    (g : TowerHom A n d e) :
    towerAmp A n c e (f ≫ g) = towerAmp A n c d f ≫ towerAmp A n d e g := by
  rw [towerAmp_apply, towerAmp_apply, towerAmp_apply]
  show _ = ((α_ A (towerObj A n) c).hom ≫ A ◁ f ≫ (α_ A (towerObj A n) d).inv) ≫
    ((α_ A (towerObj A n) d).hom ≫ A ◁ g ≫ (α_ A (towerObj A n) e).inv)
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Iterated amplification from level `m` to level `n ≥ m`. -/
def towerAmpLE (A : C) (c d : C) {m n : ℕ} (h : m ≤ n) :
    TowerHom A m c d →ₗ[ℂ] TowerHom A n c d :=
  Nat.leRecOn (C := fun k => TowerHom A m c d →ₗ[ℂ] TowerHom A k c d) h
    (fun {k} φ => (towerAmp A k c d).comp φ) LinearMap.id

/-- The iterated amplification from a level to itself is the identity. -/
@[simp] theorem towerAmpLE_refl (A : C) (c d : C) (n : ℕ) (f : TowerHom A n c d) :
    towerAmpLE A c d (le_refl n) f = f := by
  unfold towerAmpLE
  rw [Nat.leRecOn_self]
  rfl

/-- The iterated amplification to the level `n + 1` is the amplification of the iterated
amplification to the level `n`. -/
theorem towerAmpLE_succ (A : C) (c d : C) {m n : ℕ} (h : m ≤ n) (f : TowerHom A m c d) :
    towerAmpLE A c d (Nat.le_succ_of_le h) f = towerAmp A n c d (towerAmpLE A c d h f) := by
  unfold towerAmpLE
  rw [Nat.leRecOn_succ h]
  rfl

/-- Iterated amplifications compose. -/
theorem towerAmpLE_trans (A : C) (c d : C) {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n)
    (f : TowerHom A l c d) :
    towerAmpLE A c d h' (towerAmpLE A c d h f) = towerAmpLE A c d (h.trans h') f := by
  induction h' with
  | refl => simp
  | step h' ih => rw [towerAmpLE_succ A c d h', ih, ← towerAmpLE_succ]

/-- The iterated amplification of an identity is an identity. -/
@[simp] theorem towerAmpLE_id (A : C) (c : C) {m n : ℕ} (h : m ≤ n) :
    towerAmpLE A c c h (𝟙 _) = 𝟙 _ := by
  induction h with
  | refl => simp
  | step h ih => rw [towerAmpLE_succ A c c h, ih, towerAmp_id]

/-- Iterated amplification commutes with composition. -/
@[simp] theorem towerAmpLE_comp (A : C) {c d e : C} {m n : ℕ} (h : m ≤ n)
    (f : TowerHom A m c d) (g : TowerHom A m d e) :
    towerAmpLE A c e h (f ≫ g) = towerAmpLE A c d h f ≫ towerAmpLE A d e h g := by
  induction h with
  | refl => simp
  | step h ih => rw [towerAmpLE_succ A c e h, ih, towerAmp_comp, ← towerAmpLE_succ,
      ← towerAmpLE_succ]

/-- The morphisms of the levels form a directed system along the iterated amplifications. -/
instance towerDirectedSystem (A : C) (c d : C) :
    DirectedSystem (fun n => TowerHom A n c d) (fun _ _ h => towerAmpLE A c d h) where
  map_self _ f := towerAmpLE_refl A c d _ f
  map_map _ _ _ h h' f := towerAmpLE_trans A c d h h' f

/-- The limit category of the tower of `A`: its objects are the objects of `C`, and its morphisms
from `c` to `d` are the direct limit of the morphisms `W_n ⊗ c ⟶ W_n ⊗ d`. -/
structure TowerLimit (A : C) where
  /-- The underlying object of `C`. -/
  obj : C

namespace TowerLimit

variable {A : C}

/-- The morphisms of the limit category. -/
protected abbrev Hom (c d : TowerLimit A) : Type v :=
  DirectLimit (fun n => TowerHom A n c.obj d.obj) (fun _ _ h => towerAmpLE A c.obj d.obj h)

namespace Hom

/-- The class of a morphism of level `n`. -/
protected def mk {c d : TowerLimit A} (n : ℕ) (f : TowerHom A n c.obj d.obj) :
    TowerLimit.Hom c d :=
  Quotient.mk _ ⟨n, f⟩

/-- Every morphism of the limit category is the class of a morphism of some level. -/
theorem exists_mk {c d : TowerLimit A} (f : TowerLimit.Hom c d) : ∃ n x, f = Hom.mk n x :=
  DirectLimit.exists_eq_mk (F := fun n => TowerHom A n c.obj d.obj)
    (fun _ _ h => towerAmpLE A c.obj d.obj h) f

/-- A morphism of level `m` and its amplification to a level `n ≥ m` have the same class. -/
theorem mk_towerAmpLE {c d : TowerLimit A} {m n : ℕ} (h : m ≤ n)
    (f : TowerHom A m c.obj d.obj) : Hom.mk n (towerAmpLE A c.obj d.obj h f) = Hom.mk m f :=
  (DirectLimit.eq_of_le (F := fun n => TowerHom A n c.obj d.obj)
    (f := fun _ _ h => towerAmpLE A c.obj d.obj h) ⟨m, f⟩ n h).symm

/-- Morphisms of levels `m` and `n` have the same class exactly when their amplifications to some
common level agree. -/
theorem mk_eq_mk_iff {c d : TowerLimit A} {m n : ℕ} (f : TowerHom A m c.obj d.obj)
    (g : TowerHom A n c.obj d.obj) :
    Hom.mk m f = Hom.mk n g ↔ ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k),
      towerAmpLE A c.obj d.obj hm f = towerAmpLE A c.obj d.obj hn g :=
  Quotient.eq

/-- Composition of morphisms of the limit category. -/
protected noncomputable def comp {c d e : TowerLimit A} (f : TowerLimit.Hom c d)
    (g : TowerLimit.Hom d e) : TowerLimit.Hom c e :=
  DirectLimit.map₂ (F₁ := fun n => TowerHom A n c.obj d.obj)
    (F₂ := fun n => TowerHom A n d.obj e.obj) (F := fun n => TowerHom A n c.obj e.obj)
    (fun _ _ h => towerAmpLE A c.obj d.obj h) (fun _ _ h => towerAmpLE A d.obj e.obj h)
    (fun _ _ h => towerAmpLE A c.obj e.obj h) (fun _ x y => x ≫ y)
    (fun _ _ h x y => towerAmpLE_comp A h x y) f g

/-- The composite of the classes of two morphisms of one level is the class of their composite. -/
theorem mk_comp_mk {c d e : TowerLimit A} (n : ℕ) (f : TowerHom A n c.obj d.obj)
    (g : TowerHom A n d.obj e.obj) : (Hom.mk n f).comp (Hom.mk n g) = Hom.mk n (f ≫ g) :=
  DirectLimit.map₂_def (F₁ := fun n => TowerHom A n c.obj d.obj)
    (F₂ := fun n => TowerHom A n d.obj e.obj) (F := fun n => TowerHom A n c.obj e.obj) ..

/-- The identities of all levels have the same class. -/
theorem mk_zero_id (c : TowerLimit A) (n : ℕ) :
    (Hom.mk 0 (𝟙 _) : TowerLimit.Hom c c) = Hom.mk n (𝟙 _) := by
  rw [← mk_towerAmpLE (Nat.zero_le n), towerAmpLE_id]

end Hom

/-- The limit category: the identity of an object is the class of the identity of level `0`, and
classes are composed through representatives of a common level. -/
noncomputable instance : Category (TowerLimit A) where
  Hom := TowerLimit.Hom
  id c := Hom.mk 0 (𝟙 _)
  comp f g := f.comp g
  id_comp {c d} f := by
    obtain ⟨n, x, rfl⟩ := Hom.exists_mk f
    rw [Hom.mk_zero_id c n, Hom.mk_comp_mk, Category.id_comp]
  comp_id {c d} f := by
    obtain ⟨n, x, rfl⟩ := Hom.exists_mk f
    rw [Hom.mk_zero_id d n, Hom.mk_comp_mk, Category.comp_id]
  assoc {c d e e'} f g h := by
    obtain ⟨l, x, rfl⟩ := Hom.exists_mk f
    obtain ⟨m, y, rfl⟩ := Hom.exists_mk g
    obtain ⟨n, z, rfl⟩ := Hom.exists_mk h
    have hl : l ≤ max l (max m n) := le_max_left _ _
    have hm : m ≤ max l (max m n) := (le_max_left _ _).trans (le_max_right _ _)
    have hn : n ≤ max l (max m n) := (le_max_right _ _).trans (le_max_right _ _)
    rw [← Hom.mk_towerAmpLE hl x, ← Hom.mk_towerAmpLE hm y, ← Hom.mk_towerAmpLE hn z]
    simp only [Hom.mk_comp_mk, Category.assoc]

/-- The class in the limit category of a morphism of level `n`. -/
def homMk {c d : TowerLimit A} (n : ℕ) (f : TowerHom A n c.obj d.obj) : c ⟶ d :=
  Hom.mk n f

/-- Every morphism of the limit category is the class of a morphism of some level. -/
theorem exists_homMk {c d : TowerLimit A} (f : c ⟶ d) : ∃ n x, f = homMk n x :=
  Hom.exists_mk f

/-- A morphism of level `m` and its amplification to a level `n ≥ m` have the same class. -/
@[simp] theorem homMk_towerAmpLE {c d : TowerLimit A} {m n : ℕ} (h : m ≤ n)
    (f : TowerHom A m c.obj d.obj) : homMk n (towerAmpLE A c.obj d.obj h f) = homMk m f :=
  Hom.mk_towerAmpLE h f

/-- Two morphisms of the limit category are the classes of morphisms of one common level. -/
theorem exists_homMk₂ {c d c' d' : TowerLimit A} (f : c ⟶ d) (g : c' ⟶ d') :
    ∃ n x y, f = homMk n x ∧ g = homMk n y := by
  obtain ⟨m, x, rfl⟩ := exists_homMk f
  obtain ⟨n, y, rfl⟩ := exists_homMk g
  exact ⟨max m n, towerAmpLE A _ _ (le_max_left m n) x, towerAmpLE A _ _ (le_max_right m n) y,
    (homMk_towerAmpLE _ x).symm, (homMk_towerAmpLE _ y).symm⟩

/-- Morphisms of levels `m` and `n` have the same class exactly when their amplifications to some
common level agree. -/
theorem homMk_eq_homMk_iff {c d : TowerLimit A} {m n : ℕ} (f : TowerHom A m c.obj d.obj)
    (g : TowerHom A n c.obj d.obj) :
    homMk m f = homMk n g ↔ ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k),
      towerAmpLE A c.obj d.obj hm f = towerAmpLE A c.obj d.obj hn g :=
  Hom.mk_eq_mk_iff f g

/-- The identity of an object of the limit category is the class of the identity of any level. -/
theorem id_eq_homMk (c : TowerLimit A) (n : ℕ) : 𝟙 c = homMk n (𝟙 _) :=
  Hom.mk_zero_id c n

/-- The class of the identity of any level is the identity of the limit category. -/
@[simp] theorem homMk_id (c : TowerLimit A) (n : ℕ) : homMk n (𝟙 _) = 𝟙 c :=
  (id_eq_homMk c n).symm

/-- The composite of the classes of two morphisms of one level is the class of their composite. -/
@[simp] theorem homMk_comp_homMk {c d e : TowerLimit A} (n : ℕ) (f : TowerHom A n c.obj d.obj)
    (g : TowerHom A n d.obj e.obj) : homMk n f ≫ homMk n g = homMk n (f ≫ g) :=
  Hom.mk_comp_mk n f g

/-- The limit category is preadditive: its groups of morphisms are the direct limits of those of
the levels. -/
noncomputable instance : Preadditive (TowerLimit A) where
  homGroup c d := inferInstanceAs (AddCommGroup (TowerLimit.Hom c d))
  add_comp {c d e} f f' g := by
    obtain ⟨l, x, rfl⟩ := exists_homMk f
    obtain ⟨m, y, rfl⟩ := exists_homMk f'
    obtain ⟨n, z, rfl⟩ := exists_homMk g
    have hl : l ≤ max l (max m n) := le_max_left _ _
    have hm : m ≤ max l (max m n) := (le_max_left _ _).trans (le_max_right _ _)
    have hn : n ≤ max l (max m n) := (le_max_right _ _).trans (le_max_right _ _)
    rw [← homMk_towerAmpLE hl x, ← homMk_towerAmpLE hm y, ← homMk_towerAmpLE hn z]
    simp only [homMk_comp_homMk]
    exact ((congrArg (fun t => t ≫ homMk _ _) (DirectLimit.add_def ..)).trans
      (homMk_comp_homMk ..)).trans ((congrArg (homMk _) (Preadditive.add_comp ..)).trans
        (DirectLimit.add_def ..).symm)
  comp_add {c d e} f g g' := by
    obtain ⟨l, x, rfl⟩ := exists_homMk f
    obtain ⟨m, y, rfl⟩ := exists_homMk g
    obtain ⟨n, z, rfl⟩ := exists_homMk g'
    have hl : l ≤ max l (max m n) := le_max_left _ _
    have hm : m ≤ max l (max m n) := (le_max_left _ _).trans (le_max_right _ _)
    have hn : n ≤ max l (max m n) := (le_max_right _ _).trans (le_max_right _ _)
    rw [← homMk_towerAmpLE hl x, ← homMk_towerAmpLE hm y, ← homMk_towerAmpLE hn z]
    simp only [homMk_comp_homMk]
    exact ((congrArg (fun t => homMk _ _ ≫ t) (DirectLimit.add_def ..)).trans
      (homMk_comp_homMk ..)).trans ((congrArg (homMk _) (Preadditive.comp_add ..)).trans
        (DirectLimit.add_def ..).symm)

/-- The class of a sum of two morphisms of one level is the sum of their classes. -/
theorem homMk_add {c d : TowerLimit A} (n : ℕ) (f g : TowerHom A n c.obj d.obj) :
    homMk n (f + g) = homMk n f + homMk n g :=
  (DirectLimit.add_def ..).symm

/-- The class of the zero morphism of any level is zero. -/
@[simp] theorem homMk_zero {c d : TowerLimit A} (n : ℕ) :
    homMk n (0 : TowerHom A n c.obj d.obj) = 0 :=
  (DirectLimit.zero_def ..).symm

/-- The limit category is `ℂ`-linear. -/
noncomputable instance : Linear ℂ (TowerLimit A) where
  homModule c d := inferInstanceAs (Module ℂ (TowerLimit.Hom c d))
  smul_comp {c d e} r f g := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
    simp only [homMk_comp_homMk]
    exact ((congrArg (fun t => t ≫ homMk _ _) (DirectLimit.smul_def ..)).trans
      (homMk_comp_homMk ..)).trans ((congrArg (homMk _) (Linear.smul_comp ..)).trans
        (DirectLimit.smul_def ..).symm)
  comp_smul {c d e} f r g := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
    simp only [homMk_comp_homMk]
    exact ((congrArg (fun t => homMk _ _ ≫ t) (DirectLimit.smul_def ..)).trans
      (homMk_comp_homMk ..)).trans ((congrArg (homMk _) (Linear.comp_smul ..)).trans
        (DirectLimit.smul_def ..).symm)

/-- The class of a scalar multiple is the scalar multiple of the class. -/
theorem homMk_smul {c d : TowerLimit A} (n : ℕ) (r : ℂ) (f : TowerHom A n c.obj d.obj) :
    homMk n (r • f) = r • homMk n f :=
  (DirectLimit.smul_def ..).symm

end TowerLimit

/-- The amplification of `W_n ◁ g` is `W_{n+1} ◁ g`. -/
theorem towerAmp_whiskerLeft (A : C) (n : ℕ) {c d : C} (g : c ⟶ d) :
    towerAmp A n c d (towerObj A n ◁ g) = towerObj A (n + 1) ◁ g := by
  rw [towerAmp_apply]
  exact (tensor_whiskerLeft A (towerObj A n) g).symm

/-- The iterated amplification of `W_m ◁ g` to the level `n` is `W_n ◁ g`. -/
theorem towerAmpLE_whiskerLeft (A : C) {m n : ℕ} (h : m ≤ n) {c d : C} (g : c ⟶ d) :
    towerAmpLE A c d h (towerObj A m ◁ g) = towerObj A n ◁ g := by
  induction h with
  | refl => simp
  | step h ih => rw [towerAmpLE_succ A c d h, ih, towerAmp_whiskerLeft]

namespace TowerLimit

variable {A : C}

variable (A) in
/-- The image in the limit category of a morphism `g` of `C`: the class of the morphism `𝟙 ⊗ g`
of level `0`. -/
noncomputable def ofHom {c d : C} (g : c ⟶ d) : (⟨c⟩ : TowerLimit A) ⟶ ⟨d⟩ :=
  homMk 0 (towerObj A 0 ◁ g)

/-- The image of a morphism `g` of `C` in the limit category is the class of `W_n ◁ g`, for every
level `n`. -/
theorem ofHom_eq_homMk {c d : C} (g : c ⟶ d) (n : ℕ) :
    ofHom A g = homMk (c := ⟨c⟩) (d := ⟨d⟩) n (towerObj A n ◁ g) := by
  rw [← towerAmpLE_whiskerLeft A (Nat.zero_le n) g]
  exact (homMk_towerAmpLE (c := ⟨c⟩) (d := ⟨d⟩) (Nat.zero_le n) _).symm

/-- The image of an identity of `C` in the limit category is an identity. -/
@[simp] theorem ofHom_id (c : C) : ofHom A (𝟙 c) = 𝟙 (⟨c⟩ : TowerLimit A) := by
  rw [ofHom, whiskerLeft_id]
  exact homMk_id (⟨c⟩ : TowerLimit A) 0

/-- The passage from `C` to the limit category preserves composition. -/
@[simp] theorem ofHom_comp {c d e : C} (g : c ⟶ d) (h : d ⟶ e) :
    ofHom A (g ≫ h) = ofHom A g ≫ ofHom A h := by
  rw [ofHom, ofHom, ofHom, whiskerLeft_comp]
  exact (homMk_comp_homMk (c := ⟨c⟩) (d := ⟨d⟩) (e := ⟨e⟩) 0 _ _).symm

/-- The passage from `C` to the limit category preserves sums. -/
theorem ofHom_add {c d : C} (g h : c ⟶ d) : ofHom A (g + h) = ofHom A g + ofHom A h := by
  rw [ofHom, ofHom, ofHom, MonoidalPreadditive.whiskerLeft_add]
  exact homMk_add (c := ⟨c⟩) (d := ⟨d⟩) 0 _ _

/-- The image of a zero morphism of `C` in the limit category is zero. -/
@[simp] theorem ofHom_zero (c d : C) : ofHom A (0 : c ⟶ d) = 0 := by
  rw [ofHom, MonoidalPreadditive.whiskerLeft_zero]
  exact homMk_zero (c := ⟨c⟩) (d := ⟨d⟩) 0

/-- The passage from `C` to the limit category preserves scalar multiples. -/
theorem ofHom_smul {c d : C} (r : ℂ) (g : c ⟶ d) : ofHom A (r • g) = r • ofHom A g := by
  rw [ofHom, ofHom, MonoidalLinear.whiskerLeft_smul]
  exact homMk_smul (c := ⟨c⟩) (d := ⟨d⟩) 0 r _

variable (A) in
/-- The isomorphism of the limit category given by an isomorphism of `C`. -/
@[simps]
noncomputable def ofIso {c d : C} (e : c ≅ d) : (⟨c⟩ : TowerLimit A) ≅ ⟨d⟩ where
  hom := ofHom A e.hom
  inv := ofHom A e.inv
  hom_inv_id := by rw [← ofHom_comp, e.hom_inv_id, ofHom_id]
  inv_hom_id := by rw [← ofHom_comp, e.inv_hom_id, ofHom_id]

variable (A) in
/-- The functor from `C` to the limit category: the identity on objects, `ofHom` on morphisms. -/
noncomputable def incl : C ⥤ TowerLimit A where
  obj c := ⟨c⟩
  map g := ofHom A g
  map_id c := ofHom_id (A := A) c
  map_comp f g := ofHom_comp (A := A) f g

/-- The functor from `C` to the limit category is the identity on objects. -/
@[simp] theorem incl_obj (c : C) : (incl A).obj c = ⟨c⟩ := rfl

/-- The functor from `C` to the limit category is `ofHom` on morphisms. -/
@[simp] theorem incl_map {c d : C} (g : c ⟶ d) : (incl A).map g = ofHom A g := rfl

end TowerLimit

end TensorCat
