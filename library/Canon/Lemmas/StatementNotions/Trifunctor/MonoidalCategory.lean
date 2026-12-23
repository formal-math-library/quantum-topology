/-
Monoidal functors as trifunctors between tricategories with one object.
-/
import Canon.Lemmas.StatementNotions.Tricategory.OfPseudofunctor
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Monoidal functors as trifunctors

A monoidal category is a tricategory with one object whose 2-morphisms form sets. In Segal form, it
is the simplicial diagram of the strings of objects, together with their products. A functor of
monoidal categories is the action on arrows of a trifunctor precisely if it is monoidal.

## Main definitions

* `StatementNotions.monoidalNerve V`: a monoidal category `V` in Segal form.
* `StatementNotions.trifunctorOfMonoidal F`: a monoidal functor `F` as a trifunctor.

## Main results

* `StatementNotions.isProduct_monoidalNerve`: the Segal condition.
* `StatementNotions.exists_trifunctor_iff_nonempty_monoidal`: a functor is the action on arrows of a
  trifunctor precisely if it is monoidal.
-/

universe w v u v' u'

noncomputable section

open CategoryTheory Opposite Simplicial CobordismLurie
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

section Bicategories

open Bicategory

/-- The simplex of two composable 1-morphisms. -/
def NerveSimplex.ofPair {A : Type u} [Bicategory.{w, v} A] {v : Fin 3 → A} (f : v 0 ⟶ v 1)
    (g : v 1 ⟶ v 2) : NerveSimplex v where
  map {i j} ij := match i, j, ij with
    | 0, 0, _ => 𝟙 _
    | 0, 1, _ => f
    | 0, 2, _ => f ≫ g
    | 1, 1, _ => 𝟙 _
    | 1, 2, _ => g
    | 2, 2, _ => 𝟙 _
  mapId i := match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
    | 2 => Iso.refl _
  mapComp {i j k} ij jk := match i, j, k, ij, jk with
    | 0, 0, 0, _, _ => λ_ _
    | 0, 0, 1, _, _ => λ_ _
    | 0, 0, 2, _, _ => λ_ _
    | 0, 1, 1, _, _ => ρ_ _
    | 0, 1, 2, _, _ => Iso.refl _
    | 0, 2, 2, _, _ => ρ_ _
    | 1, 1, 1, _, _ => λ_ _
    | 1, 1, 2, _, _ => λ_ _
    | 1, 2, 2, _, _ => ρ_ _
    | 2, 2, 2, _, _ => λ_ _
  assoc {i j k l} ij jk kl := match i, j, k, l, ij, jk, kl with
    | 0, 0, 0, 0, _, _, _ => by simp
    | 0, 0, 0, 1, _, _, _ => by simp [-unitors_equal]
    | 0, 0, 0, 2, _, _, _ => by simp [-unitors_equal]
    | 0, 0, 1, 1, _, _, _ => by simp
    | 0, 0, 1, 2, _, _, _ => by simp
    | 0, 0, 2, 2, _, _, _ => by simp
    | 0, 1, 1, 1, _, _, _ => by simp
    | 0, 1, 1, 2, _, _, _ => by simp
    | 0, 1, 2, 2, _, _, _ => by simp
    | 0, 2, 2, 2, _, _, _ => by simp
    | 1, 1, 1, 1, _, _, _ => by simp
    | 1, 1, 1, 2, _, _, _ => by simp [-unitors_equal]
    | 1, 1, 2, 2, _, _, _ => by simp
    | 1, 2, 2, 2, _, _, _ => by simp
    | 2, 2, 2, 2, _, _, _ => by simp
  id_comp {i j} ij := match i, j, ij with
    | 0, 0, _ => by simp
    | 0, 1, _ => by simp
    | 0, 2, _ => by simp
    | 1, 1, _ => by simp
    | 1, 2, _ => by simp
    | 2, 2, _ => by simp
  comp_id {i j} ij := match i, j, ij with
    | 0, 0, _ => by simp
    | 0, 1, _ => by simp
    | 0, 2, _ => by simp
    | 1, 1, _ => by simp
    | 1, 2, _ => by simp
    | 2, 2, _ => by simp

variable {X : Type*} [Bicategory X] {C : Type*} [Category C] {P Q : X ⥤ᵖ LocallyDiscrete C}

/-- The isomorphisms that an equivalence of pseudofunctors to a category consists of. -/
@[simps]
def componentIso (e : Bicategory.Equivalence P Q) (x : X) : (P.obj x).as ≅ (Q.obj x).as where
  hom := (e.hom.app x).as
  inv := (e.inv.app x).as
  hom_inv_id := congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.unit.inv.as.app x))
  inv_hom_id := congrArg Discrete.as (LocallyDiscrete.eq_of_hom (e.counit.hom.as.app x))

end Bicategories

open MonoidalCategory

/-- The strings of `n` objects of a monoidal category, together with their products. -/
abbrev TensorString (V : Type u) [Category.{v} V] [MonoidalCategory V] (n : ℕ) :=
  NerveSimplex fun _ : Fin (n + 1) => MonoidalSingleObj.star V

/-- A monoidal category in Segal form: the strings of objects, together with their products. -/
def monoidalNerve (V : Type u) [Category.{v} V] [MonoidalCategory V] :
    SimplexCategoryᵒᵖ ⥤ Cat.{v, max u v} where
  obj n := Cat.of (TensorString V n.unop.len)
  map f := (NerveSimplex.face f.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The *Segal condition* for a monoidal category: the strings of `m` objects are the families of
`m` objects, up to equivalence. -/
theorem isProduct_monoidalNerve (V : Type u) [Category.{v} V] [MonoidalCategory V] (m : ℕ) :
    Trifunctor.IsProduct fun i : Fin m =>
      (monoidalNerve V ⋙ locallyDiscrete).map (SimplexCategory.mkOfSucc i).op :=
  Trifunctor.isSegal_locallyDiscrete
    (NerveSimplex.isSegalDiagram_bicategoryNerve (A := MonoidalSingleObj V))
    ⟨m, fun _ => MonoidalSingleObj.star V⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {W : Type u'} [Category.{v'} W]
  [MonoidalCategory W]

/-- Comparisons of the products of strings of objects, and of the units, with their values under a
functor. -/
structure StringComparison (F : V ⥤ W) where
  /-- The comparison of products. -/
  comp {n : ℕ} (x : TensorString V n) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    F.obj (x.map ij) ⊗ F.obj (x.map jk) ≅ F.obj (x.map (ij.trans jk))
  comp_natural {n : ℕ} {x y : TensorString V n} (f : x ⟶ y) {i j k : Fin (n + 1)} (ij : i ≤ j)
    (jk : j ≤ k) : F.map (f.app ij) ▷ F.obj (x.map jk) ≫ F.obj (y.map ij) ◁ F.map (f.app jk) ≫
      (comp y ij jk).hom = (comp x ij jk).hom ≫ F.map (f.app (ij.trans jk))
  comp_face {m n : ℕ} (x : TensorString V n) (θ : Fin (m + 1) →o Fin (n + 1))
    {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (comp ((NerveSimplex.face θ).obj x) ij jk).hom = (comp x (θ.monotone ij) (θ.monotone jk)).hom
  /-- The comparison of units. -/
  unit {n : ℕ} (x : TensorString V n) (i : Fin (n + 1)) : 𝟙_ W ≅ F.obj (x.map (le_refl i))
  unit_natural {n : ℕ} {x y : TensorString V n} (f : x ⟶ y) (i : Fin (n + 1)) :
    (unit y i).hom = (unit x i).hom ≫ F.map (f.app (le_refl i))
  unit_face {m n : ℕ} (x : TensorString V n) (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    (unit ((NerveSimplex.face θ).obj x) i).hom = (unit x (θ i)).hom
  assoc {n : ℕ} (x : TensorString V n) {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) : (comp x ij jk).hom ▷ F.obj (x.map kl) ≫ (comp x (ij.trans jk) kl).hom =
      (α_ _ _ _).hom ≫ F.obj (x.map ij) ◁ (comp x jk kl).hom ≫ (comp x ij (jk.trans kl)).hom
  left {n : ℕ} (x : TensorString V n) {i j : Fin (n + 1)} (ij : i ≤ j) :
    (unit x i).hom ▷ F.obj (x.map ij) ≫ (comp x (le_refl i) ij).hom = (λ_ _).hom
  right {n : ℕ} (x : TensorString V n) {i j : Fin (n + 1)} (ij : i ≤ j) :
    F.obj (x.map ij) ◁ (unit x j).hom ≫ (comp x ij (le_refl j)).hom = (ρ_ _).hom

/-- A morphism of strings of two objects, with given values on the objects. -/
theorem TensorString.exists_hom {x y : TensorString V 2}
    (a : x.map (show (0 : Fin 3) ≤ 1 by decide) ⟶ y.map (show (0 : Fin 3) ≤ 1 by decide))
    (b : x.map (show (1 : Fin 3) ≤ 2 by decide) ⟶ y.map (show (1 : Fin 3) ≤ 2 by decide)) :
    ∃ f : x ⟶ y, f.app (show (0 : Fin 3) ≤ 1 by decide) = a ∧
      f.app (show (1 : Fin 3) ≤ 2 by decide) = b := by
  let φ : ∀ t : Fin 2, x.map (Fin.castSucc_le_succ t) ⟶ y.map (Fin.castSucc_le_succ t)
    | 0 => a
    | 1 => b
  exact ⟨NerveSimplex.ofEdges φ, NerveSimplex.onEdge_castSucc_succ φ 0,
    NerveSimplex.onEdge_castSucc_succ φ 1⟩

namespace StringComparison

variable {F : V ⥤ W} (S : StringComparison F)

/-- The comparison of the product of two objects. -/
def mul (x y : V) : F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y) :=
  S.comp (NerveSimplex.ofPair x y : TensorString V 2) (i := 0) (j := 1) (k := 2) (by decide)
    (by decide)

/-- The comparison at a string is given by those of two objects. -/
theorem comp_eq {n : ℕ} (x : TensorString V n) {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (S.comp x ij jk).hom = (S.mul (x.map ij) (x.map jk)).hom ≫ F.map (x.mapComp ij jk).hom := by
  let θ := (SimplexCategory.mkOfLeComp i j k ij jk).toOrderHom
  let p : TensorString V 2 := NerveSimplex.ofPair (x.map ij) (x.map jk)
  obtain ⟨f, h₀, h₁⟩ := TensorString.exists_hom (x := p) (y := (NerveSimplex.face θ).obj x)
    (𝟙 _) (𝟙 _)
  have h := S.comp_natural f (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have h₂ := f.mapComp (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  rw [h₀, h₁] at h h₂
  have e₁ {a b c : V} (g : a ⊗ b ⟶ c) : (𝟙 a ▷ b ≫ a ◁ 𝟙 b) ≫ g = g := by simp
  have e₂ {a b : V} {c : W} (g : F.obj a ⊗ F.obj b ⟶ c) :
      F.map (𝟙 a) ▷ F.obj b ≫ F.obj a ◁ F.map (𝟙 b) ≫ g = g := by simp
  have h₃ : f.app (i := 0) (j := 2) (by decide) = (x.mapComp ij jk).hom :=
    (Category.id_comp _).symm.trans (h₂.trans (e₁ _))
  rw [h₃, S.comp_face] at h
  exact (e₂ _).symm.trans h

/-- The comparison of products is natural. -/
theorem mul_natural {x x' y y' : V} (a : x ⟶ x') (b : y ⟶ y') :
    F.map a ▷ F.obj y ≫ F.obj x' ◁ F.map b ≫ (S.mul x' y').hom =
      (S.mul x y).hom ≫ F.map (a ▷ y ≫ x' ◁ b) := by
  obtain ⟨f, h₀, h₁⟩ := TensorString.exists_hom (x := NerveSimplex.ofPair x y)
    (y := NerveSimplex.ofPair x' y') a b
  have h := S.comp_natural f (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have h₂ := f.mapComp (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  rw [h₀, h₁] at h h₂
  have h₃ : f.app (i := 0) (j := 2) (by decide) = (a ▷ y ≫ x' ◁ b) :=
    (Category.id_comp _).symm.trans (h₂.trans (Category.comp_id _))
  rw [h₃] at h
  exact h

/-- The comparisons of units at two strings agree. -/
theorem unit_eq {m n : ℕ} (x : TensorString V n) (i : Fin (n + 1)) (y : TensorString V m)
    (j : Fin (m + 1)) :
    (S.unit x i).hom ≫ F.map (x.mapId i).hom = (S.unit y j).hom ≫ F.map (y.mapId j).hom := by
  let θ : Fin 1 →o Fin (n + 1) := OrderHom.const _ i
  let θ' : Fin 1 →o Fin (m + 1) := OrderHom.const _ j
  let f : (NerveSimplex.face θ).obj x ⟶ (NerveSimplex.face θ').obj y :=
    NerveSimplex.ofEdges fun t => t.elim0
  have h := S.unit_natural f (0 : Fin 1)
  rw [S.unit_face, S.unit_face, NerveSimplex.app_self] at h
  have e {a b : V} {c : W} (k : c ⟶ F.obj a) (l : c ⟶ F.obj b) (s : a ≅ 𝟙_ V) (t : b ≅ 𝟙_ V)
      (h : l = k ≫ F.map (s.hom ≫ t.inv)) : k ≫ F.map s.hom = l ≫ F.map t.hom := by
    rw [h, Category.assoc, ← F.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact e _ _ _ _ h

/-- The comparison of products is associative on the arrows of a string. -/
theorem mul_assoc_map (x : TensorString V 3) {i j k l : Fin 4} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) :
    (S.mul (x.map ij) (x.map jk)).hom ▷ F.obj (x.map kl) ≫
        (S.mul (x.map ij ⊗ x.map jk) (x.map kl)).hom ≫ F.map (α_ (x.map ij) _ _).hom =
      (α_ _ _ _).hom ≫ F.obj (x.map ij) ◁ (S.mul (x.map jk) (x.map kl)).hom ≫
        (S.mul (x.map ij) (x.map jk ⊗ x.map kl)).hom := by
  have h := S.assoc x ij jk kl
  have h' := x.assoc ij jk kl
  simp only [S.comp_eq] at h
  have e {a b c ab bc abc : V} (m : a ⊗ b ≅ ab) (m' : b ⊗ c ≅ bc) (n : ab ⊗ c ≅ abc)
      (n' : a ⊗ bc ≅ abc) (h' : (α_ a b c).hom ≫ a ◁ m'.hom ≫ n'.hom = m.hom ▷ c ≫ n.hom)
      (h : ((S.mul a b).hom ≫ F.map m.hom) ▷ F.obj c ≫ (S.mul ab c).hom ≫ F.map n.hom =
        (α_ _ _ _).hom ≫ F.obj a ◁ ((S.mul b c).hom ≫ F.map m'.hom) ≫
          (S.mul a bc).hom ≫ F.map n'.hom) :
      (S.mul a b).hom ▷ F.obj c ≫ (S.mul (a ⊗ b) c).hom ≫ F.map (α_ a b c).hom =
        (α_ _ _ _).hom ≫ F.obj a ◁ (S.mul b c).hom ≫ (S.mul a (b ⊗ c)).hom := by
    have h₁ := S.mul_natural m.hom (𝟙 c)
    have h₂ := S.mul_natural (𝟙 a) m'.hom
    simp only [F.map_id, whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id]
      at h₁ h₂
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      reassoc_of% h₁, reassoc_of% h₂, ← F.map_comp, ← F.map_comp, ← h', F.map_comp] at h
    rw [← cancel_mono (F.map (a ◁ m'.hom ≫ n'.hom))]
    simpa only [Category.assoc] using h
  exact e _ _ _ _ h' h

/-- The comparison of products is associative. -/
theorem mul_assoc (a b c : V) :
    (S.mul a b).hom ▷ F.obj c ≫ (S.mul (a ⊗ b) c).hom ≫ F.map (α_ a b c).hom =
      (α_ _ _ _).hom ≫ F.obj a ◁ (S.mul b c).hom ≫ (S.mul a (b ⊗ c)).hom := by
  have e {a a' b b' c c' : V} (s : a ≅ a') (t : b ≅ b') (r : c ≅ c')
      (h : (S.mul a b).hom ▷ F.obj c ≫ (S.mul (a ⊗ b) c).hom ≫ F.map (α_ a b c).hom =
        (α_ _ _ _).hom ≫ F.obj a ◁ (S.mul b c).hom ≫ (S.mul a (b ⊗ c)).hom) :
      (S.mul a' b').hom ▷ F.obj c' ≫ (S.mul (a' ⊗ b') c').hom ≫ F.map (α_ a' b' c').hom =
        (α_ _ _ _).hom ≫ F.obj a' ◁ (S.mul b' c').hom ≫ (S.mul a' (b' ⊗ c')).hom := by
    have n {x x' y y' : V} (p : x ⟶ x') (q : y ⟶ y') :
        (F.map p ⊗ₘ F.map q) ≫ (S.mul x' y').hom = (S.mul x y).hom ≫ F.map (p ⊗ₘ q) := by
      simpa only [MonoidalCategory.tensorHom_def, Category.assoc] using S.mul_natural p q
    rw [← cancel_epi ((F.map s.hom ⊗ₘ F.map t.hom) ⊗ₘ F.map r.hom)]
    have h₁ : ((F.map s.hom ⊗ₘ F.map t.hom) ⊗ₘ F.map r.hom) ≫ (S.mul a' b').hom ▷ F.obj c' =
        (S.mul a b).hom ▷ F.obj c ≫ (F.map (s.hom ⊗ₘ t.hom) ⊗ₘ F.map r.hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, n, Category.comp_id, ← tensorHom_id,
        tensorHom_comp_tensorHom, Category.id_comp]
    have h₂ : (F.map s.hom ⊗ₘ (F.map t.hom ⊗ₘ F.map r.hom)) ≫ F.obj a' ◁ (S.mul b' c').hom =
        F.obj a ◁ (S.mul b c).hom ≫ (F.map s.hom ⊗ₘ F.map (t.hom ⊗ₘ r.hom)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, n, Category.comp_id, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp]
    rw [reassoc_of% h₁, reassoc_of% n, ← F.map_comp, associator_naturality, F.map_comp,
      associator_naturality_assoc, reassoc_of% h₂, n, reassoc_of% h]
  let f : ∀ t : Fin 3, V
    | 0 => a
    | 1 => b
    | 2 => c
  obtain ⟨x, ⟨i⟩⟩ := NerveSimplex.exists_edges_iso (A := MonoidalSingleObj V) (n := 3)
    (v := fun _ => MonoidalSingleObj.star V) f
  exact e (Pi.isoApp i 0) (Pi.isoApp i 1) (Pi.isoApp i 2) (S.mul_assoc_map x _ _ _)

include S in
/-- The functor is monoidal. -/
theorem nonempty_monoidal : Nonempty F.Monoidal := by
  let p (x : V) : TensorString V 1 := NerveSimplex.ofHom x
  have hl (x : V) : (S.unit (p x) 0).hom = (S.unit (p (𝟙_ V)) 0).hom := by
    have h := S.unit_eq (p x) 0 (p (𝟙_ V)) 0
    exact (cancel_mono (F.map (𝟙 _))).1 h
  have hr (x : V) : (S.unit (p x) 1).hom = (S.unit (p (𝟙_ V)) 0).hom := by
    have h := S.unit_eq (p x) 1 (p (𝟙_ V)) 0
    exact (cancel_mono (F.map (𝟙 _))).1 h
  refine ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := S.unit (p (𝟙_ V)) 0
      μIso := S.mul
      μIso_hom_natural_left := fun {x x'} f y => ?_
      μIso_hom_natural_right := fun {x x'} y f => ?_
      associativity := S.mul_assoc
      left_unitality := fun x => ?_
      right_unitality := fun x => ?_ }⟩
  · simpa using S.mul_natural f (𝟙 y)
  · simpa using S.mul_natural (𝟙 y) f
  · rw [← hl x]
    have h := S.left (p x) (i := 0) (j := 1) (Fin.zero_le 1)
    rw [S.comp_eq] at h
    exact h.symm
  · rw [← hr x]
    have h := S.right (p x) (i := 0) (j := 1) (Fin.zero_le 1)
    rw [S.comp_eq] at h
    exact h.symm

end StringComparison

section TensorHom

variable {X X' Y Y' Z K L M : W}

/-- Associativity of a comparison, whose morphisms are tensored with identities. -/
theorem assoc_of_tensorHom {f : Y ⊗ Z ⟶ K} {g : X ⊗ K ⟶ L} {e : X ⊗ Y ⟶ M} {k : M ⊗ Z ⟶ L}
    (h : (α_ X Y Z).hom ≫ (𝟙 X ▷ (Y ⊗ Z) ≫ X ◁ f) ≫ g = (e ▷ Z ≫ M ◁ 𝟙 Z) ≫ k) :
    e ▷ Z ≫ k = (α_ X Y Z).hom ≫ X ◁ f ≫ g := by
  simpa using h.symm

/-- A composite, whose first morphism is tensored with an identity on the right. -/
theorem left_of_tensorHom {f : X ⟶ X'} {g : X' ⊗ Y ⟶ Z} {k : X ⊗ Y ⟶ Z}
    (h : (f ▷ Y ≫ X' ◁ 𝟙 Y) ≫ g = k) : f ▷ Y ≫ g = k := by
  simpa using h

/-- A composite, whose first morphism is tensored with an identity on the left. -/
theorem right_of_tensorHom {f : Y ⟶ Y'} {g : X ⊗ Y' ⟶ Z} {k : X ⊗ Y ⟶ Z}
    (h : (𝟙 X ▷ Y ≫ X ◁ f) ≫ g = k) : X ◁ f ≫ g = k := by
  simpa using h

end TensorHom

/-- A monoidal functor, as a pseudofunctor of bicategories with one object. -/
def singleObjPseudofunctor (F : V ⥤ W) [F.Monoidal] :
    Pseudofunctor (MonoidalSingleObj V) (MonoidalSingleObj W) where
  obj _ := MonoidalSingleObj.star W
  map x := F.obj x
  map₂ f := F.map f
  map₂_id _ := F.map_id _
  map₂_comp _ _ := F.map_comp _ _
  mapId _ := (Functor.Monoidal.εIso F).symm
  mapComp x y := (Functor.Monoidal.μIso F x y).symm
  map₂_whisker_left x _ _ f := Functor.Monoidal.map_whiskerLeft F x f
  map₂_whisker_right f x := Functor.Monoidal.map_whiskerRight F f x
  map₂_associator x y z := Functor.Monoidal.map_associator F x y z
  map₂_left_unitor x := Functor.Monoidal.map_leftUnitor F x
  map₂_right_unitor x := Functor.Monoidal.map_rightUnitor F x

/-- A simplex with one label, as a simplex. -/
abbrev forgetLabel : (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  Functor.op { obj s := ⦋s.len⦌, map f := f.1 }

/-- A monoidal functor as a trifunctor between tricategories with one object. -/
def trifunctorOfMonoidal (F : V ⥤ W) [F.Monoidal] :
    Trifunctor (forgetLabel ⋙ monoidalNerve V ⋙ locallyDiscrete)
      (ofBicategory (MonoidalSingleObj W)) :=
  let T : Trifunctor (bicategoryNerve (MonoidalSingleObj V) ⋙ locallyDiscrete)
    (ofBicategory (MonoidalSingleObj W)) := Trifunctor.ofPseudofunctor (singleObjPseudofunctor F)
  T

/-- The action on arrows of a trifunctor is given by that on a single arrow. -/
theorem hom_eq_edge_comp {E : Trifunctor (forgetLabel ⋙ monoidalNerve V ⋙ locallyDiscrete)
      (ofBicategory (MonoidalSingleObj W))} {F : V ⥤ W}
    (hE : E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) =
      (NerveSimplex.edge _ (Fin.zero_le 1) ⋙ F : TensorString V 1 ⥤ W).toPseudofunctor)
    (s : LabelledSimplex PUnit.{1}) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    E.hom s ij = (NerveSimplex.edge _ ij ⋙ F : TensorString V s.len ⥤ W).toPseudofunctor := by
  have h := E.hom_restrict s (SimplexCategory.mkOfLe i j ij).toOrderHom (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le 1)
  refine h.symm.trans ?_
  refine (congrArg (Pseudofunctor.comp _) hE).trans ?_
  exact ext_of_locallyDiscrete rfl HEq.rfl

/-- A trifunctor with action `F` on arrows compares the products of strings, and the units, with
their values under `F`. -/
theorem nonempty_stringComparison {E : Trifunctor (forgetLabel ⋙ monoidalNerve V ⋙ locallyDiscrete)
      (ofBicategory (MonoidalSingleObj W))} {F : V ⥤ W}
    (hE : E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) =
      (NerveSimplex.edge _ (Fin.zero_le 1) ⋙ F : TensorString V 1 ⥤ W).toPseudofunctor) :
    Nonempty (StringComparison F) := by
  have key := @hom_eq_edge_comp V _ _ W _ _ E F hE
  obtain ⟨segal, obj, hom, hom_restrict, χ, χ_restrict, ι, ι_restrict, ω, ω_nat, ω_res, γ, γ_nat,
    γ_res, δ, δ_nat, δ_res, h₁, h₂⟩ := E
  replace key : @hom = fun (s : LabelledSimplex PUnit.{1}) i j ij =>
      (NerveSimplex.edge _ ij ⋙ F : TensorString V s.len ⥤ W).toPseudofunctor := by
    funext s i j ij
    exact key s ij
  subst key
  refine ⟨{
    comp := fun {n} x {i j k} ij jk => componentIso (χ ⟨n, fun _ => ⟨⟩⟩ ij jk) ⟨x⟩
    comp_natural := ?_
    comp_face := ?_
    unit := fun {n} x i => componentIso (ι ⟨n, fun _ => ⟨⟩⟩ i) ⟨x⟩
    unit_natural := ?_
    unit_face := ?_
    assoc := ?_
    left := ?_
    right := ?_ }⟩
  · intro n x y f i j k ij jk
    have h := LocallyDiscrete.eq_of_hom ((χ ⟨n, fun _ => ⟨⟩⟩ ij jk).hom.naturality
      (a := ⟨x⟩) (b := ⟨y⟩) ⟨f⟩).hom
    exact (Category.assoc _ _ _).symm.trans (congrArg Discrete.as h)
  · intro m n x θ i j k ij jk
    have h hF hG := app_of_heq hF hG
      (Trifunctor.hom_heq hF hG (χ_restrict ⟨n, fun _ => ⟨⟩⟩ θ ij jk)) ⟨x⟩
    exact congrArg Discrete.as (eq_of_heq (h (ext_of_locallyDiscrete rfl HEq.rfl)
      (ext_of_locallyDiscrete rfl HEq.rfl)))
  · intro n x y f i
    have h := LocallyDiscrete.eq_of_hom ((ι ⟨n, fun _ => ⟨⟩⟩ i).hom.naturality
      (a := ⟨x⟩) (b := ⟨y⟩) ⟨f⟩).hom
    exact (Category.id_comp _).symm.trans (congrArg Discrete.as h)
  · intro m n x θ i
    have h hF hG := app_of_heq hF hG
      (Trifunctor.hom_heq hF hG (ι_restrict ⟨n, fun _ => ⟨⟩⟩ θ i)) ⟨x⟩
    exact congrArg Discrete.as (eq_of_heq (h (ext_of_locallyDiscrete rfl HEq.rfl)
      (ext_of_locallyDiscrete rfl HEq.rfl)))
  · intro n x i j k l ij jk kl
    have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom
      (ω ⟨n, fun _ => ⟨⟩⟩ ij jk kl ⟨x⟩).hom)
    exact assoc_of_tensorHom h
  · intro n x i j ij
    have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom
      (γ ⟨n, fun _ => ⟨⟩⟩ ij ⟨x⟩).hom)
    exact left_of_tensorHom h
  · intro n x i j ij
    have h := congrArg Discrete.as (LocallyDiscrete.eq_of_hom
      (δ ⟨n, fun _ => ⟨⟩⟩ ij ⟨x⟩).hom)
    exact right_of_tensorHom h

/-- A functor of monoidal categories is the action on arrows of a trifunctor precisely if it is
monoidal. -/
theorem exists_trifunctor_iff_nonempty_monoidal (F : V ⥤ W) :
    (∃ E : Trifunctor (forgetLabel ⋙ monoidalNerve V ⋙ locallyDiscrete)
        (ofBicategory (MonoidalSingleObj W)),
      E.hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) =
        (NerveSimplex.edge _ (Fin.zero_le 1) ⋙ F : TensorString V 1 ⥤ W).toPseudofunctor) ↔
      Nonempty F.Monoidal :=
  ⟨fun ⟨_, h⟩ => (nonempty_stringComparison h).elim fun S => S.nonempty_monoidal,
    fun ⟨_⟩ => ⟨trifunctorOfMonoidal F, rfl⟩⟩

end StatementNotions
