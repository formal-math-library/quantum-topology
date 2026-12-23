import Canon.Other.Proofs.Category.TensorPower
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Operators passing an absorbed object between neighbouring factors

An object `g` is absorbed by `m` from both sides when `g ⊗ m ≅ m` and `m ⊗ g ≅ m`. Creating `g` at
one factor `m` and absorbing it into the next gives an automorphism of `m ⊗ m`, which can be placed
at any two neighbouring factors of a tensor power of `m`. A half-braiding on `m` moves these
operators in a simple way.

## Main definitions

* `Canon.Absorption m g`, `Canon.Absorption.pass`
* `Canon.placeHead`, `Canon.placePair`, `Canon.placeTriple`: operators on tensor powers given by
  operators on two or three neighbouring factors.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]

/-- Isomorphisms by which `m` absorbs `g` from the left and from the right. -/
structure Absorption (m g : E) where
  /-- Absorption from the left. -/
  left : g ⊗ m ≅ m
  /-- Absorption from the right. -/
  right : m ⊗ g ≅ m

namespace Absorption

variable {m g g' : E}

/-- An absorption of an isomorphic object. -/
@[simps]
def congr (a : Absorption m g) (e : g' ≅ g) : Absorption m g' where
  left := whiskerRightIso e m ≪≫ a.left
  right := whiskerLeftIso m e ≪≫ a.right

/-- The absorption of a tensor product, one factor after the other. -/
@[simps]
def tensor (a : Absorption m g) (b : Absorption m g') : Absorption m (g ⊗ g') where
  left := α_ g g' m ≪≫ whiskerLeftIso g b.left ≪≫ a.left
  right := (α_ m g g').symm ≪≫ whiskerRightIso a.right g' ≪≫ b.right

/-- Create `g` at the left factor and absorb it into the right one. -/
@[simps!]
def pass (a : Absorption m g) : Aut (m ⊗ m) :=
  whiskerRightIso a.right.symm m ≪≫ α_ m g m ≪≫ whiskerLeftIso m a.left

/-- An isomorphism of the object passed does not change the operator. -/
theorem pass_congr (a : Absorption m g) (e : g' ≅ g) : (a.congr e).pass = a.pass := by
  apply Iso.ext
  simp only [pass_hom, congr_left, congr_right, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_inv, whiskerRightIso_hom, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc, associator_naturality_middle_assoc]
  rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id]
  simp

/-- Passing a tensor product is passing its factors one after the other. -/
theorem pass_tensor (a : Absorption m g) (b : Absorption m g') :
    (a.tensor b).pass = a.pass * b.pass := by
  apply Iso.ext
  show _ = b.pass.hom ≫ a.pass.hom
  simp only [pass_hom, tensor_left, tensor_right, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerLeftIso_hom]
  calc _ = b.right.inv ▷ m ⊗≫ ((a.right.inv ▷ g') ▷ m ≫ (α_ (m ⊗ g) g' m).hom ≫
        (m ⊗ g) ◁ b.left.hom) ⊗≫ m ◁ a.left.hom := by monoidal
    _ = b.right.inv ▷ m ⊗≫ ((α_ m g' m).hom ≫ m ◁ b.left.hom ≫ a.right.inv ▷ m) ⊗≫
        m ◁ a.left.hom := by
      rw [associator_naturality_left_assoc, whisker_exchange]
    _ = _ := by monoidal

end Absorption

variable {m : E}

/-- An operator on two leading factors, the rest `S` untouched. -/
def placeHead (S : E) : Aut (m ⊗ m) →* Aut (m ⊗ m ⊗ S) :=
  (α_ m m S).conjAut.toMonoidHom.comp ((tensorRight S).mapAut (m ⊗ m))

@[simp]
theorem placeHead_hom (S : E) (x : Aut (m ⊗ m)) :
    (placeHead S x).hom = (α_ m m S).inv ≫ x.hom ▷ S ≫ (α_ m m S).hom := by
  simp [placeHead, Iso.conjAut_hom, Iso.conj_apply, Functor.mapAut, tensorRight]
  rfl

/-- An operator on three leading factors, the rest `S` untouched. -/
def placeHeadTriple (S : E) : Aut (m ⊗ m ⊗ m) →* Aut (m ⊗ m ⊗ m ⊗ S) :=
  (α_ m (m ⊗ m) S ≪≫ whiskerLeftIso m (α_ m m S)).conjAut.toMonoidHom.comp
    ((tensorRight S).mapAut (m ⊗ m ⊗ m))

@[simp]
theorem placeHeadTriple_hom (S : E) (x : Aut (m ⊗ m ⊗ m)) :
    (placeHeadTriple S x).hom = m ◁ (α_ m m S).inv ≫ (α_ m (m ⊗ m) S).inv ≫ x.hom ▷ S ≫
      (α_ m (m ⊗ m) S).hom ≫ m ◁ (α_ m m S).hom := by
  simp [placeHeadTriple, Iso.conjAut_hom, Iso.conj_apply, Functor.mapAut]
  rfl

/-- Whiskering an operator by `m` on the left. -/
abbrev whiskerLeftAut {T : E} : Aut T →* Aut (m ⊗ T) := (tensorLeft m).mapAut T

@[simp]
theorem whiskerLeftAut_hom {T : E} (x : Aut T) : (whiskerLeftAut (m := m) x).hom = m ◁ x.hom := rfl

theorem placeHeadTriple_whiskerLeftAut (S : E) (x : Aut (m ⊗ m)) :
    placeHeadTriple S (whiskerLeftAut x) = whiskerLeftAut (placeHead S x) := by
  apply Iso.ext
  simp only [placeHeadTriple_hom, whiskerLeftAut_hom, placeHead_hom]
  generalize x.hom = f
  monoidal

theorem placeHeadTriple_placeHead (S : E) (x : Aut (m ⊗ m)) :
    placeHeadTriple S (placeHead m x) = placeHead (m ⊗ S) x := by
  apply Iso.ext
  simp only [placeHeadTriple_hom, placeHead_hom]
  generalize x.hom = f
  monoidal

/-- Operators on two leading factors commute with operators on the rest. -/
theorem commute_placeHead_whiskerLeftAut {S : E} (x : Aut (m ⊗ m)) (y : Aut S) :
    Commute (placeHead S x) (whiskerLeftAut (whiskerLeftAut y)) := by
  apply Iso.ext
  show (whiskerLeftAut (whiskerLeftAut y)).hom ≫ (placeHead S x).hom =
    (placeHead S x).hom ≫ (whiskerLeftAut (whiskerLeftAut y)).hom
  simp only [placeHead_hom, whiskerLeftAut_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]

variable (m) in
/-- An operator on two factors, placed at the positions `i` and `i + 1` of a tensor power. -/
def placePair : ∀ n _i : ℕ, Aut (m ⊗ m) →* Aut (tensorPow m n)
  | 0, _ => 1
  | 1, 0 => 1
  | n + 2, 0 => placeHead (tensorPow m n)
  | n + 1, i + 1 => (whiskerLeftAut (m := m)).comp (placePair n i)

variable (m) in
/-- An operator on three factors, placed at the positions `i`, `i + 1` and `i + 2` of a tensor
power. -/
def placeTriple : ∀ n _i : ℕ, Aut (m ⊗ m ⊗ m) →* Aut (tensorPow m n)
  | 0, _ => 1
  | 1, 0 => 1
  | 2, 0 => 1
  | n + 3, 0 => placeHeadTriple (tensorPow m n)
  | n + 1, i + 1 => (whiskerLeftAut (m := m)).comp (placeTriple n i)

theorem placePair_succ (n i : ℕ) (x : Aut (m ⊗ m)) :
    placePair m (n + 1) (i + 1) x = whiskerLeftAut (placePair m n i x) := by
  cases n <;> rfl

theorem placeTriple_succ (n i : ℕ) (x : Aut (m ⊗ m ⊗ m)) :
    placeTriple m (n + 1) (i + 1) x = whiskerLeftAut (placeTriple m n i x) := by
  rcases n with _ | _ | n <;> rfl

theorem placePair_zero (n : ℕ) (x : Aut (m ⊗ m)) :
    placePair m (n + 2) 0 x = placeHead (tensorPow m n) x := rfl

theorem placeTriple_placeHead (x : Aut (m ⊗ m)) : ∀ {n i : ℕ}, i + 2 < n →
    placeTriple m n i (placeHead m x) = placePair m n i x
  | n + 3, 0, _ => placeHeadTriple_placeHead (tensorPow m n) x
  | n + 1, i + 1, h => by
    rw [placeTriple_succ, placePair_succ, placeTriple_placeHead x (by omega)]
  | 0, _, h => by omega
  | 1, 0, h => by omega
  | 2, 0, h => by omega

theorem placeTriple_whiskerLeftAut (x : Aut (m ⊗ m)) : ∀ {n i : ℕ}, i + 2 < n →
    placeTriple m n i (whiskerLeftAut x) = placePair m n (i + 1) x
  | n + 3, 0, _ => placeHeadTriple_whiskerLeftAut (tensorPow m n) x
  | n + 1, i + 1, h => by
    rw [placeTriple_succ, placePair_succ, placeTriple_whiskerLeftAut x (by omega)]
  | 0, _, h => by omega
  | 1, 0, h => by omega
  | 2, 0, h => by omega

/-- Operators at disjoint pairs of factors commute. -/
theorem commute_placePair (x y : Aut (m ⊗ m)) : ∀ {n i j : ℕ}, i + 2 ≤ j → j + 1 < n →
    Commute (placePair m n i x) (placePair m n j y)
  | n + 2, 0, j + 2, _, _ => by
    rw [placePair_zero, placePair_succ, placePair_succ]
    exact commute_placeHead_whiskerLeftAut x (placePair m n j y)
  | n + 1, i + 1, j + 1, h, h' => by
    rw [placePair_succ, placePair_succ]
    have hc := congrArg (whiskerLeftAut (m := m))
      (commute_placePair x y (n := n) (i := i) (j := j) (by omega) (by omega)).eq
    rw [map_mul, map_mul] at hc
    exact hc
  | 1, 0, j + 2, _, h => by omega
  | 0, i, j, _, h => by omega

variable (h : HalfBraiding m) {g : E}

/-- A half-braiding at `m` as an automorphism of `m ⊗ m`. -/
def selfBraiding : Aut (m ⊗ m) := h.β m

@[simp]
theorem selfBraiding_hom : (selfBraiding h).hom = (h.β m).hom := rfl

/-- Passing at the next pair of factors and then braiding is braiding and then passing at both
pairs, up to the comparison of the crossing past `g` with the absorptions. -/
theorem whiskerLeftAut_pass_comp_selfBraiding (a : Absorption m g) (θ : m ≅ m)
    (hθ : (h.β g).hom = a.right.hom ≫ θ.hom ≫ a.left.inv) :
    (whiskerLeftAut a.pass).hom ≫ (placeHead m (selfBraiding h)).hom =
      (placeHead m (selfBraiding h)).hom ≫ (placeHead m a.pass).hom ≫
        m ◁ θ.inv ▷ m ≫ (whiskerLeftAut a.pass).hom := by
  have hinv : (h.β g).inv = a.left.hom ≫ θ.inv ≫ a.right.inv := by
    rw [← cancel_epi (h.β g).hom, Iso.hom_inv_id, hθ]
    simp
  rw [placeHead_hom]
  have key : m ◁ a.right.inv ≫ (α_ m m g).inv ≫ (h.β m).hom ▷ g =
      (h.β m).hom ≫ a.right.inv ▷ m ≫ (α_ m g m).hom ≫
        m ◁ (h.β g).inv ≫ (α_ m m g).inv := by
    have hn := h.naturality a.right.inv
    rw [h.monoidal] at hn
    rw [← reassoc_of% hn]
    simp
  simp only [whiskerLeftAut_hom, selfBraiding_hom, placeHead_hom, Absorption.pass_hom,
    Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (m ◁ a.right.inv) ▷ m ⊗≫
        ((m ⊗ m) ◁ a.left.hom ≫ (h.β m).hom ▷ m) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (m ◁ a.right.inv) ▷ m ⊗≫
        ((h.β m).hom ▷ (g ⊗ m) ≫ (m ⊗ m) ◁ a.left.hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (m ◁ a.right.inv ≫ (α_ m m g).inv ≫ (h.β m).hom ▷ g) ▷ m ⊗≫
        (m ⊗ m) ◁ a.left.hom ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [key, hinv]
      monoidal

/-- Braiding the middle factor onwards intertwines operators on the two pairs. -/
theorem whiskerLeftAut_comp_selfBraiding_comp (x : Aut (m ⊗ m)) :
    (whiskerLeftAut x).hom ≫ (placeHead m (selfBraiding h)).hom ≫
        (whiskerLeftAut (selfBraiding h)).hom =
      (placeHead m (selfBraiding h)).hom ≫ (whiskerLeftAut (selfBraiding h)).hom ≫
        (placeHead m x).hom := by
  have hn := h.naturality x.hom
  rw [h.monoidal] at hn
  simp only [whiskerLeftAut_hom, placeHead_hom, selfBraiding_hom]
  calc _ = (m ◁ x.hom ≫ (α_ m m m).inv ≫ (h.β m).hom ▷ m ≫ (α_ m m m).hom ≫
        m ◁ (h.β m).hom ≫ (α_ m m m).inv) ≫ (α_ m m m).hom := by simp
    _ = _ := by
      rw [show m ◁ x.hom ≫ (α_ m m m).inv ≫ (h.β m).hom ▷ m ≫ (α_ m m m).hom ≫
        m ◁ (h.β m).hom ≫ (α_ m m m).inv = _ from hn]
      simp

/-- Passing `g'` and `g` across the shared factor in either order, up to an automorphism of that
factor. -/
theorem pass_comp_whiskerLeftAut_pass {g' : E} (a : Absorption m g) (b : Absorption m g')
    (θ : m ≅ m)
    (hθ : a.left.hom ≫ b.right.inv = g ◁ (θ.hom ≫ b.right.inv) ≫ (α_ g m g').inv ≫
      a.left.hom ▷ g') :
    (placeHead m a.pass).hom ≫ (whiskerLeftAut b.pass).hom =
      m ◁ θ.hom ▷ m ≫ (whiskerLeftAut b.pass).hom ≫ (placeHead m a.pass).hom := by
  simp only [whiskerLeftAut_hom, placeHead_hom, Absorption.pass_hom, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ (a.right.inv ▷ m) ▷ m ⊗≫ m ◁ (a.left.hom ≫ b.right.inv) ▷ m ⊗≫
        m ◁ m ◁ b.left.hom := by monoidal
    _ = 𝟙 _ ⊗≫ (a.right.inv ▷ m ≫ (m ⊗ g) ◁ (θ.hom ≫ b.right.inv)) ▷ m ⊗≫
        m ◁ (a.left.hom ▷ (g' ⊗ m) ≫ m ◁ b.left.hom) := by
      rw [hθ]
      monoidal
    _ = 𝟙 _ ⊗≫ (m ◁ (θ.hom ≫ b.right.inv) ≫ a.right.inv ▷ (m ⊗ g')) ▷ m ⊗≫
        m ◁ ((g ⊗ m) ◁ b.left.hom ≫ a.left.hom ▷ m) := by
      rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ m ◁ (θ.hom ≫ b.right.inv) ▷ m ⊗≫
        (a.right.inv ▷ ((m ⊗ g') ⊗ m) ≫ (m ⊗ g) ◁ ((α_ m g' m).hom ≫ m ◁ b.left.hom)) ⊗≫
        m ◁ a.left.hom ▷ m := by monoidal
    _ = 𝟙 _ ⊗≫ m ◁ (θ.hom ≫ b.right.inv) ▷ m ⊗≫
        (m ◁ ((α_ m g' m).hom ≫ m ◁ b.left.hom) ≫ a.right.inv ▷ (m ⊗ m)) ⊗≫
        m ◁ a.left.hom ▷ m := by rw [whisker_exchange]
    _ = _ := by monoidal

end Canon
