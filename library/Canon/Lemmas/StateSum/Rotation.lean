/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.DirectedLabels
import Canon.Lemmas.StateSum.Recoupling

/-!
# Rotations of trees of labelled triangles

A triangle with labelled sides has a vector for each order of its three corners, and a polygon
cut into triangles has the tree of these vectors.  A flip rotates two neighbouring nodes of the
tree, and the coefficients are the weights of the tetrahedron for the increasing order of its
four corners: positive for an odd order when the first bracketing is to the left, positive for
an even order when it is to the right.

## Main definitions

* `StateSum.node`: a vertex of a tree.
* `StateSum.pairsThree`, `StateSum.pairsFour`: labels of a triangle and of a tetrahedron.
* `StateSum.cornerState`, `StateSum.vec012`, …: the states of a triangle in any order of its
  corners.

## Main results

* `StateSum.node_rotate`, `StateSum.node_rotate_symm`: a rotation inside a tree.
* `StateSum.negWeight_labelledState`, `StateSum.posWeight_labelledState`: the coefficients.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁

namespace StateSum

section Node

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The node `x` of a tree with the two subtrees `f` and `g`. -/
def node {X A B A' B' : C} (x : X ⟶ A ⊗ B) (f : A ⟶ A') (g : B ⟶ B') : X ⟶ A' ⊗ B' :=
  x ≫ (f ⊗ₘ g)

/-- **A rotation inside a tree**, the first bracketing to the left. -/
theorem node_rotate {X U V W U' V' W' Y : C} (x : X ⟶ Y ⊗ W) (x' : Y ⟶ U ⊗ V) (f : U ⟶ U')
    (g : V ⟶ V') (h : W ⟶ W') (T : X ⟶ U ⊗ (V ⊗ W))
    (hT : x ≫ x' ▷ W ≫ (α_ U V W).hom = T) :
    node x (node x' f g) h ≫ (α_ U' V' W').hom = T ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  rw [← hT, node, node, Category.assoc, Category.assoc, Category.assoc, ← associator_naturality,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- **A rotation inside a tree**, the first bracketing to the right. -/
theorem node_rotate_symm {X U V W U' V' W' Y : C} (x : X ⟶ U ⊗ Y) (x' : Y ⟶ V ⊗ W) (f : U ⟶ U')
    (g : V ⟶ V') (h : W ⟶ W') (T : X ⟶ (U ⊗ V) ⊗ W)
    (hT : x ≫ U ◁ x' ≫ (α_ U V W).inv = T) :
    node x f (node x' g h) ≫ (α_ U' V' W').inv = T ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [← hT, node, node, Category.assoc, Category.assoc, Category.assoc,
    ← associator_inv_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem node_node {X U V W U' V' W' Y : C} (x : X ⟶ U ⊗ Y) (x' : Y ⟶ V ⊗ W) (f : U ⟶ U')
    (g : V ⟶ V') (h : W ⟶ W') :
    (x ≫ U ◁ x') ≫ (f ⊗ₘ (g ⊗ₘ h)) = node x f (node x' g h) := by
  rw [node, node, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

theorem node_node' {X U V W U' V' W' Y : C} (x : X ⟶ Y ⊗ W) (x' : Y ⟶ U ⊗ V) (f : U ⟶ U')
    (g : V ⟶ V') (h : W ⟶ W') :
    (x ≫ x' ▷ W) ≫ ((f ⊗ₘ g) ⊗ₘ h) = node x (node x' f g) h := by
  rw [node, node, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

variable [Preadditive C] [MonoidalPreadditive C] {k : Type u} [Field k] [Linear k C]
  [MonoidalLinear k C] {ι : Type*}

theorem node_sum_left {X A B A' B' : C} (x : X ⟶ A ⊗ B) (s : Finset ι) (f : ι → (A ⟶ A'))
    (g : B ⟶ B') : node x (∑ i ∈ s, f i) g = ∑ i ∈ s, node x (f i) g := by
  simp [node, tensorHom_def, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]

theorem node_sum_right {X A B A' B' : C} (x : X ⟶ A ⊗ B) (s : Finset ι) (f : A ⟶ A')
    (g : ι → (B ⟶ B')) : node x f (∑ i ∈ s, g i) = ∑ i ∈ s, node x f (g i) := by
  simp [node, tensorHom_def, whiskerLeft_sum, Preadditive.comp_sum]

theorem node_smul_left {X A B A' B' : C} (x : X ⟶ A ⊗ B) (c : k) (f : A ⟶ A') (g : B ⟶ B') :
    node x (c • f) g = c • node x f g := by
  simp [node, tensorHom_def]

theorem node_smul_right {X A B A' B' : C} (x : X ⟶ A ⊗ B) (c : k) (f : A ⟶ A') (g : B ⟶ B') :
    node x f (c • g) = c • node x f g := by
  simp [node, tensorHom_def]

end Node

section Labels

variable {J : Type*}

/-- The labels of a triangle, `a` opposite the first corner, `b` the second and `c` the third. -/
def pairsThree (a b c : J) (x y : Fin 3) : J :=
  ![![c, c, b], ![c, c, a], ![b, a, a]] x y

/-- The labels of a tetrahedron in the order `01, 02, 12, 23, 13, 03` of the pairs. -/
def pairsFour (a b c d e f : J) (x y : Fin 4) : J :=
  ![![a, a, b, f], ![a, a, c, e], ![b, c, c, d], ![f, e, d, d]] x y

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The states of a labelled triangle with the corners in the order `x`, `y`, `z`. -/
def cornerState (a b c : J) (i : I₀) (x y z : Fin 3) (h : x ≠ y := by decide)
    (h' : x ≠ z := by decide) (h'' : y ≠ z := by decide) :=
  labelledState S S' D (pairsThree a b c) B B' (fun _ _ _ => i) x y z h h' h''

/-- The vector of a triangle with its corners in the order `012`. -/
abbrev vec012 (a b c : J) (i : I₀) : S b ⟶ S a ⊗ S c :=
  (cornerState S S' D B B' a b c i 0 1 2).1

/-- The covector of a triangle with its corners in the order `012`. -/
abbrev covec012 (a b c : J) (i : I₀) : S a ⊗ S c ⟶ S b :=
  (cornerState S S' D B B' a b c i 0 1 2).2

/-- The vector of a triangle with its corners in the order `021`. -/
abbrev vec021 (a b c : J) (i : I₀) : S c ⟶ S' a ⊗ S b :=
  (cornerState S S' D B B' a b c i 0 2 1).1

/-- The covector of a triangle with its corners in the order `021`. -/
abbrev covec021 (a b c : J) (i : I₀) : S' a ⊗ S b ⟶ S c :=
  (cornerState S S' D B B' a b c i 0 2 1).2

/-- The vector of a triangle with its corners in the order `102`. -/
abbrev vec102 (a b c : J) (i : I₀) : S a ⟶ S b ⊗ S' c :=
  (cornerState S S' D B B' a b c i 1 0 2).1

/-- The covector of a triangle with its corners in the order `102`. -/
abbrev covec102 (a b c : J) (i : I₀) : S b ⊗ S' c ⟶ S a :=
  (cornerState S S' D B B' a b c i 1 0 2).2

/-- The vector of a triangle with its corners in the order `120`. -/
abbrev vec120 (a b c : J) (i : I₀) : S' c ⟶ S' b ⊗ S a :=
  (cornerState S S' D B B' a b c i 1 2 0).1

/-- The covector of a triangle with its corners in the order `120`. -/
abbrev covec120 (a b c : J) (i : I₀) : S' b ⊗ S a ⟶ S' c :=
  (cornerState S S' D B B' a b c i 1 2 0).2

/-- The vector of a triangle with its corners in the order `201`. -/
abbrev vec201 (a b c : J) (i : I₀) : S' a ⟶ S c ⊗ S' b :=
  (cornerState S S' D B B' a b c i 2 0 1).1

/-- The covector of a triangle with its corners in the order `201`. -/
abbrev covec201 (a b c : J) (i : I₀) : S c ⊗ S' b ⟶ S' a :=
  (cornerState S S' D B B' a b c i 2 0 1).2

/-- The vector of a triangle with its corners in the order `210`. -/
abbrev vec210 (a b c : J) (i : I₀) : S' b ⟶ S' c ⊗ S' a :=
  (cornerState S S' D B B' a b c i 2 1 0).1

variable [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype I₀]
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hcyc hB

/-- The states of a triangle form a dual pair in any order of its corners. -/
theorem isDualPair_cornerState (a b c : J) (x y z : Fin 3) (h : x ≠ y) (h' : x ≠ z)
    (h'' : y ≠ z) :
    IsDualPair (tracePairing tr ((labelledEdges S S' D (pairsThree a b c)).obj x z)
        ((labelledEdges S S' D (pairsThree a b c)).obj y z ⊗
          (labelledEdges S S' D (pairsThree a b c)).obj x y))
      (fun i => (cornerState S S' D B B' a b c i x y z h h' h'').1)
      fun i => (cornerState S S' D B B' a b c i x y z h h' h'').2 :=
  isDualPair_labelledState S S' D (pairsThree a b c) B B' hB hcyc (fun i _ _ _ => i) h h' h''
    fun _ _ _ _ _ _ => ⟨Equiv.refl _, fun _ => rfl⟩

variable (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
  (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hsep

/-- **The weight of either sign at the states of a tetrahedron in an order**: that of the labels,
the sign changed by the parity of the order. -/
theorem tetWeight_labelledState (σ : Bool) (τ : Equiv.Perm (Fin 4)) (χ : Fin 4 → Fin 4 → J)
    (s : Fin 4 → Fin 4 → Fin 4 → I₀) :
    (labelledEdges S S' D χ).weightAt (labelledState S S' D χ B B' s) σ τ τ.injective =
      (if xor σ (decide (Equiv.Perm.sign τ = -1)) then (categoryLabelModel tr S B B' hB).gp
        else (categoryLabelModel tr S B B' hB).gn)
        (χ 0 1) (χ 0 2) (χ 1 2) (χ 2 3) (χ 1 3) (χ 0 3) (s 1 2 3) (s 0 2 3) (s 0 1 3)
        (s 0 1 2) := by
  have hT : (labelledEdges S S' D χ).IsEquivariant (labelledState S S' D χ B B' s) :=
    EdgeObjects.isEquivariant_toOrder _ hcyc hsep _
  have h₁ := hT.weightAt_perm (O := labelledEdges S S' D χ) hcyc τ
    (xor σ (decide (Equiv.Perm.sign τ = -1))) id Function.injective_id
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at h₁
  exact h₁.trans (weightAt_labelledState S S' D χ B B' hB _ id strictMono_id s)

/-- **The coefficient of a rotation from the left**: a positive weight for an odd order. -/
theorem negWeight_labelledState (τ : Equiv.Perm (Fin 4)) (χ : Fin 4 → Fin 4 → J)
    (s : Fin 4 → Fin 4 → Fin 4 → I₀) :
    (labelledEdges S S' D χ).weightAt (labelledState S S' D χ B B' s) false τ τ.injective =
      (if Equiv.Perm.sign τ = -1 then (categoryLabelModel tr S B B' hB).gp
        else (categoryLabelModel tr S B B' hB).gn)
        (χ 0 1) (χ 0 2) (χ 1 2) (χ 2 3) (χ 1 3) (χ 0 3) (s 1 2 3) (s 0 2 3) (s 0 1 3)
        (s 0 1 2) := by
  rw [tetWeight_labelledState S S' D B B' hcyc hB hsep]
  simp

/-- **The coefficient of a rotation from the right**: a positive weight for an even order. -/
theorem posWeight_labelledState (τ : Equiv.Perm (Fin 4)) (χ : Fin 4 → Fin 4 → J)
    (s : Fin 4 → Fin 4 → Fin 4 → I₀) :
    (labelledEdges S S' D χ).weightAt (labelledState S S' D χ B B' s) true τ τ.injective =
      (if Equiv.Perm.sign τ = -1 then (categoryLabelModel tr S B B' hB).gn
        else (categoryLabelModel tr S B B' hB).gp)
        (χ 0 1) (χ 0 2) (χ 1 2) (χ 2 3) (χ 1 3) (χ 0 3) (s 1 2 3) (s 0 2 3) (s 0 1 3)
        (s 0 1 2) := by
  rw [tetWeight_labelledState S S' D B B' hcyc hB hsep]
  by_cases h : Equiv.Perm.sign τ = -1 <;> simp [h]

end Labels

/-- The states of the faces of a tetrahedron, each given at the missing vertex. -/
def statesFour {I₀ : Type*} (i₀ i₁ i₂ i₃ : I₀) (x y z : Fin 4) : I₀ :=
  ![i₀, i₁, i₂, i₃] (2 - (x + y + z))

end StateSum
