/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TriangleAction

/-!
# The objects of labelled directed edges

Labels on the increasing pairs of ordered vertices give every directed edge an object, that of
its label along the order and the dual one against it, and a chosen dual pair of the label model
gives every triangle a state in every order of its corners.  The weights of the label model are
the weights of these states.

## Main definitions

* `StateSum.labelledEdges`: the objects.
* `StateSum.labelledState`: the states.

## Main results

* `StateSum.weightAt_labelledState`: the weight is the one of the labels.
* `StateSum.isDualPair_labelledState`: the states of one triangle form a dual pair in any order.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁ w

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

/-- Duality data for equal objects. -/
def TraceDual.ofEq {A A' B B' : C} (h : A = B) (h' : A' = B') (D : TraceDual tr A A') :
    TraceDual tr B B' :=
  h ▸ h' ▸ D

theorem TraceDual.ofEq_symm {A A' B B' : C} (h : A = B) (h' : A' = B') (D : TraceDual tr A A') :
    (D.ofEq h h').symm = D.symm.ofEq h' h := by
  subst h h'
  rfl

theorem TraceDual.symm_symm {A A' : C} (D : TraceDual tr A A') : D.symm.symm = D :=
  rfl

variable {V : Type w} [LinearOrder V] {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) (χ : V → V → J)

/-- The object of the directed edge from `x` to `y`. -/
def edgeObject (x y : V) : C :=
  if x < y then S (χ x y) else if y < x then S' (χ y x) else 𝟙_ C

omit [Preadditive C] in
theorem edgeObject_of_lt {x y : V} (h : x < y) : edgeObject S S' χ x y = S (χ x y) :=
  if_pos h

omit [Preadditive C] in
theorem edgeObject_of_gt {x y : V} (h : y < x) : edgeObject S S' χ x y = S' (χ y x) :=
  (if_neg (lt_asymm h)).trans (if_pos h)

/-- The objects of labelled directed edges, with their dualities. -/
def labelledEdges : EdgeObjects tr V where
  obj := edgeObject S S' χ
  dual x y h :=
    if hxy : x < y then
      (D (χ x y)).ofEq (edgeObject_of_lt S S' χ hxy).symm (edgeObject_of_gt S S' χ hxy).symm
    else (D (χ y x)).symm.ofEq
      (edgeObject_of_gt S S' χ (h.symm.lt_of_le (not_lt.1 hxy))).symm
      (edgeObject_of_lt S S' χ (h.symm.lt_of_le (not_lt.1 hxy))).symm
  dual_symm x y h := by
    rcases h.lt_or_gt with a | a
    · rw [dif_pos a, dif_neg (lt_asymm a), TraceDual.ofEq_symm]
    · rw [dif_pos a, dif_neg (lt_asymm a), TraceDual.ofEq_symm, TraceDual.symm_symm]

variable {I₀ : Type*} (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
  (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The state `i` of a triangle with increasing corners. -/
def increasingState (x y z : V) (h : x < y) (h' : y < z) (i : I₀) :
    (labelledEdges S S' D χ).TriState x y z :=
  (eqToHom (edgeObject_of_lt S S' χ (h.trans h')) ≫ B (χ y z) (χ x z) (χ x y) i ≫
      (eqToHom (edgeObject_of_lt S S' χ h').symm ⊗ₘ eqToHom (edgeObject_of_lt S S' χ h).symm),
    (eqToHom (edgeObject_of_lt S S' χ h') ⊗ₘ eqToHom (edgeObject_of_lt S S' χ h)) ≫
      B' (χ y z) (χ x z) (χ x y) i ≫ eqToHom (edgeObject_of_lt S S' χ (h.trans h')).symm)

/-- The states of all triangles in every order, for states `s` of increasing corners. -/
def labelledState (s : V → V → V → I₀) :
    ∀ x y z, x ≠ y → x ≠ z → y ≠ z → (labelledEdges S S' D χ).TriState x y z :=
  (labelledEdges S S' D χ).toOrder fun x y z h h' =>
    increasingState S S' D χ B B' x y z h h' (s x y z)

theorem posWeight_eqToHom {a b c d e f a' b' c' d' e' f' : C} (ha : a' = a) (hb : b' = b)
    (hc : c' = c) (hd : d' = d) (he : e' = e) (hf : f' = f) (x : f ⟶ d ⊗ b) (z : b ⟶ c ⊗ a)
    (y : d ⊗ c ⟶ e) (w : e ⊗ a ⟶ f) :
    posWeight tr a' b' c' d' e' f'
        (eqToHom hf ≫ x ≫ (eqToHom hd.symm ⊗ₘ eqToHom hb.symm))
        (eqToHom hb ≫ z ≫ (eqToHom hc.symm ⊗ₘ eqToHom ha.symm))
        ((eqToHom hd ⊗ₘ eqToHom hc) ≫ y ≫ eqToHom he.symm)
        ((eqToHom he ⊗ₘ eqToHom ha) ≫ w ≫ eqToHom hf.symm) =
      posWeight tr a b c d e f x z y w := by
  subst ha hb hc hd he hf
  simp

theorem negWeight_eqToHom {a b c d e f a' b' c' d' e' f' : C} (ha : a' = a) (hb : b' = b)
    (hc : c' = c) (hd : d' = d) (he : e' = e) (hf : f' = f) (x : e ⟶ d ⊗ c) (z : f ⟶ e ⊗ a)
    (y : d ⊗ b ⟶ f) (w : c ⊗ a ⟶ b) :
    negWeight tr a' b' c' d' e' f'
        (eqToHom he ≫ x ≫ (eqToHom hd.symm ⊗ₘ eqToHom hc.symm))
        (eqToHom hf ≫ z ≫ (eqToHom he.symm ⊗ₘ eqToHom ha.symm))
        ((eqToHom hd ⊗ₘ eqToHom hb) ≫ y ≫ eqToHom hf.symm)
        ((eqToHom hc ⊗ₘ eqToHom ha) ≫ w ≫ eqToHom hb.symm) =
      negWeight tr a b c d e f x z y w := by
  subst ha hb hc hd he hf
  simp

variable [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype I₀]
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- **The weight of the states of a tetrahedron is the weight of its labels.** -/
theorem weightAt_labelledState (σ : Bool) (w : Fin 4 → V) (hw : StrictMono w)
    (s : V → V → V → I₀) :
    (labelledEdges S S' D χ).weightAt (labelledState S S' D χ B B' s) σ w hw.injective =
      (if σ then (categoryLabelModel tr S B B' hB).gp else (categoryLabelModel tr S B B' hB).gn)
        (χ (w 0) (w 1)) (χ (w 0) (w 2)) (χ (w 1) (w 2)) (χ (w 2) (w 3)) (χ (w 1) (w 3))
        (χ (w 0) (w 3)) (s (w 1) (w 2) (w 3)) (s (w 0) (w 2) (w 3)) (s (w 0) (w 1) (w 3))
        (s (w 0) (w 1) (w 2)) := by
  have h : ∀ i j : Fin 4, i < j → w i < w j := fun i j hij => hw hij
  simp only [EdgeObjects.weightAt, labelledState,
    EdgeObjects.toOrder_of_lt _ _ (h 1 2 (by decide)) (h 2 3 (by decide)),
    EdgeObjects.toOrder_of_lt _ _ (h 0 2 (by decide)) (h 2 3 (by decide)),
    EdgeObjects.toOrder_of_lt _ _ (h 0 1 (by decide)) (h 1 3 (by decide)),
    EdgeObjects.toOrder_of_lt _ _ (h 0 1 (by decide)) (h 1 2 (by decide))]
  cases σ
  · exact negWeight_eqToHom _ _ _ _ _ _ _ _ _ _
  · exact posWeight_eqToHom _ _ _ _ _ _ _ _ _ _

omit [Fintype I₀] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem isDualPair_eqToHom {a b c a' b' c' : C} (ha : a' = a) (hb : b' = b) (hc : c' = c)
    {ι : Type*} [Fintype ι] {x : ι → (b ⟶ a ⊗ c)} {y : ι → (a ⊗ c ⟶ b)}
    (h : IsDualPair (tracePairing tr b (a ⊗ c)) x y) :
    IsDualPair (tracePairing tr b' (a' ⊗ c'))
      (fun i => eqToHom hb ≫ x i ≫ (eqToHom ha.symm ⊗ₘ eqToHom hc.symm))
      (fun i => (eqToHom ha ⊗ₘ eqToHom hc) ≫ y i ≫ eqToHom hb.symm) := by
  subst ha hb hc
  simpa using h

include hB in
/-- **The states of one triangle form a dual pair in every order of its corners.** -/
theorem isDualPair_labelledState
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    {ι : Type*} [Fintype ι] (s : ι → V → V → V → I₀) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z)
    (hs : ∀ a b c, a < b → b < c → ({a, b, c} : Set V) = {x, y, z} →
      ∃ e : ι ≃ I₀, ∀ i, e i = s i a b c) :
    IsDualPair (tracePairing tr ((labelledEdges S S' D χ).obj x z)
        ((labelledEdges S S' D χ).obj y z ⊗ (labelledEdges S S' D χ).obj x y))
      (fun i => (labelledState S S' D χ B B' (s i) x y z hxy hxz hyz).1)
      fun i => (labelledState S S' D χ B B' (s i) x y z hxy hxz hyz).2 := by
  refine (labelledEdges S S' D χ).isDualPair_toOrder hcyc hxy hxz hyz
    (fun i a b c h h' => increasingState S S' D χ B B' a b c h h' (s i a b c))
    fun a b c h h' hset => ?_
  obtain ⟨e, he⟩ := hs a b c h h' hset
  simp only [← he]
  have key := isDualPair_eqToHom (edgeObject_of_lt S S' χ h')
    (edgeObject_of_lt S S' χ (h.trans h')) (edgeObject_of_lt S S' χ h)
    (hB (χ b c) (χ a c) (χ a b))
  exact ⟨fun f => (e.sum_comp (fun i => tracePairing tr _ _ f
      ((increasingState S S' D χ B B' a b c h h' i).2) •
        (increasingState S S' D χ B B' a b c h h' i).1)).trans (key.1 f),
    fun f => (e.sum_comp (fun i => tracePairing tr _ _
      ((increasingState S S' D χ B B' a b c h h' i).1) f •
        (increasingState S S' D χ B B' a b c h h' i).2)).trans (key.2 f)⟩

end StateSum
