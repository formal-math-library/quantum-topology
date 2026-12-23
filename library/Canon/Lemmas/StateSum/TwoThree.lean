/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Functional
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Semisimple trace calculus and the identity of the two-to-three move

Let `C` be a linear monoidal category with a family `tr` of linear forms on the endomorphisms of
its objects, and let `S` be a finite splitting family of objects.  A dual pair `b`, `b'` of
families of morphisms `X ⟶ Y`, `Y ⟶ X` for the trace pairing `(f, g) ↦ tr (f ≫ g)` expands every
morphism, and contracting a linear form along it evaluates the form.

## Main results

* `StateSum.sum_tr_comp_mul_apply`, `StateSum.sum_apply_mul_tr_comp`,
  `StateSum.sum_tr_comp_mul_tr_comp`: contraction along a dual pair of the trace pairing.
* `StateSum.sum_tr_id_smul_sum_comp`: the completeness relation
  `∑ j, tr (𝟙 (S j)) • ∑ i, b' j i ≫ b j i = 𝟙 X` for dual pairs of the trace pairings of the
  members `S j` with an object `X`.
* `StateSum.sum_tr_id_smul_sum_comp_of_cover`, `StateSum.categoryLabelModel_twoThree_at`: the
  completeness relation and the two-to-three identity over a finite set of labels.
* `StateSum.sum_posWeight_mul_posWeight`: the two-to-three identity of any objects.
* `StateSum.categoryLabelModel_isTwoThree`: the scalar weights of the positive tetrahedron of
  `StateSum.categoryLabelModel` satisfy the identity `StateSum.IsTwoThree` of the two-to-three
  move (the Biedenharn–Elliott identity).  The sums over the triangles contract dual pairs, the
  sum over the new edge is the completeness relation on `S e23 ⊗ S e12`, and what remains is the
  pentagon identity.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u v w u₁ v₁

namespace StateSum

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The pentagon identity together with the naturality of the associator and the exchange of
whiskerings, in the form used for the identity of the two-to-three move. -/
@[reassoc]
theorem whiskerLeft_whiskerLeft_comp_pentagon {A B D E X Y : C} (y : A ⊗ B ⟶ X)
    (x : Y ⟶ D ⊗ E) :
    A ◁ (B ◁ x) ≫ A ◁ (α_ B D E).inv ≫ (α_ A (B ⊗ D) E).inv ≫ (α_ A B D).inv ▷ E ≫
        (y ▷ D) ▷ E =
      (α_ A B Y).inv ≫ y ▷ Y ≫ X ◁ x ≫ (α_ X D E).inv := by
  rw [pentagon_inv_assoc, associator_inv_naturality_right_assoc,
    ← associator_inv_naturality_left, whisker_exchange_assoc]

end Monoidal

section Trace

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

/-- Contraction of a linear form along a dual pair of the trace pairing, in the vector slot. -/
theorem sum_tr_comp_mul_apply {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing tr X Y) b b') (x : X ⟶ Y)
    (φ : (X ⟶ Y) →ₗ[k] k) : ∑ i, tr X (x ≫ b' i) * φ (b i) = φ x := by
  conv_rhs => rw [← h.1 x]
  simp only [map_sum, map_smul, smul_eq_mul, tracePairing_apply]

/-- Contraction of a linear form along a dual pair of the trace pairing, in the covector
slot. -/
theorem sum_apply_mul_tr_comp {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing tr X Y) b b') (y : Y ⟶ X)
    (ψ : (Y ⟶ X) →ₗ[k] k) : ∑ i, ψ (b' i) * tr X (b i ≫ y) = ψ y := by
  conv_rhs => rw [← h.2 y]
  simp only [map_sum, map_smul, smul_eq_mul, tracePairing_apply, mul_comm]

/-- Contraction of two traces along a dual pair of the trace pairing. -/
theorem sum_tr_comp_mul_tr_comp {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing tr X Y) b b') (x : X ⟶ Y) (y : Y ⟶ X) :
    ∑ i, tr X (x ≫ b' i) * tr X (b i ≫ y) = tr X (x ≫ y) :=
  sum_tr_comp_mul_apply tr h x ((tracePairing tr X Y).flip y)

/-- **Completeness relation over a finite set of labels.**  Let the members `S j`, `j ∈ A`, have
only scalar endomorphisms and no non-zero morphisms between different ones, and let the identity
of `X` be a sum of composites through them.  For dual pairs `b j`, `b' j` of the trace pairings,
`∑ j ∈ A, tr (𝟙 (S j)) • ∑ i, b' j i ≫ b j i` is the identity of `X`. -/
theorem sum_tr_id_smul_sum_comp_of_cover {J : Type*} {S : J → C} (A : Finset J)
    (hend : ∀ j ∈ A, ∀ g : S j ⟶ S j, ∃ a : k, a • 𝟙 (S j) = g)
    (horth : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ g : S i ⟶ S j, g = 0) (X : C)
    (hX : ∃ (n : ℕ) (a : Fin n → Σ j : A, (X ⟶ S j) × (S j ⟶ X)),
      ∑ m, (a m).2.1 ≫ (a m).2.2 = 𝟙 X) {ι : J → Type*} [∀ j, Fintype (ι j)]
    (b : ∀ j, ι j → (S j ⟶ X)) (b' : ∀ j, ι j → (X ⟶ S j))
    (hb : ∀ j ∈ A, IsDualPair (tracePairing tr (S j) X) (b j) (b' j)) :
    ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i = 𝟙 X := by
  have key : ∀ j₀ ∈ A, ∀ p : X ⟶ S j₀,
      (∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i) ≫ p = p := by
    intro j₀ hj₀ p
    rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j₀ hj₀]
    · rw [Linear.smul_comp, Preadditive.sum_comp, Finset.smul_sum]
      conv_rhs => rw [← (hb j₀ hj₀).2 p]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨a, ha⟩ := hend j₀ hj₀ (b j₀ i ≫ p)
      rw [Category.assoc, tracePairing_apply, ← ha, Linear.comp_smul, Category.comp_id, map_smul,
        smul_smul, smul_eq_mul, mul_comm]
    · intro j hjA hj
      rw [Linear.smul_comp, Preadditive.sum_comp]
      have h0 : ∀ i, (b' j i ≫ b j i) ≫ p = 0 := fun i => by
        rw [Category.assoc, horth j hjA j₀ hj₀ hj (b j i ≫ p), Limits.comp_zero]
      rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_const_zero, smul_zero]
  obtain ⟨n, a, ha⟩ := hX
  calc ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i
      = ∑ m, ((∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i) ≫ (a m).2.1) ≫
          (a m).2.2 := by
        conv_lhs => rw [← Category.comp_id (∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i),
          ← ha, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun m _ => (Category.assoc _ _ _).symm
    _ = ∑ m, (a m).2.1 ≫ (a m).2.2 :=
      Finset.sum_congr rfl fun m _ => by rw [key _ (a m).1.2]
    _ = 𝟙 X := ha

/-- **Completeness relation.**  Let `S` be a splitting family of objects and, for every member
`S j`, let `b j`, `b' j` be a dual pair of families of morphisms `S j ⟶ X` and `X ⟶ S j` for the
trace pairing.  Then `∑ j, tr (𝟙 (S j)) • ∑ i, b' j i ≫ b j i` is the identity of `X`. -/
theorem sum_tr_id_smul_sum_comp {J : Type*} [Fintype J] {S : J → C}
    (hS : IsSplittingFamily k S) (X : C) {ι : J → Type*} [∀ j, Fintype (ι j)]
    (b : ∀ j, ι j → (S j ⟶ X)) (b' : ∀ j, ι j → (X ⟶ S j))
    (hb : ∀ j, IsDualPair (tracePairing tr (S j) X) (b j) (b' j)) :
    ∑ j, tr (S j) (𝟙 (S j)) • ∑ i, b' j i ≫ b j i = 𝟙 X := by
  obtain ⟨n, a, ha⟩ := hS.exists_sum_comp_eq_id X
  exact sum_tr_id_smul_sum_comp_of_cover tr Finset.univ (fun j _ => hS.exists_smul_id_eq j)
    (fun _ _ _ _ hij g => hS.eq_zero_of_ne hij g) X
    ⟨n, fun m => ⟨⟨(a m).1, Finset.mem_univ _⟩, (a m).2⟩, ha⟩ b b' fun j _ => hb j

end Trace

section TwoThree

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

/-- A sum of traces of composites through doubly whiskered endomorphisms is the trace of the
composite through the whiskered sum. -/
theorem sum_mul_sum_tr_whisker {J : Type*} (J₀ : Finset J) {ι : J → Type*} [∀ j, Fintype (ι j)]
    {A E W Z : C} (c : J → k) (h : ∀ j, ι j → (Z ⟶ Z)) (f : W ⟶ (A ⊗ Z) ⊗ E)
    (g : (A ⊗ Z) ⊗ E ⟶ W) :
    ∑ j ∈ J₀, c j * ∑ i, tr W (f ≫ (A ◁ h j i) ▷ E ≫ g) =
      tr W (f ≫ (A ◁ ∑ j ∈ J₀, c j • ∑ i, h j i) ▷ E ≫ g) := by
  simp only [whiskerLeft_sum, sum_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp, map_sum, map_smul, smul_eq_mul,
    Finset.smul_sum, Finset.mul_sum]

/-- **The two-to-three identity of any objects**: morphisms are given at the six outer triangles,
dual pairs at the four inner ones, and the object of the new edge runs over a finite set of
members `q` for which the completeness relation holds. -/
theorem sum_posWeight_mul_posWeight {J : Type*} (A : Finset J) {Q : J → C} {ι : Type*} [Fintype ι]
    {κ μ ν : J → Type*} [∀ j, Fintype (κ j)] [∀ j, Fintype (μ j)] [∀ j, Fintype (ν j)]
    {e01 e02 e03 e04 e12 e14 e23 e24 e34 : C} (x012 : e02 ⟶ e12 ⊗ e01) (x023 : e03 ⟶ e23 ⊗ e02)
    (x034 : e04 ⟶ e34 ⊗ e03) (y234 : e34 ⊗ e23 ⟶ e24) (y124 : e24 ⊗ e12 ⟶ e14)
    (y014 : e14 ⊗ e01 ⟶ e04) (b024 : ι → (e04 ⟶ e24 ⊗ e02)) (c024 : ι → (e24 ⊗ e02 ⟶ e04))
    (h024 : IsDualPair (tracePairing tr e04 (e24 ⊗ e02)) b024 c024)
    (b123 : ∀ j, κ j → (Q j ⟶ e23 ⊗ e12)) (c123 : ∀ j, κ j → (e23 ⊗ e12 ⟶ Q j))
    (b013 : ∀ j, μ j → (e03 ⟶ Q j ⊗ e01)) (c013 : ∀ j, μ j → (Q j ⊗ e01 ⟶ e03))
    (h013 : ∀ j ∈ A, IsDualPair (tracePairing tr e03 (Q j ⊗ e01)) (b013 j) (c013 j))
    (b134 : ∀ j, ν j → (e14 ⟶ e34 ⊗ Q j)) (c134 : ∀ j, ν j → (e34 ⊗ Q j ⟶ e14))
    (h134 : ∀ j ∈ A, IsDualPair (tracePairing tr e14 (e34 ⊗ Q j)) (b134 j) (c134 j))
    (hcompl : ∑ j ∈ A, tr (Q j) (𝟙 (Q j)) • ∑ i, c123 j i ≫ b123 j i = 𝟙 (e23 ⊗ e12)) :
    ∑ m, posWeight tr e02 e03 e23 e34 e24 e04 x034 x023 y234 (c024 m) *
        posWeight tr e01 e02 e12 e24 e14 e04 (b024 m) x012 y124 y014 =
      ∑ j ∈ A, tr (Q j) (𝟙 (Q j)) * ∑ p, ∑ q, ∑ r,
        posWeight tr e01 e02 e12 e23 (Q j) e03 x023 x012 (c123 j p) (c013 j q) *
        posWeight tr e01 e03 (Q j) e34 e14 e04 x034 (b013 j q) (c134 j r) y014 *
          posWeight tr e12 (Q j) e23 e34 e24 e14 (b134 j r) (b123 j p) y234 y124 := by
  -- the left side: contraction over the triangle `(024)`
  have hL : ∑ m, posWeight tr e02 e03 e23 e34 e24 e04 x034 x023 y234 (c024 m) *
        posWeight tr e01 e02 e12 e24 e14 e04 (b024 m) x012 y124 y014 =
      tr e04 ((x034 ≫ e34 ◁ x023 ≫ (α_ e34 e23 e02).inv ≫ y234 ▷ e02) ≫
        e24 ◁ x012 ≫ (α_ e24 e12 e01).inv ≫ y124 ▷ e01 ≫ y014) := by
    rw [← sum_tr_comp_mul_tr_comp tr h024]
    simp only [posWeight, Category.assoc]
  -- the right side: contraction over the triangles `(134)` and `(013)`
  have hR : ∀ j ∈ A, ∀ p, ∑ q, ∑ r,
      posWeight tr e01 e02 e12 e23 (Q j) e03 x023 x012 (c123 j p) (c013 j q) *
      posWeight tr e01 e03 (Q j) e34 e14 e04 x034 (b013 j q) (c134 j r) y014 *
      posWeight tr e12 (Q j) e23 e34 e24 e14 (b134 j r) (b123 j p) y234 y124 =
      posWeight tr e01 e03 (Q j) e34 e14 e04 x034
        (x023 ≫ e23 ◁ x012 ≫ (α_ e23 e12 e01).inv ≫ c123 j p ▷ e01)
        (e34 ◁ b123 j p ≫ (α_ e34 e23 e12).inv ≫ y234 ▷ e12 ≫ y124) y014 := by
    intro j hj p
    have hr : ∀ q, ∑ r,
        posWeight tr e01 e02 e12 e23 (Q j) e03 x023 x012 (c123 j p) (c013 j q) *
        posWeight tr e01 e03 (Q j) e34 e14 e04 x034 (b013 j q) (c134 j r) y014 *
        posWeight tr e12 (Q j) e23 e34 e24 e14 (b134 j r) (b123 j p) y234 y124 =
        tr e03 ((x023 ≫ e23 ◁ x012 ≫ (α_ e23 e12 e01).inv ≫ c123 j p ▷ e01) ≫ c013 j q) *
          posWeight tr e01 e03 (Q j) e34 e14 e04 x034 (b013 j q)
            (e34 ◁ b123 j p ≫ (α_ e34 e23 e12).inv ≫ y234 ▷ e12 ≫ y124) y014 := by
      intro q
      have h := sum_apply_mul_tr_comp tr (h134 j hj)
        (e34 ◁ b123 j p ≫ (α_ e34 e23 e12).inv ≫ y234 ▷ e12 ≫ y124)
        ((posWeightₗ tr e01 e03 (Q j) e34 e14 e04 x034 (b013 j q)).flip y014)
      simp only [LinearMap.flip_apply, posWeightₗ_apply] at h
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc]
      simp only [posWeight, Category.assoc]
    rw [Finset.sum_congr rfl fun q _ => hr q]
    have h := sum_tr_comp_mul_apply tr (h013 j hj)
      (x023 ≫ e23 ◁ x012 ≫ (α_ e23 e12 e01).inv ≫ c123 j p ▷ e01)
      (((posWeightₗ tr e01 e03 (Q j) e34 e14 e04 x034).flip
          (e34 ◁ b123 j p ≫ (α_ e34 e23 e12).inv ≫ y234 ▷ e12 ≫ y124)).flip y014)
    simp only [LinearMap.flip_apply, posWeightₗ_apply] at h
    exact h
  -- the resulting weight is a trace through `c ≫ b` on `e23 ⊗ e12`
  have hM : ∀ j p,
      posWeight tr e01 e03 (Q j) e34 e14 e04 x034
        (x023 ≫ e23 ◁ x012 ≫ (α_ e23 e12 e01).inv ≫ c123 j p ▷ e01)
        (e34 ◁ b123 j p ≫ (α_ e34 e23 e12).inv ≫ y234 ▷ e12 ≫ y124) y014 =
      tr e04 ((x034 ≫ e34 ◁ x023 ≫ e34 ◁ e23 ◁ x012 ≫ e34 ◁ (α_ e23 e12 e01).inv ≫
          (α_ e34 (e23 ⊗ e12) e01).inv) ≫
        (e34 ◁ (c123 j p ≫ b123 j p)) ▷ e01 ≫
        (α_ e34 e23 e12).inv ▷ e01 ≫ y234 ▷ e12 ▷ e01 ≫ y124 ▷ e01 ≫ y014) := by
    intro j p
    rw [posWeight]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_middle_assoc]
  rw [hL, Finset.sum_congr rfl fun j hj => by
    rw [Finset.sum_congr rfl fun p _ => (hR j hj p).trans (hM j p)]]
  rw [sum_mul_sum_tr_whisker tr A (fun j => tr (Q j) (𝟙 (Q j)))
    (fun j p => c123 j p ≫ b123 j p), hcompl]
  congr 1
  simp only [Category.assoc, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  rw [whiskerLeft_whiskerLeft_comp_pentagon_assoc]

/-- The identity of the two-to-three move at one position: the labels of the nine outer edges
are given and the label of the new edge `(13)` runs over a finite set `A` for which the
completeness relation holds on `S e23 ⊗ S e12`. -/
theorem categoryLabelModel_twoThree_at {J : Type v} {I₀ : Type w} [Fintype I₀] {S : J → C}
    (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (A : Finset J) {e01 e02 e03 e04 e12 e14 e23 e24 e34 : J}
    (hcompl : ∑ q ∈ A, tr (S q) (𝟙 (S q)) • ∑ i, B' e23 q e12 i ≫ B e23 q e12 i =
      𝟙 (S e23 ⊗ S e12)) (s012 s014 s023 s034 s124 s234 : I₀) :
    let M := categoryLabelModel tr S B B' hB
    ∑ m, M.gp e02 e03 e23 e34 e24 e04 s234 s034 m s023 *
        M.gp e01 e02 e12 e24 e14 e04 s124 m s014 s012 =
      ∑ e13 ∈ A, M.d e13 * ∑ p, ∑ q, ∑ r, M.gp e01 e02 e12 e23 e13 e03 p s023 q s012 *
        M.gp e01 e03 e13 e34 e14 e04 r s034 s014 q *
          M.gp e12 e13 e23 e34 e24 e14 s234 r s124 p :=
  sum_posWeight_mul_posWeight tr A (B e12 e02 e01 s012) (B e23 e03 e02 s023) (B e34 e04 e03 s034)
    (B' e34 e24 e23 s234) (B' e24 e14 e12 s124) (B' e14 e04 e01 s014) (B e24 e04 e02)
    (B' e24 e04 e02) (hB e24 e04 e02) (fun q => B e23 q e12) (fun q => B' e23 q e12)
    (fun q => B q e03 e01) (fun q => B' q e03 e01) (fun q _ => hB q e03 e01)
    (fun q => B e34 e14 q) (fun q => B' e34 e14 q) (fun q _ => hB e34 e14 q) hcompl

/-- **The identity of the two-to-three move** (Biedenharn–Elliott) for the label model of a
linear monoidal category with a family `tr` of linear forms on endomorphisms and a finite
splitting family `S` of objects: the scalar weights of the positive tetrahedron, computed in any
dual pairs of the trace pairings, satisfy `IsTwoThree`. -/
theorem categoryLabelModel_isTwoThree {J : Type v} {I₀ : Type w} [Fintype J] [Fintype I₀]
    {S : J → C} (hS : IsSplittingFamily k S) (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c))
    (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c)) :
    IsTwoThree (categoryLabelModel tr S B B' hB).d (categoryLabelModel tr S B B' hB).gp := by
  intro e01 e02 e03 e04 e12 e14 e23 e24 e34 s012 s014 s023 s034 s124 s234
  exact categoryLabelModel_twoThree_at tr B B' hB Finset.univ
    (sum_tr_id_smul_sum_comp tr hS (S e23 ⊗ S e12) (fun j => B e23 j e12) (fun j => B' e23 j e12)
      fun j => hB e23 j e12) s012 s014 s023 s034 s124 s234

end TwoThree

end StateSum
