/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Functional

/-!
# Isomorphic families of objects give equivalent label models

The label model `StateSum.categoryLabelModel tr S B B'` of a linear monoidal category with a
cyclic family `tr` of linear forms depends on the family `S` of objects only up to isomorphism,
and not at all on the dual pairs `B`, `B'`: if `e : J ≃ J'` is a bijection of labels and
`φ j : S j ≅ S' (e j)`, then conjugation by the isomorphisms `φ` carries morphisms
`S' (e q) ⟶ S' (e p) ⊗ S' (e r)` to morphisms `S q ⟶ S p ⊗ S r`, and likewise for morphisms in
the other direction.  Traces of composites, and hence the trace pairing and the weights of the
two tetrahedra, are unchanged.  This is `StateSum.categoryLabelModel_equivalence`
(Barrett–Westbury, Lemma 3.2).
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u v w v' w' u₁ v₁

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section Transport

variable {X Y Z X' Y' Z' : C}

/-- Transport of a morphism `Y' ⟶ X' ⊗ Z'` along isomorphisms of the three objects. -/
def isoVec (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z') (x : Y' ⟶ X' ⊗ Z') : Y ⟶ X ⊗ Z :=
  φY.hom ≫ x ≫ (φX.inv ⊗ₘ φZ.inv)

/-- Transport of a morphism `X' ⊗ Z' ⟶ Y'` along isomorphisms of the three objects. -/
def isoCovec (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z') (y : X' ⊗ Z' ⟶ Y') : X ⊗ Z ⟶ Y :=
  (φX.hom ⊗ₘ φZ.hom) ≫ y ≫ φY.inv

@[simp]
theorem isoVec_isoVec_symm (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z') (x : Y ⟶ X ⊗ Z) :
    isoVec φX φY φZ (isoVec φX.symm φY.symm φZ.symm x) = x := by
  simp [isoVec, tensorHom_comp_tensorHom]

@[simp]
theorem isoCovec_isoCovec_symm (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z') (y : X ⊗ Z ⟶ Y) :
    isoCovec φX φY φZ (isoCovec φX.symm φY.symm φZ.symm y) = y := by
  simp [isoCovec, tensorHom_comp_tensorHom_assoc]

variable [Preadditive C] [Linear k C]

theorem isoVec_sum_smul (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z') {ι : Type*} (s : Finset ι)
    (c : ι → k) (x : ι → (Y' ⟶ X' ⊗ Z')) :
    isoVec φX φY φZ (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • isoVec φX φY φZ (x i) := by
  simp [isoVec, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]

theorem isoCovec_sum_smul (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z') {ι : Type*} (s : Finset ι)
    (c : ι → k) (y : ι → (X' ⊗ Z' ⟶ Y')) :
    isoCovec φX φY φZ (∑ i ∈ s, c i • y i) = ∑ i ∈ s, c i • isoCovec φX φY φZ (y i) := by
  simp [isoCovec, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp]

end Transport

variable [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc

omit [MonoidalCategory C] in
/-- A cyclic family of linear forms is invariant under conjugation by isomorphisms. -/
theorem tr_conj_iso {X X' : C} (φ : X ≅ X') (z : X' ⟶ X') :
    tr X (φ.hom ≫ z ≫ φ.inv) = tr X' z := by
  rw [hcyc]
  simp

/-- The trace pairing is unchanged by transport along isomorphisms. -/
theorem tr_isoVec_comp_isoCovec {X Y Z X' Y' Z' : C} (φX : X ≅ X') (φY : Y ≅ Y') (φZ : Z ≅ Z')
    (x : Y' ⟶ X' ⊗ Z') (y : X' ⊗ Z' ⟶ Y') :
    tr Y (isoVec φX φY φZ x ≫ isoCovec φX φY φZ y) = tr Y' (x ≫ y) := by
  rw [← tr_conj_iso hcyc φY (x ≫ y)]
  simp [isoVec, isoCovec, tensorHom_comp_tensorHom_assoc]

/-- The weight of the positive tetrahedron is unchanged by transport along isomorphisms of the
six objects. -/
theorem posWeight_isoVec_isoCovec {a b c d e f a' b' c' d' e' f' : C} (φa : a ≅ a')
    (φb : b ≅ b') (φc : c ≅ c') (φd : d ≅ d') (φe : e ≅ e') (φf : f ≅ f') (β : f' ⟶ d' ⊗ b')
    (δ : b' ⟶ c' ⊗ a') (α : d' ⊗ c' ⟶ e') (γ : e' ⊗ a' ⟶ f') :
    posWeight tr a b c d e f (isoVec φd φf φb β) (isoVec φc φb φa δ) (isoCovec φd φe φc α)
      (isoCovec φe φf φa γ) = posWeight tr a' b' c' d' e' f' β δ α γ := by
  unfold posWeight isoVec isoCovec
  have hA : (φd.inv ⊗ₘ φb.inv) ≫ d ◁ (φb.hom ≫ δ ≫ (φc.inv ⊗ₘ φa.inv)) =
      d' ◁ δ ≫ (φd.inv ⊗ₘ (φc.inv ⊗ₘ φa.inv)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have hB := associator_inv_naturality φd.inv φc.inv φa.inv
  have hC : ((φd.inv ⊗ₘ φc.inv) ⊗ₘ φa.inv) ≫ ((φd.hom ⊗ₘ φc.hom) ≫ α ≫ φe.inv) ▷ a ≫
      (φe.hom ⊗ₘ φa.hom) = α ▷ a' := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have key : (φf.hom ≫ β ≫ (φd.inv ⊗ₘ φb.inv)) ≫ d ◁ (φb.hom ≫ δ ≫ (φc.inv ⊗ₘ φa.inv)) ≫
      (α_ d c a).inv ≫ ((φd.hom ⊗ₘ φc.hom) ≫ α ≫ φe.inv) ▷ a ≫ (φe.hom ⊗ₘ φa.hom) ≫ γ ≫ φf.inv =
      φf.hom ≫ (β ≫ d' ◁ δ ≫ (α_ d' c' a').inv ≫ α ▷ a' ≫ γ) ≫ φf.inv := by
    simp only [Category.assoc]
    rw [reassoc_of% hA, reassoc_of% hB, reassoc_of% hC]
  rw [key, tr_conj_iso hcyc]

/-- The weight of the negative tetrahedron is unchanged by transport along isomorphisms of the
six objects. -/
theorem negWeight_isoVec_isoCovec {a b c d e f a' b' c' d' e' f' : C} (φa : a ≅ a')
    (φb : b ≅ b') (φc : c ≅ c') (φd : d ≅ d') (φe : e ≅ e') (φf : f ≅ f') (α : e' ⟶ d' ⊗ c')
    (γ : f' ⟶ e' ⊗ a') (β : d' ⊗ b' ⟶ f') (δ : c' ⊗ a' ⟶ b') :
    negWeight tr a b c d e f (isoVec φd φe φc α) (isoVec φe φf φa γ) (isoCovec φd φf φb β)
      (isoCovec φc φb φa δ) = negWeight tr a' b' c' d' e' f' α γ β δ := by
  unfold negWeight isoVec isoCovec
  have hA : (φe.inv ⊗ₘ φa.inv) ≫ (φe.hom ≫ α ≫ (φd.inv ⊗ₘ φc.inv)) ▷ a =
      α ▷ a' ≫ ((φd.inv ⊗ₘ φc.inv) ⊗ₘ φa.inv) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have hB := associator_naturality φd.inv φc.inv φa.inv
  have hC : (φd.inv ⊗ₘ (φc.inv ⊗ₘ φa.inv)) ≫ d ◁ ((φc.hom ⊗ₘ φa.hom) ≫ δ ≫ φb.inv) ≫
      (φd.hom ⊗ₘ φb.hom) = d' ◁ δ := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  have key : (φf.hom ≫ γ ≫ (φe.inv ⊗ₘ φa.inv)) ≫ (φe.hom ≫ α ≫ (φd.inv ⊗ₘ φc.inv)) ▷ a ≫
      (α_ d c a).hom ≫ d ◁ ((φc.hom ⊗ₘ φa.hom) ≫ δ ≫ φb.inv) ≫ (φd.hom ⊗ₘ φb.hom) ≫ β ≫ φf.inv =
      φf.hom ≫ (γ ≫ α ▷ a' ≫ (α_ d' c' a').hom ≫ d' ◁ δ ≫ β) ≫ φf.inv := by
    simp only [Category.assoc]
    rw [reassoc_of% hA, reassoc_of% hB, reassoc_of% hC]
  rw [key, tr_conj_iso hcyc]

/-- Transport along isomorphisms carries dual pairs for the trace pairing to dual pairs. -/
theorem isDualPair_isoVec_isoCovec {X Y Z X' Y' Z' : C} (φX : X ≅ X') (φY : Y ≅ Y')
    (φZ : Z ≅ Z') {ι : Type*} [Fintype ι] (b : ι → (Y' ⟶ X' ⊗ Z')) (b' : ι → (X' ⊗ Z' ⟶ Y'))
    (hb : IsDualPair (tracePairing tr Y' (X' ⊗ Z')) b b') :
    IsDualPair (tracePairing tr Y (X ⊗ Z)) (fun i => isoVec φX φY φZ (b i))
      (fun i => isoCovec φX φY φZ (b' i)) := by
  constructor
  · intro x
    have h := congrArg (isoVec φX φY φZ) (hb.1 (isoVec φX.symm φY.symm φZ.symm x))
    rw [isoVec_sum_smul, isoVec_isoVec_symm] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    congr 1
    have h2 := tr_isoVec_comp_isoCovec hcyc φX φY φZ (isoVec φX.symm φY.symm φZ.symm x) (b' i)
    rw [isoVec_isoVec_symm] at h2
    exact h2
  · intro y
    have h := congrArg (isoCovec φX φY φZ) (hb.2 (isoCovec φX.symm φY.symm φZ.symm y))
    rw [isoCovec_sum_smul, isoCovec_isoCovec_symm] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    congr 1
    have h2 := tr_isoVec_comp_isoCovec hcyc φX φY φZ (b i)
      (isoCovec φX.symm φY.symm φZ.symm y)
    rw [isoCovec_isoCovec_symm] at h2
    exact h2

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Two families of objects that are isomorphic through a bijection of their index types give
equivalent label models, whatever the chosen dual pairs: vectors and covectors of the second
model are transported to the first by conjugation with the isomorphisms. -/
def categoryLabelModel_equivalence {J : Type v} {J' : Type v'} {I₀ : Type w} {I₀' : Type w'}
    [Fintype I₀] [Fintype I₀'] (S : J → C) (S' : J' → C) (e : J ≃ J')
    (φ : ∀ j, S j ≅ S' (e j))
    (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (B₁ : ∀ a b c : J', I₀' → (S' b ⟶ S' a ⊗ S' c))
    (B₁' : ∀ a b c : J', I₀' → (S' a ⊗ S' c ⟶ S' b))
    (hB₁ : ∀ a b c : J',
      IsDualPair (tracePairing tr (S' b) (S' a ⊗ S' c)) (B₁ a b c) (B₁' a b c)) :
    (categoryLabelModel tr S B B' hB).Equivalence (categoryLabelModel tr S' B₁ B₁' hB₁) where
  e := e
  d_eq j := by
    have h := tr_conj_iso hcyc (φ j) (𝟙 (S' (e j)))
    simp only [Category.id_comp, Iso.hom_inv_id] at h
    exact h.symm
  Φ p q r x := isoVec (φ p) (φ q) (φ r) x
  Ψ p q r y := isoCovec (φ p) (φ q) (φ r) y
  dual p q r b b' hb := isDualPair_isoVec_isoCovec hcyc (φ p) (φ q) (φ r) b b' hb
  wp a b c d f g x1 x3 y0 y2 :=
    (posWeight_isoVec_isoCovec hcyc (φ a) (φ b) (φ c) (φ d) (φ f) (φ g) x1 x3 y0 y2).symm
  wn a b c d f g x0 x2 y1 y3 :=
    (negWeight_isoVec_isoCovec hcyc (φ a) (φ b) (φ c) (φ d) (φ f) (φ g) x0 x2 y1 y3).symm

end StateSum
