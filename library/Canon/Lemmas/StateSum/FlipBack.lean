/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Rotation

/-!
# A flip undone

The weights of a tetrahedron and of the tetrahedron with the other sign on the same four corners,
summed over the label of one diagonal and the states of its two triangles with the dimension of
the label, give the identity on the label and the states at the other diagonal, divided by its
dimension.  This is completeness at the first diagonal and the duality of the states at the other.

## Main results

* `StateSum.tr_cornerState`: dual states are dual in every order of the corners.
* `StateSum.sum_gp_mul_gn_2013`, …: flips undone, named by the places of the corners round the
  quadrilateral.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁ w

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc in
/-- An exchange of the first two corners transposes the pairing of two states. -/
theorem EdgeObjects.tr_swapFirst {V : Type w} (O : EdgeObjects tr V) {x y z : V} (h : x ≠ y)
    (t t' : O.TriState y x z) :
    tr _ ((O.swapFirst h t).1 ≫ (O.swapFirst h t').2) = tr _ (t'.1 ≫ t.2) := by
  simp only [EdgeObjects.swapFirst]
  rw [(O.dual x y h).tr_comp_bendR hcyc, TraceDual.symm_bendR_unbendR]

include hcyc in
/-- An exchange of the last two corners transposes the pairing of two states. -/
theorem EdgeObjects.tr_swapLast {V : Type w} (O : EdgeObjects tr V) {x y z : V} (h : y ≠ z)
    (t t' : O.TriState x z y) :
    tr _ ((O.swapLast h t).1 ≫ (O.swapLast h t').2) = tr _ (t'.1 ≫ t.2) := by
  simp only [EdgeObjects.swapLast]
  rw [(O.dual y z h).tr_comp_bendL hcyc, TraceDual.symm_bendL_unbendL]

variable {J : Type*} (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [DecidableEq I₀]

include hcyc in
/-- **Dual states are dual in every order of the corners.** -/
theorem tr_cornerState (a b c : J) {i i' : I₀}
    (h : tr (S b) (B a b c i ≫ B' a b c i') = (if i = i' then 1 else 0) ∧
      tr (S b) (B a b c i' ≫ B' a b c i) = if i = i' then 1 else 0)
    (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    tr _ ((cornerState S S' D B B' a b c i x y z hxy hxz hyz).1 ≫
      (cornerState S S' D B B' a b c i' x y z hxy hxz hyz).2) = if i = i' then 1 else 0 := by
  have key : ∀ i i', tr _ ((cornerState S S' D B B' a b c i 0 1 2).1 ≫
      (cornerState S S' D B B' a b c i' 0 1 2).2) = tr (S b) (B a b c i ≫ B' a b c i') :=
    fun i i' => by
    show tr (S b) ((eqToHom (rfl : S b = S b) ≫ B a b c i ≫
      (eqToHom (rfl : S a = S a) ⊗ₘ eqToHom (rfl : S c = S c))) ≫
      (eqToHom (rfl : S a = S a) ⊗ₘ eqToHom (rfl : S c = S c)) ≫ B' a b c i' ≫
        eqToHom (rfl : S b = S b)) = _
    simp
  have h₁ := And.intro ((key i i').trans h.1) ((key i' i).trans h.2)
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | exact h₁.1
      | exact (EdgeObjects.tr_swapFirst hcyc _ _ _ _).trans h₁.2
      | exact (EdgeObjects.tr_swapLast hcyc _ _ _ _).trans h₁.2
      | exact ((EdgeObjects.tr_swapFirst hcyc _ _ _ _).trans
          (EdgeObjects.tr_swapLast hcyc _ _ _ _)).trans h₁.1
      | exact ((EdgeObjects.tr_swapLast hcyc _ _ _ _).trans
          (EdgeObjects.tr_swapFirst hcyc _ _ _ _)).trans h₁.1
      | exact (((EdgeObjects.tr_swapFirst hcyc _ _ _ _).trans
          (EdgeObjects.tr_swapLast hcyc _ _ _ _)).trans
          (EdgeObjects.tr_swapFirst hcyc _ _ _ _)).trans h₁.2

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hend : ∀ j (g : S j ⟶ S j), ∃ a : k, a • 𝟙 (S j) = g)
  (horth : ∀ i j, i ≠ j → ∀ g : S i ⟶ S j, g = 0)

omit [MonoidalLinear k C] in
include D horth in
/-- The duals of different labels have no morphisms between them. -/
theorem dual_eq_zero (i j : J) (hij : i ≠ j) (g : S' i ⟶ S' j) : g = 0 := by
  have h := horth j i (Ne.symm hij)
    ((D i).unbendL ((D j).bendR (g ≫ (λ_ (S' j)).inv)) ≫ (ρ_ (S i)).hom)
  have h' : (D i).unbendL ((D j).bendR (g ≫ (λ_ (S' j)).inv)) = 0 := by
    rw [← cancel_mono (ρ_ (S i)).hom, h, Limits.zero_comp]
  have h'' := congrArg (fun y => (D j).symm.unbendR ((D i).symm.bendL y)) h'
  simp only [TraceDual.symm_bendL_unbendL, TraceDual.symm_unbendR_bendR] at h''
  rw [← cancel_mono (λ_ (S' j)).inv, Limits.zero_comp, h'']
  simp [TraceDual.unbendR, TraceDual.bendL]

include D hend in
/-- The dual of a label with scalar endomorphisms has scalar endomorphisms. -/
theorem dual_end (j : J) (g : S' j ⟶ S' j) : ∃ a : k, a • 𝟙 (S' j) = g := by
  set m : (S' j ⟶ S' j) → (S j ⟶ S j) := fun g =>
    (D j).unbendL ((D j).bendR (g ≫ (λ_ (S' j)).inv)) ≫ (ρ_ (S j)).hom with hm
  have hsmul : ∀ (a : k) g, m (a • g) = a • m g := fun a g => by
    simp only [hm, Linear.smul_comp, TraceDual.bendR_smul, TraceDual.unbendL_smul]
  have hinv : ∀ g, (D j).symm.unbendR ((D j).symm.bendL (m g ≫ (ρ_ (S j)).inv)) ≫
      (λ_ (S' j)).hom = g := fun g => by
    simp [hm, TraceDual.symm_bendL_unbendL, TraceDual.symm_unbendR_bendR]
  obtain ⟨a, ha⟩ := hend j (m g)
  obtain ⟨b, hb⟩ := hend j (m (𝟙 _))
  by_cases hb0 : b = 0
  · refine ⟨1, ?_⟩
    have h1 : 𝟙 (S' j) = 0 := by
      rw [← hinv (𝟙 _), ← hb, hb0, zero_smul]
      simp [TraceDual.unbendR, TraceDual.bendL]
    rw [one_smul, h1, ← Category.comp_id g, h1, Limits.comp_zero]
  · refine ⟨a / b, ?_⟩
    rw [← hinv g, ← hinv (_ • _), hsmul, ← hb, smul_smul, div_mul_cancel₀ _ hb0, ha]

variable [DecidableEq J]

section Close

variable {T : J → C} {f d Z : C}

/-- The closed value of two triangles at one diagonal and their duals. -/
theorem tr_comp_whiskerLeft_comp (hT : ∀ j (g : T j ⟶ T j), ∃ a : k, a • 𝟙 (T j) = g)
    (hT' : ∀ i j, i ≠ j → ∀ g : T i ⟶ T j, g = 0) (x₁ : ∀ m, I₀ → (f ⟶ d ⊗ T m))
    (y₁ : ∀ m, I₀ → (d ⊗ T m ⟶ f)) (x₃ : ∀ m, I₀ → (T m ⟶ Z)) (y₃ : ∀ m, I₀ → (Z ⟶ T m))
    (x x' : J) (s s' t t' : I₀) (hd : tr (T x) (𝟙 (T x)) ≠ 0)
    (h₁ : x = x' → tr f (x₁ x s ≫ y₁ x s') = if s = s' then 1 else 0)
    (h₃ : x = x' → tr (T x) (x₃ x t ≫ y₃ x t') = if t = t' then 1 else 0) :
    tr f (x₁ x s ≫ d ◁ (x₃ x t ≫ y₃ x' t') ≫ y₁ x' s') =
      if x = x' ∧ s = s' ∧ t = t' then (tr (T x) (𝟙 (T x)))⁻¹ else 0 := by
  by_cases h : x = x'
  · subst h
    obtain ⟨a, ha⟩ := hT x (x₃ x t ≫ y₃ x t')
    have h3 := h₃ rfl
    rw [← ha, map_smul, smul_eq_mul] at h3
    rw [← ha, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, map_smul, smul_eq_mul, h₁ rfl, eq_div_of_mul_eq hd h3]
    by_cases hs : s = s' <;> by_cases ht : t = t' <;> simp [hs, ht]
  · rw [hT' x x' h (x₃ x t ≫ y₃ x' t'), MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp,
      Limits.comp_zero, map_zero, if_neg fun e => h e.1]

/-- The same with the diagonal on the left. -/
theorem tr_comp_whiskerRight_comp (hT : ∀ j (g : T j ⟶ T j), ∃ a : k, a • 𝟙 (T j) = g)
    (hT' : ∀ i j, i ≠ j → ∀ g : T i ⟶ T j, g = 0) (x₂ : ∀ m, I₀ → (f ⟶ T m ⊗ d))
    (y₂ : ∀ m, I₀ → (T m ⊗ d ⟶ f)) (x₀ : ∀ m, I₀ → (T m ⟶ Z)) (y₀ : ∀ m, I₀ → (Z ⟶ T m))
    (x x' : J) (s s' t t' : I₀) (hd : tr (T x) (𝟙 (T x)) ≠ 0)
    (h₂ : x = x' → tr f (x₂ x s ≫ y₂ x s') = if s = s' then 1 else 0)
    (h₀ : x = x' → tr (T x) (x₀ x t ≫ y₀ x t') = if t = t' then 1 else 0) :
    tr f (x₂ x s ≫ (x₀ x t ≫ y₀ x' t') ▷ d ≫ y₂ x' s') =
      if x = x' ∧ s = s' ∧ t = t' then (tr (T x) (𝟙 (T x)))⁻¹ else 0 := by
  by_cases h : x = x'
  · subst h
    obtain ⟨a, ha⟩ := hT x (x₀ x t ≫ y₀ x t')
    have h3 := h₀ rfl
    rw [← ha, map_smul, smul_eq_mul] at h3
    rw [← ha, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, map_smul, smul_eq_mul, h₂ rfl, eq_div_of_mul_eq hd h3]
    by_cases hs : s = s' <;> by_cases ht : t = t' <;> simp [hs, ht]
  · rw [hT' x x' h (x₀ x t ≫ y₀ x' t'), MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero, map_zero, if_neg fun e => h e.1]

end Close

variable [Fintype I₀]
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) (st : J → J → J → Finset I₀)
  (hδ : ∀ a b c i i', i ∈ st a b c → i' ∈ st a b c →
    tr (S b) (B a b c i ≫ B' a b c i') = (if i = i' then 1 else 0) ∧
      tr (S b) (B a b c i' ≫ B' a b c i) = if i = i' then 1 else 0)

include hcyc hB hsep hend horth hdim hδ

/-- **A flip with the places `[2, 0, 1, 3]` undone**, its sign `+`. -/
theorem sum_gp_mul_gn_2013 (e01 e02 e23 e13 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S' j) (𝟙 _) • ∑ i, covec120 S S' D B B' e23 e13 j i ≫
        vec120 S S' D B B' e23 e13 j i =
      𝟙 (S' e13 ⊗ S e23))
    (s t s' t' : I₀) (hs : s ∈ st e13 x e01) (ht : t ∈ st e23 x e02)
    (hs' : s' ∈ st e13 x' e01) (ht' : t' ∈ st e23 x' e02) :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gp e01 e02 j e23 e13 x i t s l *
          (categoryLabelModel tr S B B' hB).gn e01 e02 j e23 e13 x' i t' s' l =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_posWeight_mul_negWeight_eq_tr
      tr A (e := fun j => S' j) (a := S e02) (b := S x) (b' := S x') (c := S e23) (d := S' e13)
      (f := S e01)
    (fun j i => vec120 S S' D B B' e23 e13 j i)
    (fun j i => covec120 S S' D B B' e23 e13 j i)
    (fun j l => vec021 S S' D B B' j e02 e01 l)
    (fun j l => covec021 S S' D B B' j e02 e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB j e02 e01 0 2 1 (by decide)
        (by decide) (by decide))
    (vec021 S S' D B B' e13 x e01 s) (vec012 S S' D B B' e23 x e02 t)
    (covec021 S S' D B B' e13 x' e01 s') (covec012 S S' D B B' e23 x' e02 t')).trans
    (tr_comp_whiskerLeft_comp (tr := tr) (T := fun m => S m) (f := S e01) (d := S' e13)
        (Z := S e23 ⊗ S e02) hend horth
      (fun m i => vec021 S S' D B B' e13 m e01 i)
      (fun m i => covec021 S S' D B B' e13 m e01 i)
      (fun m i => vec012 S S' D B B' e23 m e02 i)
      (fun m i => covec012 S S' D B B' e23 m e02 i)
      x x' s s' t t' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' e13 x e01 (hδ _ _ _ s s' hs (h ▸ hs')) 0 2 1
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e23 x e02 (hδ _ _ _ t t' ht (h ▸ ht')) 0 1 2
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) ((D j).tr_id_eq hcyc).symm ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hW := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x)
        (statesFour i t s l)
    have hV := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x')
        (statesFour i t' s' l)
    rw [if_neg (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · rfl

/-- **A flip with the places `[1, 0, 2, 3]` undone**, its sign `+`. -/
theorem sum_gp_mul_gn_1023 (e01 e02 e23 e13 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 _) • ∑ i, covec102 S S' D B B' j e02 e01 i ≫
        vec102 S S' D B B' j e02 e01 i =
      𝟙 (S e02 ⊗ S' e01))
    (s t s' t' : I₀) (hs : s ∈ st e23 x e02) (ht : t ∈ st e13 x e01)
    (hs' : s' ∈ st e23 x' e02) (ht' : t' ∈ st e13 x' e01) :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gp e01 e02 j e23 e13 x i s t l *
          (categoryLabelModel tr S B B' hB).gn e01 e02 j e23 e13 x' i s' t' l =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_negWeight_mul_posWeight_eq_tr
      tr A (b := fun j => S j) (a := S' e01) (e := S x) (e' := S x') (c := S e02) (d := S e23)
      (f := S e13)
    (fun j i => vec012 S S' D B B' e23 e13 j i)
    (fun j i => covec012 S S' D B B' e23 e13 j i)
    (fun j l => vec102 S S' D B B' j e02 e01 l)
    (fun j l => covec102 S S' D B B' j e02 e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB e23 e13 j 0 1 2 (by decide)
        (by decide) (by decide))
    (vec012 S S' D B B' e23 x e02 s) (vec102 S S' D B B' e13 x e01 t)
    (covec012 S S' D B B' e23 x' e02 s') (covec102 S S' D B B' e13 x' e01 t')).trans
    (tr_comp_whiskerRight_comp (tr := tr) (T := fun m => S m) (f := S e13) (d := S' e01)
        (Z := S e23 ⊗ S e02) hend horth
      (fun m i => vec102 S S' D B B' e13 m e01 i)
      (fun m i => covec102 S S' D B B' e13 m e01 i)
      (fun m i => vec012 S S' D B B' e23 m e02 i)
      (fun m i => covec012 S S' D B B' e23 m e02 i)
      x x' t t' s s' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' e13 x e01 (hδ _ _ _ t t' ht (h ▸ ht')) 1 0 2
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e23 x e02 (hδ _ _ _ s s' hs (h ▸ hs')) 0 1 2
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hW := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x)
        (statesFour i s t l)
    have hV := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x')
        (statesFour i s' t' l)
    rw [if_pos (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · simp only [and_comm]

/-- **A flip with the places `[3, 1, 0, 2]` undone**, its sign `+`. -/
theorem sum_gp_mul_gn_3102 (e01 e02 e23 e13 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S' j) (𝟙 _) • ∑ i, (cornerState S S' D B B' e23 j e02 i 2 1 0).2 ≫
        (cornerState S S' D B B' e23 j e02 i 2 1 0).1 =
      𝟙 (S' e02 ⊗ S' e23))
    (s t s' t' : I₀) (hs : s ∈ st x e02 e01) (ht : t ∈ st e23 e13 x)
    (hs' : s' ∈ st x' e02 e01) (ht' : t' ∈ st e23 e13 x') :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gp e01 e02 x e23 e13 j t i l s *
          (categoryLabelModel tr S B B' hB).gn e01 e02 x' e23 e13 j t' i l s' =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_posWeight_mul_negWeight_eq_tr
      tr A (e := fun j => S' j) (a := S e13) (b := S x) (b' := S x') (c := S' e23) (d := S' e02)
      (f := S' e01)
    (fun j i => (cornerState S S' D B B' e23 j e02 i 2 1 0).1)
    (fun j i => (cornerState S S' D B B' e23 j e02 i 2 1 0).2)
    (fun j l => vec120 S S' D B B' e13 j e01 l)
    (fun j l => covec120 S S' D B B' e13 j e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB e13 j e01 1 2 0 (by decide)
        (by decide) (by decide))
    (vec120 S S' D B B' x e02 e01 s) (vec021 S S' D B B' e23 e13 x t)
    (covec120 S S' D B B' x' e02 e01 s') (covec021 S S' D B B' e23 e13 x' t')).trans
    (tr_comp_whiskerLeft_comp (tr := tr) (T := fun m => S m) (f := S' e01) (d := S' e02)
        (Z := S' e23 ⊗ S e13) hend horth
      (fun m i => vec120 S S' D B B' m e02 e01 i)
      (fun m i => covec120 S S' D B B' m e02 e01 i)
      (fun m i => vec021 S S' D B B' e23 e13 m i)
      (fun m i => covec021 S S' D B B' e23 e13 m i)
      x x' s s' t t' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' x e02 e01 (hδ _ _ _ s s' hs (h ▸ hs')) 1 2 0
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e23 e13 x (hδ _ _ _ t t' ht (h ▸ ht')) 0 2 1
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) ((D j).tr_id_eq hcyc).symm ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hW := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩ (pairsFour e01 e02 x e23 e13 j)
        (statesFour t i l s)
    have hV := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩ (pairsFour e01 e02 x' e23 e13 j)
        (statesFour t' i l s')
    rw [if_neg (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · rfl

/-- **A flip with the places `[1, 0, 2, 3]` undone**, its sign `-`. -/
theorem sum_gn_mul_gp_1023 (e01 e02 e23 e13 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 _) • ∑ i, covec021 S S' D B B' e23 e13 j i ≫
        vec021 S S' D B B' e23 e13 j i =
      𝟙 (S' e23 ⊗ S e13))
    (s t s' t' : I₀) (hs : s ∈ st e23 x e02) (ht : t ∈ st e13 x e01)
    (hs' : s' ∈ st e23 x' e02) (ht' : t' ∈ st e13 x' e01) :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gn e01 e02 j e23 e13 x i s t l *
          (categoryLabelModel tr S B B' hB).gp e01 e02 j e23 e13 x' i s' t' l =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_posWeight_mul_negWeight_eq_tr
      tr A (e := fun j => S j) (a := S e01) (b := S x) (b' := S x') (c := S e13) (d := S' e23)
      (f := S e02)
    (fun j i => vec021 S S' D B B' e23 e13 j i)
    (fun j i => covec021 S S' D B B' e23 e13 j i)
    (fun j l => vec012 S S' D B B' j e02 e01 l)
    (fun j l => covec012 S S' D B B' j e02 e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB j e02 e01 0 1 2 (by decide)
        (by decide) (by decide))
    (vec021 S S' D B B' e23 x e02 s) (vec012 S S' D B B' e13 x e01 t)
    (covec021 S S' D B B' e23 x' e02 s') (covec012 S S' D B B' e13 x' e01 t')).trans
    (tr_comp_whiskerLeft_comp (tr := tr) (T := fun m => S m) (f := S e02) (d := S' e23)
        (Z := S e13 ⊗ S e01) hend horth
      (fun m i => vec021 S S' D B B' e23 m e02 i)
      (fun m i => covec021 S S' D B B' e23 m e02 i)
      (fun m i => vec012 S S' D B B' e13 m e01 i)
      (fun m i => covec012 S S' D B B' e13 m e01 i)
      x x' s s' t t' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' e23 x e02 (hδ _ _ _ s s' hs (h ▸ hs')) 0 2 1
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e13 x e01 (hδ _ _ _ t t' ht (h ▸ ht')) 0 1 2
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) rfl ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hW := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x)
        (statesFour i s t l)
    have hV := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x')
        (statesFour i s' t' l)
    rw [if_pos (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · rfl

/-- **A flip with the places `[2, 0, 1, 3]` undone**, its sign `-`. -/
theorem sum_gn_mul_gp_2013 (e01 e02 e23 e13 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S' j) (𝟙 _) • ∑ i, covec201 S S' D B B' j e02 e01 i ≫
        vec201 S S' D B B' j e02 e01 i =
      𝟙 (S e01 ⊗ S' e02))
    (s t s' t' : I₀) (hs : s ∈ st e13 x e01) (ht : t ∈ st e23 x e02)
    (hs' : s' ∈ st e13 x' e01) (ht' : t' ∈ st e23 x' e02) :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gn e01 e02 j e23 e13 x i t s l *
          (categoryLabelModel tr S B B' hB).gp e01 e02 j e23 e13 x' i t' s' l =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_negWeight_mul_posWeight_eq_tr
      tr A (b := fun j => S' j) (a := S' e02) (e := S x) (e' := S x') (c := S e01) (d := S e13)
      (f := S e23)
    (fun j i => vec102 S S' D B B' e23 e13 j i)
    (fun j i => covec102 S S' D B B' e23 e13 j i)
    (fun j l => vec201 S S' D B B' j e02 e01 l)
    (fun j l => covec201 S S' D B B' j e02 e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB e23 e13 j 1 0 2 (by decide)
        (by decide) (by decide))
    (vec012 S S' D B B' e13 x e01 s) (vec102 S S' D B B' e23 x e02 t)
    (covec012 S S' D B B' e13 x' e01 s') (covec102 S S' D B B' e23 x' e02 t')).trans
    (tr_comp_whiskerRight_comp (tr := tr) (T := fun m => S m) (f := S e23) (d := S' e02)
        (Z := S e13 ⊗ S e01) hend horth
      (fun m i => vec102 S S' D B B' e23 m e02 i)
      (fun m i => covec102 S S' D B B' e23 m e02 i)
      (fun m i => vec012 S S' D B B' e13 m e01 i)
      (fun m i => covec012 S S' D B B' e13 m e01 i)
      x x' t t' s s' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' e23 x e02 (hδ _ _ _ t t' ht (h ▸ ht')) 1 0 2
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e13 x e01 (hδ _ _ _ s s' hs (h ▸ hs')) 0 1 2
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) ((D j).tr_id_eq hcyc).symm ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hW := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x)
        (statesFour i t s l)
    have hV := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩ (pairsFour e01 e02 j e23 e13 x')
        (statesFour i t' s' l)
    rw [if_neg (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · simp only [and_comm]

/-- **A flip with the places `[3, 0, 1, 2]` undone**, its sign `-`. -/
theorem sum_gn_mul_gp_3012 (e01 e12 e23 e03 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S' j) (𝟙 _) • ∑ i, (cornerState S S' D B B' e23 j e12 i 2 1 0).2 ≫
        (cornerState S S' D B B' e23 j e12 i 2 1 0).1 =
      𝟙 (S' e12 ⊗ S' e23))
    (s t s' t' : I₀) (hs : s ∈ st e12 x e01) (ht : t ∈ st e23 e03 x)
    (hs' : s' ∈ st e12 x' e01) (ht' : t' ∈ st e23 e03 x') :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gn e01 x e12 e23 j e03 i t l s *
          (categoryLabelModel tr S B B' hB).gp e01 x' e12 e23 j e03 i t' l s' =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_posWeight_mul_negWeight_eq_tr
      tr A (e := fun j => S' j) (a := S e03) (b := S x) (b' := S x') (c := S' e23) (d := S' e12)
      (f := S e01)
    (fun j i => (cornerState S S' D B B' e23 j e12 i 2 1 0).1)
    (fun j i => (cornerState S S' D B B' e23 j e12 i 2 1 0).2)
    (fun j l => vec021 S S' D B B' j e03 e01 l)
    (fun j l => covec021 S S' D B B' j e03 e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB j e03 e01 0 2 1 (by decide)
        (by decide) (by decide))
    (vec021 S S' D B B' e12 x e01 s) (vec021 S S' D B B' e23 e03 x t)
    (covec021 S S' D B B' e12 x' e01 s') (covec021 S S' D B B' e23 e03 x' t')).trans
    (tr_comp_whiskerLeft_comp (tr := tr) (T := fun m => S m) (f := S e01) (d := S' e12)
        (Z := S' e23 ⊗ S e03) hend horth
      (fun m i => vec021 S S' D B B' e12 m e01 i)
      (fun m i => covec021 S S' D B B' e12 m e01 i)
      (fun m i => vec021 S S' D B B' e23 e03 m i)
      (fun m i => covec021 S S' D B B' e23 e03 m i)
      x x' s s' t t' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' e12 x e01 (hδ _ _ _ s s' hs (h ▸ hs')) 0 2 1
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e23 e03 x (hδ _ _ _ t t' ht (h ▸ ht')) 0 2 1
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) ((D j).tr_id_eq hcyc).symm ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    have hW := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩ (pairsFour e01 x e12 e23 j e03)
        (statesFour i t l s)
    have hV := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩ (pairsFour e01 x' e12 e23 j e03)
        (statesFour i t' l s')
    rw [if_pos (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · rfl

/-- **A flip with the places `[0, 1, 3, 2]` undone**, its sign `+`. -/
theorem sum_gp_mul_gn_0132 (e01 e02 e23 e13 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 _) • ∑ i, covec012 S S' D B B' e13 j e01 i ≫
        vec012 S S' D B B' e13 j e01 i =
      𝟙 (S e13 ⊗ S e01))
    (s t s' t' : I₀) (hs : s ∈ st e23 e13 x) (ht : t ∈ st x e02 e01)
    (hs' : s' ∈ st e23 e13 x') (ht' : t' ∈ st x' e02 e01) :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gp e01 e02 x e23 e13 j s i l t *
          (categoryLabelModel tr S B B' hB).gn e01 e02 x' e23 e13 j s' i l t' =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_negWeight_mul_posWeight_eq_tr
      tr A (b := fun j => S j) (a := S e01) (e := S x) (e' := S x') (c := S e13) (d := S' e23)
      (f := S e02)
    (fun j i => vec021 S S' D B B' e23 j e02 i)
    (fun j i => covec021 S S' D B B' e23 j e02 i)
    (fun j l => vec012 S S' D B B' e13 j e01 l)
    (fun j l => covec012 S S' D B B' e13 j e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB e23 j e02 0 2 1 (by decide)
        (by decide) (by decide))
    (vec021 S S' D B B' e23 e13 x s) (vec012 S S' D B B' x e02 e01 t)
    (covec021 S S' D B B' e23 e13 x' s') (covec012 S S' D B B' x' e02 e01 t')).trans
    (tr_comp_whiskerRight_comp (tr := tr) (T := fun m => S m) (f := S e02) (d := S e01)
        (Z := S' e23 ⊗ S e13) hend horth
      (fun m i => vec012 S S' D B B' m e02 e01 i)
      (fun m i => covec012 S S' D B B' m e02 e01 i)
      (fun m i => vec021 S S' D B B' e23 e13 m i)
      (fun m i => covec021 S S' D B B' e23 e13 m i)
      x x' t t' s s' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' x e02 e01 (hδ _ _ _ t t' ht (h ▸ ht')) 0 1 2
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e23 e13 x (hδ _ _ _ s s' hs (h ▸ hs')) 0 2 1
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hW := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (pairsFour e01 e02 x e23 e13 j)
        (statesFour s i l t)
    have hV := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (pairsFour e01 e02 x' e23 e13 j)
        (statesFour s' i l t')
    rw [if_pos (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · simp only [and_comm]

/-- **A flip with the places `[0, 1, 2, 3]` undone**, its sign `-`. -/
theorem sum_gn_mul_gp_0123 (e01 e12 e23 e03 x x' : J) (A : Finset J)
    (hcompl : ∑ j ∈ A, tr (S j) (𝟙 _) • ∑ i, covec012 S S' D B B' e12 j e01 i ≫
        vec012 S S' D B B' e12 j e01 i =
      𝟙 (S e12 ⊗ S e01))
    (s t s' t' : I₀) (hs : s ∈ st e23 x e12) (ht : t ∈ st x e03 e01)
    (hs' : s' ∈ st e23 x' e12) (ht' : t' ∈ st x' e03 e01) :
    ∑ j ∈ A, tr (S j) (𝟙 _) * ∑ i, ∑ l,
        (categoryLabelModel tr S B B' hB).gn e01 j e12 e23 x e03 s i t l *
          (categoryLabelModel tr S B B' hB).gp e01 j e12 e23 x' e03 s' i t' l =
      if x = x' ∧ s = s' ∧ t = t' then (tr (S x) (𝟙 _))⁻¹ else 0 := by
  refine (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((StateSum.sum_negWeight_mul_posWeight_eq_tr
      tr A (b := fun j => S j) (a := S e01) (e := S x) (e' := S x') (c := S e12) (d := S e23)
      (f := S e03)
    (fun j i => vec012 S S' D B B' e23 e03 j i)
    (fun j i => covec012 S S' D B B' e23 e03 j i)
    (fun j l => vec012 S S' D B B' e12 j e01 l)
    (fun j l => covec012 S S' D B B' e12 j e01 l)
    hcompl (fun j _ => isDualPair_cornerState S S' D B B' hcyc hB e23 e03 j 0 1 2 (by decide)
        (by decide) (by decide))
    (vec012 S S' D B B' e23 x e12 s) (vec012 S S' D B B' x e03 e01 t)
    (covec012 S S' D B B' e23 x' e12 s') (covec012 S S' D B B' x' e03 e01 t')).trans
    (tr_comp_whiskerRight_comp (tr := tr) (T := fun m => S m) (f := S e03) (d := S e01)
        (Z := S e23 ⊗ S e12) hend horth
      (fun m i => vec012 S S' D B B' m e03 e01 i)
      (fun m i => covec012 S S' D B B' m e03 e01 i)
      (fun m i => vec012 S S' D B B' e23 m e12 i)
      (fun m i => covec012 S S' D B B' e23 m e12 i)
      x x' t t' s s' (hdim x)
      (fun h => tr_cornerState hcyc S S' D B B' x e03 e01 (hδ _ _ _ t t' ht (h ▸ ht')) 0 1 2
          (by decide) (by decide) (by decide))
      (fun h => tr_cornerState hcyc S S' D B B' e23 x e12 (hδ _ _ _ s s' hs (h ▸ hs')) 0 1 2
          (by decide) (by decide) (by decide))))).trans ?_
  · refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    have hW := negWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (pairsFour e01 j e12 e23 x e03)
        (statesFour s i t l)
    have hV := posWeight_labelledState S S' D B B' hcyc hB hsep
        ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩ (pairsFour e01 j e12 e23 x' e03)
        (statesFour s' i t' l)
    rw [if_neg (by decide)] at hW hV
    dsimp only [pairsFour, statesFour, Matrix.cons_val] at hW hV
    refine (congrArg₂ (· * ·) hW.symm hV.symm).trans ?_
    with_unfolding_all rfl
  · simp only [and_comm]


end StateSum
