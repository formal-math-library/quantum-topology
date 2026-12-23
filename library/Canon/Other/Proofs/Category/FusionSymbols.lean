import Mathlib.CategoryTheory.Monoidal.Linear
import Canon.Other.Proofs.Category.GradedVect

/-!
# Semisimple monoidal categories from 6j-symbols

A multiplicity-free fusion rule on a set `L` of simple objects together with scalars (6j-symbols,
also called F-symbols) satisfying the pentagon and unit equations defines a `k`-linear semisimple
monoidal category, whose underlying category is that of finite-dimensional `L`-graded spaces.
-/

namespace Canon

open CategoryTheory MonoidalCategory

universe v u

open scoped Classical in
/-- Multiplicity-free 6j-symbols over `k` on a set `L` of simple objects. The spaces of morphisms
from a simple object to a product of two are zero or one-dimensional, as for representations of
`sl₂`, so that after a choice of basis vectors a 6j-symbol is a scalar. The data are a unit, for
each pair `x, y` the finite set of simple summands of `x ⊗ y`, and the matrix entries of the
associativity isomorphisms. The entry `F x y z w p q` is the coefficient from the copy of `w`
in `(x ⊗ y) ⊗ z` through the summand `p` of `x ⊗ y` to its copy in `x ⊗ (y ⊗ z)` through the
summand `q` of `y ⊗ z`. These are subject to invertibility, the unit equation and the pentagon
equation.



-/
structure FusionSymbols (k : Type v) [CommRing k] (L : Type u) where
  /-- The unit simple object. -/
  unit : L
  /-- The simple summands of the product of two simple objects. -/
  fusion : L → L → Finset L
  unit_fusion : ∀ x, fusion unit x = {x}
  fusion_unit : ∀ x, fusion x unit = {x}
  /-- The 6j-symbols, in the order `x y z w p q`. -/
  F : L → L → L → L → L → L → k
  F_eq_zero : ∀ x y z w p q,
    ¬(p ∈ fusion x y ∧ w ∈ fusion p z ∧ q ∈ fusion y z ∧ w ∈ fusion x q) → F x y z w p q = 0
  F_unit : ∀ x z w, w ∈ fusion x z → F x unit z w x z = 1
  exists_inverse : ∀ x y z w, ∃ G : L → L → k,
    (∀ p p', p ∈ fusion x y → w ∈ fusion p z → p' ∈ fusion x y → w ∈ fusion p' z →
      ∑ q ∈ fusion y z, F x y z w p q * G q p' = if p = p' then 1 else 0) ∧
    ∀ q q', q ∈ fusion y z → w ∈ fusion x q → q' ∈ fusion y z → w ∈ fusion x q' →
      ∑ p ∈ fusion x y, G q p * F x y z w p q' = if q = q' then 1 else 0
  pentagon : ∀ x y z u w p r t s,
    F p z u w r t * F x y t w p s
      = ∑ q ∈ fusion y z, F x y z r p q * F x q u w r s * F y z u s q t

namespace FusionSymbols

variable {k : Type v} [CommRing k] {L : Type u} (S : FusionSymbols k L)

open GradedVect

/-- The entries of the inverse associativity matrices, in the order `x y z w q p`. -/
noncomputable def Finv (x y z w : L) : L → L → k :=
  (S.exists_inverse x y z w).choose

open scoped Classical in
theorem sum_F_mul_Finv {x y z w p p' : L} (hp : p ∈ S.fusion x y) (hw : w ∈ S.fusion p z)
    (hp' : p' ∈ S.fusion x y) (hw' : w ∈ S.fusion p' z) :
    ∑ q ∈ S.fusion y z, S.F x y z w p q * S.Finv x y z w q p' = if p = p' then 1 else 0 :=
  (S.exists_inverse x y z w).choose_spec.1 p p' hp hw hp' hw'

open scoped Classical in
theorem sum_Finv_mul_F {x y z w q q' : L} (hq : q ∈ S.fusion y z) (hw : w ∈ S.fusion x q)
    (hq' : q' ∈ S.fusion y z) (hw' : w ∈ S.fusion x q') :
    ∑ p ∈ S.fusion x y, S.Finv x y z w q p * S.F x y z w p q' = if q = q' then 1 else 0 :=
  (S.exists_inverse x y z w).choose_spec.2 q q' hq hw hq' hw'

/-- The tensor product of based graded spaces: a basis vector is a pair of basis vectors together
with a summand of the product of their degrees, which is its degree. -/
abbrev tensor (X Y : GradedVect k L) : GradedVect k L :=
  ⟨Σ a : X.Index × Y.Index, {z // z ∈ S.fusion (X.degree a.1) (Y.degree a.2)}, fun a => a.2.1⟩

variable {S}

theorem tensor_index_ext {X Y : GradedVect k L} {a b : (S.tensor X Y).Index} :
    a = b ↔ a.1.1 = b.1.1 ∧ a.1.2 = b.1.2 ∧ a.2.1 = b.2.1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl⟩, ?_⟩
  obtain ⟨⟨s, t⟩, z, hz⟩ := a
  obtain ⟨⟨s', t'⟩, z', hz'⟩ := b
  rintro ⟨h₁, h₂, h₃⟩
  cases h₁
  cases h₂
  cases h₃
  rfl

theorem sum_tensor_index {X Y : GradedVect k L} {M : Type*} [AddCommMonoid M]
    (f : X.Index → Y.Index → L → M) :
    ∑ a : (S.tensor X Y).Index, f a.1.1 a.1.2 a.2.1 =
      ∑ s, ∑ t, ∑ z ∈ S.fusion (X.degree s) (Y.degree t), f s t z := by
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_coe_sort _ (f s t)

open scoped Classical in
theorem matrix_id_tensor {X Y : GradedVect k L} (a b : (S.tensor X Y).Index) :
    matrix (𝟙 (S.tensor X Y)) a b =
      if a.1.1 = b.1.1 ∧ a.1.2 = b.1.2 ∧ a.2.1 = b.2.1 then (1 : k) else 0 := by
  rw [matrix_id_apply]
  by_cases h : a = b
  · rw [if_pos h, if_pos (tensor_index_ext.1 h)]
  · rw [if_neg h, if_neg fun e => h (tensor_index_ext.2 e)]

variable (S)

open scoped Classical in
/-- The tensor product of morphisms: it preserves the summand. -/
noncomputable def tensorMap {X X' Y Y' : GradedVect k L} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensor X Y ⟶ S.tensor X' Y' :=
  homMk (fun a b => if a.2.1 = b.2.1 then matrix f a.1.1 b.1.1 * matrix g a.1.2 b.1.2 else 0)
    fun _ _ h => if_neg h

open scoped Classical in
theorem tensorMap_id (X Y : GradedVect k L) : S.tensorMap (𝟙 X) (𝟙 Y) = 𝟙 (S.tensor X Y) := by
  ext a b
  simp only [tensorMap, matrix_homMk, matrix_id_tensor, matrix_id, Matrix.one_apply]
  by_cases h₁ : a.1.1 = b.1.1 <;> by_cases h₂ : a.1.2 = b.1.2 <;>
    by_cases h₃ : a.2.1 = b.2.1 <;> simp [h₁, h₂, h₃]

open scoped Classical in
theorem tensorMap_comp {X X' X'' Y Y' Y'' : GradedVect k L} (f : X ⟶ X') (g : Y ⟶ Y')
    (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    S.tensorMap f g ≫ S.tensorMap f' g' = S.tensorMap (f ≫ f') (g ≫ g') := by
  ext a c
  simp only [tensorMap, matrix_comp, matrix_homMk, Matrix.mul_apply]
  rw [sum_tensor_index (S := S) (fun s t z =>
    (if a.2.1 = z then matrix f a.1.1 s * matrix g a.1.2 t else 0) *
      (if z = c.2.1 then matrix f' s c.1.1 * matrix g' t c.1.2 else 0))]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq]
  rw [Finset.sum_mul_sum]
  by_cases hac : a.2.1 = c.2.1
  · rw [if_pos hac]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hs : matrix f a.1.1 s = 0
    · simp [hs]
    by_cases ht : matrix g a.1.2 t = 0
    · simp [ht]
    rw [if_pos hac, if_pos]
    · ring
    · rw [← degree_eq_of_matrix_ne_zero f hs, ← degree_eq_of_matrix_ne_zero g ht]
      exact a.2.2
  · simp [hac]

theorem tensorMap_zero_left {X X' Y Y' : GradedVect k L} (g : Y ⟶ Y') :
    S.tensorMap (0 : X ⟶ X') g = 0 := by
  ext a b
  simp [tensorMap]

theorem tensorMap_zero_right {X X' Y Y' : GradedVect k L} (f : X ⟶ X') :
    S.tensorMap f (0 : Y ⟶ Y') = 0 := by
  ext a b
  simp [tensorMap]

theorem tensorMap_add_left {X X' Y Y' : GradedVect k L} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorMap (f + f') g = S.tensorMap f g + S.tensorMap f' g := by
  ext a b
  simp only [tensorMap, matrix_add, Matrix.add_apply, matrix_homMk]
  split_ifs <;> simp [add_mul]

theorem tensorMap_add_right {X X' Y Y' : GradedVect k L} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    S.tensorMap f (g + g') = S.tensorMap f g + S.tensorMap f g' := by
  ext a b
  simp only [tensorMap, matrix_add, Matrix.add_apply, matrix_homMk]
  split_ifs <;> simp [mul_add]

theorem tensorMap_smul_left {X X' Y Y' : GradedVect k L} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorMap (c • f) g = c • S.tensorMap f g := by
  ext a b
  simp only [tensorMap, matrix_smul, Matrix.smul_apply, matrix_homMk, smul_eq_mul]
  split_ifs <;> simp [mul_assoc]

theorem tensorMap_smul_right {X X' Y Y' : GradedVect k L} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorMap f (c • g) = c • S.tensorMap f g := by
  ext a b
  simp only [tensorMap, matrix_smul, Matrix.smul_apply, matrix_homMk, smul_eq_mul]
  split_ifs <;> simp [mul_left_comm]

open scoped Classical in
/-- The associativity morphism, with the 6j-symbols as matrix entries. -/
noncomputable def associatorHom (X Y Z : GradedVect k L) :
    S.tensor (S.tensor X Y) Z ⟶ S.tensor X (S.tensor Y Z) :=
  homMk
    (fun a b =>
      if a.1.1.1.1 = b.1.1 ∧ a.1.1.1.2 = b.1.2.1.1 ∧ a.1.2 = b.1.2.1.2 ∧ a.2.1 = b.2.1 then
        S.F (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) (Z.degree a.1.2) a.2.1 a.1.1.2.1 b.1.2.2.1
      else 0)
    fun _ _ h => if_neg fun e => h e.2.2.2

open scoped Classical in
/-- The inverse of the associativity morphism. -/
noncomputable def associatorInv (X Y Z : GradedVect k L) :
    S.tensor X (S.tensor Y Z) ⟶ S.tensor (S.tensor X Y) Z :=
  homMk
    (fun b a =>
      if a.1.1.1.1 = b.1.1 ∧ a.1.1.1.2 = b.1.2.1.1 ∧ a.1.2 = b.1.2.1.2 ∧ a.2.1 = b.2.1 then
        S.Finv (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) (Z.degree a.1.2) a.2.1
          b.1.2.2.1 a.1.1.2.1
      else 0)
    fun _ _ h => if_neg fun e => h e.2.2.2.symm

theorem sum_left_bracket {X Y Z : GradedVect k L} {M : Type*} [AddCommMonoid M]
    (f : X.Index → Y.Index → Z.Index → L → L → M) :
    ∑ a : (S.tensor (S.tensor X Y) Z).Index, f a.1.1.1.1 a.1.1.1.2 a.1.2 a.1.1.2.1 a.2.1 =
      ∑ s, ∑ t, ∑ p ∈ S.fusion (X.degree s) (Y.degree t), ∑ r,
        ∑ w ∈ S.fusion p (Z.degree r), f s t r p w := by
  refine (sum_tensor_index (S := S) (X := S.tensor X Y)
    fun c r w => f c.1.1 c.1.2 r c.2.1 w).trans ?_
  exact sum_tensor_index (S := S) fun s t p =>
    ∑ r, ∑ w ∈ S.fusion p (Z.degree r), f s t r p w

theorem sum_right_bracket {X Y Z : GradedVect k L} {M : Type*} [AddCommMonoid M]
    (f : X.Index → Y.Index → Z.Index → L → L → M) :
    ∑ b : (S.tensor X (S.tensor Y Z)).Index, f b.1.1 b.1.2.1.1 b.1.2.1.2 b.1.2.2.1 b.2.1 =
      ∑ s, ∑ t, ∑ r, ∑ q ∈ S.fusion (Y.degree t) (Z.degree r),
        ∑ w ∈ S.fusion (X.degree s) q, f s t r q w := by
  refine (sum_tensor_index (S := S) (Y := S.tensor Y Z)
    fun s c w => f s c.1.1 c.1.2 c.2.1 w).trans ?_
  exact Finset.sum_congr rfl fun s _ => sum_tensor_index (S := S) fun t r q =>
    ∑ w ∈ S.fusion (X.degree s) q, f s t r q w

open scoped Classical in
/-- A sum over bases of the right bracketing in which all but the intermediate summand are
fixed. -/
theorem sum_right_collapse {X Y Z : GradedVect k L} {M : Type*} [AddCommMonoid M] (s : X.Index)
    (t : Y.Index) (r : Z.Index) (w : L) (f : L → M)
    (hf : ∀ q, w ∉ S.fusion (X.degree s) q → f q = 0) :
    (∑ b : (S.tensor X (S.tensor Y Z)).Index,
      if s = b.1.1 ∧ t = b.1.2.1.1 ∧ r = b.1.2.1.2 ∧ w = b.2.1 then f b.1.2.2.1 else 0) =
      ∑ q ∈ S.fusion (Y.degree t) (Z.degree r), f q := by
  rw [S.sum_right_bracket (fun bs bt br bq bw =>
    if s = bs ∧ t = bt ∧ r = br ∧ w = bw then f bq else 0)]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hw
  · rfl
  · exact (hf q hw).symm

open scoped Classical in
/-- A sum over bases of the left bracketing in which all but the intermediate summand are
fixed. -/
theorem sum_left_collapse {X Y Z : GradedVect k L} {M : Type*} [AddCommMonoid M] (s : X.Index)
    (t : Y.Index) (r : Z.Index) (w : L) (f : L → M)
    (hf : ∀ p, w ∉ S.fusion p (Z.degree r) → f p = 0) :
    (∑ a : (S.tensor (S.tensor X Y) Z).Index,
      if a.1.1.1.1 = s ∧ a.1.1.1.2 = t ∧ a.1.2 = r ∧ a.2.1 = w then f a.1.1.2.1 else 0) =
      ∑ p ∈ S.fusion (X.degree s) (Y.degree t), f p := by
  rw [S.sum_left_bracket (fun as at' ar ap aw =>
    if as = s ∧ at' = t ∧ ar = r ∧ aw = w then f ap else 0)]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hw
  · rfl
  · exact (hf p hw).symm

open scoped Classical in
/-- A sum over bases of `(W ⊗ (X ⊗ Y)) ⊗ Z` in which all but the innermost summand are fixed. -/
theorem sum_middle_collapse {W X Y Z : GradedVect k L} {M : Type*} [AddCommMonoid M]
    (s : W.Index) (t : X.Index) (v : Y.Index) (r : L) (u : Z.Index) (w : L) (f : L → M)
    (hw : w ∈ S.fusion r (Z.degree u)) (hf : ∀ q, r ∉ S.fusion (W.degree s) q → f q = 0) :
    (∑ m : (S.tensor (S.tensor W (S.tensor X Y)) Z).Index,
      if m.1.1.1.1 = s ∧ m.1.1.1.2.1.1 = t ∧ m.1.1.1.2.1.2 = v ∧ m.1.1.2.1 = r ∧
          m.1.2 = u ∧ m.2.1 = w then f m.1.1.1.2.2.1 else 0) =
      ∑ q ∈ S.fusion (X.degree t) (Y.degree v), f q := by
  refine (sum_tensor_index (S := S) (X := S.tensor W (S.tensor X Y)) fun c mu mw =>
    if c.1.1 = s ∧ c.1.2.1.1 = t ∧ c.1.2.1.2 = v ∧ c.2.1 = r ∧ mu = u ∧ mw = w
      then f c.1.2.2.1 else 0).trans ?_
  rw [S.sum_right_bracket (fun ms mt mv mq mr => ∑ mu, ∑ mw ∈ S.fusion mr (Z.degree mu),
    if ms = s ∧ mt = t ∧ mv = v ∧ mr = r ∧ mu = u ∧ mw = w then f mq else 0)]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, if_pos hw]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hr
  · rfl
  · exact (hf q hr).symm

open scoped Classical in
theorem associatorHom_inv (X Y Z : GradedVect k L) :
    S.associatorHom X Y Z ≫ S.associatorInv X Y Z = 𝟙 _ := by
  ext a c
  simp only [matrix_comp, Matrix.mul_apply, associatorHom, associatorInv, matrix_homMk]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_right_collapse a.1.1.1.1 a.1.1.1.2 a.1.2 a.2.1
      (fun q => S.F (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) (Z.degree a.1.2) a.2.1 a.1.1.2.1 q *
        if c.1.1.1.1 = a.1.1.1.1 ∧ c.1.1.1.2 = a.1.1.1.2 ∧ c.1.2 = a.1.2 ∧ c.2.1 = a.2.1 then
          S.Finv (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) (Z.degree a.1.2) a.2.1 q c.1.1.2.1
        else 0)
      fun q hq => by rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.2), zero_mul]).trans ?_)
  · split_ifs <;> simp_all
  · by_cases h : c.1.1.1.1 = a.1.1.1.1 ∧ c.1.1.1.2 = a.1.1.1.2 ∧ c.1.2 = a.1.2 ∧ c.2.1 = a.2.1
    · obtain ⟨e₁, e₂, e₃, e₄⟩ := h
      simp only [e₁, e₂, e₃, e₄, and_self, if_true]
      rw [S.sum_F_mul_Finv a.1.1.2.2 a.2.2 (by simpa only [e₁, e₂] using c.1.1.2.2)
        (by simpa only [e₃, e₄] using c.2.2)]
      by_cases hpp : a.1.1.2.1 = c.1.1.2.1
      · have : a = c :=
          tensor_index_ext.2 ⟨tensor_index_ext.2 ⟨e₁.symm, e₂.symm, hpp⟩, e₃.symm, e₄.symm⟩
        rw [if_pos hpp, matrix_id_apply, if_pos this]
      · rw [if_neg hpp]
        rw [matrix_id_apply, if_neg fun e => hpp (congrArg (fun i => i.1.1.2.1) e)]
    · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
      rw [matrix_id_apply, if_neg]
      rintro rfl
      exact h ⟨rfl, rfl, rfl, rfl⟩

open scoped Classical in
theorem associatorInv_hom (X Y Z : GradedVect k L) :
    S.associatorInv X Y Z ≫ S.associatorHom X Y Z = 𝟙 _ := by
  ext b c
  simp only [matrix_comp, Matrix.mul_apply, associatorHom, associatorInv, matrix_homMk]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_left_collapse b.1.1 b.1.2.1.1 b.1.2.1.2 b.2.1
      (fun p => if b.1.1 = c.1.1 ∧ b.1.2.1.1 = c.1.2.1.1 ∧ b.1.2.1.2 = c.1.2.1.2 ∧ b.2.1 = c.2.1
        then S.Finv (X.degree b.1.1) (Y.degree b.1.2.1.1) (Z.degree b.1.2.1.2) b.2.1 b.1.2.2.1 p *
          S.F (X.degree b.1.1) (Y.degree b.1.2.1.1) (Z.degree b.1.2.1.2) b.2.1 p c.1.2.2.1
        else 0)
      fun p hp => by rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hp e.2.1), mul_zero, ite_self]).trans
        ?_)
  · split_ifs <;> simp_all
  · by_cases h : b.1.1 = c.1.1 ∧ b.1.2.1.1 = c.1.2.1.1 ∧ b.1.2.1.2 = c.1.2.1.2 ∧ b.2.1 = c.2.1
    · simp only [if_pos h]
      obtain ⟨e₁, e₂, e₃, e₄⟩ := h
      rw [S.sum_Finv_mul_F b.1.2.2.2 b.2.2 (by simpa only [← e₂, ← e₃] using c.1.2.2.2)
        (by simpa only [← e₁, ← e₄] using c.2.2)]
      by_cases hqq : b.1.2.2.1 = c.1.2.2.1
      · have : b = c := tensor_index_ext.2 ⟨e₁, tensor_index_ext.2 ⟨e₂, e₃, hqq⟩, e₄⟩
        rw [if_pos hqq, matrix_id_apply, if_pos this]
      · rw [if_neg hqq]
        rw [matrix_id_apply, if_neg fun e => hqq (congrArg (fun i => i.1.2.2.1) e)]
    · simp only [if_neg h, Finset.sum_const_zero]
      rw [matrix_id_apply, if_neg]
      rintro rfl
      exact h ⟨rfl, rfl, rfl, rfl⟩

open scoped Classical in
theorem associatorHom_naturality {X X' Y Y' Z Z' : GradedVect k L} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    S.tensorMap (S.tensorMap f g) h ≫ S.associatorHom X' Y' Z' =
      S.associatorHom X Y Z ≫ S.tensorMap f (S.tensorMap g h) := by
  ext a b
  simp only [matrix_comp, Matrix.mul_apply, tensorMap, associatorHom, matrix_homMk]
  have key : ∀ p,
      matrix f a.1.1.1.1 b.1.1 * matrix g a.1.1.1.2 b.1.2.1.1 * matrix h a.1.2 b.1.2.1.2 *
          S.F (X'.degree b.1.1) (Y'.degree b.1.2.1.1) (Z'.degree b.1.2.1.2) b.2.1 p b.1.2.2.1 =
        matrix f a.1.1.1.1 b.1.1 * matrix g a.1.1.1.2 b.1.2.1.1 * matrix h a.1.2 b.1.2.1.2 *
          S.F (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) (Z.degree a.1.2) b.2.1 p b.1.2.2.1 := by
    intro p
    by_cases h1 : matrix f a.1.1.1.1 b.1.1 = 0
    · simp [h1]
    by_cases h2 : matrix g a.1.1.1.2 b.1.2.1.1 = 0
    · simp [h2]
    by_cases h3 : matrix h a.1.2 b.1.2.1.2 = 0
    · simp [h3]
    rw [degree_eq_of_matrix_ne_zero f h1, degree_eq_of_matrix_ne_zero g h2,
      degree_eq_of_matrix_ne_zero h h3]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_left_collapse b.1.1 b.1.2.1.1 b.1.2.1.2 b.2.1
      (fun p => if a.2.1 = b.2.1 ∧ a.1.1.2.1 = p then
        matrix f a.1.1.1.1 b.1.1 * matrix g a.1.1.1.2 b.1.2.1.1 * matrix h a.1.2 b.1.2.1.2 *
          S.F (X'.degree b.1.1) (Y'.degree b.1.2.1.1) (Z'.degree b.1.2.1.2) b.2.1 p b.1.2.2.1
        else 0)
      fun p hp => by rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hp e.2.1), mul_zero, ite_self]).trans
      (Eq.trans ?_ (Eq.trans (S.sum_right_collapse a.1.1.1.1 a.1.1.1.2 a.1.2 a.2.1
      (fun q => if a.2.1 = b.2.1 ∧ q = b.1.2.2.1 then
        matrix f a.1.1.1.1 b.1.1 * matrix g a.1.1.1.2 b.1.2.1.1 * matrix h a.1.2 b.1.2.1.2 *
          S.F (X.degree a.1.1.1.1) (Y.degree a.1.1.1.2) (Z.degree a.1.2) a.2.1 a.1.1.2.1 q
        else 0)
      fun q hq => by rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.2), mul_zero, ite_self]).symm
      (Finset.sum_congr rfl fun j _ => ?_))))
  · split_ifs <;> simp_all
  · by_cases hw : a.2.1 = b.2.1
    · simp only [hw, true_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
      rw [key]
      split_ifs with hp hq hq
      · rfl
      · rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.1), mul_zero]
      · rw [← key, S.F_eq_zero _ _ _ _ _ _ (fun e => hp e.1), mul_zero]
      · rfl
    · simp [hw]
  · split_ifs <;> simp_all; ring

open scoped Classical in
theorem associatorHom_tail {W X Y Z : GradedVect k L}
    (m : (S.tensor (S.tensor W (S.tensor X Y)) Z).Index)
    (b : (S.tensor W (S.tensor X (S.tensor Y Z))).Index) :
    matrix (S.associatorHom W (S.tensor X Y) Z ≫ S.tensorMap (𝟙 W) (S.associatorHom X Y Z)) m b =
      if m.1.1.1.1 = b.1.1 ∧ m.1.1.1.2.1.1 = b.1.2.1.1 ∧ m.1.1.1.2.1.2 = b.1.2.1.2.1.1 ∧
          m.1.2 = b.1.2.1.2.1.2 ∧ m.2.1 = b.2.1 then
        S.F (W.degree m.1.1.1.1) m.1.1.1.2.2.1 (Z.degree m.1.2) m.2.1 m.1.1.2.1 b.1.2.2.1 *
          S.F (X.degree m.1.1.1.2.1.1) (Y.degree m.1.1.1.2.1.2) (Z.degree m.1.2) b.1.2.2.1
            m.1.1.1.2.2.1 b.1.2.1.2.2.1
      else 0 := by
  simp only [matrix_comp, Matrix.mul_apply, tensorMap, associatorHom, matrix_homMk, matrix_id_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_right_collapse m.1.1.1.1 m.1.1.1.2 m.1.2 m.2.1
      (fun q => if q = b.1.2.2.1 then
        if m.1.1.1.1 = b.1.1 ∧ m.1.1.1.2.1.1 = b.1.2.1.1 ∧ m.1.1.1.2.1.2 = b.1.2.1.2.1.1 ∧
            m.1.2 = b.1.2.1.2.1.2 ∧ m.2.1 = b.2.1 then
          S.F (W.degree m.1.1.1.1) m.1.1.1.2.2.1 (Z.degree m.1.2) m.2.1 m.1.1.2.1 q *
            S.F (X.degree m.1.1.1.2.1.1) (Y.degree m.1.1.1.2.1.2) (Z.degree m.1.2) q
              m.1.1.1.2.2.1 b.1.2.1.2.2.1
        else 0 else 0)
      fun q hq => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.2), zero_mul, ite_self, ite_self]).trans ?_)
  · simp only [ite_mul, mul_ite, one_mul, mul_zero, zero_mul, ← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind [tensor_index_ext]
    · intro h
      grind [tensor_index_ext]
  · rw [Finset.sum_ite_eq']
    split_ifs with h₁ h₂ <;> try rfl
    rw [S.F_eq_zero _ _ _ _ _ _ (fun e => h₁ e.2.2.1), zero_mul]

open scoped Classical in
theorem associatorHom_pentagon (W X Y Z : GradedVect k L) :
    S.tensorMap (S.associatorHom W X Y) (𝟙 Z) ≫ S.associatorHom W (S.tensor X Y) Z ≫
        S.tensorMap (𝟙 W) (S.associatorHom X Y Z) =
      S.associatorHom (S.tensor W X) Y Z ≫ S.associatorHom W X (S.tensor Y Z) := by
  ext a b
  rw [matrix_comp, Matrix.mul_apply]
  simp only [associatorHom_tail]
  simp only [matrix_comp, Matrix.mul_apply, tensorMap, associatorHom, matrix_homMk, matrix_id_apply]
  let x := W.degree a.1.1.1.1.1.1
  let y := X.degree a.1.1.1.1.1.2
  let z := Y.degree a.1.1.1.2
  let u := Z.degree a.1.2
  let same : Prop := a.1.1.1.1.1.1 = b.1.1 ∧ a.1.1.1.1.1.2 = b.1.2.1.1 ∧
    a.1.1.1.2 = b.1.2.1.2.1.1 ∧ a.1.2 = b.1.2.1.2.1.2 ∧ a.2.1 = b.2.1
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_middle_collapse a.1.1.1.1.1.1 a.1.1.1.1.1.2 a.1.1.1.2 a.1.1.2.1 a.1.2 a.2.1
      (fun q => if same then
        S.F x y z a.1.1.2.1 a.1.1.1.1.2.1 q * S.F x q u a.2.1 a.1.1.2.1 b.1.2.2.1 *
          S.F y z u b.1.2.2.1 q b.1.2.1.2.2.1
        else 0) a.2.2
      fun q hq => by
        rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.2), zero_mul, zero_mul, ite_self]).trans
      (Eq.trans ?_ (Eq.trans
        (S.sum_right_collapse a.1.1.1.1 a.1.1.1.2 a.1.2 a.2.1
          (fun t => if same ∧ t = b.1.2.1.2.2.1 then
            S.F a.1.1.1.1.2.1 z u a.2.1 a.1.1.2.1 t *
              S.F x y t a.2.1 a.1.1.1.1.2.1 b.1.2.2.1
            else 0)
          fun t ht => by
            rw [S.F_eq_zero _ _ _ _ _ _ (fun e => ht e.2.2.2), zero_mul, ite_self]).symm
        (Finset.sum_congr rfl fun j _ => ?_))))
  · simp only [same, x, y, z, u, ite_mul, mul_ite, mul_one, mul_zero, zero_mul, ← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind [tensor_index_ext]
    · intro h
      grind [tensor_index_ext]
  · by_cases hs : same
    · simp only [hs, true_and, if_true, Finset.sum_ite_eq']
      rw [← S.pentagon]
      split_ifs with ht
      · rfl
      · rw [S.F_eq_zero _ _ _ _ _ _ (fun e => ht e.2.2.1), zero_mul]
    · simp [hs]
  · simp only [same, x, y, z, u, ite_mul, mul_ite, mul_zero, zero_mul, ← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind [tensor_index_ext]
    · intro h
      grind [tensor_index_ext]

/-- A basis vector of `1 ⊗ X` has the degree of its second factor. -/
theorem degree_unit_tensor {X : GradedVect k L} (a : (S.tensor (single S.unit) X).Index) :
    a.2.1 = X.degree a.1.2 := by
  simpa only [S.unit_fusion, Finset.mem_singleton] using a.2.2

/-- A basis vector of `X ⊗ 1` has the degree of its first factor. -/
theorem degree_tensor_unit {X : GradedVect k L} (a : (S.tensor X (single S.unit)).Index) :
    a.2.1 = X.degree a.1.1 := by
  simpa only [S.fusion_unit, Finset.mem_singleton] using a.2.2

open scoped Classical in
/-- The left unit morphism. -/
noncomputable def leftUnitorHom (X : GradedVect k L) : S.tensor (single S.unit) X ⟶ X :=
  homMk (fun a s => if a.1.2 = s then 1 else 0) fun a s h => if_neg fun e => h (by
    rw [← e]
    exact S.degree_unit_tensor a)

open scoped Classical in
/-- The inverse of the left unit morphism. -/
noncomputable def leftUnitorInv (X : GradedVect k L) : X ⟶ S.tensor (single S.unit) X :=
  homMk (fun s a => if a.1.2 = s then 1 else 0) fun s a h => if_neg fun e => h (by
    rw [← e]
    exact (S.degree_unit_tensor a).symm)

open scoped Classical in
/-- The right unit morphism. -/
noncomputable def rightUnitorHom (X : GradedVect k L) : S.tensor X (single S.unit) ⟶ X :=
  homMk (fun a s => if a.1.1 = s then 1 else 0) fun a s h => if_neg fun e => h (by
    rw [← e]
    exact S.degree_tensor_unit a)

open scoped Classical in
/-- The inverse of the right unit morphism. -/
noncomputable def rightUnitorInv (X : GradedVect k L) : X ⟶ S.tensor X (single S.unit) :=
  homMk (fun s a => if a.1.1 = s then 1 else 0) fun s a h => if_neg fun e => h (by
    rw [← e]
    exact (S.degree_tensor_unit a).symm)

open scoped Classical in
theorem leftUnitorHom_inv (X : GradedVect k L) :
    S.leftUnitorHom X ≫ S.leftUnitorInv X = 𝟙 _ := by
  ext a b
  rw [matrix_id_tensor]
  simp only [matrix_comp, Matrix.mul_apply, leftUnitorHom, leftUnitorInv, matrix_homMk, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have ha := a.2.2
  have hb := b.2.2
  simp only [S.unit_fusion, Finset.mem_singleton] at ha hb
  grind

open scoped Classical in
theorem leftUnitorInv_hom (X : GradedVect k L) :
    S.leftUnitorInv X ≫ S.leftUnitorHom X = 𝟙 _ := by
  ext s t
  rw [matrix_id_apply]
  simp only [matrix_comp, Matrix.mul_apply, leftUnitorHom, leftUnitorInv, matrix_homMk]
  rw [sum_tensor_index (S := S) (X := single S.unit)
    (fun _ t' _ => (if t' = s then (1 : k) else 0) * if t' = t then 1 else 0)]
  simp [S.unit_fusion, eq_comm]

open scoped Classical in
theorem rightUnitorHom_inv (X : GradedVect k L) :
    S.rightUnitorHom X ≫ S.rightUnitorInv X = 𝟙 _ := by
  ext a b
  rw [matrix_id_tensor]
  simp only [matrix_comp, Matrix.mul_apply, rightUnitorHom, rightUnitorInv, matrix_homMk, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have ha := a.2.2
  have hb := b.2.2
  simp only [S.fusion_unit, Finset.mem_singleton] at ha hb
  grind

open scoped Classical in
theorem rightUnitorInv_hom (X : GradedVect k L) :
    S.rightUnitorInv X ≫ S.rightUnitorHom X = 𝟙 _ := by
  ext s t
  rw [matrix_id_apply]
  simp only [matrix_comp, Matrix.mul_apply, rightUnitorHom, rightUnitorInv, matrix_homMk]
  rw [sum_tensor_index (S := S) (Y := single S.unit)
    (fun s' _ _ => (if s' = s then (1 : k) else 0) * if s' = t then 1 else 0)]
  simp [S.fusion_unit, eq_comm]

open scoped Classical in
theorem leftUnitorHom_naturality {X Y : GradedVect k L} (f : X ⟶ Y) :
    S.tensorMap (𝟙 _) f ≫ S.leftUnitorHom Y = S.leftUnitorHom X ≫ f := by
  ext a t
  have ha := a.2.2
  simp only [S.unit_fusion, Finset.mem_singleton] at ha
  simp only [matrix_comp, Matrix.mul_apply, leftUnitorHom, tensorMap, matrix_homMk,
    matrix_id_apply, if_true, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
  rw [sum_tensor_index (S := S) (X := single S.unit)
    (fun _ t' z => if a.2.1 = z then matrix f a.1.2 t' * (if t' = t then (1 : k) else 0) else 0)]
  simp only [S.unit_fusion, Finset.sum_singleton, Finset.univ_unique, mul_ite, mul_one, mul_zero]
  simp only [← ite_and]
  rw [Finset.sum_eq_single t]
  · rw [ha]
    by_cases h : matrix f a.1.2 t = 0
    · simp [h]
    · simp [degree_eq_of_matrix_ne_zero f h]
  · intro t' _ ht
    simp [ht]
  · simp

open scoped Classical in
theorem rightUnitorHom_naturality {X Y : GradedVect k L} (f : X ⟶ Y) :
    S.tensorMap f (𝟙 _) ≫ S.rightUnitorHom Y = S.rightUnitorHom X ≫ f := by
  ext a t
  have ha := a.2.2
  simp only [S.fusion_unit, Finset.mem_singleton] at ha
  simp only [matrix_comp, Matrix.mul_apply, rightUnitorHom, tensorMap, matrix_homMk,
    matrix_id_apply, if_true, mul_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ]
  rw [sum_tensor_index (S := S) (Y := single S.unit)
    (fun s' _ z => if a.2.1 = z then matrix f a.1.1 s' * (if s' = t then (1 : k) else 0) else 0)]
  simp only [S.fusion_unit, Finset.sum_singleton, Finset.univ_unique, mul_ite, mul_one, mul_zero]
  simp only [← ite_and]
  rw [Finset.sum_eq_single t]
  · rw [ha]
    by_cases h : matrix f a.1.1 t = 0
    · simp [h]
    · simp [degree_eq_of_matrix_ne_zero f h]
  · intro t' _ ht
    simp [ht]
  · simp

open scoped Classical in
theorem associatorHom_triangle (X Y : GradedVect k L) :
    S.associatorHom X (single S.unit) Y ≫ S.tensorMap (𝟙 X) (S.leftUnitorHom Y) =
      S.tensorMap (S.rightUnitorHom X) (𝟙 Y) := by
  ext a b
  have hp := a.1.1.2.2
  have hw := a.2.2
  simp only [S.fusion_unit, Finset.mem_singleton] at hp
  simp only [matrix_comp, Matrix.mul_apply, associatorHom, tensorMap, leftUnitorHom,
    rightUnitorHom, matrix_homMk, matrix_id_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    ((S.sum_right_collapse (Y := single S.unit) a.1.1.1.1 a.1.1.1.2 a.1.2 a.2.1
      (fun q => if a.2.1 = b.2.1 ∧ a.1.1.1.1 = b.1.1 ∧ a.1.2 = b.1.2 then
          S.F (X.degree a.1.1.1.1) S.unit (Y.degree a.1.2) a.2.1 a.1.1.2.1 q else 0)
      fun q hq => by rw [S.F_eq_zero _ _ _ _ _ _ (fun e => hq e.2.2.2), ite_self]).trans ?_)
  · simp only [mul_ite, mul_one, mul_zero, ← ite_and]
    refine if_ctx_congr ?_ ?_ fun _ => rfl
    · constructor <;> intro h <;> grind
    · intro h
      grind
  · simp only [S.unit_fusion, Finset.sum_singleton]
    simp only [hp]
    rw [S.F_unit _ _ _ (by simpa only [hp] using hw)]
    grind

/-- The objects of the category defined by multiplicity-free 6j-symbols: based finite-dimensional
graded spaces.
The underlying category does not depend on the 6j-symbols. -/
def Cat (_S : FusionSymbols k L) : Type (u + 1) :=
  GradedVect k L

noncomputable instance category : Category (S.Cat) :=
  inferInstanceAs (Category (GradedVect k L))

noncomputable instance preadditive : Preadditive (S.Cat) :=
  inferInstanceAs (Preadditive (GradedVect k L))

noncomputable instance linear : Linear k (S.Cat) :=
  inferInstanceAs (Linear k (GradedVect k L))

noncomputable instance monoidalCategoryStruct : MonoidalCategoryStruct (S.Cat) where
  tensorObj X Y := S.tensor X Y
  whiskerLeft X _ _ f := S.tensorMap (𝟙 X) f
  whiskerRight f Y := S.tensorMap f (𝟙 Y)
  tensorHom f g := S.tensorMap f g
  tensorUnit := GradedVect.single S.unit
  associator X Y Z := ⟨S.associatorHom X Y Z, S.associatorInv X Y Z, S.associatorHom_inv X Y Z,
    S.associatorInv_hom X Y Z⟩
  leftUnitor X := ⟨S.leftUnitorHom X, S.leftUnitorInv X, S.leftUnitorHom_inv X,
    S.leftUnitorInv_hom X⟩
  rightUnitor X := ⟨S.rightUnitorHom X, S.rightUnitorInv X, S.rightUnitorHom_inv X,
    S.rightUnitorInv_hom X⟩

/-- The monoidal structure defined by multiplicity-free 6j-symbols: the product of two simple
objects is the sum of their summands in the fusion rules, each occurring once, associativity from
`(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)` is given by the 6j-symbols and the unit constraints are trivial. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (S.Cat) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => S.tensorMap_id X Y)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => S.tensorMap_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f g h => S.associatorHom_naturality f g h)
    (leftUnitor_naturality := fun f => S.leftUnitorHom_naturality f)
    (rightUnitor_naturality := fun f => S.rightUnitorHom_naturality f)
    (pentagon := fun W X Y Z => S.associatorHom_pentagon W X Y Z)
    (triangle := fun X Y => S.associatorHom_triangle X Y)

instance monoidalPreadditive : MonoidalPreadditive (S.Cat) where
  whiskerLeft_zero := S.tensorMap_zero_right _
  zero_whiskerRight := S.tensorMap_zero_left _
  whiskerLeft_add f g := S.tensorMap_add_right _ f g
  add_whiskerRight f g := S.tensorMap_add_left f g _

instance monoidalLinear : MonoidalLinear k (S.Cat) where
  whiskerLeft_smul _ _ _ c f := S.tensorMap_smul_right c _ f
  smul_whiskerRight c _ _ f _ := S.tensorMap_smul_left c f _

noncomputable instance abelian {k : Type v} [Field k] {L : Type u} (S : FusionSymbols k L) :
    Abelian (S.Cat) :=
  inferInstanceAs (Abelian (GradedVect k L))

end FusionSymbols

end Canon
