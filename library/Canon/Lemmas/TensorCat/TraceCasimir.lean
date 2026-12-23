/-
The Casimir elements of the trace pairing, as morphisms of the product of a category with its
opposite.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.StateSum.Bend
import Canon.Lemmas.StateSum.SphericalTraceDual
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StateSum.TwoThree
import Canon.TensorCat.DeligneProduct
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Casimir elements of the trace pairing

Let `C` be a semisimple spherical category over a field `k`. For two objects `X` and `Y` the
trace pairing of `X ⟶ Y` with `Y ⟶ X` is perfect, so it has a Casimir element in
`(X ⟶ Y) ⊗ₖ (Y ⟶ X)`, which is read here as a morphism from `(X, op X)` to `(Y, op Y)` in
`LinearProduct k C Cᵒᵖ`.

* `TensorCat.BoxOp.casimir`: this morphism.
* `TensorCat.BoxOp.eq_casimir`: the criterion for a sum of pure tensors to be this morphism.
* `TensorCat.BoxOp.sum_smul_casimir_comp`, `sum_smul_casimir_comp_whiskerRight`,
  `sum_smul_casimir_comp_whiskerLeft`, `sum_smul_whiskerRight_comp_casimir`,
  `sum_smul_whiskerLeft_comp_casimir`: inserting a splitting family, weighted by the dimensions.
* `TensorCat.BoxOp.sum_smul_casimir_rotate_left`, `sum_smul_casimir_rotate_right`: the two
  rotated forms of the insertion, which use that the category is spherical.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Opposite TensorNetwork StateSum
open scoped TensorProduct

attribute [local instance] CategoryTheory.Linear.opLinear

namespace TensorCat.BoxOp

/-- The opposite of a monoidal preadditive category is monoidal preadditive. -/
theorem monoidalPreadditive_op (C : Type u) [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] : MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unop_inj (by simp)
  zero_whiskerRight := Quiver.Hom.unop_inj (by simp)
  whiskerLeft_add _ _ := Quiver.Hom.unop_inj (by simp)
  add_whiskerRight _ _ := Quiver.Hom.unop_inj (by simp)

attribute [local instance] monoidalPreadditive_op

/-- The opposite of a linear monoidal category is linear monoidal. -/
theorem monoidalLinear_op (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalLinear k Cᵒᵖ where
  whiskerLeft_smul X _ _ r f :=
    Quiver.Hom.unop_inj (MonoidalLinear.whiskerLeft_smul X.unop r f.unop)
  smul_whiskerRight r _ _ f X :=
    Quiver.Hom.unop_inj (MonoidalLinear.smul_whiskerRight r f.unop X.unop)

attribute [local instance] monoidalLinear_op

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The pair `(X, op X)` in the linear product of `C` with its opposite. -/
abbrev box (X : C) : LinearProduct k C Cᵒᵖ :=
  (X, op X)

variable {k}

/-- The morphism `(X, op X) ⟶ (Y, op Y)` of a morphism `f : X ⟶ Y` and a morphism
`g : Y ⟶ X`. -/
def pair {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) : box k X ⟶ box k Y :=
  LinearProduct.homMk (p := box k X) (q := box k Y) f g.op

/-- Composition of pairs: the second components compose in the reversed order. -/
@[simp]
theorem pair_comp_pair {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ X) (f' : Y ⟶ Z) (g' : Z ⟶ Y) :
    pair (k := k) f g ≫ pair f' g' = pair (f ≫ f') (g' ≫ g) :=
  rfl

/-- The pair of two identities is the identity. -/
theorem pair_id (X : C) : pair (k := k) (𝟙 X) (𝟙 X) = 𝟙 (box k X) :=
  rfl

/-- A pair is linear in its first component. -/
theorem pair_sum_smul_left {X Y : C} {ι : Type*} (s : Finset ι) (c : ι → k) (f : ι → (X ⟶ Y))
    (g : Y ⟶ X) :
    pair (k := k) (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i • pair (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih =>
    simp only [pair] at ih ⊢
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LinearProduct.homMk_add_left,
      LinearProduct.homMk_smul_left, ih]

/-- A pair is linear in its second component. -/
theorem pair_sum_smul_right {X Y : C} {ι : Type*} (s : Finset ι) (c : ι → k) (f : X ⟶ Y)
    (g : ι → (Y ⟶ X)) :
    pair (k := k) f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i • pair f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih =>
    simp only [pair] at ih ⊢
    rw [Finset.sum_insert ha, Finset.sum_insert ha, op_add, LinearProduct.homMk_add_right, ih,
      show (c a • g a).op = c a • (g a).op from rfl, LinearProduct.homMk_smul_right]

section Monoidal

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Whiskering a pair on the right whiskers both components. -/
@[simp]
theorem pair_whiskerRight {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (Z : C) :
    pair (k := k) f g ▷ box k Z = pair (f ▷ Z) (g ▷ Z) := by
  change LinearProduct.homMk (p := box k X ⊗ box k Z) (q := box k Y ⊗ box k Z)
    (f ⊗ₘ 𝟙 Z) (g.op ⊗ₘ 𝟙 (op Z)) = _
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id]
  rfl

/-- Whiskering a pair on the left whiskers both components. -/
@[simp]
theorem whiskerLeft_pair (Z : C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    box k Z ◁ pair (k := k) f g = pair (Z ◁ f) (Z ◁ g) := by
  change LinearProduct.homMk (p := box k Z ⊗ box k X) (q := box k Z ⊗ box k Y)
    (𝟙 Z ⊗ₘ f) (𝟙 (op Z) ⊗ₘ g.op) = _
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom]
  rfl

/-- The associator on pairs. -/
theorem associator_hom_box (X Y Z : C) :
    (α_ (box k X) (box k Y) (box k Z)).hom = pair (k := k) (α_ X Y Z).hom (α_ X Y Z).inv :=
  rfl

/-- The inverse associator on pairs. -/
theorem associator_inv_box (X Y Z : C) :
    (α_ (box k X) (box k Y) (box k Z)).inv = pair (k := k) (α_ X Y Z).inv (α_ X Y Z).hom :=
  rfl

end Monoidal

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The trace pairing of a semisimple spherical category has dual pairs of families. -/
theorem exists_dualPair (hC : IsSemisimpleSpherical k C) (X Y : C) :
    ∃ (b : Fin (Module.finrank k (X ⟶ Y)) → (X ⟶ Y))
      (b' : Fin (Module.finrank k (X ⟶ Y)) → (Y ⟶ X)),
      IsDualPair (tracePairing (scalarTraceForm k) X Y) b b' :=
  haveI := hC.1.finite_hom
  exists_isDualPair_tracePairing k hC.1.algebraMap_bijective hC.2.1 X Y

/-- A dual pair for `X ⟶ Y` and `Y ⟶ X`, read in the other direction. -/
theorem isDualPair_flip {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing (scalarTraceForm k) X Y) b b') :
    IsDualPair (tracePairing (scalarTraceForm k) Y X) b' b := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · conv_rhs => rw [← h.2 y]
    simp only [tracePairing_apply, scalarTraceForm_comp_comm k]
  · conv_rhs => rw [← h.1 x]
    simp only [tracePairing_apply, scalarTraceForm_comp_comm k]

variable (hC : IsSemisimpleSpherical k C)

include hC in
/-- The trace pairing identifies `Y ⟶ X` with the dual space of `X ⟶ Y`. -/
theorem bijective_tracePairing_flip (X Y : C) :
    Function.Bijective (tracePairing (scalarTraceForm k) X Y).flip := by
  obtain ⟨b, b', hb⟩ := exists_dualPair hC X Y
  refine ⟨fun y y' h => ?_, fun φ => ⟨∑ i, φ (b i) • b' i, LinearMap.ext fun x => ?_⟩⟩
  · have h' : ∀ i, tracePairing (scalarTraceForm k) X Y (b i) y =
        tracePairing (scalarTraceForm k) X Y (b i) y' := fun i => LinearMap.congr_fun h (b i)
    rw [← hb.2 y, ← hb.2 y']
    simp only [h']
  · conv_rhs => rw [← hb.1 x, map_sum]
    rw [LinearMap.flip_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, _root_.mul_comm]

/-- The Casimir element of the trace pairing of `X ⟶ Y` with `Y ⟶ X`, as a morphism from
`(X, op X)` to `(Y, op Y)`: the sum of the pairs of a basis and its dual basis. It does not
depend on the basis (`eq_casimir`). -/
def casimir (X Y : C) : box k X ⟶ box k Y :=
  haveI := hC.1.finite_hom X Y
  ∑ i, (Module.finBasis k (X ⟶ Y) i ⊗ₜ[k]
    ((LinearEquiv.ofBijective ((Linear.comp X Y X).compr₂ (scalarTraceForm k X)).flip
      ((bijective_tracePairing_flip hC X Y).imp id id)).symm ((Module.finBasis k (X ⟶ Y)).coord i)).op :
    LinearProduct.category.Hom (X, op X) (Y, op Y))

/-- A weighted sum of pairs is the Casimir element as soon as its contraction with every
morphism gives back that morphism. -/
theorem eq_casimir {X Y : C} {ι : Type*} [Fintype ι] (c : ι → k) (f : ι → (X ⟶ Y))
    (g : ι → (Y ⟶ X))
    (h : ∀ x, ∑ a, (c a * scalarTraceForm k X (x ≫ g a)) • f a = x) :
    ∑ a, c a • pair (f a) (g a) = casimir hC X Y := by
  have := hC.1.finite_hom X Y
  unfold casimir
  set b := Module.finBasis k (X ⟶ Y) with hbdef
  set e := LinearEquiv.ofBijective ((Linear.comp X Y X).compr₂ (scalarTraceForm k X)).flip
      (bijective_tracePairing_flip hC X Y) with hedef
  set b' := fun i => e.symm (b.coord i) with hb'def
  have hflip : ∀ y x, tracePairing (scalarTraceForm k) X Y x y = e y x :=
    fun y x => rfl
  have hb : IsDualPair (tracePairing (scalarTraceForm k) X Y) b b' := by
    refine ⟨fun x => ?_, fun y => e.injective ?_⟩
    · simp only [hb'def, hflip, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      exact b.sum_repr x
    · simp only [hb'def, map_sum, map_smul, LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun x => ?_
      conv_rhs => rw [← b.sum_repr x, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        map_smul, smul_eq_mul, hflip]
      exact Finset.sum_congr rfl fun i _ => _root_.mul_comm _ _
  calc ∑ a, c a • pair (f a) (g a)
      = ∑ a, ∑ i, (c a * scalarTraceForm k X (b i ≫ g a)) • pair (f a) (b' i) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [← hb.2 (g a), pair_sum_smul_right, Finset.smul_sum]
        simp only [smul_smul, tracePairing_apply]
    _ = ∑ i, pair (∑ a, (c a * scalarTraceForm k X (b i ≫ g a)) • f a) (b' i) := by
        rw [Finset.sum_comm]
        simp only [pair_sum_smul_left]
    _ = ∑ i, pair (b i) (b' i) := by simp only [h]

/-- The Casimir element is computed by every dual pair. -/
theorem casimir_eq_sum {X Y : C} {ι : Type*} [Fintype ι] {b : ι → (X ⟶ Y)}
    {b' : ι → (Y ⟶ X)} (h : IsDualPair (tracePairing (scalarTraceForm k) X Y) b b') :
    casimir hC X Y = ∑ i, pair (b i) (b' i) := by
  rw [← eq_casimir hC (fun _ => 1) b b' fun x => by simpa using h.1 x]
  simp

/-- Composing a Casimir element with the pair of an isomorphism and its inverse. -/
theorem casimir_comp_pair_iso {X Y Y' : C} (e : Y ≅ Y') :
    casimir hC X Y ≫ pair e.hom e.inv = casimir hC X Y' := by
  obtain ⟨b, b', hb⟩ := exists_dualPair hC X Y
  rw [casimir_eq_sum hC hb, Preadditive.sum_comp, ← eq_casimir hC (fun _ => (1 : k))
    (fun i => b i ≫ e.hom) (fun i => e.inv ≫ b' i) fun x => ?_]
  · simp
  · simp only [one_mul, ← Linear.smul_comp, ← Category.assoc]
    rw [← Preadditive.sum_comp]
    have := hb.1 (x ≫ e.inv)
    simp only [tracePairing_apply] at this
    rw [this, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Composing the pair of an isomorphism and its inverse with a Casimir element. -/
theorem pair_iso_comp_casimir {X X' Y : C} (e : X' ≅ X) :
    pair e.hom e.inv ≫ casimir hC X Y = casimir hC X' Y := by
  obtain ⟨b, b', hb⟩ := exists_dualPair hC X Y
  rw [casimir_eq_sum hC hb, Preadditive.comp_sum, ← eq_casimir hC (fun _ => (1 : k))
    (fun i => e.hom ≫ b i) (fun i => b' i ≫ e.inv) fun x => ?_]
  · simp
  · simp only [one_mul, ← Linear.comp_smul]
    rw [← Preadditive.comp_sum]
    have h2 : ∀ i, scalarTraceForm k X' (x ≫ b' i ≫ e.inv) =
        scalarTraceForm k X ((e.inv ≫ x) ≫ b' i) := fun i => by
      rw [← Category.assoc, scalarTraceForm_comp_comm k (x ≫ b' i) e.inv, Category.assoc]
    have := hb.1 (e.inv ≫ x)
    simp only [tracePairing_apply] at this
    simp only [h2, this, e.hom_inv_id_assoc]

/-- The Casimir element of two objects without non-zero morphisms between them is zero. -/
theorem casimir_eq_zero {X Y : C} (h : ∀ x : X ⟶ Y, x = 0) : casimir hC X Y = 0 := by
  rw [← eq_casimir hC (ι := Empty) (fun _ => 0) Empty.elim Empty.elim fun x => by simp [h x]]
  simp

/-- The dimension of a simple object times its Casimir element is its identity. -/
theorem scalarDim_smul_casimir_self {X : C} (hX : IsSimpleObject k X) :
    PivotalCategoryB.scalarDim k X • casimir hC X X = 𝟙 (box k X) := by
  have hd := StateSum.scalarDim_ne_zero_of_isSimpleObject k hC.1.algebraMap_bijective hC.2.1 hX
  rw [← eq_casimir hC (ι := Unit) (fun _ => (PivotalCategoryB.scalarDim k X)⁻¹)
    (fun _ => 𝟙 X) (fun _ => 𝟙 X) fun x => ?_]
  · rw [Fintype.sum_unique, smul_smul, mul_inv_cancel₀ hd, one_smul]
    rfl
  · obtain ⟨a, rfl⟩ := hX.exists_smul_id_eq x
    rw [Fintype.sum_unique, Category.comp_id, map_smul,
      scalarTraceForm_id k hC.1.algebraMap_bijective, smul_eq_mul]
    congr 1
    field_simp

section Family

variable {J : Type*} [Fintype J] {S : J → C} (hS : IsSplittingFamily k S)

include hS hC in
/-- Completeness: the identity of `W` through a splitting family and dual pairs. -/
theorem sum_scalarDim_smul_comp_eq_id (W : C) {ι : J → Type*} [∀ j, Fintype (ι j)]
    (b : ∀ j, ι j → (S j ⟶ W)) (b' : ∀ j, ι j → (W ⟶ S j))
    (hb : ∀ j, IsDualPair (tracePairing (scalarTraceForm k) (S j) W) (b j) (b' j)) :
    ∑ j, PivotalCategoryB.scalarDim k (S j) • ∑ i, b' j i ≫ b j i = 𝟙 W := by
  have h := sum_tr_id_smul_sum_comp (scalarTraceForm k) hS W b b' hb
  simpa only [scalarTraceForm_id k hC.1.algebraMap_bijective] using h

include hS in
/-- Inserting a splitting family between two Casimir elements. -/
theorem sum_smul_casimir_comp (X Y : C) :
    ∑ r, PivotalCategoryB.scalarDim k (S r) • (casimir hC X (S r) ≫ casimir hC (S r) Y) =
      casimir hC X Y := by
  choose p p' hp using fun r => exists_dualPair hC X (S r)
  choose q q' hq using fun r => exists_dualPair hC (S r) Y
  rw [← eq_casimir hC
    (ι := Σ r, Fin (Module.finrank k (X ⟶ S r)) × Fin (Module.finrank k (S r ⟶ Y)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1)) (fun t => p t.1 t.2.1 ≫ q t.1 t.2.2)
    (fun t => q' t.1 t.2.2 ≫ p' t.1 t.2.1) fun x => ?_]
  · simp only [casimir_eq_sum hC (hp _), casimir_eq_sum hC (hq _), Preadditive.sum_comp,
      Preadditive.comp_sum, pair_comp_pair, Finset.smul_sum]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  · rw [Fintype.sum_sigma]
    conv_rhs => rw [← Category.id_comp x,
      ← sum_scalarDim_smul_comp_eq_id hC hS X p' p (fun r => isDualPair_flip (hp r)),
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Linear.smul_comp, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Category.assoc, ← (hq r).1 (p' r i ≫ x), Preadditive.comp_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Linear.comp_smul, smul_smul, tracePairing_apply]
    simp only [← Category.assoc]
    rw [scalarTraceForm_comp_comm k (x ≫ q' r j) (p' r i)]
    simp only [Category.assoc]

include hS in
/-- Inserting a splitting family to the left of a fixed factor, after a Casimir element. -/
theorem sum_smul_casimir_comp_whiskerRight (X W Z : C) :
    ∑ r, PivotalCategoryB.scalarDim k (S r) •
        (casimir hC X (S r ⊗ Z) ≫ casimir hC (S r) W ▷ box k Z) = casimir hC X (W ⊗ Z) := by
  choose p p' hp using fun r => exists_dualPair hC X (S r ⊗ Z)
  choose q q' hq using fun r => exists_dualPair hC (S r) W
  rw [← eq_casimir hC
    (ι := Σ r, Fin (Module.finrank k (S r ⟶ W)) × Fin (Module.finrank k (X ⟶ S r ⊗ Z)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1)) (fun t => p t.1 t.2.2 ≫ q t.1 t.2.1 ▷ Z)
    (fun t => q' t.1 t.2.1 ▷ Z ≫ p' t.1 t.2.2) fun x => ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [casimir_eq_sum hC (hp r), casimir_eq_sum hC (hq r), sum_whiskerRight,
      Preadditive.comp_sum, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.sum_comp, Finset.smul_sum]
    simp only [pair_whiskerRight, pair_comp_pair]
  · rw [Fintype.sum_sigma]
    conv_rhs => rw [← Category.comp_id x, ← id_whiskerRight,
      ← sum_scalarDim_smul_comp_eq_id hC hS W q q' hq, sum_whiskerRight, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      sum_whiskerRight, Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [comp_whiskerRight, ← Category.assoc, ← (hp r).1 (x ≫ q' r j ▷ Z),
      Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.smul_comp, smul_smul, tracePairing_apply, Category.assoc]

include hS in
/-- Inserting a splitting family to the right of a fixed factor, after a Casimir element. -/
theorem sum_smul_casimir_comp_whiskerLeft (X Z W : C) :
    ∑ r, PivotalCategoryB.scalarDim k (S r) •
        (casimir hC X (Z ⊗ S r) ≫ box k Z ◁ casimir hC (S r) W) = casimir hC X (Z ⊗ W) := by
  choose p p' hp using fun r => exists_dualPair hC X (Z ⊗ S r)
  choose q q' hq using fun r => exists_dualPair hC (S r) W
  rw [← eq_casimir hC
    (ι := Σ r, Fin (Module.finrank k (S r ⟶ W)) × Fin (Module.finrank k (X ⟶ Z ⊗ S r)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1)) (fun t => p t.1 t.2.2 ≫ Z ◁ q t.1 t.2.1)
    (fun t => Z ◁ q' t.1 t.2.1 ≫ p' t.1 t.2.2) fun x => ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [casimir_eq_sum hC (hp r), casimir_eq_sum hC (hq r), whiskerLeft_sum,
      Preadditive.comp_sum, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.sum_comp, Finset.smul_sum]
    simp only [whiskerLeft_pair, pair_comp_pair]
  · rw [Fintype.sum_sigma]
    conv_rhs => rw [← Category.comp_id x, ← MonoidalCategory.whiskerLeft_id,
      ← sum_scalarDim_smul_comp_eq_id hC hS W q q' hq, whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      whiskerLeft_sum, Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
      ← (hp r).1 (x ≫ Z ◁ q' r j), Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.smul_comp, smul_smul, tracePairing_apply, Category.assoc]

include hS in
/-- Inserting a splitting family to the left of a fixed factor, before a Casimir element. -/
theorem sum_smul_whiskerRight_comp_casimir (W Z X : C) :
    ∑ r, PivotalCategoryB.scalarDim k (S r) •
        (casimir hC W (S r) ▷ box k Z ≫ casimir hC (S r ⊗ Z) X) = casimir hC (W ⊗ Z) X := by
  choose p p' hp using fun r => exists_dualPair hC (S r ⊗ Z) X
  choose q q' hq using fun r => exists_dualPair hC W (S r)
  rw [← eq_casimir hC
    (ι := Σ r, Fin (Module.finrank k (W ⟶ S r)) × Fin (Module.finrank k (S r ⊗ Z ⟶ X)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1)) (fun t => q t.1 t.2.1 ▷ Z ≫ p t.1 t.2.2)
    (fun t => p' t.1 t.2.2 ≫ q' t.1 t.2.1 ▷ Z) fun x => ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [casimir_eq_sum hC (hp r), casimir_eq_sum hC (hq r), sum_whiskerRight,
      Preadditive.sum_comp, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.smul_sum]
    simp only [pair_whiskerRight, pair_comp_pair]
  · rw [Fintype.sum_sigma]
    conv_rhs => rw [← Category.id_comp x, ← id_whiskerRight,
      ← sum_scalarDim_smul_comp_eq_id hC hS W q' q (fun r => isDualPair_flip (hq r)),
      sum_whiskerRight, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      sum_whiskerRight, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [comp_whiskerRight, Category.assoc, ← (hp r).1 (q' r j ▷ Z ≫ x),
      Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.comp_smul, smul_smul, tracePairing_apply]
    simp only [← Category.assoc]
    rw [scalarTraceForm_comp_comm k (x ≫ p' r i) (q' r j ▷ Z)]
    simp only [Category.assoc]

include hS in
/-- Inserting a splitting family to the right of a fixed factor, before a Casimir element. -/
theorem sum_smul_whiskerLeft_comp_casimir (Z W X : C) :
    ∑ r, PivotalCategoryB.scalarDim k (S r) •
        (box k Z ◁ casimir hC W (S r) ≫ casimir hC (Z ⊗ S r) X) = casimir hC (Z ⊗ W) X := by
  choose p p' hp using fun r => exists_dualPair hC (Z ⊗ S r) X
  choose q q' hq using fun r => exists_dualPair hC W (S r)
  rw [← eq_casimir hC
    (ι := Σ r, Fin (Module.finrank k (W ⟶ S r)) × Fin (Module.finrank k (Z ⊗ S r ⟶ X)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1)) (fun t => Z ◁ q t.1 t.2.1 ≫ p t.1 t.2.2)
    (fun t => p' t.1 t.2.2 ≫ Z ◁ q' t.1 t.2.1) fun x => ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [casimir_eq_sum hC (hp r), casimir_eq_sum hC (hq r), whiskerLeft_sum,
      Preadditive.sum_comp, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum, Finset.smul_sum]
    simp only [whiskerLeft_pair, pair_comp_pair]
  · rw [Fintype.sum_sigma]
    conv_rhs => rw [← Category.id_comp x, ← MonoidalCategory.whiskerLeft_id,
      ← sum_scalarDim_smul_comp_eq_id hC hS W q' q (fun r => isDualPair_flip (hq r)),
      whiskerLeft_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      whiskerLeft_sum, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← (hp r).1 (Z ◁ q' r j ≫ x), Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.comp_smul, smul_smul, tracePairing_apply]
    simp only [← Category.assoc]
    rw [scalarTraceForm_comp_comm k (x ≫ p' r i) (Z ◁ q' r j)]
    simp only [Category.assoc]

include hS in
/-- Inserting a splitting family between two Casimir elements whose fixed factors are on
opposite sides, with a strand of `W` bent to the left: the Frobenius move of a spherical
category. -/
theorem sum_smul_casimir_rotate_left (U V W Z : C) :
    ∑ s, PivotalCategoryB.scalarDim k (S s) •
        (casimir hC U (W ⊗ S s) ▷ box k V ≫ (α_ (box k W) (box k (S s)) (box k V)).hom ≫
          box k W ◁ casimir hC (S s ⊗ V) Z) = casimir hC (U ⊗ V) (W ⊗ Z) := by
  have := hC.1.toIsSpherical
  set D := traceDualOfIso k (Iso.refl (Wᘁ : C))
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
    fun _ _ => scalarTraceForm_comp_comm k
  choose b b' hb using fun s => exists_dualPair hC (S s) ((Wᘁ : C) ⊗ U)
  choose q q' hq using fun s => exists_dualPair hC (S s ⊗ V) Z
  have he := fun s => D.isDualPair_unbendL_bendL hcyc (hb s)
  rw [← eq_casimir hC
    (ι := Σ s, Fin (Module.finrank k (S s ⟶ (Wᘁ : C) ⊗ U)) ×
      Fin (Module.finrank k (S s ⊗ V ⟶ Z)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1))
    (fun t => D.unbendL (b' t.1 t.2.1) ▷ V ≫ (α_ W (S t.1) V).hom ≫ W ◁ q t.1 t.2.2)
    (fun t => (W ◁ q' t.1 t.2.2 ≫ (α_ W (S t.1) V).inv) ≫ D.bendL (b t.1 t.2.1) ▷ V)
    fun x => ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [casimir_eq_sum hC (he s), casimir_eq_sum hC (hq s), sum_whiskerRight,
      Preadditive.sum_comp, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [whiskerLeft_sum, Preadditive.comp_sum, Preadditive.comp_sum, Finset.smul_sum]
    simp only [pair_whiskerRight, whiskerLeft_pair, associator_hom_box, pair_comp_pair]
  · let Φ : ((Wᘁ : C) ⊗ U) ⊗ V ⟶ Z := (α_ (Wᘁ : C) U V).hom ≫ (Wᘁ : C) ◁ x ≫
      (α_ (Wᘁ : C) W Z).inv ≫ D.ε ▷ Z ≫ (λ_ Z).hom
    have key : ∀ s m n, scalarTraceForm k (U ⊗ V)
        (x ≫ (W ◁ q' s n ≫ (α_ W (S s) V).inv) ≫ D.bendL (b s m) ▷ V) =
          scalarTraceForm k (S s ⊗ V) ((b s m ▷ V ≫ Φ) ≫ q' s n) := by
      intro s m n
      have hbs : D.symm.unbendL (D.bendL (b s m)) = b s m := D.symm_unbendL_bendL _
      calc scalarTraceForm k (U ⊗ V)
            (x ≫ (W ◁ q' s n ≫ (α_ W (S s) V).inv) ≫ D.bendL (b s m) ▷ V)
          = scalarTraceForm k (U ⊗ V)
              ((x ≫ W ◁ q' s n) ≫ ((α_ W (S s) V).inv ≫ D.bendL (b s m) ▷ V)) := by
            simp only [Category.assoc]
        _ = scalarTraceForm k (W ⊗ (S s ⊗ V))
              (((α_ W (S s) V).inv ≫ D.bendL (b s m) ▷ V ≫ x) ≫ W ◁ q' s n) := by
            rw [scalarTraceForm_comp_comm k]
            simp only [Category.assoc]
        _ = scalarTraceForm k (S s ⊗ V) ((D.symm.unbendL (D.bendL (b s m)) ▷ V ≫ Φ) ≫ q' s n) := by
            rw [← D.trace_left]
            congr 1
            simp only [Φ, TraceDual.unbendL, TraceDual.symm]
            generalize D.bendL (b s m) = e
            calc _ = 𝟙 _ ⊗≫ D.η' ▷ (S s ⊗ V) ⊗≫ (Wᘁ : C) ◁ e ▷ V ⊗≫ (Wᘁ : C) ◁ x ⊗≫
                    (((Wᘁ : C) ⊗ W) ◁ q' s n ≫ D.ε ▷ (S s ⊗ V)) ⊗≫ 𝟙 _ := by monoidal
              _ = _ := by rw [whisker_exchange]; monoidal
        _ = _ := by rw [hbs]
    simp only [key]
    rw [Fintype.sum_sigma]
    have hx : D.unbendL (𝟙 _) ▷ V ≫ (α_ W ((Wᘁ : C) ⊗ U) V).hom ≫ W ◁ Φ = x := by
      simp only [Φ, TraceDual.unbendL]
      calc _ = 𝟙 _ ⊗≫ (D.η ▷ (U ⊗ V) ≫ (W ⊗ (Wᘁ : C)) ◁ x) ⊗≫ W ◁ D.ε ▷ Z ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ x ⊗≫
              (D.η ▷ W ≫ (α_ W (Wᘁ : C) W).hom ≫ W ◁ D.ε) ▷ Z ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
        _ = x := by rw [D.zag]; monoidal
    conv_rhs => rw [← hx, ← sum_scalarDim_smul_comp_eq_id hC hS _ b b' hb,
      D.unbendL_sum_smul, sum_whiskerRight, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsum : D.unbendL (∑ i, b' s i ≫ b s i) = ∑ i, D.unbendL (b' s i ≫ b s i) := by
      simpa using D.unbendL_sum_smul Finset.univ (fun _ => (1 : k)) fun i => b' s i ≫ b s i
    rw [Fintype.sum_prod_type, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hsum,
      sum_whiskerRight, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hslide : D.unbendL (b' s m ≫ b s m) ▷ V ≫ (α_ W ((Wᘁ : C) ⊗ U) V).hom ≫ W ◁ Φ =
        D.unbendL (b' s m) ▷ V ≫ (α_ W (S s) V).hom ≫ W ◁ (b s m ▷ V ≫ Φ) := by
      simp only [TraceDual.unbendL]
      monoidal
    conv_rhs => rw [hslide, ← (hq s).1 (b s m ▷ V ≫ Φ), whiskerLeft_sum, Preadditive.comp_sum,
      Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, smul_smul,
      tracePairing_apply]

include hS in
/-- Inserting a splitting family between two Casimir elements whose fixed factors are on
opposite sides, with a strand of `Z` bent to the right. -/
theorem sum_smul_casimir_rotate_right (U V W Z : C) :
    ∑ s, PivotalCategoryB.scalarDim k (S s) •
        (box k U ◁ casimir hC V (S s ⊗ Z) ≫ (α_ (box k U) (box k (S s)) (box k Z)).inv ≫
          casimir hC (U ⊗ S s) W ▷ box k Z) = casimir hC (U ⊗ V) (W ⊗ Z) := by
  have := hC.1.toIsSpherical
  set D := traceDualOfIso k (Iso.refl (Zᘁ : C))
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
    fun _ _ => scalarTraceForm_comp_comm k
  choose b b' hb using fun s => exists_dualPair hC (S s) (V ⊗ (Zᘁ : C))
  choose q q' hq using fun s => exists_dualPair hC (U ⊗ S s) W
  have he := fun s => D.isDualPair_unbendR_bendR hcyc (hb s)
  rw [← eq_casimir hC
    (ι := Σ s, Fin (Module.finrank k (S s ⟶ V ⊗ (Zᘁ : C))) ×
      Fin (Module.finrank k (U ⊗ S s ⟶ W)))
    (fun t => PivotalCategoryB.scalarDim k (S t.1))
    (fun t => U ◁ D.unbendR (b' t.1 t.2.1) ≫ (α_ U (S t.1) Z).inv ≫ q t.1 t.2.2 ▷ Z)
    (fun t => (q' t.1 t.2.2 ▷ Z ≫ (α_ U (S t.1) Z).hom) ≫ U ◁ D.bendR (b t.1 t.2.1))
    fun x => ?_]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [casimir_eq_sum hC (he s), casimir_eq_sum hC (hq s), whiskerLeft_sum,
      Preadditive.sum_comp, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_whiskerRight, Preadditive.comp_sum, Preadditive.comp_sum, Finset.smul_sum]
    simp only [pair_whiskerRight, whiskerLeft_pair, associator_inv_box, pair_comp_pair]
  · let Φ : U ⊗ (V ⊗ (Zᘁ : C)) ⟶ W := (α_ U V (Zᘁ : C)).inv ≫ x ▷ (Zᘁ : C) ≫
      (α_ W Z (Zᘁ : C)).hom ≫ W ◁ D.ε' ≫ (ρ_ W).hom
    have key : ∀ s m n, scalarTraceForm k (U ⊗ V)
        (x ≫ (q' s n ▷ Z ≫ (α_ U (S s) Z).hom) ≫ U ◁ D.bendR (b s m)) =
          scalarTraceForm k (U ⊗ S s) ((U ◁ b s m ≫ Φ) ≫ q' s n) := by
      intro s m n
      have hbs : D.symm.unbendR (D.bendR (b s m)) = b s m := D.symm_unbendR_bendR _
      calc scalarTraceForm k (U ⊗ V)
            (x ≫ (q' s n ▷ Z ≫ (α_ U (S s) Z).hom) ≫ U ◁ D.bendR (b s m))
          = scalarTraceForm k (U ⊗ V)
              ((x ≫ q' s n ▷ Z) ≫ ((α_ U (S s) Z).hom ≫ U ◁ D.bendR (b s m))) := by
            simp only [Category.assoc]
        _ = scalarTraceForm k ((U ⊗ S s) ⊗ Z)
              (((α_ U (S s) Z).hom ≫ U ◁ D.bendR (b s m) ≫ x) ≫ q' s n ▷ Z) := by
            rw [scalarTraceForm_comp_comm k]
            simp only [Category.assoc]
        _ = scalarTraceForm k (U ⊗ S s) ((U ◁ D.symm.unbendR (D.bendR (b s m)) ≫ Φ) ≫ q' s n) := by
            rw [← D.trace_right]
            congr 1
            simp only [Φ, TraceDual.unbendR, TraceDual.symm]
            generalize D.bendR (b s m) = e
            calc _ = 𝟙 _ ⊗≫ (U ⊗ S s) ◁ D.η ⊗≫ U ◁ e ▷ (Zᘁ : C) ⊗≫ x ▷ (Zᘁ : C) ⊗≫
                    (q' s n ▷ (Z ⊗ (Zᘁ : C)) ≫ (U ⊗ S s) ◁ D.ε') ⊗≫ 𝟙 _ := by monoidal
              _ = _ := by rw [← whisker_exchange]; monoidal
        _ = _ := by rw [hbs]
    simp only [key]
    rw [Fintype.sum_sigma]
    have hx : U ◁ D.unbendR (𝟙 _) ≫ (α_ U (V ⊗ (Zᘁ : C)) Z).inv ≫ Φ ▷ Z = x := by
      simp only [Φ, TraceDual.unbendR]
      calc _ = 𝟙 _ ⊗≫ ((U ⊗ V) ◁ D.η' ≫ x ▷ ((Zᘁ : C) ⊗ Z)) ⊗≫ W ◁ D.ε' ▷ Z ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ x ▷ 𝟙_ C ⊗≫
              W ◁ (Z ◁ D.η' ≫ (α_ Z (Zᘁ : C) Z).inv ≫ D.ε' ▷ Z) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
        _ = x := by rw [D.zig']; monoidal
    conv_rhs => rw [← hx, ← sum_scalarDim_smul_comp_eq_id hC hS _ b b' hb,
      D.unbendR_sum_smul, whiskerLeft_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsum : D.unbendR (∑ i, b' s i ≫ b s i) = ∑ i, D.unbendR (b' s i ≫ b s i) := by
      simpa using D.unbendR_sum_smul Finset.univ (fun _ => (1 : k)) fun i => b' s i ≫ b s i
    rw [Fintype.sum_prod_type, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hsum,
      whiskerLeft_sum, Preadditive.sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hslide : U ◁ D.unbendR (b' s m ≫ b s m) ≫ (α_ U (V ⊗ (Zᘁ : C)) Z).inv ≫ Φ ▷ Z =
        U ◁ D.unbendR (b' s m) ≫ (α_ U (S s) Z).inv ≫ (U ◁ b s m ≫ Φ) ▷ Z := by
      simp only [TraceDual.unbendR]
      monoidal
    conv_rhs => rw [hslide, ← (hq s).1 (U ◁ b s m ≫ Φ), sum_whiskerRight, Preadditive.comp_sum,
      Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.comp_smul, smul_smul,
      tracePairing_apply]

end Family

end TensorCat.BoxOp
