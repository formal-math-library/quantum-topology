/-
The coend of `Z ↦ Z' ⊗ Z` in a linear monoidal category with a generator whose endomorphism
algebra is separable.
-/
import Canon.Lemmas.TensorCat.Dual.CenterCoend
import Canon.Frobenius.Separable
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The coend of `Z ↦ Z' ⊗ Z` from a separable generator

Let `C` be a `k`-linear monoidal category in which idempotents split, and `g` an object with a
right dual `g'` such that every object is a retract of a finite sum of copies of `g`: there are
`a t : Z ⟶ g` and `b t : g ⟶ Z` with `∑ a t ≫ b t = 𝟙 Z`. Assume that the algebra `End g` is
separable, with separability element `∑ xᵢ ⊗ yᵢ`.

Writing `f'` for the mate of `f`, the endomorphism `p = ∑ (xᵢ)' ⊗ yᵢ` of `g' ⊗ g` is idempotent
and satisfies `w' ▷ g ≫ p = g' ◁ w ≫ p` for every endomorphism `w` of `g`
(`TensorCat.GeneratorCoend.sum_mate_tensor_idem`,
`TensorCat.GeneratorCoend.mate_whiskerRight_comp_sum`). Its image `A`, with the projection
`q : g' ⊗ g ⟶ A`, is the coend of `Z ↦ Z' ⊗ Z`: the structure morphism of `Z` is
`∑ ((b t)' ⊗ a t) ≫ q`, which is dinatural and does not depend on the presentation
(`TensorCat.GeneratorCoend.iotaOf_dinatural`).

The result is `TensorCat.DinaturalCoend.exists_of_separable_generator`: under these hypotheses
there is an additively presented `TensorCat.DinaturalCoend C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Pivotal
open scoped TensorProduct

universe v u w

namespace GeneratorCoend

/-- Every element of a tensor product is a sum of pure tensors indexed by some `Fin r`. -/
theorem exists_fin_sum_tmul {k M N : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N]
    [Module k M] [Module k N] (e : M ⊗[k] N) :
    ∃ (r : ℕ) (x : Fin r → M) (y : Fin r → N), e = ∑ i, x i ⊗ₜ[k] y i := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset e
  refine ⟨S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2, ?_⟩
  rw [← Finset.sum_coe_sort S (fun s => s.1 ⊗ₜ[k] s.2)]
  exact (Fintype.sum_equiv S.equivFin.symm _ _ (fun i => rfl)).symm

section Construction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable (g g' : C) [ExactPairing g g']

variable (k) in
/-- The bilinear map `(a, b) ↦ a' ⊗ b` from pairs of endomorphisms of `g` to endomorphisms of
`g' ⊗ g`, where `a'` is the mate of `a`. -/
def mateTensor : End g →ₗ[k] End g →ₗ[k] (g' ⊗ g ⟶ g' ⊗ g) :=
  LinearMap.mk₂ k (fun a b => rightMate g g' g g' a ⊗ₘ b)
    (fun a a' b => by
      rw [CenterInduction.rightMate_add, MonoidalPreadditive.add_tensor])
    (fun c a b => by
      rw [CenterInduction.rightMate_smul, tensorHom_def, tensorHom_def,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp])
    (fun a b b' => MonoidalPreadditive.tensor_add _ _ _)
    (fun c a b => by
      rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])


/-- The value of `mateTensor` at a pair of endomorphisms `a`, `b` of `g`: the tensor product of
the mate of `a` with `b`. -/
@[simp]
theorem mateTensor_apply (a b : End g) :
    mateTensor k g g' a b = rightMate g g' g g' a ⊗ₘ b :=
  rfl

/-- A separability element of `End g` in explicit form: endomorphisms `x i`, `y i` of `g` with
`∑ y i ≫ x i = 𝟙 g` such that `∑ (x i ≫ w)' ⊗ y i = ∑ (x i)' ⊗ (w ≫ y i)` for every
endomorphism `w`. -/
theorem exists_separability_family (hsep : Frobenius.IsSeparableAlgebra k (End g)) :
    ∃ (r : ℕ) (x y : Fin r → (g ⟶ g)), ∑ i, y i ≫ x i = 𝟙 g ∧
      ∀ w : g ⟶ g, ∑ i, rightMate g g' g g' (x i ≫ w) ⊗ₘ y i =
        ∑ i, rightMate g g' g g' (x i) ⊗ₘ (w ≫ y i) := by
  obtain ⟨e, hc, hm⟩ := hsep
  obtain ⟨r, x, y, rfl⟩ := exists_fin_sum_tmul e
  refine ⟨r, x, y, ?_, fun w => ?_⟩
  · rw [map_sum] at hm
    simp only [LinearMap.mul'_apply] at hm
    exact hm
  · have h := congrArg (TensorProduct.lift (mateTensor k g g')) (hc w)
    rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum] at h
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.lift.tmul,
      mateTensor_apply] at h
    exact h

variable {g g'}

omit [MonoidalPreadditive C] in
/-- The endomorphism `∑ (x i)' ⊗ y i` of `g' ⊗ g` absorbs an endomorphism `w` of `g` on either
factor. -/
theorem mate_whiskerRight_comp_sum {r : ℕ} {x y : Fin r → (g ⟶ g)}
    (hc : ∀ w : g ⟶ g, ∑ i, rightMate g g' g g' (x i ≫ w) ⊗ₘ y i =
      ∑ i, rightMate g g' g g' (x i) ⊗ₘ (w ≫ y i)) (w : g ⟶ g) :
    rightMate g g' g g' w ▷ g ≫ ∑ i, rightMate g g' g g' (x i) ⊗ₘ y i =
      g' ◁ w ≫ ∑ i, rightMate g g' g g' (x i) ⊗ₘ y i := by
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  calc ∑ i, rightMate g g' g g' w ▷ g ≫ (rightMate g g' g g' (x i) ⊗ₘ y i)
      = ∑ i, rightMate g g' g g' (x i ≫ w) ⊗ₘ y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
          ← CenterInduction.rightMate_comp]
    _ = ∑ i, rightMate g g' g g' (x i) ⊗ₘ (w ≫ y i) := hc w
    _ = ∑ i, g' ◁ w ≫ (rightMate g g' g g' (x i) ⊗ₘ y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- The endomorphism `∑ (x i)' ⊗ y i` of `g' ⊗ g` is idempotent. -/
theorem sum_mate_tensor_idem {r : ℕ} {x y : Fin r → (g ⟶ g)} (h1 : ∑ i, y i ≫ x i = 𝟙 g)
    (hc : ∀ w : g ⟶ g, ∑ i, rightMate g g' g g' (x i ≫ w) ⊗ₘ y i =
      ∑ i, rightMate g g' g g' (x i) ⊗ₘ (w ≫ y i)) :
    (∑ i, rightMate g g' g g' (x i) ⊗ₘ y i) ≫ ∑ i, rightMate g g' g g' (x i) ⊗ₘ y i =
      ∑ i, rightMate g g' g g' (x i) ⊗ₘ y i := by
  set p := ∑ i, rightMate g g' g g' (x i) ⊗ₘ y i with hp
  have step : ∀ i, (rightMate g g' g g' (x i) ⊗ₘ y i) ≫ p = g' ◁ (y i ≫ x i) ≫ p := by
    intro i
    rw [tensorHom_def', Category.assoc, hp, mate_whiskerRight_comp_sum hc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc p ≫ p = ∑ i, (rightMate g g' g g' (x i) ⊗ₘ y i) ≫ p := by
        conv_lhs => rw [hp, Preadditive.sum_comp]
    _ = ∑ i, g' ◁ (y i ≫ x i) ≫ p := Finset.sum_congr rfl fun i _ => step i
    _ = p := by
        rw [← Preadditive.sum_comp, ← whiskerLeft_sum, h1,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable (g g') in
/-- The morphism `Z' ⊗ Z ⟶ A` attached to a morphism `q : g' ⊗ g ⟶ A` and finitely many
`a t : Z ⟶ g`, `b t : g ⟶ Z`: the sum of the morphisms `(b t)' ⊗ a t` followed by `q`. -/
def iotaOf {A : C} (q : g' ⊗ g ⟶ A) {Z : C} (Z' : C) [ExactPairing Z Z'] {n : ℕ}
    (a : Fin n → (Z ⟶ g)) (b : Fin n → (g ⟶ Z)) : Z' ⊗ Z ⟶ A :=
  ∑ t, (rightMate g g' Z Z' (b t) ⊗ₘ a t) ≫ q

/-- The morphisms `iotaOf` are dinatural, for any presentations of the two objects as retracts
of sums of copies of `g`; in particular they do not depend on the presentation. -/
theorem iotaOf_dinatural {A : C} {q : g' ⊗ g ⟶ A}
    (hq : ∀ w : g ⟶ g, rightMate g g' g g' w ▷ g ≫ q = g' ◁ w ≫ q) {Z W : C} (Z' W' : C)
    [ExactPairing Z Z'] [ExactPairing W W'] {n : ℕ} (a : Fin n → (Z ⟶ g))
    (b : Fin n → (g ⟶ Z)) (hab : ∑ t, a t ≫ b t = 𝟙 Z) {m : ℕ} (c : Fin m → (W ⟶ g))
    (d : Fin m → (g ⟶ W)) (hcd : ∑ l, c l ≫ d l = 𝟙 W) (f : Z ⟶ W) :
    rightMate Z Z' W W' f ▷ Z ≫ iotaOf g g' q Z' a b = W' ◁ f ≫ iotaOf g g' q W' c d := by
  have key : ∀ t l, (rightMate g g' W W' (b t ≫ f ≫ c l ≫ d l) ⊗ₘ a t) ≫ q =
      (rightMate g g' W W' (d l) ⊗ₘ (a t ≫ b t ≫ f ≫ c l)) ≫ q := by
    intro t l
    have h1 : b t ≫ f ≫ c l ≫ d l = (b t ≫ f ≫ c l) ≫ d l := by
      simp only [Category.assoc]
    rw [h1, CenterInduction.rightMate_comp (Y' := g')]
    calc ((rightMate g g' W W' (d l) ≫ rightMate g g' g g' (b t ≫ f ≫ c l)) ⊗ₘ a t) ≫ q
        = (rightMate g g' W W' (d l) ⊗ₘ a t) ≫ rightMate g g' g g' (b t ≫ f ≫ c l) ▷ g ≫ q := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = (rightMate g g' W W' (d l) ⊗ₘ a t) ≫ g' ◁ (b t ≫ f ≫ c l) ≫ q := by rw [hq]
      _ = _ := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  calc rightMate Z Z' W W' f ▷ Z ≫ iotaOf g g' q Z' a b
      = ∑ t, (rightMate g g' W W' (b t ≫ f) ⊗ₘ a t) ≫ q := by
        rw [iotaOf, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← CenterInduction.rightMate_comp]
    _ = ∑ t, ∑ l, (rightMate g g' W W' (b t ≫ f ≫ c l ≫ d l) ⊗ₘ a t) ≫ q := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Preadditive.sum_comp, ← sum_tensor,
          ← CenterInduction.rightMate_sum]
        congr 3
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, hcd, Category.comp_id]
    _ = ∑ t, ∑ l, (rightMate g g' W W' (d l) ⊗ₘ (a t ≫ b t ≫ f ≫ c l)) ≫ q :=
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => key t l
    _ = ∑ l, ∑ t, (rightMate g g' W W' (d l) ⊗ₘ (a t ≫ b t ≫ f ≫ c l)) ≫ q := Finset.sum_comm
    _ = ∑ l, (rightMate g g' W W' (d l) ⊗ₘ (f ≫ c l)) ≫ q := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Preadditive.sum_comp, ← tensor_sum]
        congr 2
        simp only [← Category.assoc]
        rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, hab, Category.id_comp]
    _ = W' ◁ f ≫ iotaOf g g' q W' c d := by
        rw [iotaOf, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

end Construction

end GeneratorCoend

open GeneratorCoend in
/-- Let `C` be a `k`-linear monoidal category in which idempotents split, and let `g` be an
object with a right dual `g'` such that every object is a retract of a finite sum of copies of
`g` and the algebra `End g` is separable. Then the functor `Z ↦ Z' ⊗ Z` has a coend, presented
additively through `g`: there is an additively presented `DinaturalCoend C`. Its point is the
image of the idempotent `∑ (xᵢ)' ⊗ yᵢ` of `g' ⊗ g`, for a separability element `∑ xᵢ ⊗ yᵢ` of
`End g`. -/
theorem DinaturalCoend.exists_of_separable_generator {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsIdempotentComplete C] (g g' : C) [ExactPairing g g']
    (hg : ∀ q : C, ∃ (n : ℕ) (a : Fin n → (q ⟶ g)) (b : Fin n → (g ⟶ q)), ∑ t, a t ≫ b t = 𝟙 q)
    (hsep : Frobenius.IsSeparableAlgebra k (End g)) :
    ∃ D : DinaturalCoend C, D.IsAdditivelyPresented := by
  obtain ⟨r, x, y, h1, hc⟩ := exists_separability_family (k := k) g g' hsep
  obtain ⟨A, j, q, hjq, hqj⟩ :=
    IsIdempotentComplete.idempotents_split (g' ⊗ g) _ (sum_mate_tensor_idem h1 hc)
  have hq : ∀ w : g ⟶ g, rightMate g g' g g' w ▷ g ≫ q = g' ◁ w ≫ q := by
    intro w
    have hpq : (∑ i, rightMate g g' g g' (x i) ⊗ₘ y i) ≫ q = q := by
      rw [← hqj, Category.assoc, hjq, Category.comp_id]
    rw [← hpq, ← Category.assoc, mate_whiskerRight_comp_sum hc, Category.assoc]
  choose n a b hab using hg
  have hgen : iotaOf g g' q g' (a g) (b g) = q := by
    have h := iotaOf_dinatural hq g' g' (a g) (b g) (hab g) (fun _ : Fin 1 => 𝟙 g)
      (fun _ => 𝟙 g) (by simp) (𝟙 g)
    rw [CenterInduction.rightMate_id, id_whiskerRight, Category.id_comp,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    rw [h, iotaOf, Fin.sum_univ_one, CenterInduction.rightMate_id, tensorHom_id,
      id_whiskerRight, Category.id_comp]
  refine ⟨{ pt := A
            ι := fun Z Z' _ => iotaOf g g' q Z' (a Z) (b Z)
            ι_dinatural := fun Z Z' W W' _ _ f =>
              iotaOf_dinatural hq Z' W' _ _ (hab Z) _ _ (hab W) f
            gen := g
            gen' := g'
            π := j
            π_ι := by rw [hgen, hjq] }, ?_⟩
  intro Z Z' _
  refine ⟨n Z * r, fun s => x (finProdFinEquiv.symm s).2 ≫ b Z (finProdFinEquiv.symm s).1,
    fun s => a Z (finProdFinEquiv.symm s).1 ≫ y (finProdFinEquiv.symm s).2, ?_, ?_⟩
  · rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun ti : Fin (n Z) × Fin r => (a Z ti.1 ≫ y ti.2) ≫ x ti.2 ≫ b Z ti.1) (fun s => rfl),
      Fintype.sum_prod_type]
    calc ∑ t, ∑ i, (a Z t ≫ y i) ≫ x i ≫ b Z t
        = ∑ t, a Z t ≫ (∑ i, y i ≫ x i) ≫ b Z t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = 𝟙 Z := by
          simp only [h1, Category.id_comp, hab]
  · change iotaOf g g' q Z' (a Z) (b Z) ≫ j = _
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun ti : Fin (n Z) × Fin r =>
        rightMate g g' Z Z' (x ti.2 ≫ b Z ti.1) ⊗ₘ (a Z ti.1 ≫ y ti.2)) (fun s => rfl),
      Fintype.sum_prod_type, iotaOf, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Category.assoc, hqj, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensorHom_comp_tensorHom, ← CenterInduction.rightMate_comp]

end TensorCat
