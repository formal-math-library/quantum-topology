/-
Retracts of finite sums of the values of a monoidal functor on a product.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.Dual.CenterCoendProd
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Retracts of sums of the values of a functor

For a functor `U : X × Y ⥤ R` into a preadditive category, `TensorCat.IsImageRetract U p` says
that the identity of `p` is a finite sum of morphisms through values of `U`, that is, that `p` is
a direct summand of a finite sum of such values.

* `TensorCat.IsImageRetract.of_retract`, `.biproduct`: closure under retracts and finite sums;
* `TensorCat.IsImageRetract.tensor`, `.tensorUnit`, `.exists_exactPairing`: for a monoidal `U`
  out of rigid categories into a rigid category the class is closed under products and duals.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₁} [Category.{v₁} Y]
  {R : Type u₂} [Category.{v₂} R] [Preadditive R] (U : X × Y ⥤ R)

/-- The identity of `p` is a finite sum of morphisms through values of `U`. -/
def IsImageRetract : ObjectProperty R := fun p =>
  ∃ (l : ℕ) (m : Fin l → X) (n : Fin l → Y) (i : ∀ a, p ⟶ U.obj (m a, n a))
    (r : ∀ a, U.obj (m a, n a) ⟶ p), ∑ a, i a ≫ r a = 𝟙 p

variable {U}

namespace IsImageRetract

/-- The class is closed under retracts. -/
theorem of_retract {p q : R} (j : p ⟶ q) (s : q ⟶ p) (hjs : j ≫ s = 𝟙 p)
    (h : IsImageRetract U q) : IsImageRetract U p := by
  obtain ⟨l, m, n, i, r, hir⟩ := h
  refine ⟨l, m, n, fun a => j ≫ i a, fun a => r a ≫ s, ?_⟩
  calc _ = j ≫ (∑ a, i a ≫ r a) ≫ s := by simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 p := by rw [hir, Category.id_comp, hjs]

/-- The class is closed under isomorphisms. -/
theorem of_iso {p q : R} (e : p ≅ q) (h : IsImageRetract U q) : IsImageRetract U p :=
  of_retract e.hom e.inv e.hom_inv_id h

/-- The values of `U` belong to the class. -/
theorem obj (x : X) (y : Y) : IsImageRetract U (U.obj (x, y)) :=
  ⟨1, fun _ => x, fun _ => y, fun _ => 𝟙 _, fun _ => 𝟙 _, by simp⟩

/-- An object whose identity is a finite sum of morphisms through objects of the class belongs
to it. -/
theorem of_sum {p : R} {J : Type*} [Fintype J] (q : J → R) (i : ∀ j, p ⟶ q j)
    (r : ∀ j, q j ⟶ p) (hir : ∑ j, i j ≫ r j = 𝟙 p) (h : ∀ j, IsImageRetract U (q j)) :
    IsImageRetract U p := by
  choose l m n i' r' hir' using h
  let e := Fintype.equivFin (Σ j, Fin (l j))
  refine ⟨_, fun a => m _ (e.symm a).2, fun a => n _ (e.symm a).2,
    fun a => i _ ≫ i' _ (e.symm a).2, fun a => r' _ (e.symm a).2 ≫ r _, ?_⟩
  rw [e.symm.sum_comp (fun s => (i s.1 ≫ i' _ s.2) ≫ r' _ s.2 ≫ r s.1), Fintype.sum_sigma]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hir
  calc _ = i j ≫ (∑ b, i' j b ≫ r' j b) ≫ r j := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = i j ≫ r j := by rw [hir', Category.id_comp]

/-- The class is closed under finite biproducts. -/
theorem biproduct [HasFiniteBiproducts R] {n : ℕ} (V : Fin n → R)
    (h : ∀ a, IsImageRetract U (V a)) : IsImageRetract U (⨁ V) :=
  of_sum V (biproduct.π V) (biproduct.ι V) (biproduct.total) h

variable [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory R]

/-- The unit object belongs to the class. -/
theorem tensorUnit [U.Monoidal] : IsImageRetract U (𝟙_ R) :=
  of_iso (Functor.Monoidal.εIso U) (obj _ _)

variable [MonoidalPreadditive R]

/-- The class is closed under products. -/
theorem tensor [U.Monoidal] {p q : R} (hp : IsImageRetract U p) (hq : IsImageRetract U q) :
    IsImageRetract U (p ⊗ q) := by
  obtain ⟨l, m, n, i, r, hir⟩ := hp
  obtain ⟨l', m', n', i', r', hir'⟩ := hq
  refine of_sum (J := Fin l × Fin l') (fun a => U.obj (m a.1, n a.1) ⊗ U.obj (m' a.2, n' a.2))
    (fun a => i a.1 ⊗ₘ i' a.2) (fun a => r a.1 ⊗ₘ r' a.2) ?_
    (fun a => of_iso (Functor.Monoidal.μIso U _ _) (obj _ _))
  calc _ = (∑ a, i a ≫ r a) ⊗ₘ (∑ b, i' b ≫ r' b) := by
        simp only [tensorHom_def, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
          Preadditive.comp_sum, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        simp [whisker_exchange_assoc]
    _ = 𝟙 (p ⊗ q) := by rw [hir, hir', id_tensorHom_id]

omit [MonoidalCategory X] [MonoidalCategory Y] in
/-- The left mate of a finite sum of morphisms. -/
theorem leftAdjointMate_sum {p q : R} [HasLeftDual p] [HasLeftDual q] {J : Type*} (s : Finset J)
    (f : J → (p ⟶ q)) : (ᘁ(∑ a ∈ s, f a)) = ∑ a ∈ s, ᘁ(f a) := by
  simp [leftAdjointMate, whiskerLeft_sum, sum_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The class is closed under left duals. -/
theorem exists_exactPairing [U.Monoidal] [RigidCategory X] [RigidCategory Y] [RigidCategory R]
    {p : R} (h : IsImageRetract U p) :
    ∃ p' : R, Nonempty (ExactPairing p' p) ∧ IsImageRetract U p' := by
  obtain ⟨l, m, n, i, r, hir⟩ := h
  refine ⟨ᘁp, ⟨inferInstance⟩, of_sum (fun a => ᘁ(U.obj (m a, n a))) (fun a => ᘁ(r a))
    (fun a => ᘁ(i a)) ?_ fun a => ?_⟩
  · simp only [← comp_leftAdjointMate, ← leftAdjointMate_sum, hir, leftAdjointMate_id]
  · let _ : ExactPairing (ᘁ(m a), ᘁ(n a)) (m a, n a) := exactPairingProd _ _ _ _
    exact of_iso (leftDualIso inferInstance
      (Functor.Monoidal.mapExactPairing U (ᘁ(m a), ᘁ(n a)) (m a, n a))) (obj _ _)

end IsImageRetract

end TensorCat
