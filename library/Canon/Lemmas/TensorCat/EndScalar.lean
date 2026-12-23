import Canon.TensorCat.Basic
import Canon.TensorCat.Scalar
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The scalar of an endomorphism: values and algebraic rules

`TensorCat.endScalar k f` is the unique `a : k` with `a • 𝟙 X = f`, and `0` when there is no
such `a` or more than one.  This file computes it on scalar multiples of the identity, shows
that it is transported by isomorphisms, and proves that on an object `X` whose endomorphism
ring is the ground field (`algebraMap k (End X)` bijective) it is additive, multiplicative and
`k`-linear, with `endScalar k f • 𝟙 X = f`.  The two sources of such objects are the unit
object of a tensor category and, by Schur's lemma, a simple object of a locally finite linear
category over an algebraically closed field.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Basic

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- On an object whose identity is not zero, `a ↦ a • 𝟙 X` is injective. -/
theorem smul_id_injective {X : C} (hX : 𝟙 X ≠ 0) :
    Function.Injective fun a : k => a • 𝟙 X := by
  intro a b h
  by_contra hab
  have h0 : (a - b) • 𝟙 X = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr h
  rcases smul_eq_zero.mp h0 with h1 | h1
  · exact hab (sub_eq_zero.mp h1)
  · exact hX h1

/-- The scalar of `a • 𝟙 X` is `a`, on an object whose identity is not zero. -/
theorem endScalar_smul_id {X : C} (hX : 𝟙 X ≠ 0) (a : k) : endScalar k (a • 𝟙 X) = a := by
  have h : ∃! b : k, b • 𝟙 X = a • 𝟙 X := ⟨a, rfl, fun b hb => smul_id_injective k hX hb⟩
  unfold endScalar
  rw [dif_pos h]
  exact smul_id_injective k hX h.choose_spec.1

/-- The scalar of the identity is `1`, on an object whose identity is not zero. -/
theorem endScalar_id {X : C} (hX : 𝟙 X ≠ 0) : endScalar k (𝟙 X) = 1 := by
  simpa using endScalar_smul_id k hX 1

/-- The scalar of the zero endomorphism is `0`, on every object. -/
theorem endScalar_zero (X : C) : endScalar k (0 : X ⟶ X) = 0 := by
  by_cases hX : 𝟙 X = 0
  · have h : ¬ ∃! b : k, b • 𝟙 X = 0 := by
      rintro ⟨b, -, hb⟩
      have h0 := hb 0 (by simp)
      have h1 := hb 1 (by simp [hX])
      exact zero_ne_one (h0.trans h1.symm)
    unfold endScalar
    rw [dif_neg h]
  · simpa using endScalar_smul_id k hX 0

/-- An endomorphism that is a scalar multiple of the identity is the multiple by its scalar. -/
theorem endScalar_smul_self {X : C} {f : X ⟶ X} (h : ∃ a : k, a • 𝟙 X = f) :
    endScalar k f • 𝟙 X = f := by
  obtain ⟨a, rfl⟩ := h
  by_cases hX : 𝟙 X = 0
  · simp [hX]
  · rw [endScalar_smul_id k hX]

/-- Two endomorphisms, possibly of different objects, that are the same multiples of the
identity have the same scalar. -/
theorem endScalar_eq_of_forall_iff {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y}
    (h : ∀ a : k, a • 𝟙 X = f ↔ a • 𝟙 Y = g) : endScalar k f = endScalar k g := by
  have hiff : (∃! a : k, a • 𝟙 X = f) ↔ ∃! a : k, a • 𝟙 Y = g := existsUnique_congr h
  unfold endScalar
  by_cases hf : ∃! a : k, a • 𝟙 X = f
  · rw [dif_pos hf, dif_pos (hiff.mp hf)]
    exact (hiff.mp hf).unique ((h _).mp hf.choose_spec.1) (hiff.mp hf).choose_spec.1
  · rw [dif_neg hf, dif_neg (mt hiff.mpr hf)]

/-- The scalar of an endomorphism is transported by isomorphisms: if `e : X ≅ Y` intertwines
`f : X ⟶ X` and `g : Y ⟶ Y`, they have the same scalar. -/
theorem endScalar_eq_of_iso {X Y : C} (e : X ≅ Y) {f : X ⟶ X} {g : Y ⟶ Y}
    (h : f ≫ e.hom = e.hom ≫ g) : endScalar k f = endScalar k g := by
  refine endScalar_eq_of_forall_iff k fun a => ⟨?_, ?_⟩
  · rintro rfl
    have : g = e.inv ≫ (a • 𝟙 X) ≫ e.hom := by rw [h, e.inv_hom_id_assoc]
    rw [this]
    simp
  · rintro rfl
    have : f = (e.hom ≫ (a • 𝟙 Y)) ≫ e.inv := by rw [← h, Category.assoc, e.hom_inv_id,
      Category.comp_id]
    rw [this]
    simp

/-- The scalar of a natural endomorphism of the identity functor is the same on isomorphic
objects. -/
theorem endScalar_app_eq_of_iso (θ : 𝟭 C ⟶ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    endScalar k (θ.app X) = endScalar k (θ.app Y) :=
  endScalar_eq_of_iso k e (by simpa using (θ.naturality e.hom).symm)

end Basic

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The structure map `k → End X` of a linear category sends `a` to `a • 𝟙 X`. -/
theorem algebraMap_end_apply (X : C) (a : k) : algebraMap k (End X) a = a • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

variable {X : C} (hX : Function.Bijective (algebraMap k (End X)))

include hX

/-- If `k → End X` is bijective, the identity of `X` is not zero. -/
theorem id_ne_zero_of_bijective_algebraMap : 𝟙 X ≠ 0 := by
  intro h
  have := hX.1 (a₁ := 0) (a₂ := 1) (by rw [algebraMap_end_apply, algebraMap_end_apply, h]; simp)
  exact zero_ne_one this

/-- If `k → End X` is bijective, every endomorphism of `X` is a scalar multiple of the
identity. -/
theorem exists_smul_id_eq (f : X ⟶ X) : ∃ a : k, a • 𝟙 X = f := by
  obtain ⟨a, ha⟩ := hX.2 f
  exact ⟨a, by rw [← algebraMap_end_apply]; exact ha⟩

/-- If `k → End X` is bijective, every endomorphism of `X` is the multiple of the identity by
its scalar. -/
theorem endScalar_smul_id_eq (f : X ⟶ X) : endScalar k f • 𝟙 X = f :=
  endScalar_smul_self k (exists_smul_id_eq hX f)

/-- If `k → End X` is bijective, an endomorphism of `X` is determined by its scalar. -/
theorem endScalar_injective : Function.Injective fun f : X ⟶ X => endScalar k f := by
  intro f g h
  rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g]
  exact congrArg (· • 𝟙 X) h

/-- If `k → End X` is bijective, an endomorphism of `X` is zero exactly when its scalar is. -/
theorem endScalar_eq_zero_iff (f : X ⟶ X) : endScalar k f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← endScalar_smul_id_eq hX f, h, zero_smul]
  · rintro rfl
    exact endScalar_zero k X

/-- If `k → End X` is bijective, the scalar of a sum is the sum of the scalars. -/
theorem endScalar_add (f g : X ⟶ X) : endScalar k (f + g) = endScalar k f + endScalar k g := by
  have h := id_ne_zero_of_bijective_algebraMap hX
  conv_lhs => rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g, ← add_smul]
  exact endScalar_smul_id k h _

/-- If `k → End X` is bijective, the scalar of a multiple is the multiple of the scalar. -/
theorem endScalar_smul (a : k) (f : X ⟶ X) : endScalar k (a • f) = a * endScalar k f := by
  have h := id_ne_zero_of_bijective_algebraMap hX
  conv_lhs => rw [← endScalar_smul_id_eq hX f, smul_smul]
  exact endScalar_smul_id k h _

/-- If `k → End X` is bijective, the scalar of a composite is the product of the scalars. -/
theorem endScalar_comp (f g : X ⟶ X) : endScalar k (f ≫ g) = endScalar k f * endScalar k g := by
  have h := id_ne_zero_of_bijective_algebraMap hX
  conv_lhs => rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
  exact endScalar_smul_id k h _

/-- If `k → End X` is bijective, the scalar of a finite sum is the sum of the scalars. -/
theorem endScalar_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ X)) :
    endScalar k (∑ i ∈ s, f i) = ∑ i ∈ s, endScalar k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using endScalar_zero k X
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, endScalar_add hX, ih]

/-- If `k → End X` is bijective, an automorphism of `X` has a nonzero scalar. -/
theorem endScalar_ne_zero_of_isIso (f : X ⟶ X) [IsIso f] : endScalar k f ≠ 0 := by
  intro h
  have h0 : f = 0 := (endScalar_eq_zero_iff hX f).mp h
  have h1 : f ≫ inv f = (0 : X ⟶ X) ≫ inv f := congrArg (· ≫ inv f) h0
  rw [IsIso.hom_inv_id, zero_comp] at h1
  exact id_ne_zero_of_bijective_algebraMap hX h1

end Scalar

section Schur

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- **Schur's lemma**: in a linear category with kernels over an algebraically closed field,
the endomorphism ring of a simple object with finite-dimensional endomorphisms is the ground
field. -/
theorem bijective_algebraMap_end_of_simple [HasKernels C] (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] : Function.Bijective (algebraMap k (End X)) := by
  constructor
  · intro a b h
    rw [algebraMap_end_apply, algebraMap_end_apply] at h
    exact smul_id_injective k (id_nonzero X) h
  · intro f
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
    exact ⟨c, by rw [algebraMap_end_apply]; exact hc⟩

/-- In a locally finite linear category over an algebraically closed field, the endomorphism
ring of a simple object is the ground field. -/
theorem IsLocallyFinite.bijective_algebraMap_end [IsLocallyFinite k C] (X : C) [Simple X] :
    Function.Bijective (algebraMap k (End X)) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsLocallyFinite.finite_hom (k := k) X X
  exact bijective_algebraMap_end_of_simple k X

end Schur

end TensorCat
