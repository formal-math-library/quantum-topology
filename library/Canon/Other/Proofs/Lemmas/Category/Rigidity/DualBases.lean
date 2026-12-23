import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Dual bases of morphisms through a splitting family

For a finite splitting family and an object `A` we choose, for each member, morphisms into and
out of `A` that are dual to one another and sum to the identity of `A`. The sum of a bilinear
expression over such a pair of bases is natural in `A`.
-/

open CategoryTheory Limits Module

namespace Canon.IsSplittingFamily

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s)

include h in
theorem exists_dualBases (A : C) :
    ∃ (p : ∀ i, Fin (finrank k (s i ⟶ A)) → (A ⟶ s i))
      (q : ∀ i, Fin (finrank k (s i ⟶ A)) → (s i ⟶ A)),
      (∑ i, ∑ b, p i b ≫ q i b = 𝟙 A) ∧
        ∀ i b c, q i b ≫ p i c = (if b = c then (1 : k) else 0) • 𝟙 (s i) := by
  classical
  obtain ⟨π, ι', htot, hdual⟩ :=
    h.exists_total A Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
  refine ⟨fun i b => π ⟨⟨i, Finset.mem_univ i⟩, b⟩, fun i b => ι' ⟨⟨i, Finset.mem_univ i⟩, b⟩, ?_,
    fun i b c => hdual ⟨i, Finset.mem_univ i⟩ b c⟩
  rw [← htot, Fintype.sum_sigma]
  exact (Finset.sum_coe_sort Finset.univ _).symm.trans rfl

/-- The chosen basis of the morphisms from `A` to a member. -/
noncomputable def proj (A : C) (i : ι) (b : Fin (finrank k (s i ⟶ A))) : A ⟶ s i :=
  (h.exists_dualBases A).choose i b

/-- The chosen basis of the morphisms from a member to `A`, dual to `proj`. -/
noncomputable def incl (A : C) (i : ι) (b : Fin (finrank k (s i ⟶ A))) : s i ⟶ A :=
  (h.exists_dualBases A).choose_spec.choose i b

theorem total (A : C) : ∑ i, ∑ b, h.proj A i b ≫ h.incl A i b = 𝟙 A :=
  (h.exists_dualBases A).choose_spec.choose_spec.1

theorem incl_proj (A : C) (i : ι) (b c : Fin (finrank k (s i ⟶ A))) :
    h.incl A i b ≫ h.proj A i c = (if b = c then (1 : k) else 0) • 𝟙 (s i) :=
  (h.exists_dualBases A).choose_spec.choose_spec.2 i b c

theorem incl_proj_of_ne (A : C) {i j : ι} (hij : i ≠ j) (b : Fin (finrank k (s i ⟶ A)))
    (c : Fin (finrank k (s j ⟶ A))) : h.incl A i b ≫ h.proj A j c = 0 :=
  h.eq_zero i j hij _

theorem eq_sum_incl {A : C} {i : ι} (g : s i ⟶ A) :
    g = ∑ b, (g ≫ h.proj A i b) ≫ h.incl A i b := by
  conv_lhs => rw [← Category.comp_id g, ← h.total A, Preadditive.comp_sum]
  rw [Finset.sum_eq_single i, Preadditive.comp_sum]
  · simp only [Category.assoc]
  · intro j _ hj
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [← Category.assoc, h.eq_zero i j hj.symm (g ≫ h.proj A j b), zero_comp]
  · simp

theorem eq_sum_proj {A : C} {i : ι} (f : A ⟶ s i) :
    f = ∑ b, h.proj A i b ≫ h.incl A i b ≫ f := by
  conv_lhs => rw [← Category.id_comp f, ← h.total A, Preadditive.sum_comp]
  rw [Finset.sum_eq_single i, Preadditive.sum_comp]
  · simp only [Category.assoc]
  · intro j _ hj
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun b _ => by
      rw [Category.assoc, h.eq_zero j i hj (h.incl A j b ≫ f), comp_zero]
  · simp

/-- Sums of a bilinear expression over dual bases are natural in the object. -/
theorem sum_natural {A A' : C} (f : A ⟶ A') (i : ι) {M : Type*} [AddCommGroup M] [Module k M]
    (φ : (s i ⟶ A') →ₗ[k] (A ⟶ s i) →ₗ[k] M) :
    ∑ b, φ (h.incl A i b ≫ f) (h.proj A i b) = ∑ c, φ (h.incl A' i c) (f ≫ h.proj A' i c) := by
  choose d hd using fun b c => h.exists_smul i ((h.incl A i b ≫ f) ≫ h.proj A' i c)
  have hleft : ∀ b, h.incl A i b ≫ f = ∑ c, d b c • h.incl A' i c := fun b => by
    conv_lhs => rw [h.eq_sum_incl (h.incl A i b ≫ f)]
    simp [hd]
  have hright : ∀ c, f ≫ h.proj A' i c = ∑ b, d b c • h.proj A i b := fun c => by
    conv_lhs => rw [h.eq_sum_proj (f ≫ h.proj A' i c)]
    exact Finset.sum_congr rfl fun b _ => by rw [← Category.assoc (h.incl A i b), hd]; simp
  simp only [hleft, hright, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_comm

end Canon.IsSplittingFamily
