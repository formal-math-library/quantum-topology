import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Finite sums of copies of an object

An object of a preadditive category is a finite sum of copies of another one if there are finitely
many injections and projections.  Let the nonzero endomorphisms of an object be invertible.  Then
summands of finite sums of copies of it are finite sums of copies of it.

## Main definitions and results

* `CategoryTheory.Preadditive.IsSumOfCopies`
* `CategoryTheory.Preadditive.isSumOfCopies_of_summand`
-/

namespace CategoryTheory.Preadditive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- The object `E` is a **finite sum of copies** of `U`. -/
def IsSumOfCopies (U E : C) : Prop :=
  ∃ (n : ℕ) (i : Fin n → (U ⟶ E)) (p : Fin n → (E ⟶ U)),
    (∀ a b, i a ≫ p b = if a = b then 𝟙 U else 0) ∧ ∑ a, p a ≫ i a = 𝟙 E

namespace IsSumOfCopies

variable {U U' E E' : C}

theorem of_iso (h : IsSumOfCopies U E) (u : U ≅ U') (e : E ≅ E') : IsSumOfCopies U' E' := by
  obtain ⟨n, i, p, h₁, h₂⟩ := h
  refine ⟨n, fun a => u.inv ≫ i a ≫ e.hom, fun a => e.inv ≫ p a ≫ u.hom, fun a b => ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, e.hom_inv_id_assoc, reassoc_of% (h₁ a b)]
    split_ifs <;> simp
  · simp_rw [Category.assoc, u.hom_inv_id_assoc]
    rw [← comp_sum]
    simp_rw [← Category.assoc (p _)]
    rw [← sum_comp, h₂, Category.id_comp, e.inv_hom_id]

theorem map (h : IsSumOfCopies U E) (F : C ⥤ D) [F.Additive] :
    IsSumOfCopies (F.obj U) (F.obj E) := by
  obtain ⟨n, i, p, h₁, h₂⟩ := h
  refine ⟨n, fun a => F.map (i a), fun a => F.map (p a), fun a b => ?_, ?_⟩
  · rw [← F.map_comp, h₁]
    split_ifs <;> simp
  · simp_rw [← F.map_comp]
    rw [← F.map_sum, h₂, F.map_id]

theorem of_map {F : C ⥤ D} [F.Additive] [F.Full] [F.Faithful]
    (h : IsSumOfCopies (F.obj U) (F.obj E)) : IsSumOfCopies U E := by
  obtain ⟨n, i, p, h₁, h₂⟩ := h
  refine ⟨n, fun a => F.preimage (i a), fun a => F.preimage (p a), fun a b => F.map_injective ?_,
    F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage, F.map_preimage, h₁]
    split_ifs <;> simp
  · simp_rw [F.map_sum, F.map_comp, F.map_preimage]
    rw [h₂, F.map_id]

end IsSumOfCopies

/-- **Summands of finite sums of copies** of an object whose nonzero endomorphisms are invertible
are finite sums of copies. -/
theorem isSumOfCopies_of_summand {U E : C} (hU : ∀ f : U ⟶ U, f ≠ 0 → IsIso f) {n : ℕ}
    (i : Fin n → (U ⟶ E)) (p : Fin n → (E ⟶ U)) (h : ∑ l, p l ≫ i l = 𝟙 E) :
    IsSumOfCopies U E := by
  induction n with
  | zero => exact ⟨0, i, p, fun a => a.elim0, h⟩
  | succ n ih =>
    by_cases h0 : ∀ a b, i a ≫ p b = if a = b then 𝟙 U else 0
    · exact ⟨n + 1, i, p, h0, h⟩
    push Not at h0
    obtain ⟨a, b, hab⟩ := h0
    have h1 : ∑ l, ((if a = l then 𝟙 U else 0) - i a ≫ p l) ≫ i l = 0 := by
      have h2 : ∑ l, (i a ≫ p l) ≫ i l = i a := by
        simp_rw [Category.assoc]
        rw [← comp_sum, h, Category.comp_id]
      simp_rw [sub_comp]
      rw [Finset.sum_sub_distrib, h2]
      simp [ite_comp]
    have := hU _ (sub_ne_zero.2 (Ne.symm hab))
    let c := inv ((if a = b then 𝟙 U else 0) - i a ≫ p b)
    rw [Fin.sum_univ_succAbove _ b] at h1 h
    have h3 : i b = ∑ l, (-(c ≫ ((if a = b.succAbove l then 𝟙 U else 0) -
        i a ≫ p (b.succAbove l)))) ≫ i (b.succAbove l) := by
      have h4 := congrArg (c ≫ ·) (eq_neg_of_add_eq_zero_left h1)
      simp only [c, IsIso.inv_hom_id_assoc, comp_neg, comp_sum] at h4
      rw [h4, ← Finset.sum_neg_distrib]
      simp only [c, neg_comp, Category.assoc]
    refine ih (fun l => i (b.succAbove l)) (fun l => p (b.succAbove l) + p b ≫
      (-(c ≫ ((if a = b.succAbove l then 𝟙 U else 0) - i a ≫ p (b.succAbove l))))) ?_
    rw [← h]
    conv_rhs => rw [h3]
    rw [comp_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_comp, add_comm, Category.assoc]

/-- A functor that carries a sum of copies of the identity to itself has such sums as values,
naturally. -/
theorem IsSumOfCopies.comp_functor {t : C ⥤ C} (h : IsSumOfCopies (𝟭 C) t) {F : D ⥤ D} (Ψ : C ⥤ D)
    [Ψ.Additive] (κ : Ψ ⋙ F ≅ t ⋙ Ψ) : IsSumOfCopies Ψ (Ψ ⋙ F) :=
  (h.map ((Functor.whiskeringRight C C D).obj Ψ)).of_iso Ψ.leftUnitor κ.symm

omit [Preadditive C] in
/-- **Values of a sum of copies of a functor** are sums of copies of values, linearly over the
endomorphisms of the argument. -/
theorem IsSumOfCopies.exists_values {Ψ : C ⥤ D} {F : D ⥤ D} (h : IsSumOfCopies Ψ (Ψ ⋙ F)) {M : C}
    {N : D} (ι : Ψ.obj M ≅ N) : ∃ (n : ℕ) (i : Fin n → (N ⟶ F.obj N)) (p : Fin n → (F.obj N ⟶ N)),
      (∀ a b, i a ≫ p b = if a = b then 𝟙 N else 0) ∧ ∑ a, p a ≫ i a = 𝟙 (F.obj N) ∧
        ∀ (f : M ⟶ M) a, i a ≫ F.map (ι.inv ≫ Ψ.map f ≫ ι.hom) =
          (ι.inv ≫ Ψ.map f ≫ ι.hom) ≫ i a := by
  obtain ⟨n, i, p, h₁, h₂⟩ := h
  refine ⟨n, fun a => ι.inv ≫ (i a).app M ≫ F.map ι.hom,
    fun a => F.map ι.inv ≫ (p a).app M ≫ ι.hom, fun a b => ?_, ?_, fun f a => ?_⟩
  · have h := congrArg (fun f => f.app M) (h₁ a b)
    simp only [NatTrans.comp_app] at h
    simp only [Category.assoc, ← F.map_comp_assoc, ι.hom_inv_id, F.map_id, Category.id_comp]
    rw [reassoc_of% h]
    split_ifs <;> simp
  · have h := congrArg (fun f => f.app M) h₂
    rw [NatTrans.app_sum] at h
    simp only [NatTrans.comp_app, NatTrans.id_app] at h
    simp only [Category.assoc, ι.hom_inv_id_assoc]
    simp_rw [← Category.assoc ((p _).app M)]
    rw [← comp_sum, ← sum_comp, h]
    simp [← F.map_comp]
  · have h := (i a).naturality f
    simp only [Functor.comp_map] at h
    simp only [Category.assoc, F.map_comp, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h]

end CategoryTheory.Preadditive
