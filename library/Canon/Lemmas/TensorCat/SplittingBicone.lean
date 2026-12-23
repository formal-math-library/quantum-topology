import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums of the members of a splitting family

Every object is a direct sum of members of a splitting family
(`CategoryTheory.IsSplittingFamily.exists_bicone`).
-/

open CategoryTheory.Limits

namespace CategoryTheory.IsSplittingFamily

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C] {J : Type*}
  {S : J → C}

/-- A nonzero morphism between two members has an inverse. -/
theorem exists_comp_eq_id (h : IsSplittingFamily k S) {i j : J} {f : S i ⟶ S j} (hf : f ≠ 0) :
    ∃ g : S j ⟶ S i, g ≫ f = 𝟙 (S j) := by
  obtain rfl : i = j := by
    by_contra hij
    exact hf (h.eq_zero_of_ne hij f)
  obtain ⟨a, rfl⟩ := h.exists_smul_id_eq i f
  have ha : a ≠ 0 := fun h0 => hf (by rw [h0, zero_smul])
  exact ⟨a⁻¹ • 𝟙 _, by rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ ha,
    one_smul]⟩

/-- **Every object is a direct sum of members of a splitting family.** -/
theorem exists_bicone (h : IsSplittingFamily k S) (X : C) :
    ∃ (n : ℕ) (s : Fin n → J) (b : Bicone fun a => S (s a)), Nonempty b.IsBilimit ∧ b.pt = X := by
  classical
  have hex : ∃ n : ℕ, ∃ (s : Fin n → J) (p : ∀ a, X ⟶ S (s a)) (i : ∀ a, S (s a) ⟶ X),
      ∑ a, p a ≫ i a = 𝟙 X := by
    obtain ⟨n, a, ha⟩ := h.exists_sum_comp_eq_id X
    exact ⟨n, fun m => (a m).1, fun m => (a m).2.1, fun m => (a m).2.2, ha⟩
  obtain ⟨s, p, i, hpi⟩ := Nat.find_spec hex
  have hmin {m : ℕ} := Nat.find_min hex (m := m)
  generalize Nat.find hex = n at s p i hpi hmin
  have key (l l' : Fin n) :
      i l ≫ p l' = if e : l = l' then eqToHom (congrArg (fun a => S (s a)) e) else 0 := by
    by_contra hne
    let g (a : Fin n) : S (s l) ⟶ S (s a) :=
      i l ≫ p a - if e : l = a then eqToHom (congrArg (fun a => S (s a)) e) else 0
    have hg : ∑ a, g a ≫ i a = 0 := by
      simp [g, Preadditive.sub_comp, Finset.sum_sub_distrib, ← Preadditive.comp_sum, hpi,
        dite_comp]
    obtain ⟨r, hr⟩ := h.exists_comp_eq_id (f := g l') (sub_ne_zero.2 hne)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l'.pos.ne'
    refine hmin m.lt_succ_self ⟨fun a => s (l'.succAbove a),
      fun a => p (l'.succAbove a) - p l' ≫ r ≫ g (l'.succAbove a), fun a => i (l'.succAbove a), ?_⟩
    rw [Fin.sum_univ_succAbove _ l'] at hpi hg
    have hi : i l' = -∑ a, r ≫ g (l'.succAbove a) ≫ i (l'.succAbove a) := by
      rw [← Preadditive.comp_sum, ← Preadditive.comp_neg, ← eq_neg_of_add_eq_zero_left hg,
        reassoc_of% hr]
    rw [← hpi, hi]
    simp only [Preadditive.sub_comp, Category.assoc, Finset.sum_sub_distrib, Preadditive.comp_neg,
      Preadditive.comp_sum]
    abel
  exact ⟨n, s, ⟨X, p, i, fun l l' => by convert key l l'⟩, ⟨isBilimitOfTotal _ hpi⟩, rfl⟩

end CategoryTheory.IsSplittingFamily
