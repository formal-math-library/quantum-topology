import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.BarFinality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Factorisation into collapses and injective maps

A map of multi-simplices which is not injective in some direction factors through an elementary
collapse in that direction, so properties closed under composition hold of every map once they
hold of the injective ones and of the elementary collapses.
-/

open CategoryTheory Simplicial

namespace Canon.MultiSimplex

variable {n : ℕ}

/-- A map not injective in one direction factors through a cellular elementary collapse. -/
theorem exists_collapse_comp {k' k : MultiSimplex n} (g : k' ⟶ k)
    (h : ¬ ∀ i, Function.Injective (g i).toOrderHom) :
    ∃ (m : MultiSimplex n) (σ : k' ⟶ m) (g' : m ⟶ k), σ ≫ g' = g ∧ IsElementaryCollapse σ ∧
      IsCellular σ ∧ ∑ i, (m i).len < ∑ i, (k' i).len := by
  classical
  obtain ⟨i, hi⟩ := not_forall.1 h
  obtain ⟨t, ht⟩ : ∃ t : Fin (k' i).len,
      (g i).toOrderHom t.castSucc = (g i).toOrderHom t.succ := by
    by_contra hne
    push Not at hne
    exact hi (Fin.strictMono_iff_lt_succ.2 fun t ↦
      ((g i).toOrderHom.monotone (Fin.castSucc_le_succ t)).lt_of_ne (hne t)).injective
  let L : ℕ := (k' i).len - 1
  have hL : (k' i).len = L + 1 := (Nat.succ_pred_eq_of_pos t.pos).symm
  let m : MultiSimplex n := Function.update k' i ⦋L⦌
  have hm : (m i).len = L := congrArg SimplexCategory.len (Function.update_self i _ k')
  have hm' : ∀ j, j ≠ i → (m j).len = (k' j).len := fun j hj ↦
    congrArg SimplexCategory.len (Function.update_of_ne hj _ k')
  -- the values of the collapse and of the rest, as natural numbers
  let down : Fin n → ℕ → ℕ := fun j x ↦ if j = i ∧ (t : ℕ) < x then x - 1 else x
  let up : Fin n → ℕ → ℕ := fun j x ↦ if j = i ∧ (t : ℕ) < x then x + 1 else x
  have down_lt : ∀ j (x : Fin ((k' j).len + 1)), down j x < (m j).len + 1 := fun j x ↦ by
    have := x.isLt
    have := t.isLt
    simp only [down]
    rcases eq_or_ne j i with rfl | hj
    · split_ifs <;> omega
    · rw [if_neg (fun h' ↦ hj h'.1), hm' j hj]; omega
  have up_lt : ∀ j (x : Fin ((m j).len + 1)), up j x < (k' j).len + 1 := fun j x ↦ by
    have := x.isLt
    simp only [up]
    rcases eq_or_ne j i with rfl | hj
    · split_ifs <;> omega
    · rw [if_neg (fun h' ↦ hj h'.1)]; have := hm' j hj; omega
  let σ : k' ⟶ m := fun j ↦ SimplexCategory.Hom.mk ⟨fun x ↦ ⟨down j x, down_lt j x⟩, fun x y h ↦ by
    rw [Fin.le_def] at h
    simp only [Fin.mk_le_mk, down]
    split_ifs <;> omega⟩
  let δ : m ⟶ k' := fun j ↦ SimplexCategory.Hom.mk ⟨fun x ↦ ⟨up j x, up_lt j x⟩, fun x y h ↦ by
    rw [Fin.le_def] at h
    simp only [Fin.mk_le_mk, up]
    split_ifs <;> omega⟩
  refine ⟨m, σ, δ ≫ g, funext fun j ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x ↦ ?_)), fun j ↦ ?_, fun j x ↦ ?_, ?_⟩
  · show (g j).toOrderHom ((δ j).toOrderHom ((σ j).toOrderHom x)) = (g j).toOrderHom x
    by_cases hx : j = i ∧ (x : ℕ) = t + 1
    · obtain ⟨rfl, hx⟩ := hx
      rw [show x = t.succ from Fin.ext hx, ← ht]
      refine congrArg _ (Fin.ext ?_)
      show up j (down j ((t : ℕ) + 1)) = (t : ℕ)
      simp [up, down]
    · refine congrArg _ (Fin.ext ?_)
      show up j (down j x) = (x : ℕ)
      simp only [up, down]
      split_ifs <;> simp_all <;> omega
  · rcases eq_or_ne j i with rfl | hj
    · refine Or.inr ⟨t, fun x ↦ ?_⟩
      show down j x = _
      simp only [down, true_and]
      split_ifs <;> omega
    · refine Or.inl fun x y hxy ↦ Fin.ext ?_
      have : down j x = down j y := congrArg Fin.val hxy
      simpa [down, hj] using this
  · show down j ((x : ℕ) + 1) ≤ down j (x : ℕ) + 1
    simp only [down]
    split_ifs <;> omega
  · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, by omega⟩
    rcases eq_or_ne j i with rfl | hj
    · omega
    · exact (hm' j hj).le

/-- A property closed under composition holds of every map if it holds of the injective maps and
of the cellular elementary collapses. -/
theorem hom_induction {motive : ∀ ⦃k' k : MultiSimplex n⦄, (k' ⟶ k) → Prop}
    (injective : ∀ ⦃k' k⦄ (g : k' ⟶ k), (∀ i, Function.Injective (g i).toOrderHom) → motive g)
    (collapse : ∀ ⦃k' k⦄ (g : k' ⟶ k), IsElementaryCollapse g → IsCellular g → motive g)
    (comp : ∀ ⦃k'' k' k⦄ (f : k'' ⟶ k') (g : k' ⟶ k), motive f → motive g → motive (f ≫ g))
    {k' k : MultiSimplex n} (g : k' ⟶ k) : motive g := by
  by_cases h : ∀ i, Function.Injective (g i).toOrderHom
  · exact injective g h
  obtain ⟨m, σ, g', rfl, hσ, hσ', hlt⟩ := exists_collapse_comp g h
  exact comp σ g' (collapse σ hσ hσ') (hom_induction injective collapse comp g')
termination_by ∑ i, (k' i).len

end Canon.MultiSimplex
