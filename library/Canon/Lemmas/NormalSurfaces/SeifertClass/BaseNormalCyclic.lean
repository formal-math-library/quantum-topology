/-
The orbifold groups of non-exceptional symbols have no cyclic normal subgroups.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseTypes
import Canon.Lemmas.NormalSurfaces.SeifertClass.NormalCyclic
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldPresentation

/-!
# Cyclic normal subgroups over non-exceptional bases

The infinite orbifold group of a base off the exceptional list, other than the torus without cone
points, has negative characteristic or a cone of order at least three, so its only cyclic normal
subgroup is trivial.

## Main results

* `NormalSurfaces.SeifertClass.eq_one_of_normal_zpowers_of_not_isExceptional`.
-/

open Manifold3

namespace NormalSurfaces.SeifertClass

/-- The characteristic of a listed symbol counts the generators. -/
theorem baseChar_eq_sum_add_two_sub {I : SeifertSymbol} {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (hpairs : I.pairs = Finset.univ.val.map fun i => (α i, β i)) :
    baseChar I = ∑ i, (α i : ℚ)⁻¹ + 2 - genCount I.orientableBase I.genus r := by
  have hsum : (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum = ∑ i, (1 - (α i : ℚ)⁻¹) := by
    rw [hpairs, Multiset.map_map]
    rfl
  rw [baseChar, hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_one, genCount]
  cases I.orientableBase <;> simp <;> ring

/-- **The orbifold group of a non-exceptional base other than the torus has no nontrivial cyclic
normal subgroup when it is infinite.** -/
theorem eq_one_of_normal_zpowers_of_not_isExceptional {I : SeifertSymbol} (hI : I.IsNormalised)
    (hX : ¬ I.IsExceptional) (hg : I.orientableBase = false → I.genus ≠ 0)
    (hT : ¬ (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0)) {r : ℕ} {α : Fin r → ℕ}
    {β : Fin r → ℤ} (hpairs : I.pairs = Finset.univ.val.map fun i => (α i, β i))
    [Infinite (OrbifoldGroup I.orientableBase I.genus α)]
    (hord : ∀ i, orderOf
      (PresentedGroup.of (cone i) : OrbifoldGroup I.orientableBase I.genus α) = α i)
    {t : OrbifoldGroup I.orientableBase I.genus α} (hN : (Subgroup.zpowers t).Normal) :
    t = 1 := by
  have htwo : ∀ i, 2 ≤ α i := fun i => two_le_of_mem hI (x := (α i, β i))
    (by rw [hpairs]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  refine (isOrbifoldSystem
    fun i => by have := htwo i; omega).eq_one_of_normal_zpowers_of_cone_or_char
    ?_ hN
  simp only [orbifoldGen_coneIndex, hord]
  rcases baseChar_cases hI hX hg with hneg | h | ⟨-, -, hm⟩
  · refine Or.inr fun e => hneg.ne ?_
    rw [baseChar_eq_sum_add_two_sub hpairs, e, sub_self]
  · exact absurd h hT
  · refine Or.inl ?_
    obtain ⟨a, ha, ha3⟩ : ∃ a ∈ I.pairs.map Prod.fst, 3 ≤ a := by
      simp only [rigidTriples, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h <;> rw [h]
      · exact ⟨3, by simp, le_rfl⟩
      · exact ⟨3, by simp, le_rfl⟩
      · exact ⟨3, by simp, le_rfl⟩
      · exact ⟨3, by simp, le_rfl⟩
      · exact ⟨4, by simp, by norm_num⟩
      · exact ⟨3, by simp, le_rfl⟩
    rw [hpairs, Multiset.map_map] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨i, ha3⟩

end NormalSurfaces.SeifertClass
