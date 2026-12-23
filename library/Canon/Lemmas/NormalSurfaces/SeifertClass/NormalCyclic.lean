/-
Cyclic normal subgroups of infinite orbifold groups.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldChar
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldTorsion

/-!
# Cyclic normal subgroups of orbifold groups

An infinite orbifold group with a cone of order at least three, or of nonzero characteristic, has
no cyclic normal subgroup but the trivial one: the square of such a cone would commute with a
generator of an infinite one, which would then keep the one coset it fixes.

## Main results

* `NormalSurfaces.SeifertClass.IsOrbifoldSystem.eq_one_of_normal_zpowers_of_cone_or_char`.
-/

namespace NormalSurfaces.SeifertClass

variable {Q : Type} [Group Q] {n r : ℕ} {gen : Fin n → Q} {cone : Fin r → Fin n}
  {L : List (Fin n × Bool)}

/-- An element that generates a normal subgroup of infinite order commutes with squares. -/
theorem commute_sq_of_normal_zpowers {t : Q} (ht : ¬ IsOfFinOrder t)
    (hN : (Subgroup.zpowers t).Normal) (x : Q) : Commute (x ^ 2) t := by
  have h2 : x ^ 2 * t * (x ^ 2)⁻¹ = t := calc
    x ^ 2 * t * (x ^ 2)⁻¹ = x * (x * t * x⁻¹) * x⁻¹ := by rw [pow_two]; group
    _ = t := by
      rcases conj_eq_or_eq_inv_of_normal_zpowers ht hN x with e | e
      · rw [e, e]
      · rw [e, ← conj_inv, e, inv_inv]
  exact mul_inv_eq_iff_eq_mul.1 h2

/-- **An infinite orbifold group with a cone of order at least three, or of characteristic not
zero, has no nontrivial cyclic normal subgroup.** -/
theorem IsOrbifoldSystem.eq_one_of_normal_zpowers_of_cone_or_char [Infinite Q]
    (h : IsOrbifoldSystem gen cone L)
    (hcase : (∃ i, 3 ≤ orderOf (gen (cone i))) ∨
      ∑ i, (orderOf (gen (cone i)) : ℚ)⁻¹ + 2 ≠ n)
    {t : Q} (hN : (Subgroup.zpowers t).Normal) : t = 1 := by
  by_contra hne
  have ht : ¬ IsOfFinOrder t := fun hfin => hne (h.eq_one_of_normal_zpowers hfin hN)
  rcases hcase with ⟨i, hi⟩ | hchar
  · set x := gen (cone i) with hx
    have hsq : x ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf two_ne_zero hi
    obtain ⟨F, -, huniq⟩ := h.existsUnique_fixed (g := x ^ 2) (h.isOfFinOrder i).pow hsq
    have hmem : x ^ 2 ∈ Subgroup.zpowers (gen (cone i)) := Subgroup.npow_mem_zpowers x 2
    have h₁ := huniq ⟨i, QuotientGroup.mk 1⟩ ((smul_coset_eq_iff i 1).2 (by simpa using hmem))
    have h₂ := huniq ⟨i, QuotientGroup.mk t⟩ ((smul_coset_eq_iff i t).2 (by
      rw [mul_assoc, (commute_sq_of_normal_zpowers ht hN x).eq, inv_mul_cancel_left]
      exact hmem))
    have h₃ := eq_of_heq (Sigma.mk.inj_iff.1 (h₁.trans h₂.symm)).2
    rw [QuotientGroup.eq] at h₃
    simp only [inv_one, one_mul] at h₃
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 h₃
    exact ht (h.isOfFinOrder i).zpow
  · exact hchar (h.char_eq_zero_of_normal_zpowers ht hN)

end NormalSurfaces.SeifertClass
