/-
Fibre-preserving isomorphisms of the groups of Seifert fibre spaces with boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Invariants
import Canon.Lemmas.Links3.Proofs.Seifert.BorderedGroup
import Canon.Published3.Seifert.FibredIsomorphism
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic

/-!
# Marked isomorphisms and large fibrations

The proofs on Seifert fibre spaces with boundary use marked isomorphisms of the groups, with given
signs, twists and conjugating elements, and large fibrations, which are given by a list of
conditions.  These are the fibre-preserving isomorphisms and the fibrations with boundary over a
hyperbolic orbifold.

## Main results

* `Published3.Links.MarkedIsomorphism.isFibredIsomorphism_iff`: the isomorphisms.
* `Published3.Links.MarkedIsomorphism.isLarge_iff`: the fibrations.
-/

namespace Published3.Links.MarkedIsomorphism

open LowDimensionalTopology Seifert Links.SeifertBordered

variable {ε ε' : Bool} {g g' n n' r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ}

/-- **Fibre-preserving isomorphisms.** An isomorphism is fibre-preserving exactly when it is marked
for some signs, twists and conjugating elements. -/
theorem isFibredIsomorphism_iff (φ : LowDimensionalTopology.SeifertBordered.BorderedGroup ε g n α β ≃*
      LowDimensionalTopology.SeifertBordered.BorderedGroup ε' g' n' α' β') (σ : Fin n ≃ Fin n') :
    IsFibredIsomorphism ((borderedGroupEquiv α β ε g n).symm.trans
        (φ.trans (borderedGroupEquiv α' β' ε' g' n'))) σ ↔
      ∃ a k y s, LowDimensionalTopology.SeifertBordered.IsMarked φ σ a k y s := by
  set e := borderedGroupEquiv α β ε g n
  set e' := borderedGroupEquiv α' β' ε' g' n'
  have h0 : e.symm BorderedGroup.fibre = LowDimensionalTopology.SeifertBordered.fibre :=
    e.symm_apply_eq.2 (borderedGroupEquiv_fibre α β).symm
  have h0' : e' LowDimensionalTopology.SeifertBordered.fibre = BorderedGroup.fibre :=
    borderedGroupEquiv_fibre α' β'
  have h1 : ∀ j, e.symm (BorderedGroup.boundaryLoop j) = LowDimensionalTopology.SeifertBordered.periph j :=
    fun j => e.symm_apply_eq.2 (borderedGroupEquiv_periph α β j).symm
  have h1' : ∀ j, e' (LowDimensionalTopology.SeifertBordered.periph j) = BorderedGroup.boundaryLoop j :=
    borderedGroupEquiv_periph α' β'
  constructor
  · rintro ⟨hf, hb⟩
    choose a k hak using hb
    simp only [isConj_iff] at hak
    choose y hy using hak
    have hs : ∃ s : ℤˣ, φ LowDimensionalTopology.SeifertBordered.fibre =
        LowDimensionalTopology.SeifertBordered.fibre ^ (s : ℤ) := by
      simp only [MulEquiv.trans_apply, h0] at hf
      rw [← h0', ← map_inv, e'.apply_eq_iff_eq, e'.apply_eq_iff_eq] at hf
      rcases hf with hf | hf
      · exact ⟨1, by simpa using hf⟩
      · exact ⟨-1, by simpa using hf⟩
    obtain ⟨s, hs⟩ := hs
    refine ⟨a, k, fun j => e'.symm (y j), s, hs, fun j => e'.injective ?_⟩
    have := hy j
    simp only [MulEquiv.trans_apply, h1] at this
    simp only [map_mul, map_inv, map_zpow, h0', h1', MulEquiv.apply_symm_apply, this]
  · rintro ⟨a, k, y, s, h⟩
    refine ⟨?_, fun j => ⟨a j, k j, isConj_iff.2 ⟨e' (y j), ?_⟩⟩⟩
    · simp only [MulEquiv.trans_apply, h0, h.map_fibre, map_zpow, h0']
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    · simp only [MulEquiv.trans_apply, h1, h.map_periph, map_mul, map_inv, map_zpow, h0', h1']

/-- The contribution of the exceptional fibres to the Euler characteristic. -/
theorem sum_inv_sub_one_le (h : ∀ i, 2 ≤ α i) :
    ∑ i, ((α i : ℚ)⁻¹ - 1) ≤ -(r / 2 : ℚ) := by
  have key : ∀ i, (α i : ℚ)⁻¹ - 1 ≤ -(1 / 2) := fun i => by
    have h2 : (2 : ℚ) ≤ α i := by exact_mod_cast h i
    linarith [inv_anti₀ two_pos h2]
  calc ∑ i, ((α i : ℚ)⁻¹ - 1) ≤ ∑ _i : Fin r, (-(1 / 2) : ℚ) := Finset.sum_le_sum fun i _ => key i
    _ = -(r / 2 : ℚ) := by simp; ring

/-- **Large fibrations.** A fibration is large exactly when it has a boundary, its invariants are
those of exceptional fibres and of a surface, and its base is a hyperbolic orbifold. -/
theorem isLarge_iff : LowDimensionalTopology.SeifertBordered.IsLarge ε g n α ↔
    (0 < n ∧ (∀ i, 2 ≤ α i) ∧ (ε = false → 0 < g)) ∧ IsHyperbolicOrbifold ε g n α := by
  have hpos : ∀ i, (0 : ℚ) ≤ (α i : ℚ)⁻¹ := fun i => by positivity
  constructor
  · intro h
    refine ⟨⟨h.bordered, h.two_le, h.crosscap⟩, ?_⟩
    have hS := sum_inv_sub_one_le h.two_le
    have hn : (1 : ℚ) ≤ n := by exact_mod_cast h.bordered
    have hr : (0 : ℚ) ≤ r := r.cast_nonneg
    unfold IsHyperbolicOrbifold orbifoldEulerChar
    cases ε with
    | true =>
      simp only [if_true]
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · have h3 := h.sphere rfl rfl
        by_cases h2 : n = 1 ∧ r = 2
        · obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨i, hi⟩ := h.notTwoTwo rfl rfl rfl rfl
          have h4 : ∀ j, (α j : ℚ)⁻¹ ≤ 2⁻¹ := fun j =>
            inv_anti₀ two_pos (by exact_mod_cast h.two_le j)
          have h5 : (α i : ℚ)⁻¹ ≤ 3⁻¹ := inv_anti₀ three_pos (by exact_mod_cast hi)
          have h6 : (α 0 : ℚ)⁻¹ + (α 1 : ℚ)⁻¹ < 1 := by
            have := h4 0
            have := h4 1
            fin_cases i <;> simp at h5 <;> linarith
          rw [Fin.sum_univ_two]
          push_cast
          linarith
        · have h4 : 5 ≤ 2 * n + r := by
            have := h.bordered
            omega
          have h5 : (5 : ℚ) ≤ 2 * n + r := by exact_mod_cast h4
          push_cast
          linarith
      · have hg' : (1 : ℚ) ≤ g := by exact_mod_cast hg
        push_cast
        linarith
    | false =>
      simp only [Bool.false_eq_true, if_false]
      have hg := h.crosscap rfl
      have h3 : 5 ≤ 2 * g + 2 * n + r := by
        have := h.projective rfl
        have := h.bordered
        omega
      have h4 : (5 : ℚ) ≤ 2 * g + 2 * n + r := by exact_mod_cast h3
      linarith
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    unfold IsHyperbolicOrbifold orbifoldEulerChar at h
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · rintro rfl rfl
      by_contra hc
      obtain ⟨rfl, rfl⟩ : r = 0 ∧ n = 1 := by omega
      norm_num at h
    · rintro rfl rfl
      by_contra hc
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          (r = 0 ∧ n = 1) ∨ (r = 1 ∧ n = 1) ∨ (r = 0 ∧ n = 2) := by omega
      · norm_num at h
      · have := hpos 0
        norm_num at h
        linarith
      · norm_num at h
    · rintro rfl rfl rfl rfl
      by_contra hc
      push Not at hc
      have h4 : ∀ i, α i = 2 := fun i => by have := h2 i; have := hc i; omega
      norm_num [h4] at h

end Published3.Links.MarkedIsomorphism
