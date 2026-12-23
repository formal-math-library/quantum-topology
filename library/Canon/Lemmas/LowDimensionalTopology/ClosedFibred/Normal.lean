/-
Which closed Seifert groups have normal invariants.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.NormalSurfaces.SeifertClass.FlatSubgroup

/-!
# Groups without cyclic subgroups of finite index

A closed Seifert group with normalised pairs whose base is spherical has its fibre of finite index.
So where no cyclic subgroup has finite index the invariants are normal.

## Main results

* `LowDimensionalTopology.ClosedFibred.isAdmissible_of_index_zpowers`: the base is not spherical.
* `LowDimensionalTopology.ClosedFibred.index_zpowers_eq_zero`: groups over a group of rank two.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.ClosedFibred

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- A spherical base has a finite group. -/
theorem finite_orbifold_of_char_pos (h2 : ∀ i, 2 ≤ α i) (hc : ε = false → g ≠ 0)
    (hχ : (genCount ε g r : ℚ) < ∑ i, (α i : ℚ)⁻¹ + 2) : Finite (OrbifoldGroup ε g α) := by
  have hle : ∑ i, (α i : ℚ)⁻¹ ≤ (r : ℚ) / 2 := by
    calc ∑ i, (α i : ℚ)⁻¹ ≤ ∑ _i : Fin r, (2 : ℚ)⁻¹ :=
          sum_le_sum fun i _ => inv_anti₀ two_pos (by exact_mod_cast h2 i)
      _ = (r : ℚ) / 2 := by simp [div_eq_mul_inv]
  have hn : r + 2 * (g * cond ε 2 1) < 4 := by
    have : ((r + 2 * (g * cond ε 2 1) : ℕ) : ℚ) < (4 : ℕ) := by
      push_cast [genCount] at hχ ⊢
      linarith
    exact_mod_cast this
  cases ε
  · have := hc rfl
    simp only [cond_false, mul_one] at hn
    obtain rfl : g = 1 := by omega
    exact finite_orbifold_projective h2 (by omega)
  · simp only [cond_true] at hn
    obtain rfl : g = 0 := by omega
    refine finite_orbifold_sphere h2 (by omega) fun hr => ?_
    subst hr
    simp only [Fin.sum_univ_three, genCount, zero_mul, add_zero, Nat.cast_ofNat] at hχ
    have h0 : ∀ i, (0 : ℚ) < α i := fun i => by
      have := h2 i
      exact_mod_cast (by omega : 0 < α i)
    have := h0 0
    have := h0 1
    have := h0 2
    field_simp at hχ
    simp only [Fin.cast_eq_self]
    exact_mod_cast (by linarith : (α 0 : ℚ) * α 1 * α 2 < α 1 * α 2 + α 0 * α 2 + α 0 * α 1)

/-- **Without a cyclic subgroup of finite index the base is not spherical.** -/
theorem isAdmissible_of_index_zpowers (hr : ∀ i, 0 < β i ∧ β i < α i)
    (hc : ε = false → g ≠ 0) (hno : ∀ z : SeifertGroup ε g α β b, (Subgroup.zpowers z).index = 0) :
    IsAdmissible ε g α β := by
  refine ⟨hr, hc, not_lt.1 fun hlt => ?_⟩
  have := finite_orbifold_of_char_pos (fun i => by have := hr i; omega) hc hlt
  have h := hno (PresentedGroup.of none)
  rw [← ker_toOrbifold, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 toOrbifold_surjective, Subgroup.card_top] at h
  exact Nat.card_pos.ne' h

/-- A group with a subgroup onto the free abelian group of rank two has no cyclic subgroup of
finite index. -/
theorem index_zpowers_eq_zero {G H : Type*} [Group G] [Group H] (i : H →* G)
    (hi : Function.Injective i) (f : H →* Multiplicative (ℤ × ℤ)) (hf : Function.Surjective f)
    (z : G) : (Subgroup.zpowers z).index = 0 := by
  by_contra h0
  have : (Subgroup.zpowers z).FiniteIndex := ⟨h0⟩
  set C := (Subgroup.zpowers z).comap i
  have hC : C.index ≠ 0 := fun e => h0 (by
    rw [Subgroup.index_comap] at e
    exact Subgroup.index_eq_zero_of_relIndex_eq_zero e)
  have : IsCyclic C := isCyclic_of_injective (i.subgroupComap (Subgroup.zpowers z))
    fun a b e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨w, hw⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top (H := C)).1 this
  rw [← hw] at hC
  have hD : (Subgroup.zpowers (f w)).index ≠ 0 := fun e => hC (Nat.eq_zero_of_zero_dvd (by
    rw [← e, ← MonoidHom.map_zpowers]
    exact Subgroup.index_map_dvd _ hf))
  have key : ∀ v : ℤ × ℤ, ∃ n : ℕ, n ≠ 0 ∧ ∃ k : ℤ,
      (n : ℤ) * v.1 = k * (f w).toAdd.1 ∧ (n : ℤ) * v.2 = k * (f w).toAdd.2 := fun v => by
    obtain ⟨n, hn, hmem⟩ : ∃ n : ℕ, n ≠ 0 ∧
        Multiplicative.ofAdd v ^ n ∈ Subgroup.zpowers (f w) :=
      ⟨_, hD, Subgroup.pow_index_mem _ _⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    refine ⟨n, hn, k, ?_⟩
    have := congrArg Multiplicative.toAdd hk
    rw [toAdd_zpow, toAdd_pow, toAdd_ofAdd] at this
    constructor
    · simpa using (congrArg Prod.fst this).symm
    · simpa using (congrArg Prod.snd this).symm
  obtain ⟨n, hn, k, h1, h2⟩ := key (1, 0)
  obtain ⟨m, hm, l, h3, h4⟩ := key (0, 1)
  simp only [mul_one, mul_zero] at h1 h2 h3 h4
  rcases mul_eq_zero.1 h2.symm with rfl | hq
  · simp at h1; exact hn h1
  · rw [hq, mul_zero] at h4
    simp at h4
    exact hm h4

end LowDimensionalTopology.ClosedFibred
