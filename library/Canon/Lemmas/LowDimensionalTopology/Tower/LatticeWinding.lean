/-
Independent windings on free abelian groups of rank two.
-/
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Windings on free abelian groups of rank two

Two homomorphisms to the integers with a non-zero determinant on a free abelian group of rank two
have no common zero in it but the neutral element.  So their determinant is non-zero on each pair
of independent elements of the group.

## Main results

* `LowDimensionalTopology.Tower.eq_one_of_windings_eq_one`: no common zero.
* `LowDimensionalTopology.Tower.toAdd_mul_ne_of_independent`: **the determinant passes on**.
-/

open Multiplicative

namespace LowDimensionalTopology.Tower

variable {G : Type*} [Group G] {Λ : Subgroup G} {f φ : G →* Multiplicative ℤ}

/-- The windings of a product of powers. -/
theorem toAdd_map_zpow_mul_zpow (f : G →* Multiplicative ℤ) (a b : G) (i j : ℤ) :
    (f (a ^ i * b ^ j)).toAdd = i * (f a).toAdd + j * (f b).toAdd := by
  simp [toAdd_mul, toAdd_zpow]

/-- A free abelian group of rank two is torsion free. -/
theorem eq_one_of_zpow_eq_one_of_mulEquiv (θ : Λ ≃* Multiplicative (ℤ × ℤ)) {g : G} (hg : g ∈ Λ)
    {m : ℤ} (hm : m ≠ 0) (h : g ^ m = 1) : g = 1 := by
  have h' : θ ⟨g, hg⟩ ^ m = 1 := by
    rw [← map_zpow, show (⟨g, hg⟩ : Λ) ^ m = 1 from Subtype.ext (by simpa using h), map_one]
  have h'' : (θ ⟨g, hg⟩).toAdd = 0 :=
    (smul_eq_zero.1 ((toAdd_zpow _ _).symm.trans (congrArg toAdd h'))).resolve_left hm
  simpa using congrArg Subtype.val (θ.injective
    ((show θ ⟨g, hg⟩ = 1 from Multiplicative.toAdd.injective h'').trans θ.map_one.symm))

/-- **With a non-zero determinant the windings have no common zero.** -/
theorem eq_one_of_windings_eq_one (θ : Λ ≃* Multiplicative (ℤ × ℤ)) {a b : G} (ha : a ∈ Λ)
    (hb : b ∈ Λ) (hdet : (f a).toAdd * (φ b).toAdd ≠ (f b).toAdd * (φ a).toAdd) {g : G}
    (hg : g ∈ Λ) (hf : f g = 1) (hφ : φ g = 1) : g = 1 := by
  set v := (θ ⟨a, ha⟩).toAdd
  set w := (θ ⟨b, hb⟩).toAdd
  set p := (θ ⟨g, hg⟩).toAdd
  set d := v.1 * w.2 - w.1 * v.2 with hd
  have key : ∀ l i j : ℤ, l • p = i • v + j • w → g ^ l = a ^ i * b ^ j := fun l i j h => by
    have h' : θ (⟨g, hg⟩ ^ l) = θ (⟨a, ha⟩ ^ i * ⟨b, hb⟩ ^ j) := by
      apply Multiplicative.toAdd.injective
      simp only [map_mul θ, map_zpow θ, toAdd_mul, toAdd_zpow]
      exact h
    simpa using congrArg Subtype.val (θ.injective h')
  have hd0 : d ≠ 0 := fun h0 => hdet (by
    by_cases hv : v = 0
    · have : a = 1 := by simpa using congrArg Subtype.val (θ.injective ((show θ ⟨a, ha⟩ = 1 from
        Multiplicative.toAdd.injective hv).trans θ.map_one.symm))
      simp [this]
    -- the two are dependent
    obtain ⟨i, j, hne, hij⟩ : ∃ i j : ℤ, j ≠ 0 ∧ i • v + j • w = 0 := by
      rcases ne_or_eq v.1 0 with h1 | h1
      · exact ⟨-w.1, v.1, h1, by ext <;> simp <;> linarith⟩
      · have h0' : w.1 * v.2 = 0 := by simpa [hd, h1] using h0
        exact ⟨-w.2, v.2, fun h2 => hv (Prod.ext h1 h2), Prod.ext
          (by simpa [h1, or_comm] using h0') (by simp; ring)⟩
    have h : a ^ i * b ^ j = 1 := (key 0 i j (by rw [hij, zero_smul])).symm.trans (zpow_zero g)
    have h1 := toAdd_map_zpow_mul_zpow f a b i j
    have h2 := toAdd_map_zpow_mul_zpow φ a b i j
    rw [h, map_one, toAdd_one] at h1 h2
    refine mul_left_cancel₀ hne ?_
    linear_combination (f a).toAdd * h2.symm - (φ a).toAdd * h1.symm)
  have h := key d (p.1 * w.2 - p.2 * w.1) (v.1 * p.2 - v.2 * p.1)
    (by ext <;> simp [hd] <;> ring)
  have h1 := toAdd_map_zpow_mul_zpow f a b (p.1 * w.2 - p.2 * w.1) (v.1 * p.2 - v.2 * p.1)
  have h2 := toAdd_map_zpow_mul_zpow φ a b (p.1 * w.2 - p.2 * w.1) (v.1 * p.2 - v.2 * p.1)
  rw [← h, map_zpow, hf, one_zpow, toAdd_one] at h1
  rw [← h, map_zpow, hφ, one_zpow, toAdd_one] at h2
  have hne := sub_ne_zero.2 hdet
  have hi : p.1 * w.2 - p.2 * w.1 = 0 := mul_right_cancel₀ hne (by
    linear_combination (φ b).toAdd * h1.symm - (f b).toAdd * h2.symm)
  have hj : v.1 * p.2 - v.2 * p.1 = 0 := mul_right_cancel₀ hne (by
    linear_combination (f a).toAdd * h2.symm - (φ a).toAdd * h1.symm)
  rw [hi, hj, zpow_zero, zpow_zero, mul_one] at h
  exact eq_one_of_zpow_eq_one_of_mulEquiv θ hg hd0 h

/-- **The determinant passes on** to two independent elements. -/
theorem toAdd_mul_ne_of_independent (θ : Λ ≃* Multiplicative (ℤ × ℤ))
    (hdet : ∃ a ∈ Λ, ∃ b ∈ Λ, (f a).toAdd * (φ b).toAdd ≠ (f b).toAdd * (φ a).toAdd) {p q : G}
    (hp : p ∈ Λ) (hq : q ∈ Λ) (hind : ∀ i j : ℤ, p ^ i * q ^ j = 1 → i = 0 ∧ j = 0) :
    (f p).toAdd * (φ q).toAdd ≠ (f q).toAdd * (φ p).toAdd := by
  obtain ⟨a, ha, b, hb, hdet⟩ := hdet
  intro h
  obtain ⟨i, j, hne, hf, hφ⟩ : ∃ i j : ℤ, (i, j) ≠ (0, 0) ∧
      (f (p ^ i * q ^ j)).toAdd = 0 ∧ (φ (p ^ i * q ^ j)).toAdd = 0 := by
    simp only [toAdd_map_zpow_mul_zpow]
    by_cases hφ0 : (φ q).toAdd = 0 ∧ (φ p).toAdd = 0
    · by_cases hf0 : (f q).toAdd = 0 ∧ (f p).toAdd = 0
      · exact ⟨1, 0, by simp, by simp [hf0], by simp [hφ0]⟩
      · exact ⟨(f q).toAdd, -(f p).toAdd, fun e => hf0 (by simpa using e), by ring,
          by simp [hφ0]⟩
    · exact ⟨(φ q).toAdd, -(φ p).toAdd, fun e => hφ0 (by simpa using e),
        by linear_combination h, by ring⟩
  have h1 := eq_one_of_windings_eq_one θ ha hb hdet (mul_mem (zpow_mem hp i) (zpow_mem hq j))
    (Multiplicative.toAdd.injective (hf.trans toAdd_one.symm))
    (Multiplicative.toAdd.injective (hφ.trans toAdd_one.symm))
  exact hne (by simp [hind i j h1])

end LowDimensionalTopology.Tower
