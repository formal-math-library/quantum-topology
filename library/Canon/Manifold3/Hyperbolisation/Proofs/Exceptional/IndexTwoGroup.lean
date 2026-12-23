/-
Groups with a maximal free abelian subgroup of rank two and index two.
-/
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Index two over a maximal `ℤ²`

Let a subgroup isomorphic to `ℤ²` have index two and contain every other such subgroup.  The
group is not abelian, so any two homomorphisms to `ℤ` are dependent.

* `Subgroup.exists_not_commute_of_index_eq_two`;
* `Subgroup.exists_zpow_mul_zpow_eq_one_of_index_eq_two`.

This file contains auxiliary lemmas only.
-/

namespace Subgroup

variable {G : Type*} [Group G] {P : Subgroup G}

/-- An element outside such a subgroup fails to commute with one of its elements. -/
theorem exists_not_commute_of_index_eq_two (e : P ≃* Multiplicative (ℤ × ℤ)) (h2 : P.index = 2)
    (hmax : ∀ H : Subgroup G, Nonempty (H ≃* Multiplicative (ℤ × ℤ)) → H ≤ P) :
    ∃ t : G, ∃ p ∈ P, ¬ Commute t p := by
  have : P.Normal := normal_of_index_eq_two h2
  obtain ⟨t, ht⟩ : ∃ t, t ∉ P := by
    by_contra h
    simp only [not_exists, not_not] at h
    rw [(eq_top_iff' P).2 h, index_top] at h2
    exact one_ne_zero (Nat.succ_injective h2).symm
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hsq : t ^ 2 ∈ P := sq_mem_of_index_two h2 t
  set a := (e ⟨_, hsq⟩).toAdd.1 with ha
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 2 * k + a ≠ 0 := by
    by_cases h : a = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  let u : P := e.symm (.ofAdd (k, 0))
  let v : P := e.symm (.ofAdd (0, 1))
  let s : G := u * t
  have hsv : Commute s v := by
    refine (Commute.mul_left ?_ (hcon t v v.2))
    have : u * v = v * u := e.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val this
  let f : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun m => s ^ m.toAdd.1 * (v : G) ^ m.toAdd.2
      map_one' := by simp
      map_mul' := fun m n => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc, ← mul_assoc (s ^ n.toAdd.1), (hsv.zpow_zpow _ _).eq]
        simp only [mul_assoc] }
  have hs2 : s ^ 2 ∈ P := sq_mem_of_index_two h2 s
  have hes : (e ⟨_, hs2⟩).toAdd.1 = 2 * k + a := by
    have : (⟨_, hs2⟩ : P) = u ^ 2 * ⟨_, hsq⟩ := Subtype.ext
      ((show Commute (u : G) t from (hcon t u u.2).symm).mul_pow 2)
    simp [this, u, ha]
  have hf : Function.Injective f := (injective_iff_map_eq_one f).2 fun m hm => by
    obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective m
    have h1 : s ^ i * (v : G) ^ j = 1 := hm
    have h' : (⟨_, hs2⟩ : P) ^ i * v ^ (2 * j) = 1 := Subtype.ext <| by
      push_cast
      rw [← zpow_natCast s 2, ← zpow_mul, mul_comm ((2 : ℕ) : ℤ) i, zpow_mul, mul_comm 2 j,
        zpow_mul, show ((2 : ℕ) : ℤ) = 2 from rfl, zpow_two, zpow_two]
      calc s ^ i * s ^ i * ((v : G) ^ j * (v : G) ^ j)
          = s ^ i * (v : G) ^ j * (s ^ i * (v : G) ^ j) := by
            rw [mul_assoc, mul_assoc, ← mul_assoc (s ^ i) ((v : G) ^ j) ((v : G) ^ j),
              ← mul_assoc ((v : G) ^ j) (s ^ i), (hsv.zpow_zpow i j).eq]
        _ = 1 := by rw [h1, mul_one]
    have h'' := congrArg (fun z => (e z).toAdd) h'
    simp only [map_mul, map_zpow, map_one, toAdd_mul, toAdd_zpow, toAdd_one,
      show (e v).toAdd = ((0 : ℤ), (1 : ℤ)) by simp [v]] at h''
    obtain ⟨hi, hj⟩ := Prod.ext_iff.1 h''
    simp [hes, hk] at hi
    simp [hi] at hj
    simp [hi, hj]
  have hsP : s ∈ P := hmax f.range ⟨(MonoidHom.ofInjective hf).symm⟩
    ⟨.ofAdd (1, 0), by simp [f]⟩
  exact ht (((mul_mem_cancel_left u.2).1 hsP))

/-- Any two homomorphisms from such a group to the integers are dependent. -/
theorem exists_zpow_mul_zpow_eq_one_of_index_eq_two (e : P ≃* Multiplicative (ℤ × ℤ))
    (h2 : P.index = 2) (hmax : ∀ H : Subgroup G, Nonempty (H ≃* Multiplicative (ℤ × ℤ)) → H ≤ P)
    (φ ψ : G →* Multiplicative ℤ) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ g, φ g ^ a * ψ g ^ b = 1 := by
  have : P.Normal := normal_of_index_eq_two h2
  obtain ⟨t, p, hp, hne⟩ := exists_not_commute_of_index_eq_two e h2 hmax
  let c : P := ⟨t * p * t⁻¹ * p⁻¹, mul_mem (Normal.conj_mem ‹_› p hp t) (inv_mem hp)⟩
  have hc : c ≠ 1 := fun h => hne (commutatorElement_eq_one_iff_commute.1 (congrArg Subtype.val h))
  let e₁ : P := e.symm (.ofAdd (1, 0))
  let e₂ : P := e.symm (.ofAdd (0, 1))
  set u := (e c).toAdd.1
  set v := (e c).toAdd.2
  have hdec : c = e₁ ^ u * e₂ ^ v := e.injective (Multiplicative.toAdd.injective
    (by ext <;> simp [e₁, e₂, u, v]))
  have hker : ∀ χ : G →* Multiplicative ℤ, (χ e₁).toAdd * u + (χ e₂).toAdd * v = 0 := fun χ => by
    have h : χ c = 1 := by simp [c]
    rw [hdec] at h
    have h' := congrArg Multiplicative.toAdd h
    simpa [mul_comm, add_comm] using h'
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hc (by rw [hdec, h.1, h.2]; simp)
  -- a combination that vanishes on both generators vanishes on the subgroup, so on the group
  have hext : ∀ a b : ℤ, a * (φ e₁).toAdd + b * (ψ e₁).toAdd = 0 →
      a * (φ e₂).toAdd + b * (ψ e₂).toAdd = 0 → ∀ g, φ g ^ a * ψ g ^ b = 1 := fun a b h₁ h₂ g => by
    have hsq := sq_mem_of_index_two h2 g
    obtain ⟨⟨i, j⟩, hij⟩ : ∃ z : ℤ × ℤ, (⟨_, hsq⟩ : P) = e₁ ^ z.1 * e₂ ^ z.2 :=
      ⟨(e ⟨_, hsq⟩).toAdd, e.injective (Multiplicative.toAdd.injective
        (by ext <;> simp [e₁, e₂]))⟩
    have hφ := congrArg (fun z => (φ z).toAdd) (congrArg Subtype.val hij)
    have hψ := congrArg (fun z => (ψ z).toAdd) (congrArg Subtype.val hij)
    simp at hφ hψ
    refine Multiplicative.toAdd.injective ?_
    simp
    exact (mul_eq_zero.1 (by linear_combination a * hφ + b * hψ + i * h₁ + j * h₂ :
      2 * (a * (φ g).toAdd + b * (ψ g).toAdd) = 0)).resolve_left two_ne_zero
  set a₁ := (φ e₁).toAdd
  set a₂ := (φ e₂).toAdd
  set b₁ := (ψ e₁).toAdd
  set b₂ := (ψ e₂).toAdd
  have hdet : a₁ * b₂ - a₂ * b₁ = 0 := by
    rcases huv with h | h
    · exact (mul_eq_zero.1 (by linear_combination b₂ * hker φ - a₂ * hker ψ :
        u * (a₁ * b₂ - a₂ * b₁) = 0)).resolve_left h
    · exact (mul_eq_zero.1 (by linear_combination a₁ * hker ψ - b₁ * hker φ :
        v * (a₁ * b₂ - a₂ * b₁) = 0)).resolve_left h
  by_cases h1 : a₁ = 0
  · by_cases h2' : a₂ = 0
    · exact ⟨1, 0, .inl one_ne_zero, hext 1 0 (by simp [h1]) (by simp [h2'])⟩
    · exact ⟨b₂, -a₂, .inr (neg_ne_zero.2 h2'),
        hext _ _ (by linear_combination hdet) (by ring)⟩
  · exact ⟨b₁, -a₁, .inr (neg_ne_zero.2 h1),
      hext _ _ (by ring) (by linear_combination -hdet)⟩

end Subgroup
