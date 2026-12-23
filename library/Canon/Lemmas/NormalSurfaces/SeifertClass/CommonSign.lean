/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.BigOperators

/-!
# One sign for all cone generators

A group is given by generators and relators with a character `w`: one relator `c i ^ α i` for
each cone generator `c i` and one relator `R` on which every crossed homomorphism takes the sum of
its values on the cone generators. A function on the relator subgroup that is additive and
`w`-equivariant has an Euler number, its value on `R` less its values on the `c i ^ α i` divided
by `α i`. A homomorphism of two such presentations that sends cone generators to conjugates of
powers of cone generators multiplies all Euler numbers by one integer `d`, and the powers are
congruent to `d` up to the characters of the conjugating elements. If it has an inverse modulo
relators and some Euler number is not zero, then `d` is a sign.

## Main results

* `NormalSurfaces.SeifertClass.IsConeData.exists_degree`: the integer `d`.
* `NormalSurfaces.SeifertClass.IsConeData.exists_sign`: it is a sign for an isomorphism.
* `NormalSurfaces.SeifertClass.exists_isEquivariant_of_extension`: functions from extensions.

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace NormalSurfaces.SeifertClass

variable {F F' E : Type*} [Group F] [Group F'] [Group E] {r r' : ℕ}

/-- The number `±1` that a character gives. -/
def charValue (w : F →* ℤˣ) (u : F) : ℚ := ((w u : ℤˣ) : ℤ)

/-- A character is `1` at the identity. -/
@[simp] theorem charValue_one (w : F →* ℤˣ) : charValue w 1 = 1 := by simp [charValue]

/-- A character is multiplicative. -/
theorem charValue_mul (w : F →* ℤˣ) (u v : F) :
    charValue w (u * v) = charValue w u * charValue w v := by simp [charValue]

/-- A character squares to `1`. -/
theorem charValue_sq (w : F →* ℤˣ) (u : F) : charValue w u * charValue w u = 1 := by
  rcases Int.units_eq_one_or (w u) with h | h <;> simp [charValue, h]

/-- A function that is additive up to the character of the left factor. -/
def IsCrossed (w : F →* ℤˣ) (δ : F → ℚ) : Prop :=
  ∀ u v, δ (u * v) = δ u + charValue w u * δ v

/-- A function additive on a normal subgroup on which conjugation acts by the character. -/
structure IsEquivariant (w : F →* ℤˣ) (N : Subgroup F) (χ : F → ℚ) : Prop where
  /-- The function is additive on the subgroup. -/
  add : ∀ u ∈ N, ∀ v ∈ N, χ (u * v) = χ u + χ v
  /-- Conjugation multiplies the values by the character. -/
  conj : ∀ u, ∀ n ∈ N, χ (u * n * u⁻¹) = charValue w u * χ n

/-- The cone data of a presentation: cone generators with orders, one further relator on which
crossed homomorphisms take the sum of their values on the cones, and crossed homomorphisms dual to
the cones. -/
structure IsConeData (w : F →* ℤˣ) (c : Fin r → F) (α : Fin r → ℕ) (R : F) : Prop where
  /-- The orders are positive. -/
  pos : ∀ i, 0 < α i
  /-- The cones keep the orientation. -/
  char_cone : ∀ i, w (c i) = 1
  /-- The further relator keeps the orientation. -/
  char_relator : w R = 1
  /-- The further relator has the sum of the values on the cones. -/
  crossed_relator : ∀ δ, IsCrossed w δ → δ R = ∑ i, δ (c i)
  /-- Some crossed homomorphism is one on a given cone and zero on the others. -/
  exists_crossed : ∀ j, ∃ δ, IsCrossed w δ ∧ δ (c j) = 1 ∧ ∀ i, i ≠ j → δ (c i) = 0

/-- The subgroup of relators of cone data. -/
def relators (c : Fin r → F) (α : Fin r → ℕ) (R : F) : Subgroup F :=
  Subgroup.normalClosure (insert R (Set.range fun i => c i ^ α i))

/-- The Euler number of a function on the relators. -/
def eulerNumber (c : Fin r → F) (α : Fin r → ℕ) (R : F) (χ : F → ℚ) : ℚ :=
  χ R - ∑ i, χ (c i ^ α i) / α i

variable {w : F →* ℤˣ} {w' : F' →* ℤˣ} {c : Fin r → F} {α : Fin r → ℕ} {R : F}
  {c' : Fin r' → F'} {α' : Fin r' → ℕ} {R' : F'} {χ δ : F → ℚ}

namespace IsCrossed

/-- A crossed function vanishes at the identity. -/
theorem map_one (h : IsCrossed w δ) : δ 1 = 0 := by
  have := h 1 1
  simp only [one_mul, charValue_one] at this
  linarith

/-- The value of a crossed function at an inverse. -/
theorem map_inv (h : IsCrossed w δ) (u : F) : δ u⁻¹ = -(charValue w u * δ u) := by
  have e := h u u⁻¹
  rw [mul_inv_cancel, h.map_one] at e
  linear_combination (-charValue w u) * e - δ u⁻¹ * charValue_sq w u

/-- A crossed function at a conjugate of an element that keeps the orientation. -/
theorem map_conj (h : IsCrossed w δ) (g : F) {v : F} (hv : w v = 1) :
    δ (g * v * g⁻¹) = charValue w g * δ v := by
  have : charValue w v = 1 := by simp [charValue, hv]
  rw [h, h, h.map_inv, charValue_mul, this]
  linear_combination (-δ g) * charValue_sq w g

/-- A crossed function at a power of an element that keeps the orientation. -/
theorem map_pow (h : IsCrossed w δ) {v : F} (hv : w v = 1) (n : ℕ) : δ (v ^ n) = n * δ v := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    have : charValue w (v ^ n) = 1 := by simp [charValue, hv]
    rw [pow_succ, h, ih, this]
    push_cast
    ring

/-- A crossed function at an integral power of an element that keeps the orientation. -/
theorem map_zpow (h : IsCrossed w δ) {v : F} (hv : w v = 1) (n : ℤ) : δ (v ^ n) = n * δ v := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.map_pow hv k
  · have : charValue w (v ^ k) = 1 := by simp [charValue, hv]
    rw [zpow_neg, zpow_natCast, h.map_inv, this, h.map_pow hv]
    simp

end IsCrossed

/-- On a free group crossed homomorphisms take any values on the generators. -/
theorem exists_isCrossed_freeGroup {X : Type*} (w : FreeGroup X →* ℤˣ) (v : X → ℚ) :
    ∃ δ, IsCrossed w δ ∧ ∀ x, δ (FreeGroup.of x) = v x := by
  let P : FreeGroup X →* Equiv.Perm ℚ := FreeGroup.lift fun x =>
    { toFun := fun a => v x + charValue w (FreeGroup.of x) * a
      invFun := fun a => charValue w (FreeGroup.of x) * (a - v x)
      left_inv := fun a => by
        linear_combination a * charValue_sq w (FreeGroup.of x)
      right_inv := fun a => by
        linear_combination (a - v x) * charValue_sq w (FreeGroup.of x) }
  have key : ∀ u a, P u a = P u 0 + charValue w u * a := fun u => by
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of x => simp [P]
    | inv_of x _ =>
      intro a
      have : charValue w (FreeGroup.of x)⁻¹ = charValue w (FreeGroup.of x) := by
        rcases Int.units_eq_one_or (w (FreeGroup.of x)) with h | h <;> simp [charValue, h]
      rw [this]
      simp only [P, _root_.map_inv, FreeGroup.lift_apply_of, Equiv.Perm.inv_def]
      show charValue w (FreeGroup.of x) * (a - v x) =
        charValue w (FreeGroup.of x) * (0 - v x) + charValue w (FreeGroup.of x) * a
      ring
    | mul u u' h h' =>
      intro a
      rw [_root_.map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h', h, h (P u' 0),
        charValue_mul]
      ring
  refine ⟨fun u => P u 0, fun u u' => ?_, fun x => by simp [P]⟩
  show P (u * u') 0 = _
  rw [_root_.map_mul, Equiv.Perm.mul_apply, key u]

namespace IsEquivariant

variable {N : Subgroup F}

/-- An equivariant function vanishes at the identity. -/
theorem map_one (h : IsEquivariant w N χ) : χ 1 = 0 := by
  have := h.add 1 N.one_mem 1 N.one_mem
  simp only [one_mul] at this
  linarith

/-- An equivariant function changes sign on inverses. -/
theorem map_inv (h : IsEquivariant w N χ) {n : F} (hn : n ∈ N) : χ n⁻¹ = -χ n := by
  have e := h.add n hn n⁻¹ (N.inv_mem hn)
  rw [mul_inv_cancel, h.map_one] at e
  linarith

/-- An equivariant function is linear on integral powers. -/
theorem map_zpow (h : IsEquivariant w N χ) {n : F} (hn : n ∈ N) (k : ℤ) :
    χ (n ^ k) = k * χ n := by
  induction k with
  | zero => simp [h.map_one]
  | succ k ih =>
    rw [zpow_add_one, h.add _ (N.zpow_mem hn _) _ hn, ih]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, h.add _ (N.zpow_mem hn _) _ (N.inv_mem hn), ih, h.map_inv hn]
    push_cast
    ring

/-- Composition with a homomorphism that keeps the characters and the subgroups. -/
theorem comp {N' : Subgroup F'} {χ' : F' → ℚ} (h : IsEquivariant w' N' χ') (Φ : F →* F')
    (hw : ∀ u, w' (Φ u) = w u) (hN : ∀ n ∈ N, Φ n ∈ N') : IsEquivariant w N fun u => χ' (Φ u) where
  add u hu v hv := by simpa using h.add _ (hN u hu) _ (hN v hv)
  conj u n hn := by simpa [charValue, hw] using h.conj (Φ u) _ (hN n hn)

end IsEquivariant

namespace IsConeData

variable (hD : IsConeData w c α R) (hD' : IsConeData w' c' α' R')
include hD

/-- The character is trivial on the relators. -/
theorem char_relators {n : F} (hn : n ∈ relators c α R) : w n = 1 := by
  have hle : relators c α R ≤ w.ker := by
    refine Subgroup.normalClosure_le_normal fun x hx => ?_
    rcases hx with rfl | ⟨i, rfl⟩
    · exact hD.char_relator
    · simp [MonoidHom.mem_ker, hD.char_cone i]
  exact hle hn

/-- A crossed function is equivariant on the relators. -/
theorem isEquivariant_of_isCrossed (h : IsCrossed w δ) :
    IsEquivariant w (relators c α R) δ where
  add u hu v _ := by simp [h u v, charValue, hD.char_relators hu]
  conj u n hn := h.map_conj u (hD.char_relators hn)

/-- A crossed homomorphism has Euler number zero. -/
theorem eulerNumber_of_isCrossed (h : IsCrossed w δ) : eulerNumber c α R δ = 0 := by
  rw [eulerNumber, hD.crossed_relator δ h, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => ?_
  have := hD.pos i
  rw [h.map_pow (hD.char_cone i)]
  field_simp
  ring

omit hD in
/-- A relator has the same coordinates for all equivariant functions. -/
theorem exists_coordinates {n : F} (hn : n ∈ relators c α R) :
    ∃ (a₀ : ℤ) (a : Fin r → ℤ), ∀ χ, IsEquivariant w (relators c α R) χ →
      χ n = a₀ * χ R + ∑ i, a i * χ (c i ^ α i) := by
  refine Subgroup.closure_induction
    (p := fun x _ => x ∈ relators c α R ∧ ∃ (a₀ : ℤ) (a : Fin r → ℤ),
      ∀ χ, IsEquivariant w (relators c α R) χ → χ x = a₀ * χ R + ∑ i, a i * χ (c i ^ α i))
    ?_ ?_ ?_ ?_ hn |>.2
  · intro x hx
    have hx' : x ∈ relators c α R := Subgroup.subset_closure hx
    obtain ⟨y, hy, hxy⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨u, rfl⟩ := isConj_iff.1 hxy
    have hyN : y ∈ relators c α R := Subgroup.subset_normalClosure hy
    refine ⟨hx', ?_⟩
    rcases hy with rfl | ⟨j, rfl⟩
    · exact ⟨(w u : ℤˣ), 0, fun χ hχ => by simp [hχ.conj u _ hyN, charValue]⟩
    · refine ⟨0, Pi.single j ((w u : ℤˣ) : ℤ), fun χ hχ => ?_⟩
      rw [hχ.conj u _ hyN, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
        fun h => absurd (mem_univ j) h]
      simp [charValue]
  · exact ⟨one_mem _, 0, 0, fun χ hχ => by simp [hχ.map_one]⟩
  · rintro x y _ _ ⟨hx, a₀, a, ha⟩ ⟨hy, b₀, b, hb⟩
    refine ⟨mul_mem hx hy, a₀ + b₀, a + b, fun χ hχ => ?_⟩
    simp only [hχ.add x hx y hy, ha χ hχ, hb χ hχ, Pi.add_apply, Int.cast_add, add_mul,
      sum_add_distrib]
    ring
  · rintro x _ ⟨hx, a₀, a, ha⟩
    refine ⟨inv_mem hx, -a₀, -a, fun χ hχ => ?_⟩
    simp only [hχ.map_inv hx, ha χ hχ, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib]
    ring

include hD' in
/-- **The degree.** A homomorphism of presentations sending the cones to conjugates of powers of
cones multiplies the Euler numbers by one integer, congruent to each power. -/
theorem exists_degree (σ : Fin r ≃ Fin r') (hα : ∀ i, α' (σ i) = α i) (Φ : F →* F')
    (hw : ∀ u, w' (Φ u) = w u) (hN : ∀ n ∈ relators c α R, Φ n ∈ relators c' α' R')
    (g : Fin r → F') (k : Fin r → ℤ) (hΦ : ∀ i, Φ (c i) = g i * c' (σ i) ^ k i * (g i)⁻¹) :
    ∃ d : ℤ, (∀ i, (α i : ℤ) ∣ ((w' (g i) : ℤˣ) : ℤ) * k i - d) ∧
      ∀ χ, IsEquivariant w' (relators c' α' R') χ →
        eulerNumber c α R (fun u => χ (Φ u)) = d * eulerNumber c' α' R' χ := by
  have hR : R ∈ relators c α R := Subgroup.subset_normalClosure (Set.mem_insert _ _)
  obtain ⟨d, a, hda⟩ := exists_coordinates (w := w') (hN R hR)
  have hk : ∀ i, charValue w' (g i) * k i = d + α i * a (σ i) := by
    intro i
    obtain ⟨δ, hδ, h1, h0⟩ := hD'.exists_crossed (σ i)
    have e := hda δ (hD'.isEquivariant_of_isCrossed hδ)
    rw [hD'.crossed_relator δ hδ, Finset.sum_eq_single (σ i) (fun j _ hj => h0 j hj)
      (fun h => absurd (mem_univ _) h), h1, Finset.sum_eq_single (σ i) (fun j _ hj => by
        rw [hδ.map_pow (hD'.char_cone j), h0 j hj, mul_zero, mul_zero])
      (fun h => absurd (mem_univ _) h), hδ.map_pow (hD'.char_cone _), h1, hα i] at e
    have hδΦ : IsCrossed w fun u => δ (Φ u) := fun u v => by
      simp [hδ (Φ u) (Φ v), charValue, hw]
    have e' : δ (Φ R) = charValue w' (g i) * k i := by
      rw [hD.crossed_relator _ hδΦ, Finset.sum_eq_single i (fun j _ hj => ?_)
        (fun h => absurd (mem_univ _) h)]
      · rw [hΦ, hδ.map_conj _ (by simp [hD'.char_cone]), hδ.map_zpow (hD'.char_cone _), h1]
        simp
      · rw [hΦ, hδ.map_conj _ (by simp [hD'.char_cone]), hδ.map_zpow (hD'.char_cone _),
          h0 _ (σ.injective.ne hj)]
        simp
    linear_combination e.symm.trans e' |>.symm
  refine ⟨d, fun i => ⟨a (σ i), ?_⟩, fun χ hχ => ?_⟩
  · have h := hk i
    rw [charValue] at h
    have h' : ((((w' (g i) : ℤˣ) : ℤ) * k i - d : ℤ) : ℚ) = ((α i * a (σ i) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'
  have hpow : ∀ i, χ (Φ (c i ^ α i)) = charValue w' (g i) * k i * χ (c' (σ i) ^ α i) := by
    intro i
    have hm : c' (σ i) ^ α i ∈ relators c' α' R' :=
      Subgroup.subset_normalClosure (Or.inr ⟨σ i, by simp [hα]⟩)
    rw [_root_.map_pow, hΦ, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hχ.conj _ _ (Subgroup.zpow_mem _ hm _), hχ.map_zpow hm]
    ring
  have hsum : ∀ f : Fin r' → ℚ, ∑ j, f j = ∑ i, f (σ i) := fun f => (σ.sum_comp f).symm
  rw [eulerNumber, eulerNumber, hda χ hχ, hsum fun j => (a j : ℚ) * χ (c' j ^ α' j),
    hsum fun j => χ (c' j ^ α' j) / α' j, mul_sub, mul_sum, add_sub_assoc, ← sum_sub_distrib,
    sub_eq_add_neg ((d : ℚ) * χ R'), ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [hpow, hk, hα]
  have := hD.pos i
  field_simp
  ring

/-- Homomorphisms that agree modulo relators give the same Euler numbers. -/
theorem eulerNumber_comp_eq {N' : Subgroup F'} [hN : N'.Normal] {χ : F' → ℚ}
    (h : IsEquivariant w' N' χ) (Φ Φ₀ : F →* F') (hw : ∀ u, w' (Φ u) = w u)
    (hΦ : ∀ n ∈ relators c α R, Φ₀ n ∈ N') (hmod : ∀ u, Φ u * (Φ₀ u)⁻¹ ∈ N') :
    eulerNumber c α R (fun u => χ (Φ u)) = eulerNumber c α R (fun u => χ (Φ₀ u)) := by
  have hδ : IsCrossed w fun u => χ (Φ u * (Φ₀ u)⁻¹) := fun u v => by
    have hn : Φ u * (Φ v * (Φ₀ v)⁻¹) * (Φ u)⁻¹ ∈ N' := hN.conj_mem _ (hmod v) (Φ u)
    rw [show charValue w u = charValue w' (Φ u) by simp [charValue, hw], ← h.conj _ _ (hmod v),
      add_comm, ← h.add _ hn _ (hmod u)]
    simp [mul_assoc]
  have hval : ∀ n ∈ relators c α R, χ (Φ n) = χ (Φ n * (Φ₀ n)⁻¹) + χ (Φ₀ n) := fun n hn => by
    rw [← h.add _ (hmod n) _ (hΦ n hn), inv_mul_cancel_right]
  have h0 := hD.eulerNumber_of_isCrossed hδ
  rw [eulerNumber] at h0 ⊢
  rw [eulerNumber, hval R (Subgroup.subset_normalClosure (Set.mem_insert _ _)),
    sum_congr rfl fun i _ => show χ (Φ (c i ^ α i)) / α i =
      χ (Φ (c i ^ α i) * (Φ₀ (c i ^ α i))⁻¹) / α i + χ (Φ₀ (c i ^ α i)) / α i by
      rw [hval _ (Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)), add_div], sum_add_distrib]
  linarith

include hD' in
/-- **One sign.** For an isomorphism of presentations with a nonzero Euler number the integer is
a sign. -/
theorem exists_sign (σ : Fin r ≃ Fin r') (hα : ∀ i, α' (σ i) = α i) (Φ : F →* F') (Ψ : F' →* F)
    (hw : ∀ u, w' (Φ u) = w u) (hw' : ∀ u, w (Ψ u) = w' u)
    (hN : ∀ n ∈ relators c α R, Φ n ∈ relators c' α' R')
    (hN' : ∀ n ∈ relators c' α' R', Ψ n ∈ relators c α R)
    (hΨΦ : ∀ u, Ψ (Φ u) * u⁻¹ ∈ relators c α R)
    (g : Fin r → F') (k : Fin r → ℤ) (hΦ : ∀ i, Φ (c i) = g i * c' (σ i) ^ k i * (g i)⁻¹)
    (g' : Fin r' → F) (k' : Fin r' → ℤ)
    (hΨ : ∀ j, Ψ (c' j) = g' j * c (σ.symm j) ^ k' j * (g' j)⁻¹)
    (hne : ∃ χ, IsEquivariant w (relators c α R) χ ∧ eulerNumber c α R χ ≠ 0) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ (∀ i, (α i : ℤ) ∣ ((w' (g i) : ℤˣ) : ℤ) * k i - d) ∧
      ∀ χ, IsEquivariant w' (relators c' α' R') χ →
        eulerNumber c α R (fun u => χ (Φ u)) = d * eulerNumber c' α' R' χ := by
  obtain ⟨d, hd, hde⟩ := hD.exists_degree hD' σ hα Φ hw hN g k hΦ
  obtain ⟨d', -, hde'⟩ := hD'.exists_degree hD σ.symm
    (fun j => by simpa using (hα (σ.symm j)).symm) Ψ hw' hN' g' k' hΨ
  refine ⟨d, ?_, hd, hde⟩
  obtain ⟨χ, hχ, hχ0⟩ := hne
  have e := hD.eulerNumber_comp_eq (hN := Subgroup.normalClosure_normal) hχ (Ψ.comp Φ)
    (MonoidHom.id F) (fun u => by simp [hw, hw']) (fun n hn => hn) hΨΦ
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at e
  rw [hde _ (hχ.comp Ψ hw' hN'), hde' χ hχ] at e
  have : ((d * d' : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    refine mul_right_cancel₀ hχ0 ?_
    linear_combination e
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast this)

end IsConeData

/-- **Functions from extensions.** A homomorphism sending the relators into an infinite cyclic
subgroup on which conjugation acts by the character gives an equivariant function. -/
theorem exists_isEquivariant_of_extension (Θ : F →* E) {t : E}
    (ht : Function.Injective fun m : ℤ => t ^ m)
    (hconj : ∀ u, Θ u * t * (Θ u)⁻¹ = t ^ ((w u : ℤˣ) : ℤ))
    (hR : Θ R ∈ Subgroup.zpowers t) (hc : ∀ i, Θ (c i ^ α i) ∈ Subgroup.zpowers t) :
    ∃ χ, IsEquivariant w (relators c α R) χ ∧
      ∀ n ∈ relators c α R, ∀ m : ℤ, Θ n = t ^ m → χ n = m := by
  let N := relators c α R
  have hpow : ∀ u (m : ℤ), Θ u * t ^ m * (Θ u)⁻¹ = t ^ (((w u : ℤˣ) : ℤ) * m) := fun u m => by
    rw [← conj_zpow, hconj, zpow_mul]
  let M : Subgroup F := (Subgroup.zpowers t).comap Θ
  have hM : M.Normal := ⟨fun n hn u => by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 hn)
    refine Subgroup.mem_comap.2 (Subgroup.mem_zpowers_iff.2 ⟨((w u : ℤˣ) : ℤ) * m, ?_⟩)
    rw [← hpow, hm, _root_.map_mul, _root_.map_mul, _root_.map_inv]⟩
  have hNM : N ≤ M := Subgroup.normalClosure_le_normal fun x hx => by
    rcases hx with rfl | ⟨i, rfl⟩
    · exact hR
    · exact hc i
  have hval : ∀ n : F, ∃ m : ℤ, n ∈ N → Θ n = t ^ m := fun n => by
    by_cases hn : n ∈ N
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.mem_comap.1 (hNM hn))
      exact ⟨m, fun _ => hm.symm⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose val hval using hval
  have huniq : ∀ n ∈ N, ∀ m : ℤ, Θ n = t ^ m → val n = m := fun n hn m hm =>
    ht ((hval n hn).symm.trans hm)
  refine ⟨fun u => val u, ⟨fun u hu v hv => ?_, fun u n hn => ?_⟩,
    fun n hn m hm => congrArg _ (huniq n hn m hm)⟩
  · have := huniq (u * v) (mul_mem hu hv) (val u + val v) (by
      rw [_root_.map_mul, hval u hu, hval v hv, zpow_add])
    simp [this]
  · have := huniq (u * n * u⁻¹) (Subgroup.normalClosure_normal.conj_mem n hn u)
      (((w u : ℤˣ) : ℤ) * val n) (by
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hval n hn, hpow])
    simp [this, charValue]

end NormalSurfaces.SeifertClass
