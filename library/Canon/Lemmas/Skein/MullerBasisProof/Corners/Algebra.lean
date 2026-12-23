/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Bases made of a family and of inverses of some of its multipliers

Let `A` be an algebra over a commutative ring `R`, let `X ν`, `ν ∈ adm`, be a linearly
independent family indexed by a set of vectors, and let multiplication on either side by an
element `Cp p` shift the index of the family by `v p`, up to a unit of `R`.  Suppose that each
`Cp p` has a right inverse `Cm p` up to a unit and that every element of `A` times a product of
some `Cp p` lies in the span of the family.  In the reduced stated skein algebra the family is
that of the plus diagrams, `Cp p` and `Cm p` are the corner arcs at the boundary puncture `p`
with the states `+`, `+` and `-`, `-`.

Then the elements `Cm p₁ ⋯ Cm pₗ X ν` such that no `pᵢ` can be cancelled in `ν` span `A`, and
a family of unit multiples of such products is linearly independent as soon as its weights
`ν - v p₁ - ⋯ - v pₗ` are pairwise different.

## Main statements

* `Skein.IsCornerFamily`: the hypotheses.
* `Skein.IsCornerFamily.span_cornerProduct_eq_top`: spanning.
* `Skein.IsCornerFamily.linearIndependent_of_weight_injective`: independence.
-/

open MulAction Set

namespace Skein

variable (R : Type*) {A P V : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V]

/-- The elements `Cp p` shift the index of the family `X` on `adm` by `v p` from both sides, up
to units; they have right inverses `Cm p` up to units; products with them bring every element
into the span of the family, which is linearly independent and contains the unit. -/
structure IsCornerFamily (Cp Cm : P → A) (v : P → V) (adm : Set V) (X : V → A) : Prop where
  /-- The indices are kept by the shifts. -/
  add_mem : ∀ p, ∀ ν ∈ adm, ν + v p ∈ adm
  /-- The shift from the left. -/
  cp_mul : ∀ p, ∀ ν ∈ adm, Cp p * X ν ∈ orbit Rˣ (X (ν + v p))
  /-- The shift from the right. -/
  mul_cp : ∀ p, ∀ ν ∈ adm, X ν * Cp p ∈ orbit Rˣ (X (ν + v p))
  /-- The right inverses. -/
  cp_mul_cm : ∀ p, Cp p * Cm p ∈ orbit Rˣ (1 : A)
  /-- The index of the unit. -/
  zero_mem : (0 : V) ∈ adm
  /-- The unit belongs to the family. -/
  eq_one : X 0 = 1
  /-- The family is linearly independent. -/
  linearIndependent : LinearIndependent R fun ν : adm => X ν
  /-- Every element is brought into the span of the family. -/
  exists_mul_mem : ∀ a, ∃ L : List P, a * (L.map Cp).prod ∈ Submodule.span R (X '' adm)

variable {R}

namespace CornerFamily

/-- A unit multiple stays one after multiplication on the left. -/
theorem mul_left_mem_orbit {x y : A} (c : A) (h : x ∈ orbit Rˣ y) : c * x ∈ orbit Rˣ (c * y) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, (mul_smul_comm _ _ _).symm⟩

/-- A unit multiple stays one after multiplication on the right. -/
theorem mul_right_mem_orbit {x y : A} (c : A) (h : x ∈ orbit Rˣ y) :
    x * c ∈ orbit Rˣ (y * c) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u, (smul_mul_assoc _ _ _).symm⟩

/-- Being a unit multiple is transitive. -/
theorem mem_orbit_trans {α : Type*} [MulAction Rˣ α] {x y z : α} (h : x ∈ orbit Rˣ y)
    (h' : y ∈ orbit Rˣ z) : x ∈ orbit Rˣ z :=
  orbit_eq_iff.2 h' ▸ h

/-- Products of unit multiples are unit multiples of the products. -/
theorem orbit_mul_orbit {x y x' y' : A} (h : x ∈ orbit Rˣ y) (h' : x' ∈ orbit Rˣ y') :
    x * x' ∈ orbit Rˣ (y * y') :=
  mem_orbit_trans (mul_right_mem_orbit x' h) (mul_left_mem_orbit y h')

/-- Commutation up to units passes to permuted products. -/
theorem prod_mem_orbit_of_perm {C : P → A} (hC : ∀ p q, C p * C q ∈ orbit Rˣ (C q * C p))
    {L L' : List P} (h : L.Perm L') : (L.map C).prod ∈ orbit Rˣ (L'.map C).prod := by
  induction h with
  | nil => exact mem_orbit_self _
  | cons p _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_left_mem_orbit _ ih
  | swap p q L =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact mul_right_mem_orbit _ (hC q p)
  | trans _ _ ih ih' => exact mem_orbit_trans ih ih'

end CornerFamily

open CornerFamily

namespace IsCornerFamily

variable {Cp Cm : P → A} {v : P → V} {adm : Set V} {X : V → A}
  (h : IsCornerFamily R Cp Cm v adm X)
include h

theorem cp_comm (p q : P) : Cp p * Cp q ∈ orbit Rˣ (Cp q * Cp p) := by
  have key : ∀ p q : P, Cp p * Cp q ∈ orbit Rˣ (X (v p + v q)) := by
    intro p q
    have h1 := h.cp_mul q 0 h.zero_mem
    rw [h.eq_one, mul_one, zero_add] at h1
    refine mem_orbit_trans (mul_left_mem_orbit _ h1) ?_
    have := h.cp_mul p _ (by simpa using h.add_mem q 0 h.zero_mem)
    rwa [add_comm (v q)] at this
  exact mem_orbit_trans (key p q) (add_comm (v p) (v q) ▸ mem_orbit_symm.1 (key q p))

theorem prod_cp_mul (L : List P) {ν : V} (hν : ν ∈ adm) :
    ν + (L.map v).sum ∈ adm ∧ (L.map Cp).prod * X ν ∈ orbit Rˣ (X (ν + (L.map v).sum)) := by
  induction L with
  | nil => simpa using hν
  | cons p L ih =>
    have e : ν + ((p :: L).map v).sum = ν + (L.map v).sum + v p := by
      simp only [List.map_cons, List.sum_cons]
      abel
    rw [e]
    refine ⟨h.add_mem p _ ih.1, ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    exact mem_orbit_trans (mul_left_mem_orbit _ ih.2) (h.cp_mul p _ ih.1)

/-- A product of the `Cp p` times the product of the `Cm p` in the opposite order is a unit. -/
theorem prod_cp_mul_prod_cm (L : List P) :
    (L.map Cp).prod * (L.reverse.map Cm).prod ∈ orbit Rˣ (1 : A) := by
  induction L with
  | nil => simp [mem_orbit_self]
  | cons p L ih =>
    have e : ((p :: L).map Cp).prod * ((p :: L).reverse.map Cm).prod =
        Cp p * ((L.map Cp).prod * (L.reverse.map Cm).prod) * Cm p := by
      simp [mul_assoc]
    rw [e]
    refine mem_orbit_trans (mul_right_mem_orbit _ (mul_left_mem_orbit _ ih)) ?_
    rw [mul_one]
    exact h.cp_mul_cm p

/-- Multiplication by `Cp p` on the left is injective. -/
theorem cp_mul_eq_zero {p : P} {a : A} (ha : Cp p * a = 0) : a = 0 := by
  classical
  obtain ⟨L, hL⟩ := h.exists_mul_mem a
  rw [image_eq_range] at hL
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hL
  choose u hu using fun ν : adm => h.cp_mul p ν.1 ν.2
  have hz : (c.sum fun ν e => (e * u ν) • X (ν.1 + v p)) = 0 := by
    calc (c.sum fun ν e => (e * u ν) • X (ν.1 + v p))
        = Cp p * (c.sum fun ν e => e • X ν.1) := by
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun ν _ => ?_
          simp only [mul_smul_comm, ← hu ν, Units.smul_def, smul_smul]
      _ = 0 := by rw [hc, ← mul_assoc, ha, zero_mul]
  have hli : LinearIndependent R fun ν : adm => X (ν.1 + v p) :=
    h.linearIndependent.comp (fun ν : adm => ⟨ν.1 + v p, h.add_mem p _ ν.2⟩)
      fun ν ν' e => Subtype.ext (add_right_cancel (congrArg Subtype.val e))
  have hc0 : ∀ ν : adm, c ν = 0 := fun ν => by
    by_cases hν : ν ∈ c.support
    · have := linearIndependent_iff'.1 hli c.support (fun ν => c ν * u ν) hz ν hν
      exact (Units.mul_left_eq_zero _).1 this
    · exact Finsupp.notMem_support_iff.1 hν
  have hzero : a * (L.map Cp).prod = 0 := by
    rw [← hc, Finsupp.ext (g := 0) hc0, Finsupp.sum_zero_index]
  obtain ⟨w, hw⟩ := h.prod_cp_mul_prod_cm L
  have h1 : a * (w • (1 : A)) = 0 := by
    rw [show (w • (1 : A)) = _ from hw, ← mul_assoc, hzero, zero_mul]
  rwa [mul_smul_comm, mul_one, smul_eq_zero_iff_eq] at h1

/-- The right inverses are left inverses, up to units. -/
theorem cm_mul_cp (p : P) : Cm p * Cp p ∈ orbit Rˣ (1 : A) := by
  obtain ⟨u, hu⟩ := h.cp_mul_cm p
  refine ⟨u, (sub_eq_zero.1 (h.cp_mul_eq_zero (p := p) ?_)).symm⟩
  rw [mul_sub, ← mul_assoc, show Cp p * Cm p = u • (1 : A) from hu.symm, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, sub_self]

theorem cm_comm (p q : P) : Cm p * Cm q ∈ orbit Rˣ (Cm q * Cm p) := by
  have hl : Cm p * Cm q * (Cp q * Cp p) ∈ orbit Rˣ (1 : A) := by
    rw [show Cm p * Cm q * (Cp q * Cp p) = Cm p * (Cm q * Cp q) * Cp p by simp only [mul_assoc]]
    refine mem_orbit_trans (mul_right_mem_orbit _ (mul_left_mem_orbit _ (h.cm_mul_cp q))) ?_
    rw [mul_one]
    exact h.cm_mul_cp p
  have hr : Cp p * Cp q * (Cm q * Cm p) ∈ orbit Rˣ (1 : A) := by
    rw [show Cp p * Cp q * (Cm q * Cm p) = Cp p * (Cp q * Cm q) * Cm p by simp only [mul_assoc]]
    refine mem_orbit_trans (mul_right_mem_orbit _ (mul_left_mem_orbit _ (h.cp_mul_cm q))) ?_
    rw [mul_one]
    exact h.cp_mul_cm p
  have h1 := mem_orbit_symm.1 (mul_left_mem_orbit (Cm p * Cm q) hr)
  rw [mul_one, ← mul_assoc] at h1
  refine mem_orbit_trans h1 (mem_orbit_trans (mul_right_mem_orbit _
    (mul_left_mem_orbit _ (h.cp_comm p q))) ?_)
  have h2 := mul_right_mem_orbit (Cm q * Cm p) hl
  rwa [one_mul] at h2

theorem mul_cm_mem_orbit (p : P) {ν : V} (hν : ν ∈ adm) :
    X ν * Cm p ∈ orbit Rˣ (Cm p * X ν) := by
  have h1 : X ν * Cm p ∈ orbit Rˣ (Cm p * (Cp p * X ν) * Cm p) := by
    refine mem_orbit_symm.1 ?_
    rw [show Cm p * (Cp p * X ν) * Cm p = Cm p * Cp p * (X ν * Cm p) by simp only [mul_assoc]]
    have := mul_right_mem_orbit (X ν * Cm p) (h.cm_mul_cp p)
    rwa [one_mul] at this
  have h2 : Cp p * X ν ∈ orbit Rˣ (X ν * Cp p) :=
    mem_orbit_trans (h.cp_mul p ν hν) (mem_orbit_symm.1 (h.mul_cp p ν hν))
  refine mem_orbit_trans h1
    (mem_orbit_trans (mul_right_mem_orbit _ (mul_left_mem_orbit _ h2)) ?_)
  rw [show Cm p * (X ν * Cp p) * Cm p = Cm p * X ν * (Cp p * Cm p) by simp only [mul_assoc]]
  have := mul_left_mem_orbit (Cm p * X ν) (h.cp_mul_cm p)
  rwa [mul_one] at this

theorem mul_prod_cm_mem_orbit (L : List P) {ν : V} (hν : ν ∈ adm) :
    X ν * (L.map Cm).prod ∈ orbit Rˣ ((L.map Cm).prod * X ν) := by
  induction L with
  | nil => simp [mem_orbit_self]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    refine mem_orbit_trans (mul_right_mem_orbit _ (h.mul_cm_mem_orbit p hν)) ?_
    rw [mul_assoc, mul_assoc]
    exact mul_left_mem_orbit _ ih

/-- The product of `Cm p` and of a member from which `p` can be cancelled. -/
theorem cm_mul_mem_orbit {p : P} {ν : V} (hν : ν - v p ∈ adm) :
    Cm p * X ν ∈ orbit Rˣ (X (ν - v p)) := by
  have h1 := mul_left_mem_orbit (Cm p) (mem_orbit_symm.1 (h.cp_mul p _ hν))
  rw [sub_add_cancel] at h1
  refine mem_orbit_trans h1 ?_
  rw [← mul_assoc]
  have := mul_right_mem_orbit (X (ν - v p)) (h.cm_mul_cp p)
  rwa [one_mul] at this

/-- **Spanning.**  Let `size` decrease by every shift, and let `Red p ν` hold unless `p` can be
cancelled in `ν`.  The products `Cm p₁ ⋯ Cm pₗ X ν` with `Red pᵢ ν` for all `i` span. -/
theorem span_cornerProduct_eq_top (size : V → ℕ) (Red : P → V → Prop)
    (hred : ∀ p, ∀ ν ∈ adm, ¬ Red p ν → ν - v p ∈ adm ∧ size (ν - v p) < size ν) :
    Submodule.span R {z : A | ∃ (L : List P) (ν : V), ν ∈ adm ∧ (∀ p ∈ L, Red p ν) ∧
      z = (L.map Cm).prod * X ν} = ⊤ := by
  classical
  set M := Submodule.span R {z : A | ∃ (L : List P) (ν : V), ν ∈ adm ∧ (∀ p ∈ L, Red p ν) ∧
    z = (L.map Cm).prod * X ν}
  have horbit : ∀ {x y : A}, x ∈ orbit Rˣ y → y ∈ M → x ∈ M := by
    rintro x y ⟨u, rfl⟩ hy
    exact M.smul_mem (u : R) hy
  have key : ∀ (n : ℕ) (ν : V), size ν ≤ n → ν ∈ adm → ∀ L : List P,
      (L.map Cm).prod * X ν ∈ M := by
    intro n
    induction n with
    | zero =>
      intro ν hn hν L
      refine Submodule.subset_span ⟨L, ν, hν, fun p _ => ?_, rfl⟩
      by_contra hp
      have := (hred p ν hν hp).2
      omega
    | succ n ih =>
      intro ν hn hν L
      by_cases hall : ∀ p ∈ L, Red p ν
      · exact Submodule.subset_span ⟨L, ν, hν, hall, rfl⟩
      push Not at hall
      obtain ⟨p, hp, hnr⟩ := hall
      obtain ⟨hmem, hlt⟩ := hred p ν hν hnr
      have hperm : L.Perm (L.erase p ++ [p]) :=
        (List.perm_cons_erase hp).trans (List.perm_append_singleton p (L.erase p)).symm
      refine horbit (mul_right_mem_orbit _ (prod_mem_orbit_of_perm h.cm_comm hperm))
        (horbit ?_ (ih _ (by omega) hmem (L.erase p)))
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, mul_assoc]
      exact mul_left_mem_orbit _ (h.cm_mul_mem_orbit hmem)
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨L, hL⟩ := h.exists_mul_mem a
  obtain ⟨u, hu⟩ := h.prod_cp_mul_prod_cm L
  have h1 : a * (L.map Cp).prod * (L.reverse.map Cm).prod ∈ M := by
    generalize a * (L.map Cp).prod = x at hL ⊢
    induction hL using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ν, hν, rfl⟩ := hx
      exact horbit (h.mul_prod_cm_mem_orbit _ hν) (key _ ν le_rfl hν _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul]
      exact M.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_mul_assoc]
      exact M.smul_mem c hx
  rw [mul_assoc, ← show u • (1 : A) = _ from hu, mul_smul_comm, mul_one] at h1
  exact (Submodule.smul_mem_iff_of_isUnit M u.isUnit).1 h1

/-- **Independence.**  Unit multiples of products `Cm p₁ ⋯ Cm pₗ X ν` with pairwise different
weights `ν - v p₁ - ⋯ - v pₗ` are linearly independent. -/
theorem linearIndependent_of_weight_injective {ι : Type*} {z : ι → A} {L : ι → List P}
    {ν : ι → V} (hν : ∀ i, ν i ∈ adm) (hz : ∀ i, z i ∈ orbit Rˣ (((L i).map Cm).prod * X (ν i)))
    (hinj : Function.Injective fun i => ν i - ((L i).map v).sum) :
    LinearIndependent R z := by
  classical
  rw [linearIndependent_iff']
  intro s c hs i hi
  -- a common product of the `Cp` makes all terms members
  set M : List P := s.toList.flatMap L
  have hmem : ∀ j : s, ν j + (M.map v).sum - ((L j).map v).sum ∈ adm ∧
      (M.map Cp).prod * z j ∈ orbit Rˣ (X (ν j + (M.map v).sum - ((L j).map v).sum)) := by
    intro j
    obtain ⟨Q, hQ⟩ : ∃ Q, M.Perm (Q ++ (L j).reverse) := by
      have hsub : (L j).Subperm M := by
        obtain ⟨l₁, l₂, e⟩ := List.mem_iff_append.1 (Finset.mem_toList.2 j.2)
        simp only [M, e, List.flatMap_append, List.flatMap_cons]
        exact ((List.sublist_append_left _ _).trans
          (List.sublist_append_right _ _)).subperm
      obtain ⟨Q, hQ⟩ := List.subperm_iff.1 hsub
      obtain ⟨Q', hQ'⟩ := hQ.2.exists_perm_append
      exact ⟨Q', hQ.1.symm.trans (hQ'.trans (List.perm_append_comm.trans
        ((List.reverse_perm _).symm.append_left _)))⟩
    have esum : (M.map v).sum = (Q.map v).sum + ((L j).map v).sum := by
      rw [(hQ.map v).sum_eq, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
    rw [esum, ← add_assoc, add_sub_cancel_right]
    refine ⟨(h.prod_cp_mul Q (hν j)).1, mem_orbit_trans ?_ (h.prod_cp_mul Q (hν j)).2⟩
    refine mem_orbit_trans (orbit_mul_orbit (prod_mem_orbit_of_perm h.cp_comm hQ) (hz j)) ?_
    rw [List.map_append, List.prod_append]
    have := mul_right_mem_orbit (X (ν j)) (mul_left_mem_orbit (Q.map Cp).prod
      (h.prod_cp_mul_prod_cm (L j).reverse))
    rw [List.reverse_reverse, mul_one] at this
    simpa only [mul_assoc] using this
  choose u hu using fun j : s => (hmem j).2
  have hli : LinearIndependent R
      fun j : s => X (ν j + (M.map v).sum - ((L j).map v).sum) :=
    h.linearIndependent.comp (fun j : s => ⟨_, (hmem j).1⟩) fun j k e => by
      have e' := congrArg Subtype.val e
      simp only [add_sub_right_comm] at e'
      exact Subtype.ext (hinj (add_right_cancel e'))
  have hsum : ∑ j : s, (c j * u j) • X (ν j + (M.map v).sum - ((L j).map v).sum) = 0 := by
    calc ∑ j : s, (c j * u j) • X (ν j + (M.map v).sum - ((L j).map v).sum)
        = (M.map Cp).prod * ∑ j : s, c j • z j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_smul_comm, ← hu j, Units.smul_def, smul_smul]
      _ = 0 := by rw [Finset.sum_coe_sort s fun j => c j • z j, hs, mul_zero]
  have := linearIndependent_iff'.1 hli Finset.univ (fun j : s => c j * u j) hsum ⟨i, hi⟩
    (Finset.mem_univ _)
  exact (Units.mul_left_eq_zero _).1 this

end IsCornerFamily

end Skein
