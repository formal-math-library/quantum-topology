/-
Integral charges on a triangulation given by four-element sets of vertices.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Existence of integral charges

A finite oriented family of four-element subsets of an ordered set, any triangle of which lies in
exactly two, with connected vertex links of Euler characteristic two, and a set of pairs, two at
each vertex, has an integral charge in the sense of Baseilhac and Benedetti.

The argument follows Neumann's: changes of charges sweep out the edge vectors which are balanced
at every vertex and even; the parity along loops is a 1-cocycle on the triangles, which is trivial
on every vertex link, and a last change given by the potentials on the links removes it.

## Main results

* `QuantumHyperbolic.exists_charge_of_simplicial`: a charge exists.
* `QuantumHyperbolic.exists_charge_of_finset`: the same on any ordered type of vertices.
-/

open Finset

namespace QuantumHyperbolic.ChargeExists

variable {V : Type*} [LinearOrder V]

/-- The place of `a` in the increasing list of the elements of `t`. -/
def place (t : Finset V) (a : V) : ℕ := (t.filter (· < a)).card

/-- A set of four elements, with the places of its elements. -/
theorem exists_list {t : Finset V} (h : t.card = 4) :
    ∃ e : Fin 4 → V, StrictMono e ∧ univ.image e = t ∧ ∀ i, place t (e i) = i := by
  refine ⟨t.orderEmbOfFin h, (t.orderEmbOfFin h).strictMono, image_orderEmbOfFin_univ t h,
    fun i => ?_⟩
  have : t.filter (· < t.orderEmbOfFin h i) = (Iio i).image (t.orderEmbOfFin h) := by
    ext x
    simp only [mem_filter, mem_image, mem_Iio]
    constructor
    · rintro ⟨hx, hlt⟩
      rw [← image_orderEmbOfFin_univ t h, mem_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      exact ⟨j, (t.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem t h j, (t.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  rw [place, this, card_image_of_injective _ (t.orderEmbOfFin h).injective, Fin.card_Iio]

/-- The pairs in `t` at `a` are those of `a` and another element. -/
theorem sum_pairs_at {M : Type*} [AddCommMonoid M] {t : Finset V} {a : V} (ha : a ∈ t)
    (F : Finset V → M) :
    ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), F s = ∑ y ∈ t.erase a, F {a, y} := by
  symm
  refine sum_bij (fun y _ => {a, y}) (fun y hy => ?_) (fun y hy z hz h => ?_) (fun s hs => ?_)
    fun _ _ => rfl
  · simp only [mem_erase] at hy
    simp [mem_powersetCard, insert_subset_iff, ha, hy.2, card_pair (Ne.symm hy.1)]
  · simp only [mem_erase] at hy hz
    have : y ∈ ({a, z} : Finset V) := h ▸ by simp
    simpa [hy.1] using this
  · simp only [mem_filter, mem_powersetCard] at hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hs.1.2
    simp only [insert_subset_iff, singleton_subset_iff] at hs
    rcases mem_insert.1 hs.2 with rfl | h
    · exact ⟨y, mem_erase.2 ⟨hxy.symm, hs.1.1.2⟩, rfl⟩
    · obtain rfl := mem_singleton.1 h
      exact ⟨x, mem_erase.2 ⟨hxy, hs.1.1.1⟩, pair_comm _ _⟩

/-- What lies in a pair of positions. -/
theorem exists_eq_pair {t : Finset V} {e : Fin 4 → V} (he : univ.image e = t) {s : Finset V}
    (hs : s ⊆ t) (h2 : s.card = 2) : ∃ i j, i < j ∧ s = {e i, e j} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
  simp only [← he, insert_subset_iff, singleton_subset_iff, mem_image, mem_univ, true_and] at hs
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := hs
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨i, j, h, rfl⟩
  · exact absurd rfl hxy
  · exact ⟨j, i, h, pair_comm _ _⟩

theorem image_sdiff_pair {t : Finset V} {e : Fin 4 → V} (he : univ.image e = t)
    (hm : StrictMono e) (i j : Fin 4) :
    t \ {e i, e j} = (univ \ {i, j} : Finset (Fin 4)).image e := by
  rw [image_sdiff _ _ hm.injective, he, image_insert, image_singleton]

theorem image_erase_position {t : Finset V} {e : Fin 4 → V} (he : univ.image e = t)
    (hm : StrictMono e) (i : Fin 4) : t.erase (e i) = (univ.erase i).image e := by
  rw [image_erase hm.injective, he]

/-- The difference of the values at the larger and at the smaller element of a pair. -/
def diff (A : V → ℤ) (s : Finset V) : ℤ :=
  ∑ x ∈ s, ∑ y ∈ s, if y < x then A x - A y else 0

theorem sum_image_univ {M : Type*} [AddCommMonoid M] {e : Fin 4 → V} (hm : StrictMono e)
    (F : V → M) (s : Finset (Fin 4)) :
    ∑ x ∈ s.image e, F x = ∑ x : Fin 4, if x ∈ s then F (e x) else 0 := by
  rw [sum_image hm.injective.injOn, sum_ite_mem, univ_inter]

theorem diff_image {e : Fin 4 → V} (hm : StrictMono e) (A : V → ℤ) (s : Finset (Fin 4)) :
    diff A (s.image e) = ∑ x : Fin 4, if x ∈ s then
      (∑ y : Fin 4, if y ∈ s then (if y < x then A (e x) - A (e y) else 0) else 0) else 0 := by
  rw [diff, sum_image_univ hm]
  simp only [sum_image_univ hm, hm.lt_iff_lt]

/-- The change of a charge on the pair `s` of `t` given by values at the vertices of `t`. -/
def twist (ε : ℤ) (A : V → ℤ) (t s : Finset V) : ℤ :=
  ε * (-1) ^ (∑ x ∈ s, place t x) * diff A s * diff A (t \ s)

theorem twist_local {t : Finset V} (h4 : t.card = 4) (ε : ℤ) (A : V → ℤ) :
    (∀ s ⊆ t, s.card = 2 → twist ε A t (t \ s) = twist ε A t s) ∧
      (∀ a ∈ t, ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), twist ε A t s = 0) ∧
      ∀ p ∈ t, ∀ q ∈ t, p ≠ q →
        (twist ε A t ((t.erase p).erase q) : ZMod 2) = (ε : ZMod 2) *
          ((∑ x ∈ t.erase p, ∑ y ∈ t.erase p, if y < x then (A x : ZMod 2) * A y else 0) +
            ∑ x ∈ t.erase q, ∑ y ∈ t.erase q, if y < x then (A x : ZMod 2) * A y else 0) := by
  obtain ⟨e, hm, he, hpl⟩ := exists_list h4
  have hsum : ∀ s : Finset (Fin 4),
      ∑ x ∈ s.image e, place t x = ∑ x : Fin 4, if x ∈ s then (x : ℕ) else 0 := fun s => by
    rw [sum_image_univ hm]
    simp only [hpl]
  have htw : ∀ s : Finset (Fin 4), twist ε A t (s.image e) =
      ε * (-1) ^ (∑ x : Fin 4, if x ∈ s then (x : ℕ) else 0) *
        (∑ x : Fin 4, if x ∈ s then
          (∑ y : Fin 4, if y ∈ s then (if y < x then A (e x) - A (e y) else 0) else 0) else 0) *
        ∑ x : Fin 4, if x ∈ univ \ s then
          (∑ y : Fin 4, if y ∈ univ \ s then (if y < x then A (e x) - A (e y) else 0) else 0)
          else 0 := fun s => by
    rw [twist, hsum, diff_image hm]
    congr 1
    rw [← diff_image hm, image_sdiff _ _ hm.injective, he]
  refine ⟨fun s hs h2 => ?_, fun a ha => ?_, fun p hp q hq hpq => ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := exists_eq_pair he hs h2
    rw [image_sdiff_pair he hm, show ({e i, e j} : Finset V) = ({i, j} : Finset (Fin 4)).image e
      from by simp, htw, htw]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_four] <;> ring
  · rw [← he, mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rw [sum_pairs_at (he ▸ mem_image_of_mem e (mem_univ i)), image_erase_position he hm,
      sum_image hm.injective.injOn]
    simp only [show ∀ j, ({e i, e j} : Finset V) = ({i, j} : Finset (Fin 4)).image e from
      fun j => by simp, htw]
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  · rw [← he, mem_image] at hp hq
    obtain ⟨i, -, rfl⟩ := hp
    obtain ⟨j, -, rfl⟩ := hq
    have hij : i ≠ j := fun h => hpq (by rw [h])
    rw [image_erase_position he hm, image_erase_position he hm, ← image_erase hm.injective, htw]
    simp only [sum_image_univ hm, hm.lt_iff_lt]
    have key : ∀ (a : Fin 4 → ZMod 2) (i j : Fin 4), i ≠ j →
        (∑ x : Fin 4, if x ∈ (univ.erase i).erase j then (∑ y : Fin 4,
          if y ∈ (univ.erase i).erase j then (if y < x then a x - a y else 0) else 0) else 0) *
        (∑ x : Fin 4, if x ∈ univ \ (univ.erase i).erase j then (∑ y : Fin 4,
          if y ∈ univ \ (univ.erase i).erase j then (if y < x then a x - a y else 0) else 0)
          else 0) =
        (∑ x : Fin 4, if x ∈ univ.erase i then (∑ y : Fin 4,
          if y ∈ univ.erase i then (if y < x then a x * a y else 0) else 0) else 0) +
        ∑ x : Fin 4, if x ∈ univ.erase j then (∑ y : Fin 4,
          if y ∈ univ.erase j then (if y < x then a x * a y else 0) else 0) else 0 := by
      decide
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hneg, one_pow, mul_one,
      Int.cast_sum, apply_ite (fun z : ℤ => (z : ZMod 2)), Int.cast_sub, Int.cast_zero]
    rw [mul_assoc, key (fun x => (A (e x) : ZMod 2)) i j hij]

theorem two_mul_twist {t : Finset V} (h4 : t.card = 4) (ε : ℤ) (A : V → ℤ) {s : Finset V}
    (hs : s ⊆ t) (h2 : s.card = 2) :
    -2 * twist ε A t s = ∑ v ∈ t \ s, ε * (-1) ^ place t v *
      ∑ x ∈ t.erase v \ s, (-1) ^ place (t.erase v) x * (diff A s * (2 * A x - 1)) := by
  obtain ⟨e, hm, he, hpl⟩ := exists_list h4
  have hplace : ∀ i j, place (t.erase (e i)) (e j) = (j : ℕ) - (if i < j then 1 else 0) :=
    fun i j => by
      have h : ∀ i j : Fin 4, ((univ.erase i).filter (· < j) : Finset (Fin 4)).card =
          (j : ℕ) - (if i < j then 1 else 0) := by decide
      rw [place, image_erase_position he hm, filter_image, card_image_of_injective _ hm.injective,
        ← h]
      congr 1
      exact filter_congr fun x _ => hm.lt_iff_lt
  obtain ⟨k, l, hkl, rfl⟩ := exists_eq_pair he hs h2
  rw [twist, image_sdiff_pair he hm,
    show ({e k, e l} : Finset V) = ({k, l} : Finset (Fin 4)).image e from by simp]
  simp only [sum_image_univ hm, image_erase_position he hm, ← image_sdiff _ _ hm.injective, hpl,
    diff_image hm]
  simp only [← image_erase_position he hm, hplace]
  fin_cases k <;> fin_cases l <;> simp_all [Fin.sum_univ_four] <;> ring

theorem place_pairs {t : Finset V} (h4 : t.card = 4) :
    (∀ s ⊆ t, s.card = 2 → (Even (∑ x ∈ t \ s, place t x) ↔ Even (∑ x ∈ s, place t x))) ∧
      (∀ a ∈ t, ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·),
        (if Even (∑ x ∈ s, place t x) then (1 : ℤ) else 0) = 1) ∧
      ∀ x ∈ t, ∀ y ∈ t, x < y → ((if Even (∑ z ∈ ({x, y} : Finset V), place t z) then (1 : ℤ)
        else 0 : ℤ) : ZMod 2) =
          ∑ w ∈ t \ {x, y}, if x < w ∧ w < y then (1 : ZMod 2) else 0 := by
  obtain ⟨e, hm, he, hpl⟩ := exists_list h4
  have hsum : ∀ s : Finset (Fin 4), ∑ x ∈ s.image e, place t x = ∑ x ∈ s, (x : ℕ) := fun s => by
    rw [sum_image hm.injective.injOn]
    exact sum_congr rfl fun x _ => hpl x
  have hpair : ∀ i j : Fin 4, ({e i, e j} : Finset V) = ({i, j} : Finset (Fin 4)).image e :=
    fun i j => by simp
  refine ⟨fun s hs h2 => ?_, fun a ha => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := exists_eq_pair he hs h2
    rw [image_sdiff_pair he hm, hpair, hsum, hsum]
    fin_cases i <;> fin_cases j <;> simp_all <;> decide
  · rw [← he, mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rw [sum_pairs_at (he ▸ mem_image_of_mem e (mem_univ i)), image_erase_position he hm,
      sum_image hm.injective.injOn]
    simp only [hpair, hsum]
    fin_cases i <;> decide
  · rw [← he, mem_image] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    rw [image_sdiff_pair he hm, hpair, hsum, sum_image hm.injective.injOn]
    simp only [hm.lt_iff_lt]
    have hij := hm.lt_iff_lt.1 hxy
    fin_cases i <;> fin_cases j <;> simp_all <;> decide

theorem exists_parity_potential {t : Finset V} (h4 : t.card = 4) (c : Finset V → ℤ)
    (hopp : ∀ s ⊆ t, s.card = 2 → c (t \ s) = c s)
    (hone : ∀ a ∈ t, ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), c s = 1) :
    ∃ ψ : V → ZMod 2, ∀ p ∈ t, ∀ q ∈ t, p ≠ q →
      (c ((t.erase p).erase q) : ZMod 2) = ψ p + ψ q + 1 := by
  obtain ⟨e, hm, he, -⟩ := exists_list h4
  let C : Finset (Fin 4) → ZMod 2 := fun S => (c (S.image e) : ZMod 2)
  have hC : ∀ S ∈ (univ : Finset (Fin 4)).powersetCard 2, C (univ \ S) = C S := fun S hS => by
    simp only [C, image_sdiff _ _ hm.injective, he]
    rw [hopp _ (he ▸ image_subset_image (subset_univ _))
      (by rw [card_image_of_injective _ hm.injective]; exact (mem_powersetCard.1 hS).2)]
  have h0 := hone (e 0) (he ▸ mem_image_of_mem e (mem_univ 0))
  rw [sum_pairs_at (he ▸ mem_image_of_mem e (mem_univ 0)), image_erase_position he hm,
    sum_image hm.injective.injOn] at h0
  have h1 : C {0, 1} + C {0, 2} + C {0, 3} = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod 2)) h0
    simpa [C, show (univ.erase 0 : Finset (Fin 4)) = {1, 2, 3} from by decide, add_assoc]
      using this
  have e23 := hC {0, 1} (by decide)
  have e13 := hC {0, 2} (by decide)
  have e12 := hC {0, 3} (by decide)
  rw [show univ \ ({0, 1} : Finset (Fin 4)) = {2, 3} from by decide] at e23
  rw [show univ \ ({0, 2} : Finset (Fin 4)) = {1, 3} from by decide] at e13
  rw [show univ \ ({0, 3} : Finset (Fin 4)) = {1, 2} from by decide] at e12
  refine ⟨fun v => if v = e 0 then 0 else (c ((t.erase (e 0)).erase v) : ZMod 2) + 1,
    fun p hp q hq hpq => ?_⟩
  rw [← he, mem_image] at hp hq
  obtain ⟨i, -, rfl⟩ := hp
  obtain ⟨j, -, rfl⟩ := hq
  have hij : i ≠ j := fun h => hpq (by rw [h])
  simp only [image_erase_position he hm, ← image_erase hm.injective, hm.injective.eq_iff]
  have k : ∀ i j : Fin 4, i ≠ j → ((univ.erase i).erase j : Finset (Fin 4)) = univ \ {i, j} := by
    decide
  have hP : ∀ i j : Fin 4, i ≠ j → C ((univ.erase i).erase j) = C {i, j} := fun i j h => by
    rw [k i j h, hC]
    exact mem_powersetCard.2 ⟨subset_univ _, card_pair h⟩
  have hval : ∀ i j : Fin 4, i ≠ j → C {i, j} =
      ![![0, C {0, 1}, C {0, 2}, C {0, 3}], ![C {0, 1}, 0, C {0, 3}, C {0, 2}],
        ![C {0, 2}, C {0, 3}, 0, C {0, 1}], ![C {0, 3}, C {0, 2}, C {0, 1}, 0]] i j := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl h
        | rfl
        | exact congrArg C (pair_comm _ _)
        | exact e23
        | exact e13
        | exact e12
        | exact (congrArg C (pair_comm _ _)).trans e23
        | exact (congrArg C (pair_comm _ _)).trans e13
        | exact (congrArg C (pair_comm _ _)).trans e12
  have key : ∀ x y z : ZMod 2, x + y + z = 1 → ∀ i j : Fin 4, i ≠ j →
      ![![0, x, y, z], ![x, 0, z, y], ![y, z, 0, x], ![z, y, x, 0]] i j =
        (if i = 0 then 0 else ![0, x, y, z] i + 1) +
          (if j = 0 then 0 else ![0, x, y, z] j + 1) + 1 := by
    decide
  change C _ = (if i = 0 then 0 else C _ + 1) + (if j = 0 then 0 else C _ + 1) + 1
  rw [hP i j hij, hval i j hij, key _ _ _ h1 i j hij]
  congr 2 <;> split_ifs with h <;>
    first
      | rfl
      | (rw [hP 0 _ (Ne.symm h), hval 0 _ (Ne.symm h)]; rfl)

/-- The vector `e_ab + e_ac - e_bc` of a triangle `f = abc` at its vertex `a`. -/
def theta {α : Type*} [DecidableEq α] (a : α) (f s : Finset α) : ℤ :=
  (∑ b ∈ f.erase a, if s = {a, b} then 1 else 0) - if s = f.erase a then 1 else 0

theorem theta_image {e : Fin 4 → V} (hm : StrictMono e) (a : Fin 4) (f s : Finset (Fin 4)) :
    theta (e a) (f.image e) (s.image e) = theta a f s := by
  rw [theta, theta, ← image_erase hm.injective, sum_image hm.injective.injOn]
  simp only [(image_injective hm.injective).eq_iff,
    show ∀ b, ({e a, e b} : Finset V) = ({a, b} : Finset (Fin 4)).image e from fun b => by simp]

theorem theta_eq_zero {a : V} {f s : Finset V} (ha : a ∈ f) (hs : ¬ s ⊆ f) :
    theta a f s = 0 := by
  rw [theta, sum_eq_zero, if_neg, sub_zero]
  · rintro rfl
    exact hs (erase_subset _ _)
  · intro b hb
    rw [if_neg]
    rintro rfl
    exact hs (by simp [insert_subset_iff, ha, mem_of_mem_erase hb])

theorem theta_sub_theta_local {t : Finset V} (h4 : t.card = 4) {a v v' : V} (ha : a ∈ t)
    (hv : v ∈ t) (hv' : v' ∈ t) (hav : a ≠ v) (hav' : a ≠ v') :
    (∀ s ⊆ t, s.card = 2 →
      theta a (t.erase v) (t \ s) - theta a (t.erase v') (t \ s) =
        theta a (t.erase v) s - theta a (t.erase v') s) ∧
      ∀ x ∈ t, ∑ s ∈ (t.powersetCard 2).filter (x ∈ ·),
        (theta a (t.erase v) s - theta a (t.erase v') s) = 0 := by
  obtain ⟨e, hm, he, -⟩ := exists_list h4
  rw [← he, mem_image] at ha hv hv'
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hv
  obtain ⟨k, -, rfl⟩ := hv'
  have hij : i ≠ j := fun h => hav (by rw [h])
  have hik : i ≠ k := fun h => hav' (by rw [h])
  have key : ∀ i j k : Fin 4, i ≠ j → i ≠ k →
      (∀ a b : Fin 4, a < b →
        theta i (univ.erase j) (univ \ {a, b}) - theta i (univ.erase k) (univ \ {a, b}) =
          theta i (univ.erase j) {a, b} - theta i (univ.erase k) {a, b}) ∧
        ∀ x : Fin 4, ∑ y ∈ univ.erase x,
          (theta i (univ.erase j) {x, y} - theta i (univ.erase k) {x, y}) = 0 := by
    decide
  rw [image_erase_position he hm, image_erase_position he hm]
  refine ⟨fun s hs h2 => ?_, fun x hx => ?_⟩
  · obtain ⟨p, q, hpq, rfl⟩ := exists_eq_pair he hs h2
    rw [image_sdiff_pair he hm, show ({e p, e q} : Finset V) = ({p, q} : Finset (Fin 4)).image e
      from by simp]
    simp only [theta_image hm]
    exact (key i j k hij hik).1 p q hpq
  · rw [← he, mem_image] at hx
    obtain ⟨x, -, rfl⟩ := hx
    rw [sum_pairs_at (he ▸ mem_image_of_mem e (mem_univ x)), image_erase_position he hm,
      sum_image hm.injective.injOn]
    simp only [show ∀ y, ({e x, e y} : Finset V) = ({x, y} : Finset (Fin 4)).image e from
      fun y => by simp, theta_image hm]
    exact (key i j k hij hik).2 x

variable [Fintype V] (T : Finset (Finset V))

/-- The triangles containing `e` of the family `T`. -/
def triangles (e : Finset V) : Finset (Finset V) :=
  univ.filter fun f => f.card = 3 ∧ e ⊆ f ∧ ∃ t ∈ T, f ⊆ t

/-- The other vertices of the tetrahedra at `a`. -/
def neighbours (a : V) : Finset V :=
  univ.filter fun b => b ≠ a ∧ ∃ t ∈ T, a ∈ t ∧ b ∈ t

variable (h4 : ∀ t ∈ T, t.card = 4)
  (htri : ∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2)
  (hconn : ∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
    Relation.ReflTransGen
      (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t')
  (hchi : ∀ a, (∃ t ∈ T, a ∈ t) →
    (T.filter (a ∈ ·)).card + 4 = 2 * (neighbours T a).card)

include h4 in
theorem mem_triangles {e f : Finset V} {t : Finset V} (ht : t ∈ T) {v : V} (hv : v ∈ t)
    (he : e ⊆ t.erase v) (hf : f = t.erase v) : f ∈ triangles T e := by
  subst hf
  simp only [triangles, mem_filter, mem_univ, true_and]
  exact ⟨by rw [card_erase_of_mem hv, h4 t ht], he, t, ht, erase_subset _ _⟩

omit [Fintype V] in
include h4 in
theorem exists_eq_erase {f t : Finset V} (ht : t ∈ T) (h3 : f.card = 3) (hf : f ⊆ t) :
    ∃ v ∈ t, f = t.erase v ∧ t \ f = {v} := by
  obtain ⟨v, hv⟩ := card_eq_one.1 (show (t \ f).card = 1 by
    rw [card_sdiff_of_subset hf, h4 t ht, h3])
  have hvt : v ∈ t ∧ v ∉ f := mem_sdiff.1 (hv ▸ mem_singleton_self v)
  exact ⟨v, hvt.1, eq_of_subset_of_card_le (subset_erase.2 ⟨hf, hvt.2⟩)
    (by rw [card_erase_of_mem hvt.1, h4 t ht, h3]), hv⟩

include h4 htri in
theorem exists_two_sides {e f : Finset V} (hf : f ∈ triangles T e) :
    ∃ t t', t ∈ T ∧ t' ∈ T ∧ t ≠ t' ∧ T.filter (fun s => f ⊆ s) = {t, t'} := by
  simp only [triangles, mem_filter, mem_univ, true_and] at hf
  obtain ⟨h3, -, t, ht, hft⟩ := hf
  obtain ⟨v, hv, rfl, -⟩ := exists_eq_erase T h4 ht h3 hft
  obtain ⟨s, s', hne, hs⟩ := card_eq_two.1 (htri t ht v hv)
  have hm : ∀ x ∈ ({s, s'} : Finset (Finset V)), x ∈ T := fun x hx =>
    (mem_filter.1 (hs ▸ hx)).1
  exact ⟨s, s', hm s (by simp), hm s' (by simp), hne, hs⟩

include h4 in
/-- A sum over the sides at `e` of the tetrahedra, collected by triangles. -/
theorem sum_triangles {M : Type*} [AddCommMonoid M] (e : Finset V)
    (K : Finset V → Finset V → M) :
    ∑ t ∈ T.filter (e ⊆ ·), ∑ v ∈ t \ e, K t (t.erase v) =
      ∑ f ∈ triangles T e, ∑ t ∈ T.filter (f ⊆ ·), K t f := by
  rw [sum_comm' (s := triangles T e) (t := fun f => T.filter (f ⊆ ·)) (t' := T.filter (e ⊆ ·))
    (s' := fun t => (triangles T e).filter (· ⊆ t))]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨ht, het⟩ := mem_filter.1 ht
    refine sum_bij (fun v _ => t.erase v) (fun v hv => ?_) (fun v hv w hw h => ?_)
      (fun f hf => ?_) fun _ _ => rfl
    · obtain ⟨hvt, hve⟩ := mem_sdiff.1 hv
      exact mem_filter.2 ⟨mem_triangles T h4 ht hvt (subset_erase.2 ⟨het, hve⟩) rfl,
        erase_subset _ _⟩
    · exact erase_injOn t (mem_sdiff.1 hv).1 (mem_sdiff.1 hw).1 h
    · obtain ⟨hf, hft⟩ := mem_filter.1 hf
      simp only [triangles, mem_filter, mem_univ, true_and] at hf
      obtain ⟨v, hv, rfl, -⟩ := exists_eq_erase T h4 ht hf.1 hft
      exact ⟨v, mem_sdiff.2 ⟨hv, (subset_erase.1 hf.2.1).2⟩, rfl⟩
  · intro f t
    simp only [mem_filter, triangles, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h3, hef, hex⟩, ht, hft⟩
      exact ⟨⟨⟨h3, hef, hex⟩, hft⟩, ht, hef.trans hft⟩
    · rintro ⟨⟨h, hft⟩, ht, -⟩
      exact ⟨h, ht, hft⟩

/-- The sums round the edges of the changes of charges. -/
def changeSums : Submodule ℤ (Finset V → ℤ) where
  carrier := {x | ∃ δ : Finset V → Finset V → ℤ,
    (∀ t ∈ T, ∀ s ⊆ t, s.card = 2 → δ t (t \ s) = δ t s) ∧
    (∀ t ∈ T, ∀ a ∈ t, ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), δ t s = 0) ∧
    ∀ s : Finset V, s.card = 2 → ∑ t ∈ T.filter (s ⊆ ·), δ t s = x s}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨δ, h1, h2, h3⟩ ⟨δ', h1', h2', h3'⟩
    exact ⟨δ + δ', fun t ht s hs hc => by simp [h1 t ht s hs hc, h1' t ht s hs hc],
      fun t ht a ha => by simp [sum_add_distrib, h2 t ht a ha, h2' t ht a ha],
      fun s hs => by simp [sum_add_distrib, h3 s hs, h3' s hs]⟩
  smul_mem' := by
    rintro k x ⟨δ, h1, h2, h3⟩
    exact ⟨k • δ, fun t ht s hs hc => by simp [h1 t ht s hs hc],
      fun t ht a ha => by simp [← mul_sum, h2 t ht a ha],
      fun s hs => by simp [← mul_sum, h3 s hs]⟩

/-- The sum of an edge vector at a vertex. -/
def vertexSum (a : V) : (Finset V → ℤ) →ₗ[ℤ] ℤ :=
  ∑ b ∈ univ.erase a, LinearMap.proj {a, b}

theorem vertexSum_apply (a : V) (x : Finset V → ℤ) :
    vertexSum a x = ∑ b ∈ univ.erase a, x {a, b} := by
  simp [vertexSum]

theorem vertexSum_changeSums {a : V} {x : Finset V → ℤ} (hx : x ∈ changeSums T) :
    vertexSum a x = 0 := by
  obtain ⟨δ, -, h2, h3⟩ := hx
  rw [vertexSum_apply]
  calc ∑ b ∈ univ.erase a, x {a, b}
      = ∑ b ∈ univ.erase a, ∑ t ∈ T.filter (({a, b} : Finset V) ⊆ ·), δ t {a, b} :=
        sum_congr rfl fun b hb => (h3 _ (card_pair (mem_erase.1 hb).1.symm)).symm
    _ = ∑ t ∈ T.filter (a ∈ ·), ∑ b ∈ t.erase a, δ t {a, b} := by
        refine sum_comm' fun b t => ?_
        simp [insert_subset_iff]
        tauto
    _ = 0 := sum_eq_zero fun t ht => by
        obtain ⟨ht, ha⟩ := mem_filter.1 ht
        rw [← sum_pairs_at ha]
        exact h2 t ht a ha

omit [Fintype V] in
include h4 in
theorem theta_sub_theta_mem {t : Finset V} (ht : t ∈ T) {a : V} {f f' : Finset V}
    (h3 : f.card = 3) (h3' : f'.card = 3) (hf : f ⊆ t) (hf' : f' ⊆ t) (ha : a ∈ f)
    (ha' : a ∈ f') : theta a f - theta a f' ∈ changeSums T := by
  obtain ⟨v, hv, rfl, -⟩ := exists_eq_erase T h4 ht h3 hf
  obtain ⟨v', hv', rfl, -⟩ := exists_eq_erase T h4 ht h3' hf'
  obtain ⟨hav, hat⟩ := mem_erase.1 ha
  obtain ⟨hloc, hsum⟩ := theta_sub_theta_local (h4 t ht) hat hv hv' hav (mem_erase.1 ha').1
  refine ⟨fun u s => if u = t then theta a (t.erase v) s - theta a (t.erase v') s else 0,
    fun u hu s hs hc => ?_, fun u hu x hx => ?_, fun s hs => ?_⟩
  · by_cases h : u = t
    · subst h
      simpa using hloc s hs hc
    · simp [h]
  · by_cases h : u = t
    · subst h
      simpa using hsum x hx
    · simp [h]
  · simp only [sum_ite_eq', mem_filter, Pi.sub_apply]
    split_ifs with h
    · rfl
    · have hns : ¬ s ⊆ t := fun hh => h ⟨ht, hh⟩
      rw [theta_eq_zero ha fun hh => hns (hh.trans (erase_subset _ _)),
        theta_eq_zero ha' fun hh => hns (hh.trans (erase_subset _ _)), sub_zero]

include h4 hconn in
theorem theta_congr {a : V} {f f' : Finset V} (hf : f ∈ triangles T {a})
    (hf' : f' ∈ triangles T {a}) : theta a f - theta a f' ∈ changeSums T := by
  simp only [triangles, mem_filter, mem_univ, true_and, singleton_subset_iff] at hf hf'
  obtain ⟨h3, ha, t, ht, hft⟩ := hf
  obtain ⟨h3', ha', t', ht', hft'⟩ := hf'
  have key : ∀ u, Relation.ReflTransGen
      (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t u →
      u ∈ T ∧ ∀ g, g.card = 3 → g ⊆ u → a ∈ g → theta a f - theta a g ∈ changeSums T := by
    intro u hu
    induction hu with
    | refl => exact ⟨ht, fun g hg hgu hag => theta_sub_theta_mem T h4 ht h3 hg hft hgu ha hag⟩
    | @tail s s' _ hstep ih =>
      obtain ⟨hs, hs', has, hcard⟩ := hstep
      refine ⟨hs', fun g hg hgs hag => ?_⟩
      obtain ⟨m, hm, hmc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 has)
        (by simp : ({a} : Finset V).card ≤ 3) hcard
      have h1 := ih.2 m hmc.2 (hmc.1.trans inter_subset_left) (singleton_subset_iff.1 hm)
      have h2 := theta_sub_theta_mem T h4 hs' hmc.2 hg (hmc.1.trans inter_subset_right) hgs
        (singleton_subset_iff.1 hm) hag
      simpa using add_mem h1 h2
  exact (key t' (hconn a t ht t' ht' (hft ha) (hft' ha'))).2 f' h3' hft' ha'

theorem vertexSum_single {p q : V} (hpq : p ≠ q) (b : V) :
    vertexSum b (Pi.single ({p, q} : Finset V) (1 : ℤ)) =
      (if b = p then 1 else 0) + if b = q then 1 else 0 := by
  rw [vertexSum_apply]
  by_cases hb : b = p ∨ b = q
  · obtain ⟨r, hr, hpair⟩ : ∃ r, r ≠ b ∧ ({p, q} : Finset V) = {b, r} := by
      rcases hb with rfl | rfl
      · exact ⟨q, hpq.symm, rfl⟩
      · exact ⟨p, hpq, pair_comm _ _⟩
    rw [sum_eq_single r (fun x hx hxr => ?_) (by simp [hr]), hpair, Pi.single_eq_same]
    · rcases hb with rfl | rfl <;> simp [hpq, hpq.symm]
    · rw [hpair, Pi.single_eq_of_ne]
      intro h
      have : x ∈ ({b, r} : Finset V) := h ▸ by simp
      simp [(mem_erase.1 hx).1, hxr] at this
  · push Not at hb
    rw [sum_eq_zero fun x hx => ?_]
    · simp [hb.1, hb.2]
    · rw [Pi.single_eq_of_ne]
      intro h
      have : b ∈ ({p, q} : Finset V) := h ▸ by simp
      simp [hb.1, hb.2] at this

omit [Fintype V] in
theorem theta_eq_single {a p q : V} (hp : p ≠ a) (hq : q ≠ a) (hpq : p ≠ q) :
    theta a ({a, p, q} : Finset V) = Pi.single ({a, p} : Finset V) (1 : ℤ) +
      Pi.single ({a, q} : Finset V) 1 - Pi.single ({p, q} : Finset V) 1 := by
  funext s
  have : ({a, p, q} : Finset V).erase a = {p, q} := by
    rw [erase_insert]
    simp [Ne.symm hp, Ne.symm hq]
  simp [theta, this, sum_pair hpq, Pi.single_apply]

include h4 hconn in
theorem two_smul_mem_changeSums (y : Finset V → ℤ)
    (hy : ∀ s, y s ≠ 0 → s.card = 2 ∧ ∃ t ∈ T, s ⊆ t)
    (hbal : ∀ a, vertexSum a y = 0) : 2 • y ∈ changeSums T := by
  classical
  let Θ : V → Finset V → ℤ := fun a =>
    if h : (triangles T {a}).Nonempty then theta a h.choose else 0
  let J := changeSums T ⊔ Submodule.span ℤ (Set.range Θ)
  have hθ : ∀ a f, f ∈ triangles T {a} → theta a f ∈ J := fun a f hf => by
    have hne : (triangles T {a}).Nonempty := ⟨f, hf⟩
    have h1 : theta a f - Θ a ∈ changeSums T := by
      simp only [Θ, dif_pos hne]
      exact theta_congr T h4 hconn hf hne.choose_spec
    have h2 : Θ a ∈ J := Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)
    simpa using add_mem (Submodule.mem_sup_left h1 : _ ∈ J) h2
  have hsingle : ∀ s : Finset V, s.card = 2 → (∃ t ∈ T, s ⊆ t) →
      (2 : ℕ) • Pi.single s (1 : ℤ) ∈ J := by
    rintro s hs ⟨t, ht, hst⟩
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hs
    obtain ⟨r, hr⟩ := card_pos.1 (show 0 < (t \ {p, q}).card by
      rw [card_sdiff_of_subset hst, h4 t ht, hs]; norm_num)
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hr
    have hf : ∀ x ∈ ({p, q, r} : Finset V), ({p, q, r} : Finset V) ∈ triangles T {x} := by
      intro x hx
      simp only [triangles, mem_filter, mem_univ, true_and, singleton_subset_iff]
      refine ⟨?_, hx, t, ht, ?_⟩
      · rw [card_insert_of_notMem (by simp [hpq, Ne.symm hr.2.1]),
          card_pair (Ne.symm hr.2.2)]
      · simp only [insert_subset_iff, singleton_subset_iff] at hst ⊢
        exact ⟨hst.1, hst.2, hr.1⟩
    have e : (2 : ℕ) • Pi.single ({p, q} : Finset V) (1 : ℤ) =
        theta p {p, q, r} + theta q {p, q, r} := by
      rw [theta_eq_single hpq.symm hr.2.1 (Ne.symm hr.2.2), show ({p, q, r} : Finset V) = {q, p, r}
        from Finset.insert_comm _ _ _, theta_eq_single hpq hr.2.2 (Ne.symm hr.2.1),
        pair_comm q p]
      abel
    rw [e]
    exact add_mem (hθ p _ (hf p (by simp))) (hθ q _ (hf q (by simp)))
  have hJ : 2 • y ∈ J := by
    have e : (2 : ℕ) • y = ∑ s, y s • ((2 : ℕ) • Pi.single s (1 : ℤ)) := by
      funext u
      simp [Finset.sum_apply, Pi.single_apply]
      ring
    rw [e]
    refine sum_mem fun s _ => ?_
    by_cases h : y s = 0
    · simp [h]
    · exact J.smul_mem _ (hsingle s (hy s h).1 (hy s h).2)
  obtain ⟨i, hi, w, hw, hiw⟩ := Submodule.mem_sup.1 hJ
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hw
  have hk0 : ∀ a, k a • Θ a = 0 := by
    intro a
    by_cases hne : (triangles T {a}).Nonempty
    swap
    · simp [Θ, dif_neg hne]
    have hdeg : ∀ b c, vertexSum b (Θ c) =
        if b = c ∧ (triangles T {c}).Nonempty then 2 else 0 := by
      intro b c
      by_cases hc : (triangles T {c}).Nonempty
      swap
      · simp [Θ, dif_neg hc, hc]
      obtain ⟨f, hΘ, hmem⟩ : ∃ f, Θ c = theta c f ∧ f ∈ triangles T {c} :=
        ⟨_, dif_pos hc, hc.choose_spec⟩
      simp only [triangles, mem_filter, mem_univ, true_and, singleton_subset_iff] at hmem
      obtain ⟨h3, hcf, -⟩ := hmem
      obtain ⟨p, q, hpq, hf⟩ := card_eq_two.1
        (show (f.erase c).card = 2 by rw [card_erase_of_mem hcf, h3])
      have hp : p ≠ c := (mem_erase.1 (hf ▸ mem_insert_self p _)).1
      have hq : q ≠ c := (mem_erase.1 (hf ▸ mem_insert_of_mem (mem_singleton_self q))).1
      have hf' : f = {c, p, q} := by rw [← insert_erase hcf, hf]
      rw [hΘ, hf', theta_eq_single hp hq hpq, map_sub, map_add, vertexSum_single hp.symm,
        vertexSum_single hq.symm, vertexSum_single hpq]
      simp only [hc, and_true]
      by_cases hb : b = c <;> simp [hb, hp.symm, hq.symm]
    have hz : vertexSum a i + ∑ c, k c * vertexSum a (Θ c) = 0 := by
      have := congrArg (vertexSum a) hiw
      rw [← hk, map_add, map_nsmul, hbal, smul_zero, map_sum] at this
      simpa only [map_zsmul, smul_eq_mul] using this
    rw [vertexSum_changeSums T hi, zero_add, sum_eq_single a (fun c _ hc => ?_) (by simp),
      hdeg, if_pos ⟨rfl, hne⟩] at hz
    · rw [show k a = 0 by omega, zero_smul]
    · rw [hdeg, if_neg fun h => hc h.1.symm, mul_zero]
  rw [← hiw, ← hk, sum_eq_zero fun a _ => hk0 a, add_zero]
  exact hi

include h4 htri hconn hchi in
/-- A function on the triangles at `a` whose sums round the edges at `a` vanish is the coboundary
of a function on the tetrahedra at `a`. -/
theorem exists_link_potential (a : V) (G : Finset V → ZMod 2)
    (hG : ∀ b, b ≠ a → ∑ f ∈ triangles T {a, b}, G f = 0) :
    ∃ h : Finset V → ZMod 2, ∀ f ∈ triangles T {a},
      ∑ t ∈ T.filter (f ⊆ ·), h t = G f := by
  classical
  by_cases hA : ∃ t ∈ T, a ∈ t
  swap
  · refine ⟨0, fun f hf => absurd ?_ hA⟩
    simp only [triangles, mem_filter, mem_univ, true_and, singleton_subset_iff] at hf
    obtain ⟨-, haf, t, ht, hft⟩ := hf
    exact ⟨t, ht, hft haf⟩
  let A := T.filter (a ∈ ·)
  let B := triangles T {a}
  let C := neighbours T a
  let d0 : (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2) :=
    LinearMap.pi fun f => ∑ t : A, if f.1 ⊆ t.1 then LinearMap.proj t else 0
  let d1 : (B → ZMod 2) →ₗ[ZMod 2] (C → ZMod 2) :=
    LinearMap.pi fun b => ∑ f : B, if b.1 ∈ f.1 then LinearMap.proj f else 0
  have hd0 : ∀ (h : Finset V → ZMod 2) (f : B),
      d0 (fun t => h t.1) f = ∑ t ∈ T.filter (f.1 ⊆ ·), h t := by
    intro h f
    have hfa : a ∈ f.1 := by
      have := f.2
      simp only [B, triangles, mem_filter, mem_univ, true_and, singleton_subset_iff] at this
      exact this.2.1
    simp only [d0, LinearMap.pi_apply, LinearMap.sum_apply, apply_ite (fun l : (A → ZMod 2) →ₗ[
      ZMod 2] ZMod 2 => l fun t => h t.1), LinearMap.proj_apply, LinearMap.zero_apply]
    rw [← sum_attach (T.filter (f.1 ⊆ ·)), univ_eq_attach,
      sum_attach A fun t => if f.1 ⊆ t then h t else 0, sum_attach, ← sum_filter]
    congr 1
    ext t
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hfa⟩, h.2⟩⟩
  have hext : ∀ x : A → ZMod 2,
      x = fun t : A => (fun u => if hu : u ∈ A then x ⟨u, hu⟩ else 0) t.1 :=
    fun x => funext fun t => by simp [t.2]
  have hd1 : ∀ (g : Finset V → ZMod 2) (b : C),
      d1 (fun f => g f.1) b = ∑ f ∈ triangles T {a, b.1}, g f := by
    intro g b
    simp only [d1, LinearMap.pi_apply, LinearMap.sum_apply, apply_ite (fun l : (B → ZMod 2) →ₗ[
      ZMod 2] ZMod 2 => l fun f => g f.1), LinearMap.proj_apply, LinearMap.zero_apply]
    rw [univ_eq_attach, sum_attach B fun f => if b.1 ∈ f then g f else 0, ← sum_filter]
    congr 1
    ext f
    simp only [B, triangles, mem_filter, mem_univ, true_and, singleton_subset_iff,
      insert_subset_iff]
    tauto
  have hcomp : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨x, rfl⟩
    set h := fun u => if hu : u ∈ A then x ⟨u, hu⟩ else 0 with hh
    rw [hext x]
    funext b
    have hba : b.1 ≠ a := (mem_filter.1 b.2).2.1
    rw [show d0 (fun t : A => h t.1) = fun f : B => ∑ t ∈ T.filter (f.1 ⊆ ·), h t from
      funext (hd0 h), hd1 (fun f => ∑ t ∈ T.filter (f ⊆ ·), h t),
      ← sum_triangles T h4 {a, b.1} fun t _ => h t, Pi.zero_apply]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨ht, hsub⟩ := mem_filter.1 ht
    rw [sum_const, card_sdiff_of_subset hsub, h4 t ht, card_pair hba.symm, two_nsmul,
      CharTwo.add_self_eq_zero]
  obtain ⟨t₀, ht₀, hat₀⟩ := hA
  have hker : LinearMap.ker d0 ≤ Submodule.span (ZMod 2) {(fun _ => 1 : A → ZMod 2)} := by
    intro x hx
    set h := fun u => if hu : u ∈ A then x ⟨u, hu⟩ else 0
    have key : ∀ u, Relation.ReflTransGen
        (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t₀ u → h u = h t₀ := by
      intro u hu
      induction hu with
      | refl => rfl
      | @tail s s' _ hstep ih =>
        obtain ⟨hs, hs', has, hcard⟩ := hstep
        rcases eq_or_ne s s' with rfl | hne
        · exact ih
        obtain ⟨m, hm, hmc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 has)
          (by simp : ({a} : Finset V).card ≤ 3) hcard
        have hmB : m ∈ B := by
          simp only [B, triangles, mem_filter, mem_univ, true_and]
          exact ⟨hmc.2, hm, s, hs, hmc.1.trans inter_subset_left⟩
        obtain ⟨u, u', -, -, -, hpair⟩ := exists_two_sides T h4 htri hmB
        have hfil : T.filter (fun z => m ⊆ z) = {s, s'} := by
          symm
          refine eq_of_subset_of_card_le ?_ ?_
          · simp [insert_subset_iff, hs, hs', hmc.1.trans inter_subset_left,
              hmc.1.trans inter_subset_right]
          · rw [hpair, card_pair hne]
            exact card_le_two
        have hz := congrFun (LinearMap.mem_ker.1 hx) ⟨m, hmB⟩
        rw [hext x, hd0 h, hfil, sum_pair hne, Pi.zero_apply, CharTwo.add_eq_zero] at hz
        exact hz.symm.trans ih
    refine Submodule.mem_span_singleton.2 ⟨h t₀, ?_⟩
    funext t
    obtain ⟨ht, hat⟩ := mem_filter.1 t.2
    rw [Pi.smul_apply, smul_eq_mul, mul_one, ← key t.1 (hconn a t₀ ht₀ t.1 ht hat₀ hat)]
    exact dif_pos t.2
  obtain ⟨b₀, hb₀⟩ := card_pos.1 (show 0 < (t₀.erase a).card by
    rw [card_erase_of_mem hat₀, h4 t₀ ht₀]; norm_num)
  have hmemC : ∀ t ∈ T, a ∈ t → ∀ b ∈ t.erase a, b ∈ C := fun t ht hat b hb =>
    mem_filter.2 ⟨mem_univ _, (mem_erase.1 hb).1, t, ht, hat, (mem_erase.1 hb).2⟩
  let R := LinearMap.range d1 ⊔
    Submodule.span (ZMod 2) {(Pi.single ⟨b₀, hmemC t₀ ht₀ hat₀ b₀ hb₀⟩ 1 : C → ZMod 2)}
  have hstep : ∀ t, (ht : t ∈ T) → (hat : a ∈ t) → ∀ b, (hb : b ∈ t.erase a) →
      (Pi.single ⟨b, hmemC t ht hat b hb⟩ 1 : C → ZMod 2) ∈ R →
      ∀ b', (hb' : b' ∈ t.erase a) → (Pi.single ⟨b', hmemC t ht hat b' hb'⟩ 1 : C → ZMod 2) ∈ R :=
    by
    intro t ht hat b hb hbR b' hb'
    rcases eq_or_ne b b' with rfl | hne
    · exact hbR
    have hfB : ({a, b, b'} : Finset V) ∈ B := by
      simp only [B, triangles, mem_filter, mem_univ, true_and, singleton_subset_iff]
      refine ⟨?_, by simp, t, ht, by simp [insert_subset_iff, hat, (mem_erase.1 hb).2,
        (mem_erase.1 hb').2]⟩
      rw [card_insert_of_notMem (by simp [(mem_erase.1 hb).1.symm, (mem_erase.1 hb').1.symm]),
        card_pair hne]
    have e : d1 (Pi.single ⟨_, hfB⟩ 1) = (Pi.single ⟨b, hmemC t ht hat b hb⟩ 1 : C → ZMod 2) +
        Pi.single ⟨b', hmemC t ht hat b' hb'⟩ 1 := by
      funext c
      have hca : c.1 ≠ a := (mem_filter.1 c.2).2.1
      simp only [d1, LinearMap.pi_apply, LinearMap.sum_apply]
      rw [sum_eq_single ⟨_, hfB⟩ (fun f _ hf => ?_) (by simp)]
      · rcases eq_or_ne c.1 b with hc | hc
        · simp [hc, hne, Subtype.ext_iff, Pi.single_apply]
        · rcases eq_or_ne c.1 b' with hc' | hc' <;>
            simp [hc, hca, hc', hne.symm, Subtype.ext_iff, Pi.single_apply]
      · split_ifs <;> simp [Pi.single_eq_of_ne hf]
    have := sub_mem (Submodule.mem_sup_left ⟨_, e⟩ : _ ∈ R) hbR
    simpa using this
  have hall : ∀ t, Relation.ReflTransGen
      (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t₀ t →
      ∀ (ht : t ∈ T) (hat : a ∈ t) (b : V) (hb : b ∈ t.erase a),
        (Pi.single ⟨b, hmemC t ht hat b hb⟩ 1 : C → ZMod 2) ∈ R := by
    intro t hgen
    induction hgen with
    | refl =>
      intro ht hat b hb
      exact hstep t₀ ht hat b₀ hb₀
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) b hb
    | @tail s s' _ hst ih =>
      intro ht hat b hb
      obtain ⟨hs, -, has, hcard⟩ := hst
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < ((s ∩ s').erase a).card by
        rw [card_erase_of_mem has]; omega)
      obtain ⟨hxa, hxs⟩ := mem_erase.1 hx
      exact hstep s' ht hat x (mem_erase.2 ⟨hxa, (mem_inter.1 hxs).2⟩)
        (ih hs (mem_inter.1 has).1 x (mem_erase.2 ⟨hxa, (mem_inter.1 hxs).1⟩)) b hb
  have htop : R = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    rw [pi_eq_sum_univ x]
    refine sum_mem fun c _ => R.smul_mem _ ?_
    obtain ⟨hca, t, ht, hat, hct⟩ := (mem_filter.1 c.2).2
    convert hall t (hconn a t₀ ht₀ t ht hat₀ hat) ht hat c.1 (mem_erase.2 ⟨hca, hct⟩) using 1
    funext d
    simp [Pi.single_apply, eq_comm]
  have h2B : 3 * A.card = 2 * B.card := by
    have h := sum_triangles T h4 ({a} : Finset V) fun _ _ => (1 : ℕ)
    simp only [singleton_subset_iff, sum_const, smul_eq_mul, mul_one] at h
    have e3 : ∀ t ∈ A, (t \ {a}).card = 3 := fun t ht => by
      obtain ⟨ht, hat⟩ := mem_filter.1 ht
      rw [card_sdiff_of_subset (singleton_subset_iff.2 hat), h4 t ht, card_singleton]
    rw [sum_congr rfl e3, sum_const, smul_eq_mul] at h
    rw [mul_comm, h, mul_comm]
    refine (sum_const_nat fun f hf => ?_)
    obtain ⟨u, u', -, -, hne, hpair⟩ := exists_two_sides T h4 htri hf
    rw [hpair, card_pair hne]
  have hAC : A.card + 4 = 2 * C.card := hchi a ⟨t₀, ht₀, hat₀⟩
  have heq : LinearMap.range d0 = LinearMap.ker d1 := by
    refine Submodule.eq_of_le_of_finrank_le hcomp ?_
    have r0 := d0.finrank_range_add_finrank_ker
    have r1 := d1.finrank_range_add_finrank_ker
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at r0 r1
    have k0 : Module.finrank (ZMod 2) (LinearMap.ker d0) ≤ 1 :=
      (Submodule.finrank_mono hker).trans ((finrank_span_le_card _).trans (by simp))
    have k1 : C.card ≤ Module.finrank (ZMod 2) (LinearMap.range d1) + 1 := by
      have h := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range d1)
        (Submodule.span (ZMod 2) {(Pi.single ⟨b₀, hmemC t₀ ht₀ hat₀ b₀ hb₀⟩ 1 : C → ZMod 2)})
      change Module.finrank (ZMod 2) R ≤ _ at h
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
      exact h.trans (Nat.add_le_add_left ((finrank_span_le_card _).trans (by simp)) _)
    omega
  have hmem : (fun f : B => G f.1) ∈ LinearMap.ker d1 := by
    refine LinearMap.mem_ker.2 (funext fun b => ?_)
    rw [hd1]
    exact hG b.1 (mem_filter.1 b.2).2.1
  rw [← heq] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨fun u => if hu : u ∈ A then x ⟨u, hu⟩ else 0, fun f hf => ?_⟩
  have := congrFun hx ⟨f, hf⟩
  rw [hext x, hd0 (fun u => if hu : u ∈ A then x ⟨u, hu⟩ else 0)] at this
  exact this

omit [Fintype V] in
theorem erase_erase_sdiff {t s : Finset V} {p q : V} (hs : s ⊆ t) (h : t \ s = {p, q}) :
    (t.erase p).erase q = s := by
  conv_rhs => rw [← Finset.sdiff_sdiff_eq_self hs, h]
  ext x
  simp
  tauto

omit [Fintype V] in
/-- The sum of the products of pairs of values changes by `g` when all three change by `g`. -/
theorem pairs_add {f : Finset V} (h3 : f.card = 3) (a b : V → ZMod 2) (g : ZMod 2)
    (h : ∀ x ∈ f, a x + b x = g) :
    (∑ x ∈ f, ∑ y ∈ f, if y < x then a x * a y else 0) +
      (∑ x ∈ f, ∑ y ∈ f, if y < x then b x * b y else 0) = g := by
  let e := f.orderEmbOfFin h3
  have key : ∀ (u : Fin 3 → ZMod 2) (g : ZMod 2),
      (∑ i : Fin 3, ∑ j : Fin 3, if j < i then u i * u j else 0) +
        (∑ i : Fin 3, ∑ j : Fin 3, if j < i then (g + u i) * (g + u j) else 0) = g := by
    decide
  have hb : ∀ i, b (e i) = g + a (e i) := fun i => by
    rw [← h _ (orderEmbOfFin_mem f h3 i), add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  rw [← image_orderEmbOfFin_univ f h3]
  simp only [sum_image e.injective.injOn, show ∀ i j, (e i < e j) = (i < j) from
    fun i j => propext e.lt_iff_lt, hb, e]
  exact key (fun i => a (f.orderEmbOfFin h3 i)) g

/-- An integral charge exists on a simplicial triangulation of a closed oriented 3-manifold with
two distinguished edges at every vertex. -/
theorem _root_.QuantumHyperbolic.exists_charge_of_simplicial {V : Type*} [LinearOrder V]
    [Fintype V] (T : Finset (Finset V)) (h4 : ∀ t ∈ T, t.card = 4)
    (htri : ∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2)
    (ε : Finset V → ℤ) (hε : ∀ t ∈ T, ε t = 1 ∨ ε t = -1)
    (hsign : ∀ t ∈ T, ∀ t' ∈ T, ∀ a ∈ t, ∀ a' ∈ t', t ≠ t' → t.erase a = t'.erase a' →
      ε t * (-1) ^ (t.filter (· < a)).card + ε t' * (-1) ^ (t'.filter (· < a')).card = 0)
    (hconn : ∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
      Relation.ReflTransGen
        (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t')
    (hchi : ∀ a, (∃ t ∈ T, a ∈ t) → (T.filter (a ∈ ·)).card + 4 =
      2 * (univ.filter fun b => b ≠ a ∧ ∃ t ∈ T, a ∈ t ∧ b ∈ t).card)
    (H : Set (Finset V)) [DecidablePred (· ∈ H)]
    (hH : ∀ a, (∃ t ∈ T, a ∈ t) → (univ.filter fun b =>
      b ≠ a ∧ (∃ t ∈ T, a ∈ t ∧ b ∈ t) ∧ ({a, b} : Finset V) ∈ H).card = 2) :
    ∃ c : Finset V → Finset V → ℤ,
      (∀ t ∈ T, ∀ s ⊆ t, s.card = 2 → c t (t \ s) = c t s) ∧
      (∀ t ∈ T, ∀ a ∈ t, ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), c t s = 1) ∧
      (∀ s : Finset V, s.card = 2 → (∃ t ∈ T, s ⊆ t) →
        ∑ t ∈ T.filter (s ⊆ ·), c t s = if s ∈ H then 0 else 2) ∧
      ∀ (m : ℕ) [NeZero m] (t : Fin m → Finset V) (p q : Fin m → V),
        (∀ i, t i ∈ T ∧ p i ∈ t i ∧ q i ∈ t i ∧ p i ≠ q i ∧ t i ≠ t (i + 1) ∧
          (t i).erase (q i) = (t (i + 1)).erase (p (i + 1))) →
        Even (∑ i, c (t i) (((t i).erase (p i)).erase (q i))) := by
  classical
  let c₀ : Finset V → Finset V → ℤ := fun t s => if Even (∑ x ∈ s, place t x) then 1 else 0
  let S : Finset V → ℤ := fun s => ∑ t ∈ T.filter (s ⊆ ·), c₀ t s
  have hS : ∀ s : Finset V, s.card = 2 → Even (S s) := by
    intro s hs
    obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, x < y ∧ s = {x, y} := by
      obtain ⟨x, y, hne, rfl⟩ := card_eq_two.1 hs
      rcases hne.lt_or_gt with h | h
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, pair_comm _ _⟩
    rw [← ZMod.intCast_eq_zero_iff_even]
    let between : V → ZMod 2 := fun w => if x < w ∧ w < y then 1 else 0
    calc ((S {x, y} : ℤ) : ZMod 2)
        = ∑ t ∈ T.filter (({x, y} : Finset V) ⊆ ·), ∑ v ∈ t \ {x, y},
            ∑ w ∈ t.erase v \ {x, y}, between w := by
          rw [Int.cast_sum]
          refine sum_congr rfl fun t ht => ?_
          obtain ⟨ht, hsub⟩ := mem_filter.1 ht
          simp only [insert_subset_iff, singleton_subset_iff] at hsub
          rw [(place_pairs (h4 t ht)).2.2 x hsub.1 y hsub.2 hxy]
          simp only [erase_sdiff_comm]
          obtain ⟨u, w, huw, he⟩ := card_eq_two.1 (show (t \ {x, y}).card = 2 by
            rw [card_sdiff_of_subset (by simp [insert_subset_iff, hsub.1, hsub.2]), h4 t ht,
              card_pair hxy.ne])
          rw [he, sum_pair huw, sum_pair huw, erase_insert (by simp [huw]),
            erase_insert_of_ne huw, erase_singleton, sum_singleton, insert_empty, sum_singleton]
          exact add_comm _ _
      _ = ∑ f ∈ triangles T {x, y}, ∑ t ∈ T.filter (f ⊆ ·), ∑ w ∈ f \ {x, y}, between w :=
          sum_triangles T h4 _ fun _ f => ∑ w ∈ f \ {x, y}, between w
      _ = 0 := sum_eq_zero fun f hf => by
          obtain ⟨u, u', -, -, hne, hpair⟩ := exists_two_sides T h4 htri hf
          rw [hpair, sum_pair hne, CharTwo.add_self_eq_zero]
  let y : Finset V → ℤ := fun s => if s.card = 2 ∧ ∃ t ∈ T, s ⊆ t then
    (if s ∈ H then 0 else 1) - S s / 2 else 0
  have h2y : ∀ s : Finset V, s.card = 2 → (∃ t ∈ T, s ⊆ t) →
      2 * y s = (if s ∈ H then 0 else 2) - S s := by
    intro s hs hex
    obtain ⟨k, hk⟩ := hS s hs
    simp only [y, if_pos (And.intro hs hex), hk]
    split_ifs <;> omega
  have hbal : ∀ a, vertexSum a y = 0 := by
    intro a
    have hN : ∀ b ∈ neighbours T a, b ≠ a ∧ ∃ t ∈ T, ({a, b} : Finset V) ⊆ t := fun b hb => by
      obtain ⟨-, hne, t, ht, hat, hbt⟩ := mem_filter.1 hb
      exact ⟨hne, t, ht, by simp [insert_subset_iff, hat, hbt]⟩
    have e1 : vertexSum a y = ∑ b ∈ neighbours T a, y {a, b} := by
      rw [vertexSum_apply]
      refine (sum_subset (fun b hb => mem_erase.2 ⟨(hN b hb).1, mem_univ _⟩)
        fun b hb hnb => ?_).symm
      refine if_neg fun ⟨_, t, ht, hsub⟩ => hnb ?_
      simp only [insert_subset_iff, singleton_subset_iff] at hsub
      exact mem_filter.2 ⟨mem_univ _, (mem_erase.1 hb).1, t, ht, hsub⟩
    rw [e1]
    by_cases hA : ∃ t ∈ T, a ∈ t
    swap
    · refine sum_eq_zero fun b hb => absurd ?_ hA
      obtain ⟨-, t, ht, hsub⟩ := hN b hb
      exact ⟨t, ht, hsub (by simp)⟩
    have e2 : ∑ b ∈ neighbours T a, S {a, b} = (T.filter (a ∈ ·)).card := by
      calc ∑ b ∈ neighbours T a, S {a, b}
          = ∑ t ∈ T.filter (a ∈ ·), ∑ b ∈ t.erase a, c₀ t {a, b} := by
            refine sum_comm' fun b t => ?_
            simp only [neighbours, mem_filter, mem_univ, true_and, insert_subset_iff,
              singleton_subset_iff, mem_erase]
            constructor
            · rintro ⟨⟨hne, -⟩, ht, hat, hbt⟩
              exact ⟨⟨hne, hbt⟩, ht, hat⟩
            · rintro ⟨⟨hne, hbt⟩, ht, hat⟩
              exact ⟨⟨hne, t, ht, hat, hbt⟩, ht, hat, hbt⟩
        _ = ∑ t ∈ T.filter (a ∈ ·), 1 := sum_congr rfl fun t ht => by
            obtain ⟨ht, hat⟩ := mem_filter.1 ht
            rw [← sum_pairs_at hat]
            exact (place_pairs (h4 t ht)).2.1 a hat
        _ = ((T.filter (a ∈ ·)).card : ℤ) := by simp
    have e3 : ((neighbours T a).filter fun b => ({a, b} : Finset V) ∈ H).card = 2 := by
      rw [← hH a hA, neighbours, filter_filter]
      congr 1
      exact filter_congr fun b _ => by tauto
    have e4 : 2 * ∑ b ∈ neighbours T a, y {a, b} =
        2 * ((neighbours T a).card : ℤ) - 4 - (T.filter (a ∈ ·)).card := by
      rw [mul_sum, sum_congr rfl fun b hb => h2y _ (card_pair (hN b hb).1.symm) (hN b hb).2,
        sum_sub_distrib, e2, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have := (neighbours T a).card_filter_add_card_filter_not
        fun b => ({a, b} : Finset V) ∈ H
      omega
    have : (T.filter (a ∈ ·)).card + 4 = 2 * (neighbours T a).card := hchi a hA
    omega
  obtain ⟨δ₁, hd1, hd2, hd3⟩ := two_smul_mem_changeSums T h4 hconn y
    (fun s hs => not_not.1 fun hn => hs (if_neg hn)) hbal
  let c₁ := c₀ + δ₁
  have hopp : ∀ t ∈ T, ∀ s ⊆ t, s.card = 2 → c₁ t (t \ s) = c₁ t s := fun t ht s hs hc => by
    simp [c₁, c₀, hd1 t ht s hs hc, (place_pairs (h4 t ht)).1 s hs hc]
  have hone : ∀ t ∈ T, ∀ a ∈ t,
      ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), c₁ t s = 1 := fun t ht a ha => by
    simp only [c₁, c₀, Pi.add_apply, sum_add_distrib, hd2 t ht a ha, add_zero]
    exact (place_pairs (h4 t ht)).2.1 a ha
  have hedge : ∀ s : Finset V, s.card = 2 → (∃ t ∈ T, s ⊆ t) →
      ∑ t ∈ T.filter (s ⊆ ·), c₁ t s = if s ∈ H then 0 else 2 := fun s hs hex => by
    simp only [c₁, Pi.add_apply, sum_add_distrib, hd3 s hs, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [h2y s hs hex]
    simp only [S]
    ring
  choose! ψ hψ using fun t ht =>
    exists_parity_potential (h4 t ht) (c₁ t) (hopp t ht) (hone t ht)
  let G : Finset V → ZMod 2 := fun f =>
    (∑ t ∈ T.filter (f ⊆ ·), ∑ v ∈ t \ f, ψ t v) + 1
  have hG : ∀ s : Finset V, s.card = 2 → ∑ f ∈ triangles T s, G f = 0 := by
    intro s hs
    by_cases hex : ∃ t ∈ T, s ⊆ t
    swap
    · refine sum_eq_zero fun f hf => absurd ?_ hex
      simp only [triangles, mem_filter, mem_univ, true_and] at hf
      exact hf.2.2.imp fun t ht => ⟨ht.1, hf.2.1.trans ht.2⟩
    have hcard : ∀ t ∈ T.filter (s ⊆ ·), (t \ s).card = 2 := fun t ht => by
      obtain ⟨ht, hst⟩ := mem_filter.1 ht
      rw [card_sdiff_of_subset hst, h4 t ht, hs]
    have e : (triangles T s).card = (T.filter (s ⊆ ·)).card := by
      have h := sum_triangles T h4 s fun _ _ => (1 : ℕ)
      simp only [sum_const, smul_eq_mul, mul_one] at h
      rw [sum_const_nat hcard, sum_const_nat (m := 2) fun f hf => by
        obtain ⟨u, u', -, -, hne, hpair⟩ := exists_two_sides T h4 htri hf
        rw [hpair, card_pair hne]] at h
      omega
    calc ∑ f ∈ triangles T s, G f
        = (∑ t ∈ T.filter (s ⊆ ·), ∑ v ∈ t \ s, ψ t v) + ((T.filter (s ⊆ ·)).card : ZMod 2) := by
          simp only [G, sum_add_distrib, ← e, sum_const, nsmul_eq_mul, mul_one]
          rw [← sum_triangles T h4 s fun t f => ∑ v ∈ t \ f, ψ t v]
          congr 1
          refine sum_congr rfl fun t _ => sum_congr rfl fun v hv => ?_
          rw [sdiff_erase (mem_sdiff.1 hv).1]
          simp
      _ = ∑ t ∈ T.filter (s ⊆ ·), (c₁ t s : ZMod 2) := by
          rw [card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
          refine sum_congr rfl fun t ht => ?_
          obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 (hcard t ht)
          obtain ⟨ht, hst⟩ := mem_filter.1 ht
          have hp : p ∈ t := (mem_sdiff.1 (he ▸ mem_insert_self p {q})).1
          have hq : q ∈ t := (mem_sdiff.1 (he ▸ mem_insert_of_mem (mem_singleton_self q))).1
          rw [he, sum_pair hpq, ← erase_erase_sdiff hst he, hψ t ht p hp q hq hpq, Nat.cast_one]
      _ = 0 := by
          rw [← Int.cast_sum, hedge s hs hex]
          split_ifs <;> rfl
  choose h hh using fun a => exists_link_potential T h4 htri hconn hchi a G
    fun b hb => hG _ (card_pair hb.symm)
  let A : Finset V → V → ℤ := fun t x => ((h x t).val : ℤ)
  let c : Finset V → Finset V → ℤ := fun t s => c₁ t s + twist (ε t) (A t) t s
  refine ⟨c, fun t ht s hs hc => ?_, fun t ht a ha => ?_, fun s hs hex => ?_,
    fun m _ t p q hloop => ?_⟩
  · simp only [c, hopp t ht s hs hc, (twist_local (h4 t ht) (ε t) (A t)).1 s hs hc]
  · simp only [c, sum_add_distrib, hone t ht a ha,
      (twist_local (h4 t ht) (ε t) (A t)).2.1 a ha, add_zero]
  · simp only [c, sum_add_distrib, hedge s hs hex]
    suffices -2 * ∑ t ∈ T.filter (s ⊆ ·), twist (ε t) (A t) t s = 0 by
      split_ifs <;> omega
    let K : Finset V → Finset V → ℤ := fun t f =>
      (∑ v ∈ t \ f, ε t * (-1) ^ place t v) *
        ∑ x ∈ f \ s, (-1) ^ place f x * (diff (A t) s * (2 * A t x - 1))
    have e : ∀ t ∈ T.filter (s ⊆ ·),
        -2 * twist (ε t) (A t) t s = ∑ v ∈ t \ s, K t (t.erase v) := fun t ht => by
      obtain ⟨ht, hst⟩ := mem_filter.1 ht
      rw [two_mul_twist (h4 t ht) _ _ hst hs]
      refine sum_congr rfl fun v hv => ?_
      simp only [K, sdiff_erase (mem_sdiff.1 hv).1, sdiff_self, insert_empty, bot_eq_empty,
        sum_singleton]
    rw [mul_sum, sum_congr rfl e, sum_triangles T h4 s K]
    refine sum_eq_zero fun f hf => ?_
    obtain ⟨t, t', ht, ht', hne, hpair⟩ := exists_two_sides T h4 htri hf
    simp only [triangles, mem_filter, mem_univ, true_and] at hf
    have hft : f ⊆ t := (mem_filter.1 (hpair.symm ▸ mem_insert_self t {t'})).2
    have hft' : f ⊆ t' :=
      (mem_filter.1 (hpair.symm ▸ mem_insert_of_mem (mem_singleton_self t'))).2
    obtain ⟨v, hv, hfv, hsv⟩ := exists_eq_erase T h4 ht hf.1 hft
    obtain ⟨v', hv', hfv', hsv'⟩ := exists_eq_erase T h4 ht' hf.1 hft'
    have hsum : ∀ x ∈ f, h x t + h x t' = G f := fun x hx => by
      rw [← hh x f (mem_filter.2 ⟨mem_univ _, hf.1, singleton_subset_iff.2 hx, hf.2.2⟩), hpair,
        sum_pair hne]
    have hinv : ∀ x ∈ f,
        diff (A t') s * (2 * A t' x - 1) = diff (A t) s * (2 * A t x - 1) := by
      intro x hx
      have hval : ∀ u w : ZMod 2, u + w = G f →
          (w.val : ℤ) = if G f = 0 then (u.val : ℤ) else 1 - u.val := by
        generalize G f = g
        revert g
        decide
      have hA' : ∀ z ∈ f, A t' z = if G f = 0 then A t z else 1 - A t z := fun z hz =>
        hval _ _ (hsum z hz)
      by_cases hg : G f = 0
      · have hd : diff (A t') s = diff (A t) s := by
          refine sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
          rw [hA' u (hf.2.1 hu), hA' w (hf.2.1 hw), if_pos hg, if_pos hg]
        rw [hd, hA' x hx, if_pos hg]
      · have hd : diff (A t') s = -diff (A t) s := by
          simp only [diff, ← sum_neg_distrib]
          refine sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
          rw [hA' u (hf.2.1 hu), hA' w (hf.2.1 hw), if_neg hg, if_neg hg]
          split_ifs <;> ring
        rw [hd, hA' x hx, if_neg hg]
        ring
    have hor : ε t * (-1) ^ place t v + ε t' * (-1) ^ place t' v' = 0 :=
      hsign t ht t' ht' v hv v' hv' hne (hfv.symm.trans hfv')
    rw [hpair, sum_pair hne]
    simp only [K, hsv, hsv', sum_singleton]
    rw [show (∑ x ∈ f \ s, (-1) ^ place f x * (diff (A t') s * (2 * A t' x - 1))) =
        ∑ x ∈ f \ s, (-1) ^ place f x * (diff (A t) s * (2 * A t x - 1)) from
        sum_congr rfl fun x hx => by rw [hinv x (mem_sdiff.1 hx).1], ← add_mul, hor, zero_mul]
  · rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sum]
    let Q : Finset V → Finset V → ZMod 2 := fun t f =>
      ∑ x ∈ f, ∑ y ∈ f, if y < x then h x t * h y t else 0
    let Φ : Finset V → Finset V → ZMod 2 := fun t f => (∑ v ∈ t \ f, ψ t v) + Q t f
    have e : ∀ i, (c (t i) (((t i).erase (p i)).erase (q i)) : ZMod 2) =
        Φ (t i) ((t i).erase (p i)) + (Φ (t i) ((t i).erase (q i)) + 1) := fun i => by
      obtain ⟨ht, hp, hq, hpq, -⟩ := hloop i
      have hu : ((ε (t i) : ℤ) : ZMod 2) = 1 := by
        rcases hε _ ht with h | h <;> rw [h] <;> decide
      simp only [c, Int.cast_add]
      rw [hψ _ ht _ hp _ hq hpq,
        (twist_local (h4 _ ht) (ε (t i)) (A (t i))).2.2 _ hp _ hq hpq]
      simp only [hu, one_mul, A, Int.cast_natCast, ZMod.natCast_zmod_val, Φ, Q, sdiff_erase hp,
        sdiff_erase hq, sdiff_self, insert_empty, bot_eq_empty, sum_singleton]
      ring
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib,
      ← Equiv.sum_comp (Equiv.addRight (1 : Fin m)) fun i => Φ (t i) ((t i).erase (p i)),
      ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨ht, -, hq, -, hne, hface⟩ := hloop i
    obtain ⟨ht', hp', -⟩ := hloop (i + 1)
    simp only [Equiv.coe_addRight, ← hface]
    have hf3 : ((t i).erase (q i)).card = 3 := by rw [card_erase_of_mem hq, h4 _ ht]
    have hfil : T.filter (fun z => (t i).erase (q i) ⊆ z) = {t i, t (i + 1)} := by
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [htri _ ht _ hq, card_pair hne])
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨ht, erase_subset _ _⟩, ht', hface ▸ erase_subset _ _⟩
    have hQ : Q (t i) ((t i).erase (q i)) + Q (t (i + 1)) ((t i).erase (q i)) =
        G ((t i).erase (q i)) :=
      pairs_add hf3 _ _ _ fun x hx => by
        rw [← hh x _ (mem_filter.2 ⟨mem_univ _, hf3, singleton_subset_iff.2 hx, t i, ht,
          erase_subset _ _⟩), hfil, sum_pair hne]
    have hGv : G ((t i).erase (q i)) = (∑ v ∈ t i \ (t i).erase (q i), ψ (t i) v) +
        (∑ v ∈ t (i + 1) \ (t i).erase (q i), ψ (t (i + 1)) v) + 1 := by
      simp only [G, hfil, sum_pair hne]
    calc Φ (t (i + 1)) ((t i).erase (q i)) + (Φ (t i) ((t i).erase (q i)) + 1)
        = G ((t i).erase (q i)) + G ((t i).erase (q i)) := by
          simp only [Φ]
          linear_combination hQ - hGv
      _ = 0 := CharTwo.add_self_eq_zero _

/-- A charge exists on a family of sets of four elements of any ordered type. -/
theorem _root_.QuantumHyperbolic.exists_charge_of_finset {V : Type*} [LinearOrder V]
    (T : Finset (Finset V)) (h4 : ∀ t ∈ T, t.card = 4)
    (htri : ∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2)
    (ε : Finset V → ℤ) (hε : ∀ t ∈ T, ε t = 1 ∨ ε t = -1)
    (hsign : ∀ t ∈ T, ∀ t' ∈ T, ∀ a ∈ t, ∀ a' ∈ t', t ≠ t' → t.erase a = t'.erase a' →
      ε t * (-1) ^ (t.filter (· < a)).card + ε t' * (-1) ^ (t'.filter (· < a')).card = 0)
    (hconn : ∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
      Relation.ReflTransGen
        (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t')
    (hchi : ∀ a, (∃ t ∈ T, a ∈ t) → (T.filter (a ∈ ·)).card + 4 =
      2 * ((T.biUnion id).filter fun b => b ≠ a ∧ ∃ t ∈ T, a ∈ t ∧ b ∈ t).card)
    (H : Set (Finset V)) [DecidablePred (· ∈ H)]
    (hH : ∀ a, (∃ t ∈ T, a ∈ t) → ((T.biUnion id).filter fun b =>
      b ≠ a ∧ (∃ t ∈ T, a ∈ t ∧ b ∈ t) ∧ ({a, b} : Finset V) ∈ H).card = 2) :
    ∃ c : Finset V → Finset V → ℤ,
      (∀ t ∈ T, ∀ s ⊆ t, s.card = 2 → c t (t \ s) = c t s) ∧
      (∀ t ∈ T, ∀ a ∈ t, ∑ s ∈ (t.powersetCard 2).filter (a ∈ ·), c t s = 1) ∧
      (∀ s : Finset V, s.card = 2 → (∃ t ∈ T, s ⊆ t) →
        ∑ t ∈ T.filter (s ⊆ ·), c t s = if s ∈ H then 0 else 2) ∧
      ∀ (m : ℕ) [NeZero m] (t : Fin m → Finset V) (p q : Fin m → V),
        (∀ i, t i ∈ T ∧ p i ∈ t i ∧ q i ∈ t i ∧ p i ≠ q i ∧ t i ≠ t (i + 1) ∧
          (t i).erase (q i) = (t (i + 1)).erase (p (i + 1))) →
        Even (∑ i, c (t i) (((t i).erase (p i)).erase (q i))) := by
  classical
  let U := T.biUnion id
  let _ : DecidableEq U := LinearOrder.toDecidableEq
  let f : Finset U ↪ Finset V :=
    ⟨fun s => s.map (Function.Embedding.subtype _), map_injective _⟩
  let g : Finset V → Finset U := fun t => t.subtype (· ∈ U)
  have hU : ∀ {t}, t ∈ T → ∀ x ∈ t, x ∈ U := fun ht x hx => mem_biUnion.2 ⟨_, ht, hx⟩
  have hfg : ∀ {s}, (∀ x ∈ s, x ∈ U) → f (g s) = s := fun h => subtype_map_of_mem h
  have hgf : ∀ s, g (f s) = s := fun s => by ext x; simp [g, f]
  let T' : Finset (Finset U) := univ.filter fun s => f s ∈ T
  have hT' : ∀ {s}, s ∈ T' ↔ f s ∈ T := by simp [T']
  have hmap : T = T'.map f := by
    ext t
    simp only [mem_map, hT']
    exact ⟨fun ht => ⟨g t, (hfg (hU ht)).symm ▸ ht, hfg (hU ht)⟩, by rintro ⟨s, hs, rfl⟩; exact hs⟩
  have hc : ∀ s, (f s).card = s.card := fun s => card_map _
  have hm : ∀ {x : U} {s}, (x : V) ∈ f s ↔ x ∈ s := fun {x s} => by simp [f]
  have he : ∀ (s : Finset U) (x : U), f (s.erase x) = (f s).erase x := fun s x => map_erase _ _ _
  have hsub : ∀ {s s' : Finset U}, f s ⊆ f s' ↔ s ⊆ s' := map_subset_map
  have hlt : ∀ (s : Finset U) (x : U),
      ((f s).filter (· < (x : V))).card = (s.filter (· < x)).card := fun s x => by
    simp only [f, Function.Embedding.coeFn_mk, filter_map, card_map, Function.comp_def,
      Function.Embedding.coe_subtype, Subtype.coe_lt_coe]
  have hnb : ∀ (P : V → Prop) [DecidablePred P],
      ((univ : Finset U).filter fun b => P b.1).card = (U.filter P).card := fun P _ => by
    rw [univ_eq_attach, filter_attach, card_map, card_attach]
  have hex : ∀ (a : U), (∃ t ∈ T', a ∈ t) → ∃ t ∈ T, (a : V) ∈ t := fun a ⟨t, ht, ha⟩ =>
    ⟨f t, hT'.1 ht, hm.2 ha⟩
  have hex' : ∀ a b : U,
      (∃ t ∈ T', a ∈ t ∧ b ∈ t) ↔ ∃ t ∈ T, (a : V) ∈ t ∧ (b : V) ∈ t := fun a b => by
    simp only [hmap, mem_map, exists_exists_and_eq_and, hm]
  obtain ⟨c, h1, h2, h3, h4'⟩ := exists_charge_of_simplicial T'
    (fun t ht => hc t ▸ h4 _ (hT'.1 ht))
    (fun t ht a ha => by
      have h := htri (f t) (hT'.1 ht) a (hm.2 ha)
      rw [hmap, filter_map, card_map] at h
      simpa only [Function.comp_def, ← he, hsub] using h)
    (ε ∘ f) (fun t ht => hε _ (hT'.1 ht))
    (fun t ht t' ht' a ha a' ha' hne hf => by
      simpa only [Function.comp_apply, hlt] using hsign _ (hT'.1 ht) _ (hT'.1 ht') a (hm.2 ha) a'
        (hm.2 ha') (fun h => hne (f.injective h)) (by rw [← he, ← he, hf]))
    (fun a t ht t' ht' ha ha' => by
      have h := (hconn a _ (hT'.1 ht) _ (hT'.1 ht') (hm.2 ha) (hm.2 ha')).lift g
        (p := fun s s' => s ∈ T' ∧ s' ∈ T' ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card)
        fun s s' ⟨hs, hs', ha, h3⟩ => by
          have e : g s ∩ g s' = g (s ∩ s') := by ext x; simp [g]
          refine ⟨hT'.2 ((hfg (hU hs)).symm ▸ hs), hT'.2 ((hfg (hU hs')).symm ▸ hs'), ?_, ?_⟩
          · simpa [g] using ha
          · rw [e, ← hc, hfg fun x hx => hU hs x (mem_inter.1 hx).1]
            exact h3
      simpa only [Function.onFun, hgf] using h)
    (fun a ha => by
      have h := hchi a (hex a ha)
      rw [hmap, filter_map, card_map] at h
      rw [← hmap, ← hnb] at h
      simp only [Function.comp_def, hm, ne_eq, Subtype.coe_inj, ← hex'] at h
      convert h using 5)
    (f ⁻¹' H)
    (fun a ha => by
      have h := hH a (hex a ha)
      rw [← hnb] at h
      simpa [hex', f] using h)
  refine ⟨fun t s => c (g t) (g s), fun t ht s hs hcard => ?_, fun t ht a ha => ?_,
    fun s hs hex => ?_, fun m _ t p q hl => ?_⟩
  · have hsU := fun x hx => hU ht x (hs hx)
    have e : g (t \ s) = g t \ g s := by ext x; simp [g]
    simp only [e]
    refine h1 _ (hT'.2 ((hfg (hU ht)).symm ▸ ht)) _ (hsub.1 ?_) ?_
    · rwa [hfg hsU, hfg (hU ht)]
    · rw [← hc, hfg hsU, hcard]
  · have h := h2 _ (hT'.2 ((hfg (hU ht)).symm ▸ ht)) ⟨a, hU ht a ha⟩ (by simpa [g] using ha)
    have e : t.powersetCard 2 = ((g t).powersetCard 2).map f := by
      conv_lhs => rw [← hfg (hU ht)]
      exact powersetCard_map _ _ _
    rw [e, filter_map, sum_map]
    simpa only [Function.comp_def, hgf, show ∀ x, a ∈ f x ↔ (⟨a, hU ht a ha⟩ : U) ∈ x from
      fun x => hm (x := ⟨a, hU ht a ha⟩)] using h
  · obtain ⟨t₀, ht₀, hs₀⟩ := hex
    obtain ⟨s', rfl⟩ : ∃ s', f s' = s := ⟨g s, hfg fun x hx => hU ht₀ x (hs₀ hx)⟩
    obtain ⟨t', rfl⟩ : ∃ t', f t' = t₀ := ⟨g t₀, hfg (hU ht₀)⟩
    rw [hmap, filter_map, sum_map]
    simpa only [Function.comp_def, hgf, hsub, Set.mem_preimage] using
      h3 s' (hc s' ▸ hs) ⟨t', hT'.2 ht₀, hsub.1 hs₀⟩
  · have h := h4' m (fun i => g (t i)) (fun i => ⟨p i, hU (hl i).1 _ (hl i).2.1⟩)
      (fun i => ⟨q i, hU (hl i).1 _ (hl i).2.2.1⟩) fun i => by
        obtain ⟨ht, hp, hq, hpq, hne, hf⟩ := hl i
        have ht1 := (hl (i + 1)).1
        refine ⟨hT'.2 ((hfg (hU ht)).symm ▸ ht), by simpa [g] using hp, by simpa [g] using hq,
          fun h => hpq (congrArg Subtype.val h),
          fun h => hne (by rw [← hfg (hU ht), h, hfg (hU ht1)]), f.injective ?_⟩
        rw [he, he, hfg (hU ht), hfg (hU ht1)]
        exact hf
    convert h using 4 with i
    ext x
    simp [g, Subtype.ext_iff]

end QuantumHyperbolic.ChargeExists
