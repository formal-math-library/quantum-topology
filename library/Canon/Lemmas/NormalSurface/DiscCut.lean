/-
The sides of the seven disc types of a tetrahedron with arbitrary vertices.
-/
import Canon.NormalSurface.Cone
import Canon.Lemmas.NormalSurface.FacetComplex
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic

/-!
# Sides of the disc types

`NormalSurface.discCut s k` is defined through the ranks of the vertices of `s`.  For a
tetrahedron `s`, that is a set of four vertices, the increasing enumeration of `s` turns statements
about the sides of the disc types into statements about the table `NormalSurface.cutRanks`, which
are decided by computation:

* both sides of every disc type are nonempty;
* a disc type is determined by the pairs of vertices that it separates;
* two different quadrilateral types cross: each has an edge on either side of the other that the
  other separates;
* the arcs that cut off a corner of a face come from one triangle type and one quadrilateral
  type, so each side of a matching equation has two terms.

The last section treats `NormalSurface.twoTetrahedra`, two tetrahedra glued along a triangle: its
Haken cone is cut out of the nonnegative orthant by three matching equations
(`NormalSurface.mem_hakenCone_twoTetrahedra`), and the link of a vertex of the common triangle is
a minimal vertex solution (`NormalSurface.isMinimalVertexSolution_vertexLink`).
-/

namespace NormalSurface

variable {n : ℕ}

/-- The rank of the `r`-th vertex of `s` in increasing order is `r`. -/
theorem card_filter_lt_orderEmbOfFin (s : Finset (Fin n)) {k : ℕ} (h : s.card = k) (r : Fin k) :
    (s.filter fun w => w < s.orderEmbOfFin h r).card = r := by
  have h1 : s.filter (fun w => w < s.orderEmbOfFin h r) =
      (Finset.univ.filter fun r' : Fin k => r' < r).map (s.orderEmbOfFin h).toEmbedding := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hw, hlt⟩
      have hr : w ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hw
      obtain ⟨r', rfl⟩ := hr
      exact ⟨r', (s.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨r', hr', rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h r', (s.orderEmbOfFin h).lt_iff_lt.mpr hr'⟩
  have h2 : (Finset.univ.filter fun r' : Fin k => r' < r) = Finset.Iio r := by
    ext r'
    simp
  rw [h1, Finset.card_map, h2, Fin.card_Iio]

/-- The `r`-th vertex of a tetrahedron lies on the marked side of the disc type `k` exactly when
`r` is listed in the table at `k`. -/
theorem orderEmbOfFin_mem_discCut (s : Finset (Fin n)) (h : s.card = 4) (k : Fin 7) (r : Fin 4) :
    s.orderEmbOfFin h r ∈ discCut s k ↔ (r : ℕ) ∈ cutRanks k := by
  unfold discCut
  rw [Finset.mem_filter, card_filter_lt_orderEmbOfFin]
  simp [Finset.orderEmbOfFin_mem]

/-- The marked side of a disc type consists of vertices of the tetrahedron. -/
theorem discCut_subset (s : Finset (Fin n)) (k : Fin 7) : discCut s k ⊆ s :=
  Finset.filter_subset _ _

/-- Every vertex of a tetrahedron is one of its four vertices in increasing order. -/
theorem exists_orderEmbOfFin_eq {s : Finset (Fin n)} (h : s.card = 4) {u : Fin n} (hu : u ∈ s) :
    ∃ r : Fin 4, s.orderEmbOfFin h r = u := by
  have hr : u ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hu
  exact hr

/-- Some vertex of a tetrahedron lies on the marked side of a given disc type. -/
theorem exists_mem_discCut {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    ∃ u ∈ s, u ∈ discCut s k := by
  have key : ∀ k : Fin 7, ∃ r : Fin 4, (r : ℕ) ∈ cutRanks k := by decide
  obtain ⟨r, hr⟩ := key k
  exact ⟨_, Finset.orderEmbOfFin_mem s h r, (orderEmbOfFin_mem_discCut s h k r).mpr hr⟩

/-- Some vertex of a tetrahedron lies off the marked side of a given disc type. -/
theorem exists_notMem_discCut {s : Finset (Fin n)} (h : s.card = 4) (k : Fin 7) :
    ∃ v ∈ s, v ∉ discCut s k := by
  have key : ∀ k : Fin 7, ∃ r : Fin 4, (r : ℕ) ∉ cutRanks k := by decide
  obtain ⟨r, hr⟩ := key k
  exact ⟨_, Finset.orderEmbOfFin_mem s h r, fun hmem =>
    hr ((orderEmbOfFin_mem_discCut s h k r).mp hmem)⟩

/-- A disc type of a tetrahedron is determined by the pairs of vertices that it separates. -/
theorem eq_of_separates_iff {s : Finset (Fin n)} (h : s.card = 4) {k k' : Fin 7}
    (H : ∀ u ∈ s, ∀ v ∈ s, ((u ∈ discCut s k ↔ v ∈ discCut s k) ↔
      (u ∈ discCut s k' ↔ v ∈ discCut s k'))) : k = k' := by
  have key : ∀ k k' : Fin 7, (∀ a b : Fin 4, (((a : ℕ) ∈ cutRanks k ↔ (b : ℕ) ∈ cutRanks k) ↔
      ((a : ℕ) ∈ cutRanks k' ↔ (b : ℕ) ∈ cutRanks k'))) → k = k' := by decide
  refine key k k' fun a b => ?_
  have := H _ (Finset.orderEmbOfFin_mem s h a) _ (Finset.orderEmbOfFin_mem s h b)
  simpa only [orderEmbOfFin_mem_discCut] using this

/-- A disc type has an arc cutting off the corner `u` of a triangle `F` exactly when it separates
`u` from the other vertices of `F`. -/
theorem arc_iff_separates (s : Finset (Fin n)) (k : Fin 7) (F : Finset (Fin n)) {u : Fin n}
    (hu : u ∈ F) :
    (discCut s k ∩ F = {u} ∨ F \ discCut s k = {u}) ↔
      ∀ v ∈ F, v ≠ u → (u ∈ discCut s k ↔ v ∉ discCut s k) := by
  constructor
  · rintro (h | h) v hv hvu
    · have hu' : u ∈ discCut s k ∩ F := by rw [h]; exact Finset.mem_singleton_self u
      have hv' : v ∉ discCut s k := by
        intro hvc
        have : v ∈ discCut s k ∩ F := Finset.mem_inter.mpr ⟨hvc, hv⟩
        rw [h, Finset.mem_singleton] at this
        exact hvu this
      exact ⟨fun _ => hv', fun _ => (Finset.mem_inter.mp hu').1⟩
    · have hu' : u ∈ F \ discCut s k := by rw [h]; exact Finset.mem_singleton_self u
      have hv' : v ∈ discCut s k := by
        by_contra hvc
        have : v ∈ F \ discCut s k := Finset.mem_sdiff.mpr ⟨hv, hvc⟩
        rw [h, Finset.mem_singleton] at this
        exact hvu this
      exact ⟨fun hc => absurd hc (Finset.mem_sdiff.mp hu').2, fun hc => absurd hv' hc⟩
  · intro H
    by_cases huc : u ∈ discCut s k
    · left
      ext v
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvc, hv⟩
        by_contra hvu
        exact ((H v hv hvu).mp huc) hvc
      · rintro rfl
        exact ⟨huc, hu⟩
    · right
      ext v
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvc⟩
        by_contra hvu
        exact huc ((H v hv hvu).mpr hvc)
      · rintro rfl
        exact ⟨hu, huc⟩

/-- Two different quadrilateral types of a tetrahedron cross: the second one separates the two
vertices on the marked side of the first, and also the two vertices on its other side. -/
theorem exists_crossing_of_ne {s : Finset (Fin n)} (h : s.card = 4) {k k' : Fin 7}
    (hk : 4 ≤ (k : ℕ)) (hk' : 4 ≤ (k' : ℕ)) (hne : k ≠ k') :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s, a ≠ b ∧ c ≠ d ∧
      a ∈ discCut s k ∧ b ∈ discCut s k ∧ c ∉ discCut s k ∧ d ∉ discCut s k ∧
      (a ∈ discCut s k' ↔ b ∉ discCut s k') ∧ (c ∈ discCut s k' ↔ d ∉ discCut s k') := by
  have key : ∀ k k' : Fin 7, 4 ≤ (k : ℕ) → 4 ≤ (k' : ℕ) → k ≠ k' →
      ∃ a b c d : Fin 4, a ≠ b ∧ c ≠ d ∧ (a : ℕ) ∈ cutRanks k ∧ (b : ℕ) ∈ cutRanks k ∧
        (c : ℕ) ∉ cutRanks k ∧ (d : ℕ) ∉ cutRanks k ∧
        ((a : ℕ) ∈ cutRanks k' ↔ (b : ℕ) ∉ cutRanks k') ∧
        ((c : ℕ) ∈ cutRanks k' ↔ (d : ℕ) ∉ cutRanks k') := by decide
  obtain ⟨a, b, c, d, hab, hcd, h1, h2, h3, h4, h5, h6⟩ := key k k' hk hk' hne
  refine ⟨_, Finset.orderEmbOfFin_mem s h a, _, Finset.orderEmbOfFin_mem s h b,
    _, Finset.orderEmbOfFin_mem s h c, _, Finset.orderEmbOfFin_mem s h d,
    fun e => hab ((s.orderEmbOfFin h).injective e), fun e => hcd ((s.orderEmbOfFin h).injective e),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [orderEmbOfFin_mem_discCut]
  all_goals assumption

section ArcTypes

open Finset

/-- Exactly two disc types of a tetrahedron have an arc that cuts off a given corner of a given
face: one triangle type and one quadrilateral type. -/
theorem exists_arc_types {s : Finset (Fin n)} (h : s.card = 4) {F : Finset (Fin n)} (hF : F ⊆ s)
    (hF3 : F.card = 3) {u : Fin n} (hu : u ∈ F) :
    ∃ k₁ k₂ : Fin 7, (k₁ : ℕ) < 4 ∧ 4 ≤ (k₂ : ℕ) ∧ ∀ k : Fin 7,
      (discCut s k ∩ F = {u} ∨ F \ discCut s k = {u}) ↔ (k = k₁ ∨ k = k₂) := by
  have key : ∀ a m : Fin 4, a ≠ m → ∃ k₁ k₂ : Fin 7, (k₁ : ℕ) < 4 ∧ 4 ≤ (k₂ : ℕ) ∧ ∀ k : Fin 7,
      (∀ b : Fin 4, b ≠ m → b ≠ a → ((a : ℕ) ∈ cutRanks k ↔ (b : ℕ) ∉ cutRanks k)) ↔
        (k = k₁ ∨ k = k₂) := by
    intro a m ham
    fin_cases a <;> fin_cases m <;> first | exact absurd rfl ham | decide
  -- the vertex of `s` off `F`
  have hcard : (s \ F).card = 1 := by
    rw [card_sdiff_of_subset hF, h, hF3]
  obtain ⟨w, hw⟩ := card_eq_one.mp hcard
  have hws : w ∈ s \ F := by rw [hw]; exact mem_singleton_self w
  obtain ⟨m, hm⟩ := exists_orderEmbOfFin_eq h (mem_sdiff.mp hws).1
  obtain ⟨a, ha⟩ := exists_orderEmbOfFin_eq h (hF hu)
  have ham : a ≠ m := by
    rintro rfl
    rw [ha] at hm
    rw [← hm] at hws
    exact (mem_sdiff.mp hws).2 hu
  have hmemF : ∀ b : Fin 4, s.orderEmbOfFin h b ∈ F ↔ b ≠ m := by
    intro b
    constructor
    · rintro hb rfl
      rw [hm] at hb
      exact (mem_sdiff.mp hws).2 hb
    · intro hb
      by_contra hcon
      have h1 : s.orderEmbOfFin h b ∈ s \ F := mem_sdiff.mpr ⟨orderEmbOfFin_mem s h b, hcon⟩
      rw [hw, mem_singleton, ← hm] at h1
      exact hb ((s.orderEmbOfFin h).injective h1)
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := key a m ham
  refine ⟨k₁, k₂, hk₁, hk₂, fun k => ?_⟩
  rw [arc_iff_separates s k F hu, ← hk k]
  constructor
  · intro H b hbm hba
    have h1 := H (s.orderEmbOfFin h b) ((hmemF b).mpr hbm) (by
      rw [← ha]
      exact fun e => hba ((s.orderEmbOfFin h).injective e))
    rw [← ha, orderEmbOfFin_mem_discCut, orderEmbOfFin_mem_discCut] at h1
    exact h1
  · intro H v hv hvu
    obtain ⟨b, hb⟩ := exists_orderEmbOfFin_eq h (hF hv)
    have hbm : b ≠ m := (hmemF b).mp (hb ▸ hv)
    have hba : b ≠ a := by
      rintro rfl
      exact hvu (hb ▸ ha)
    have h1 := H b hbm hba
    rw [← ha, ← hb, orderEmbOfFin_mem_discCut, orderEmbOfFin_mem_discCut]
    exact h1

/-- Each side of a matching equation has two terms: the arcs that cut off a corner of a face of
a tetrahedron are counted by the coordinates of one triangle type and one quadrilateral type. -/
theorem exists_arcCount_eq_add {R : Type*} [AddCommMonoid R]
    (K : AbstractSimplicialComplex (Fin n)) (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4})
    {F : Finset (Fin n)} (hF : F ⊆ s.1) (hF3 : F.card = 3) {u : Fin n} (hu : u ∈ F) :
    ∃ k₁ k₂ : Fin 7, (k₁ : ℕ) < 4 ∧ 4 ≤ (k₂ : ℕ) ∧
      ∀ x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → R,
        arcCount K x s F u = x (s, k₁) + x (s, k₂) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := exists_arc_types s.2.2 hF hF3 hu
  refine ⟨k₁, k₂, hk₁, hk₂, fun x => ?_⟩
  have hne : k₁ ≠ k₂ := by
    rintro rfl
    omega
  unfold arcCount
  rw [sum_congr rfl fun k _ => if_congr (hk k) rfl rfl, ← sum_filter]
  have hfilter : (Finset.univ.filter fun k : Fin 7 => k = k₁ ∨ k = k₂) = {k₁, k₂} := by
    ext k
    simp
  rw [hfilter, sum_pair hne]

end ArcTypes

section TwoTetrahedra

/-! ### Two tetrahedra with a common face -/

/-- The arcs in the common triangle `{1, 2, 3}` of `twoTetrahedra` that cut off a corner, counted
from the first tetrahedron: they lie on the triangles at that corner and on the quadrilaterals
that separate it, together with the vertex `0`, from the other two corners. -/
theorem arcCount_tetA
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    arcCount twoTetrahedra x tetA {1, 2, 3} 1 = x (tetA, 1) + x (tetA, 4) ∧
    arcCount twoTetrahedra x tetA {1, 2, 3} 2 = x (tetA, 2) + x (tetA, 5) ∧
    arcCount twoTetrahedra x tetA {1, 2, 3} 3 = x (tetA, 3) + x (tetA, 6) := by
  have h1 : ∀ k : Fin 7, (discCut ({0, 1, 2, 3} : Finset (Fin 5)) k ∩ {1, 2, 3} = {1} ∨
      {1, 2, 3} \ discCut ({0, 1, 2, 3} : Finset (Fin 5)) k = {1}) ↔ (k = 1 ∨ k = 4) := by
    decide
  have h2 : ∀ k : Fin 7, (discCut ({0, 1, 2, 3} : Finset (Fin 5)) k ∩ {1, 2, 3} = {2} ∨
      {1, 2, 3} \ discCut ({0, 1, 2, 3} : Finset (Fin 5)) k = {2}) ↔ (k = 2 ∨ k = 5) := by
    decide
  have h3 : ∀ k : Fin 7, (discCut ({0, 1, 2, 3} : Finset (Fin 5)) k ∩ {1, 2, 3} = {3} ∨
      {1, 2, 3} \ discCut ({0, 1, 2, 3} : Finset (Fin 5)) k = {3}) ↔ (k = 3 ∨ k = 6) := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · simp [arcCount, tetA, h1, Fin.sum_univ_succ]
  · simp [arcCount, tetA, h2, Fin.sum_univ_succ]
  · simp [arcCount, tetA, h3, Fin.sum_univ_succ]

/-- The same arcs counted from the second tetrahedron, where the corners `1, 2, 3` have the
ranks `0, 1, 2`. -/
theorem arcCount_tetB
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    arcCount twoTetrahedra x tetB {1, 2, 3} 1 = x (tetB, 0) + x (tetB, 6) ∧
    arcCount twoTetrahedra x tetB {1, 2, 3} 2 = x (tetB, 1) + x (tetB, 5) ∧
    arcCount twoTetrahedra x tetB {1, 2, 3} 3 = x (tetB, 2) + x (tetB, 4) := by
  have h1 : ∀ k : Fin 7, (discCut ({1, 2, 3, 4} : Finset (Fin 5)) k ∩ {1, 2, 3} = {1} ∨
      {1, 2, 3} \ discCut ({1, 2, 3, 4} : Finset (Fin 5)) k = {1}) ↔ (k = 0 ∨ k = 6) := by
    decide
  have h2 : ∀ k : Fin 7, (discCut ({1, 2, 3, 4} : Finset (Fin 5)) k ∩ {1, 2, 3} = {2} ∨
      {1, 2, 3} \ discCut ({1, 2, 3, 4} : Finset (Fin 5)) k = {2}) ↔ (k = 1 ∨ k = 5) := by
    decide
  have h3 : ∀ k : Fin 7, (discCut ({1, 2, 3, 4} : Finset (Fin 5)) k ∩ {1, 2, 3} = {3} ∨
      {1, 2, 3} \ discCut ({1, 2, 3, 4} : Finset (Fin 5)) k = {3}) ↔ (k = 2 ∨ k = 4) := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · simp [arcCount, tetB, h1, Fin.sum_univ_succ]
  · simp [arcCount, tetB, h2, Fin.sum_univ_succ]
  · simp [arcCount, tetB, h3, Fin.sum_univ_succ]

/-- The Haken cone of two tetrahedra glued along a triangle: nonnegative vectors of `ℝ¹⁴` subject
to three matching equations, one for each corner of the common triangle. -/
theorem mem_hakenCone_twoTetrahedra
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    x ∈ hakenCone twoTetrahedra ↔ (∀ i, 0 ≤ x i) ∧
      x (tetA, 1) + x (tetA, 4) = x (tetB, 0) + x (tetB, 6) ∧
      x (tetA, 2) + x (tetA, 5) = x (tetB, 1) + x (tetB, 5) ∧
      x (tetA, 3) + x (tetA, 6) = x (tetB, 2) + x (tetB, 4) := by
  obtain ⟨a1, a2, a3⟩ := arcCount_tetA x
  obtain ⟨b1, b2, b3⟩ := arcCount_tetB x
  have hF : ({1, 2, 3} : Finset (Fin 5)).card = 3 := by decide
  have hFA : ({1, 2, 3} : Finset (Fin 5)) ⊆ tetA.1 := by decide
  have hFB : ({1, 2, 3} : Finset (Fin 5)) ⊆ tetB.1 := by decide
  constructor
  · rintro ⟨h0, hm⟩
    refine ⟨h0, ?_, ?_, ?_⟩
    · rw [← a1, ← b1]; exact hm tetA tetB _ hF hFA hFB 1 (by decide)
    · rw [← a2, ← b2]; exact hm tetA tetB _ hF hFA hFB 2 (by decide)
    · rw [← a3, ← b3]; exact hm tetA tetB _ hF hFA hFB 3 (by decide)
  · rintro ⟨h0, e1, e2, e3⟩
    refine ⟨h0, ?_⟩
    -- a triangle in both tetrahedra is the common triangle
    have key : ∀ F : Finset (Fin 5), F.card = 3 → F ⊆ tetA.1 → F ⊆ tetB.1 → ∀ u ∈ F,
        arcCount twoTetrahedra x tetA F u = arcCount twoTetrahedra x tetB F u := by
      intro F hF3 hA hB u hu
      have hsub : F ⊆ {1, 2, 3} := by
        intro v hv
        have h1 : v ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := hA hv
        have h2 : v ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := hB hv
        clear hv
        revert v
        decide
      have hFeq : F = {1, 2, 3} := Finset.eq_of_subset_of_card_le hsub (by rw [hF3]; decide)
      subst hFeq
      have hu' : u = 1 ∨ u = 2 ∨ u = 3 := by simpa using hu
      rcases hu' with rfl | rfl | rfl
      · rw [a1, b1, e1]
      · rw [a2, b2, e2]
      · rw [a3, b3, e3]
    intro s s' F hF3 hs hs' u hu
    rcases eq_tetA_or_tetB s with rfl | rfl <;> rcases eq_tetA_or_tetB s' with rfl | rfl
    · rfl
    · exact key F hF3 hs hs' u hu
    · exact (key F hF3 hs' hs u hu).symm
    · rfl

/-- The link of the vertex `1` of `twoTetrahedra`, made of the triangle at `1` in each tetrahedron,
satisfies the matching equations. -/
theorem vertexLink_mem :
    (Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 :
      {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) ∈
        hakenCone twoTetrahedra := by
  rw [mem_hakenCone_twoTetrahedra]
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · simp [tetA_ne_tetB, tetA_ne_tetB.symm]
  · simp [tetA_ne_tetB, tetA_ne_tetB.symm]
  · simp [tetA_ne_tetB, tetA_ne_tetB.symm]

/-- Points of the ray spanned by `v`. -/
theorem mem_hull_singleton {ι : Type*} {v x : ι → ℝ} :
    x ∈ PointedCone.hull ℝ {v} ↔ ∃ c : ℝ, 0 ≤ c ∧ x = c • v := by
  unfold PointedCone.hull
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨c, hc⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

/-- An integral vector with a coordinate `1` whose ray is a face is a minimal vertex solution. -/
theorem isMinimalVertexSolution_of_coord_one {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v : ι → ℤ}
    (i₀ : ι) (h1 : v i₀ = 1) (hface : (PointedCone.hull ℝ {fun i => (v i : ℝ)}).IsFaceOf C) :
    IsMinimalVertexSolution C v := by
  refine ⟨?_, hface, ?_⟩
  · intro h
    rw [h] at h1
    simp at h1
  · intro w hw
    obtain ⟨c, hc, hcw⟩ := mem_hull_singleton.mp hw
    have hc' : (w i₀ : ℝ) = c := by
      have := congrFun hcw i₀
      simpa [h1] using this
    have hw0 : 0 ≤ w i₀ := by
      have : (0 : ℝ) ≤ w i₀ := by rw [hc']; exact hc
      exact_mod_cast this
    refine ⟨(w i₀).toNat, ?_⟩
    funext j
    have := congrFun hcw j
    simp only [Pi.smul_apply, smul_eq_mul, ← hc'] at this
    have h2 : w j = w i₀ * v j := by exact_mod_cast this
    simp [Int.toNat_of_nonneg hw0, h2]

/-- The link of the vertex `1` of `twoTetrahedra` is a minimal vertex solution: a fundamental
vertex solution of the Haken cone. -/
theorem isMinimalVertexSolution_vertexLink :
    IsMinimalVertexSolution (hakenCone twoTetrahedra)
      (Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1) := by
  have hcast : (fun i => (((Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 :
      {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℤ) i : ℤ) : ℝ)) =
      Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 := by
    funext i
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num
  refine isMinimalVertexSolution_of_coord_one (tetA, 1)
    (by simp [tetA_ne_tetB]) ?_
  rw [hcast]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_hull_singleton.mp hx
    exact (hakenCone twoTetrahedra).smul_mem hc vertexLink_mem
  · intro x y a hx hy ha hxy
    obtain ⟨c, hc, hcxy⟩ := mem_hull_singleton.mp hxy
    rw [mem_hakenCone_twoTetrahedra] at hx hy
    obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
    have hy0 := hy.1
    -- the coordinates away from the two triangles of the link vanish
    have hzero : ∀ i, i ≠ (tetA, 1) → i ≠ (tetB, 0) → x i = 0 := by
      intro i h1 h2
      have := congrFun hcxy i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg h1, if_neg h2,
        add_zero, mul_zero] at this
      have h3 := hx0 i
      have h4 := hy0 i
      nlinarith [mul_nonneg ha.le h3]
    have hA4 : x (tetA, 4) = 0 := hzero _ (by simp) (by simp [tetA_ne_tetB])
    have hB6 : x (tetB, 6) = 0 := hzero _ (by simp [tetA_ne_tetB.symm]) (by simp)
    have hAB : x (tetA, 1) = x (tetB, 0) := by linarith
    refine mem_hull_singleton.mpr ⟨x (tetA, 1), hx0 _, ?_⟩
    funext i
    by_cases h1 : i = (tetA, 1)
    · subst h1; simp [tetA_ne_tetB]
    · by_cases h2 : i = (tetB, 0)
      · subst h2; simp [tetA_ne_tetB.symm, hAB]
      · simp [h1, h2, hzero i h1 h2]

end TwoTetrahedra

end NormalSurface
