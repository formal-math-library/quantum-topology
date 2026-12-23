/-
The coordinates around an edge of a cycle of tetrahedra.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone
import Canon.Lemmas.Manifold3.EquivariantSphere.EdgePlane
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo

/-!
# Coordinates around an edge

The tetrahedra at an edge `{A, B}` form a cycle `{A, B, v i, v (i + 1)}`.  A point near the open
edge is on the ray from the barycentre of one of them to a point of one of its two triangles at
the edge, on the ray from the barycentre of that triangle to a point of the edge.  Sewing the half
planes of these coordinates gives a map of a box in space into the polyhedron, injective and
continuous.

## Main definitions

* `EquivariantSphere.IsEdgeCycle`: a cycle of tetrahedra around an edge.
* `EquivariantSphere.collarPoint`, `EquivariantSphere.sectorPoint`: the coordinates in a triangle
  and in a tetrahedron.
* `EquivariantSphere.edgeChart`: the map of space.

## Main results

* `EquivariantSphere.IsEdgeCycle.edgeChart_apply`: the map in the coordinates of a tetrahedron.
* `EquivariantSphere.IsEdgeCycle.continuousOn_edgeChart`,
  `EquivariantSphere.IsEdgeCycle.injOn_edgeChart`.
-/

open Set

noncomputable section

namespace EquivariantSphere

variable {V : Type*} [DecidableEq V]

/-- The point at the share `t` of the way from `A` to `B`. -/
def edgePoint (A B : V) (t : ℝ) : V → ℝ :=
  (1 - t) • Pi.single A 1 + t • Pi.single B 1

/-- The point at the share `w` of the way from the edge to the barycentre of the triangle. -/
def collarPoint (A B g : V) (t w : ℝ) : V → ℝ :=
  radial {A, B, g} (1 - w) (edgePoint A B t)

/-- The coordinates near the edge in the tetrahedron with the number `i`. -/
def sectorPoint (A B : V) (v : ℕ → V) (i : ℕ) (t m σ : ℝ) : V → ℝ :=
  radial {A, B, v i, v (i + 1)} (1 - σ)
    (if 0 ≤ m then collarPoint A B (v i) t m else collarPoint A B (v (i + 1)) t (-m))

/-- A cycle of tetrahedra around an edge. -/
structure IsEdgeCycle (T : Set (Finset V)) (A B : V) (n : ℕ) (v : ℕ → V) : Prop where
  ne : A ≠ B
  three_le : 3 ≤ n
  periodic : v n = v 0
  injOn : Set.InjOn v (Iio n)
  ne_left : ∀ i, i < n → v i ≠ A
  ne_right : ∀ i, i < n → v i ≠ B
  mem : ∀ i, i < n → ({A, B, v i, v (i + 1)} : Finset V) ∈ T

open Classical in
/-- The sewn map of space: a point goes to the point of any half plane over it. -/
def edgeChart (A B : V) (n : ℕ) (v : ℕ → V) (q : ℝ × ℝ × ℝ) : V → ℝ :=
  if h : ∃ p : ℕ × ℝ × ℝ, p.1 < n ∧ 0 ≤ p.2.2 ∧ edgePlane n p.1 p.2.1 p.2.2 = q.2 then
    sectorPoint A B v h.choose.1 q.1 h.choose.2.1 h.choose.2.2
  else 0

/-- The domain of the chart. -/
def edgeBox : Set (ℝ × ℝ × ℝ) :=
  Ioo 0 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1

variable {A B g : V} {v : ℕ → V} {i j : ℕ} {t t' m m' σ σ' w : ℝ}

/-- The chart's domain is open. -/
theorem isOpen_edgeBox : IsOpen edgeBox :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- With no share towards the barycentre the collar gives the edge. -/
theorem collarPoint_zero (A B g : V) (t : ℝ) : collarPoint A B g t 0 = edgePoint A B t := by
  simp [collarPoint, radial]

/-- A point of the triangles is not moved. -/
theorem sectorPoint_zero (A B : V) (v : ℕ → V) (i : ℕ) (t m : ℝ) :
    sectorPoint A B v i t m 0 =
      if 0 ≤ m then collarPoint A B (v i) t m else collarPoint A B (v (i + 1)) t (-m) := by
  simp [sectorPoint, radial]

/-- The coordinates are continuous. -/
theorem continuous_sectorPoint (A B : V) (v : ℕ → V) (i : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ => sectorPoint A B v i p.1 p.2.1 p.2.2 := by
  have hcol : ∀ g, Continuous fun q : ℝ × ℝ => collarPoint A B g q.1 q.2 := fun g => by
    unfold collarPoint edgePoint radial
    fun_prop
  have hif : Continuous fun p : ℝ × ℝ × ℝ =>
      if 0 ≤ p.2.1 then collarPoint A B (v i) p.1 p.2.1
      else collarPoint A B (v (i + 1)) p.1 (-p.2.1) :=
    Continuous.if_le ((hcol (v i)).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)))
      ((hcol (v (i + 1))).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, -p.2.1)))
      continuous_const (by fun_prop) fun p hp => by
        simp [← hp, collarPoint_zero]
  have hσ : Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.2 := by fun_prop
  exact (hσ.smul hif).add ((continuous_const.sub hσ).smul continuous_const)

/-- A point of the edge lies on the rim of each triangle at it. -/
theorem edgePoint_mem_rim (hAB : A ≠ B) (hgA : g ≠ A) (hgB : g ≠ B) (ht : t ∈ Icc (0 : ℝ) 1) :
    edgePoint A B t ∈ rim ({A, B, g} : Finset V) := by
  refine ⟨⟨fun u hu => ?_, fun u => ?_, ?_⟩, g, by simp, by simp [edgePoint, hgA, hgB]⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    simp [edgePoint, hu.1, hu.2.1]
  · simp only [edgePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    obtain ⟨h0, h1⟩ := ht
    split_ifs <;> linarith
  · rw [Finset.sum_insert (by simp [hAB, Ne.symm hgA]),
      Finset.sum_insert (by simp [Ne.symm hgB]), Finset.sum_singleton]
    simp [edgePoint, hAB, hAB.symm, hgA, hgB]

/-- A collar lies in its triangle. -/
theorem collarPoint_mem_cell (hAB : A ≠ B) (hgA : g ≠ A) (hgB : g ≠ B) (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) : collarPoint A B g t w ∈ cell ({A, B, g} : Finset V) :=
  radial_mem_cell (edgePoint_mem_rim hAB hgA hgB ht).1 (sub_nonneg.2 hw.2) (sub_le_self 1 hw.1)

/-- The values of the collar at the vertices of its triangle. -/
theorem collarPoint_apply (hAB : A ≠ B) (hgA : g ≠ A) (hgB : g ≠ B) (t w : ℝ) :
    collarPoint A B g t w A = (1 - w) * (1 - t) + w / 3 ∧
    collarPoint A B g t w B = (1 - w) * t + w / 3 ∧ collarPoint A B g t w g = w / 3 := by
  have hc : ({A, B, g} : Finset V).card = 3 := Finset.card_eq_three.2
    ⟨A, B, g, hAB, Ne.symm hgA, Ne.symm hgB, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [collarPoint, radial, edgePoint, centre_of_mem, hc, hAB, hAB.symm, hgA, hgB] <;> ring

variable {T : Set (Finset V)} {n : ℕ}

namespace IsEdgeCycle

variable (hv : IsEdgeCycle T A B n v)
include hv

/-- The next number. -/
theorem apply_succ (i : ℕ) : v (i + 1) = v (if i + 1 = n then 0 else i + 1) := by
  split_ifs with h
  · rw [h, hv.periodic]
  · rfl

/-- The next number is in range. -/
theorem next_lt (hi : i < n) : (if i + 1 = n then 0 else i + 1) < n := by
  have := hv.three_le
  split_ifs <;> omega

/-- The two ends of a number. -/
theorem ne_of_lt (hi : i < n) :
    v i ≠ v (i + 1) ∧ v (i + 1) ≠ A ∧ v (i + 1) ≠ B := by
  rw [hv.apply_succ _]
  refine ⟨fun h => ?_, hv.ne_left _ (hv.next_lt hi), hv.ne_right _ (hv.next_lt hi)⟩
  have := hv.injOn hi (hv.next_lt hi) h
  have := hv.three_le
  split_ifs at * <;> omega

/-- The tetrahedra have four vertices. -/
theorem card_eq (hi : i < n) : ({A, B, v i, v (i + 1)} : Finset V).card = 4 := by
  obtain ⟨h1, h2, h3⟩ := hv.ne_of_lt hi
  rw [Finset.card_insert_of_notMem (by simp [hv.ne, (hv.ne_left i hi).symm, h2.symm]),
    Finset.card_insert_of_notMem (by simp [(hv.ne_right i hi).symm, h3.symm]),
    Finset.card_pair h1]

/-- The tetrahedra are different. -/
theorem eq_of_tetra_eq (hi : i < n) (hj : j < n)
    (h : ({A, B, v i, v (i + 1)} : Finset V) = {A, B, v j, v (j + 1)}) : i = j := by
  have key : ∀ a b, a < n → b < n → ({A, B, v a, v (a + 1)} : Finset V) = {A, B, v b, v (b + 1)} →
      a = b ∨ a = (if b + 1 = n then 0 else b + 1) := fun a b ha hb hab => by
    have hmem : v a ∈ ({A, B, v b, v (b + 1)} : Finset V) := hab ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hv.ne_left a ha, hv.ne_right a ha,
      false_or] at hmem
    rcases hmem with e | e
    · exact Or.inl (hv.injOn ha hb e)
    · exact Or.inr (hv.injOn ha (hv.next_lt hb) (e.trans (hv.apply_succ _)))
  have := hv.three_le
  rcases key i j hi hj h with e | e <;> rcases key j i hj hi h.symm with e' | e' <;>
    first
    | omega
    | (split_ifs at e e' <;> omega)

/-- The collar lies on the rim of the tetrahedra next to its triangle. -/
theorem collar_mem_rim (hi : i < n) (ht : t ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (-1 : ℝ) 1) :
    (if 0 ≤ m then collarPoint A B (v i) t m else collarPoint A B (v (i + 1)) t (-m)) ∈
      rim ({A, B, v i, v (i + 1)} : Finset V) := by
  obtain ⟨h1, h2, h3⟩ := hv.ne_of_lt hi
  have key : ∀ g h : V, g ≠ A → g ≠ B → h ≠ A → h ≠ B → g ≠ h → ∀ w ∈ Icc (0 : ℝ) 1,
      ({A, B, g} : Finset V) ⊆ {A, B, v i, v (i + 1)} → h ∈ ({A, B, v i, v (i + 1)} : Finset V) →
      collarPoint A B g t w ∈ rim ({A, B, v i, v (i + 1)} : Finset V) := by
    intro g h hgA hgB hhA hhB hgh w hw hsub hh
    have hc := radial_mem_cell (s := ({A, B, g} : Finset V))
      (edgePoint_mem_rim hv.ne hgA hgB ht).1 (sub_nonneg.2 hw.2) (sub_le_self 1 hw.1)
    exact ⟨cell_mono hsub hc, h, hh, hc.1 h (by simp [hhA, hhB, Ne.symm hgh])⟩
  split_ifs with h0
  · exact key (v i) (v (i + 1)) (hv.ne_left i hi) (hv.ne_right i hi) h2 h3 h1 m ⟨h0, hm.2⟩
      (by intro x; simp; tauto) (by simp)
  · exact key (v (i + 1)) (v i) h2 h3 (hv.ne_left i hi) (hv.ne_right i hi) h1.symm (-m)
      ⟨by linarith, by linarith [hm.1]⟩ (by intro x; simp; tauto) (by simp)

/-- The coordinates stay in their tetrahedron. -/
theorem sectorPoint_mem_cell (hi : i < n) (ht : t ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (-1 : ℝ) 1)
    (hσ : σ ∈ Icc (0 : ℝ) 1) : sectorPoint A B v i t m σ ∈ cell {A, B, v i, v (i + 1)} :=
  radial_mem_cell (hv.collar_mem_rim hi ht hm).1 (sub_nonneg.2 hσ.2) (sub_le_self 1 hσ.1)

/-- The radius of a point is one minus its height. -/
theorem radius_sectorPoint (hi : i < n) (ht : t ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (-1 : ℝ) 1)
    (hσ : σ ≤ 1) :
    radius {A, B, v i, v (i + 1)} (sectorPoint A B v i t m σ) = 1 - σ := by
  rw [sectorPoint, radius_radial ⟨A, by simp⟩ (sub_nonneg.2 hσ),
    radius_eq_one_of_mem_rim (hv.collar_mem_rim hi ht hm), mul_one]

/-- Both ends of the edge have positive coordinates. -/
theorem pos_sectorPoint (hi : i < n) (ht : t ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (-1 : ℝ) 1)
    (hσ : σ ∈ Ico (0 : ℝ) 1) :
    0 < sectorPoint A B v i t m σ A ∧ 0 < sectorPoint A B v i t m σ B := by
  obtain ⟨h1, h2, h3⟩ := hv.ne_of_lt hi
  have key : ∀ g, g ≠ A → g ≠ B → ∀ w ∈ Ico (0 : ℝ) 1,
      0 < collarPoint A B g t w A ∧ 0 < collarPoint A B g t w B := fun g hgA hgB w hw => by
    obtain ⟨eA, eB, -⟩ := collarPoint_apply hv.ne hgA hgB t w
    rw [eA, eB]
    constructor <;> nlinarith [ht.1, ht.2, hw.1, hw.2]
  have hp : 0 < (if 0 ≤ m then collarPoint A B (v i) t m
        else collarPoint A B (v (i + 1)) t (-m)) A ∧
      0 < (if 0 ≤ m then collarPoint A B (v i) t m
        else collarPoint A B (v (i + 1)) t (-m)) B := by
    split_ifs with h0
    · exact key _ (hv.ne_left i hi) (hv.ne_right i hi) m ⟨h0, hm.2⟩
    · exact key _ h2 h3 (-m) ⟨by linarith, by linarith [hm.1]⟩
  simp only [sectorPoint, radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    centre_of_mem (show A ∈ ({A, B, v i, v (i + 1)} : Finset V) by simp),
    centre_of_mem (show B ∈ ({A, B, v i, v (i + 1)} : Finset V) by simp), hv.card_eq hi]
  push_cast
  constructor <;> nlinarith [hp.1, hp.2, hσ.1, hσ.2]

/-- Two collars meet only on the edge, and are injective. -/
theorem collarPoint_inj {g h : V} (hgA : g ≠ A) (hgB : g ≠ B) (hhA : h ≠ A) (hhB : h ≠ B)
    {w' : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) (hw' : w' ∈ Ico (0 : ℝ) 1)
    (he : collarPoint A B g t w = collarPoint A B h t' w') :
    t = t' ∧ w = w' ∧ (g = h ∨ w = 0) := by
  obtain ⟨-, eB, eg⟩ := collarPoint_apply hv.ne hgA hgB t w
  obtain ⟨-, eB', eh⟩ := collarPoint_apply hv.ne hhA hhB t' w'
  have hB : (1 - w) * t + w / 3 = (1 - w') * t' + w' / 3 := by rw [← eB, he, eB']
  rcases eq_or_ne g h with rfl | hgh
  · have : w / 3 = w' / 3 := by rw [← eg, he, eh]
    obtain rfl : w = w' := by linarith
    refine ⟨mul_left_cancel₀ (sub_pos.2 hw.2).ne' (by linarith), rfl, Or.inl rfl⟩
  · have hg : w / 3 = 0 := by
      rw [← eg, he]
      simp [collarPoint, radial, edgePoint, centre, hgA, hgB, hgh]
    have hh : w' / 3 = 0 := by
      rw [← eh, ← he]
      simp [collarPoint, radial, edgePoint, centre, hhA, hhB, Ne.symm hgh]
    obtain rfl : w = 0 := by linarith
    obtain rfl : w' = 0 := by linarith
    exact ⟨by linarith, rfl, Or.inr rfl⟩

/-- Glued coordinates give one point. -/
theorem sectorPoint_glue (hw : 0 ≤ w) :
    sectorPoint A B v i t (-w) 0 =
      sectorPoint A B v (if i + 1 = n then 0 else i + 1) t w 0 := by
  rw [sectorPoint_zero, sectorPoint_zero, if_pos hw, ← hv.apply_succ i]
  rcases hw.eq_or_lt with rfl | hw
  · simp [collarPoint_zero]
  · rw [if_neg (by linarith), neg_neg]

/-- **Equal images in the plane give equal points.** -/
theorem sectorPoint_eq_of_edgePlane_eq (hi : i < n) (hj : j < n) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (h : edgePlane n i m σ = edgePlane n j m' σ') :
    sectorPoint A B v i t m σ = sectorPoint A B v j t m' σ' := by
  wlog hij : i ≤ j generalizing i j m m' σ σ'
  · exact (this hj hi hσ' hσ h.symm (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨rfl, rfl⟩ := edgePlane_injOn hv.three_le hσ hσ' h
    rfl
  obtain ⟨rfl, rfl, hc⟩ := eq_of_edgePlane_eq hv.three_le hlt hj hσ hσ' h
  rcases hc with ⟨rfl, rfl⟩ | ⟨e, hm, rfl⟩ | ⟨rfl, e, hm, rfl⟩
  · simp [sectorPoint_zero, collarPoint_zero]
  · have := hv.sectorPoint_glue (t := t) (i := i) (neg_nonneg.2 hm)
    rwa [neg_neg, if_neg (by omega), e] at this
  · have := hv.sectorPoint_glue (t := t) (i := j) (neg_nonneg.2 hm)
    rw [neg_neg, if_pos e] at this
    exact this.symm

/-- **Equal points have equal coordinates in the plane.** -/
theorem eq_of_sectorPoint_eq (hi : i < n) (hj : j < n) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (hm : m ∈ Ioo (-1 : ℝ) 1) (hm' : m' ∈ Ioo (-1 : ℝ) 1)
    (hσ : σ ∈ Ico (0 : ℝ) 1) (hσ' : σ' ∈ Ico (0 : ℝ) 1)
    (h : sectorPoint A B v i t m σ = sectorPoint A B v j t' m' σ') :
    t = t' ∧ edgePlane n i m σ = edgePlane n j m' σ' := by
  have hti := Ioo_subset_Icc_self ht
  have htj := Ioo_subset_Icc_self ht'
  have hmi := Ioo_subset_Icc_self hm
  have hmj := Ioo_subset_Icc_self hm'
  -- an open tetrahedron meets no other
  have hopen : ∀ {i j : ℕ} {t t' m m' σ σ' : ℝ}, i < n → j < n → t ∈ Icc (0 : ℝ) 1 →
      t' ∈ Icc (0 : ℝ) 1 → m ∈ Icc (-1 : ℝ) 1 → m' ∈ Icc (-1 : ℝ) 1 → σ ∈ Ioo (0 : ℝ) 1 →
      σ' ∈ Icc (0 : ℝ) 1 → sectorPoint A B v i t m σ = sectorPoint A B v j t' m' σ' → i = j := by
    intro i j t t' m m' σ σ' hi hj ht ht' hm hm' hσ hσ' h
    refine hv.eq_of_tetra_eq hi hj (Finset.eq_of_subset_of_card_le ?_
      (by rw [hv.card_eq hi, hv.card_eq hj]))
    refine fun u hu => by_contra fun hu' => ?_
    have hle := le_radius (w := sectorPoint A B v i t m σ) hu
    rw [hv.radius_sectorPoint hi ht hm hσ.2.le, h,
      (hv.sectorPoint_mem_cell hj ht' hm' hσ').1 u hu', mul_zero, sub_zero] at hle
    linarith [hσ.1]
  by_cases hσ0 : σ = 0 ∧ σ' = 0
  · obtain ⟨rfl, rfl⟩ := hσ0
    rw [sectorPoint_zero, sectorPoint_zero] at h
    obtain ⟨-, hi2, hi3⟩ := hv.ne_of_lt hi
    obtain ⟨-, hj2, hj3⟩ := hv.ne_of_lt hj
    have hn := hv.three_le
    -- both points are collars
    have hcollar : ∀ {i : ℕ} {m : ℝ}, i < n → m ∈ Ioo (-1 : ℝ) 1 →
        ∃ k < n, ∃ w ∈ Ico (0 : ℝ) 1,
          (∀ t, (if 0 ≤ m then collarPoint A B (v i) t m
            else collarPoint A B (v (i + 1)) t (-m)) = collarPoint A B (v k) t w) ∧
          edgePlane n i m 0 = edgePlane n k w 0 := by
      intro i m hi hm
      by_cases h0 : 0 ≤ m
      · exact ⟨i, hi, m, ⟨h0, hm.2⟩, fun t => if_pos h0, rfl⟩
      · refine ⟨_, hv.next_lt hi, -m, ⟨by linarith, by linarith [hm.1]⟩,
          fun t => by rw [if_neg h0, hv.apply_succ _], ?_⟩
        rw [← edgePlane_glue hn hi (by linarith : 0 ≤ -m), neg_neg]
    obtain ⟨k, hk, w, hw, e1, e2⟩ := hcollar hi hm
    obtain ⟨k', hk', w', hw', e1', e2'⟩ := hcollar hj hm'
    rw [e1, e1'] at h
    obtain ⟨rfl, rfl, hc⟩ := hv.collarPoint_inj (hv.ne_left k hk) (hv.ne_right k hk)
      (hv.ne_left k' hk') (hv.ne_right k' hk') hw hw' h
    refine ⟨rfl, e2.trans (Eq.trans ?_ e2'.symm)⟩
    rcases hc with hc | rfl
    · rw [hv.injOn hk hk' hc]
    · rw [edgePlane_origin, edgePlane_origin]
  have hij : i = j := by
    rcases not_and_or.1 hσ0 with h0 | h0
    · exact hopen hi hj hti htj hmi hmj ⟨hσ.1.lt_of_ne (Ne.symm h0), hσ.2⟩ ⟨hσ'.1, hσ'.2.le⟩ h
    · exact (hopen hj hi htj hti hmj hmi ⟨hσ'.1.lt_of_ne (Ne.symm h0), hσ'.2⟩ ⟨hσ.1, hσ.2.le⟩
        h.symm).symm
  subst hij
  have hr := congrArg (radius ({A, B, v i, v (i + 1)} : Finset V)) h
  rw [hv.radius_sectorPoint hi hti hmi hσ.2.le, hv.radius_sectorPoint hi htj hmj hσ'.2.le] at hr
  obtain rfl : σ = σ' := by linarith
  have hz := congrArg (rimPoint ({A, B, v i, v (i + 1)} : Finset V)) h
  rw [sectorPoint, sectorPoint, rimPoint_radial (hv.collar_mem_rim hi hti hmi) (sub_pos.2 hσ.2),
    rimPoint_radial (hv.collar_mem_rim hi htj hmj) (sub_pos.2 hσ.2)] at hz
  obtain ⟨hne, hi2, hi3⟩ := hv.ne_of_lt hi
  have hiA := hv.ne_left i hi
  have hiB := hv.ne_right i hi
  split_ifs at hz with h0 h0' h0'
  · obtain ⟨rfl, rfl, -⟩ := hv.collarPoint_inj hiA hiB hiA hiB ⟨h0, hm.2⟩ ⟨h0', hm'.2⟩ hz
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, e, hc⟩ := hv.collarPoint_inj hiA hiB hi2 hi3 ⟨h0, hm.2⟩
      ⟨by linarith, by linarith [hm'.1]⟩ hz
    rcases hc with hc | hc
    · exact absurd hc hne
    · exact ⟨rfl, by rw [show m = m' by linarith]⟩
  · obtain ⟨rfl, e, hc⟩ := hv.collarPoint_inj hi2 hi3 hiA hiB ⟨by linarith, by linarith [hm.1]⟩
      ⟨h0', hm'.2⟩ hz
    rcases hc with hc | hc
    · exact absurd hc.symm hne
    · exact ⟨rfl, by rw [show m = m' by linarith]⟩
  · obtain ⟨rfl, e, -⟩ := hv.collarPoint_inj hi2 hi3 hi2 hi3
      ⟨by linarith, by linarith [hm.1]⟩ ⟨by linarith, by linarith [hm'.1]⟩ hz
    exact ⟨rfl, by rw [neg_inj.1 e]⟩

/-- **The chart in the coordinates of a tetrahedron.** -/
theorem edgeChart_apply (hi : i < n) (hσ : 0 ≤ σ) :
    edgeChart A B n v (t, edgePlane n i m σ) = sectorPoint A B v i t m σ := by
  have h : ∃ p : ℕ × ℝ × ℝ, p.1 < n ∧ 0 ≤ p.2.2 ∧
      edgePlane n p.1 p.2.1 p.2.2 = edgePlane n i m σ := ⟨(i, m, σ), hi, hσ, rfl⟩
  rw [edgeChart, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  exact hv.sectorPoint_eq_of_edgePlane_eq h1 hi h2 hσ h3

/-- Every point of the box has coordinates in a tetrahedron. -/
theorem exists_coordinates {q : ℝ × ℝ × ℝ} (hq : q ∈ edgeBox) :
    ∃ i < n, ∃ m ∈ Ioo (-1 : ℝ) 1, ∃ σ ∈ Ico (0 : ℝ) 1, edgePlane n i m σ = q.2 ∧
      edgeChart A B n v q = sectorPoint A B v i q.1 m σ := by
  obtain ⟨t, k, z⟩ := q
  obtain ⟨-, hk, hz⟩ := hq
  obtain ⟨i, hi, m, σ, hσ, he⟩ := exists_edgePlane_eq hv.three_le (k, z)
  obtain ⟨hm, hs⟩ := lt_of_abs_edgePlane_lt hv.three_le (i := i) (m := m) (σ := σ) (r := 1)
    (by rw [he]; exact abs_lt.2 hk) (by rw [he]; exact abs_lt.2 hz)
  exact ⟨i, hi, m, abs_lt.1 hm, σ, ⟨hσ, hs⟩, he, he ▸ hv.edgeChart_apply hi hσ⟩

/-- The chart maps the box into the polyhedron. -/
theorem edgeChart_mem_polyhedron {q : ℝ × ℝ × ℝ} (hq : q ∈ edgeBox) :
    edgeChart A B n v q ∈ polyhedron T := by
  obtain ⟨i, hi, m, hm, σ, hσ, -, e⟩ := hv.exists_coordinates hq
  rw [e]
  exact mem_iUnion₂.2 ⟨_, hv.mem i hi,
    hv.sectorPoint_mem_cell hi (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hm)
      (Ico_subset_Icc_self hσ)⟩

/-- At a point of the box both ends of the edge have positive coordinates. -/
theorem pos_edgeChart {q : ℝ × ℝ × ℝ} (hq : q ∈ edgeBox) :
    0 < edgeChart A B n v q A ∧ 0 < edgeChart A B n v q B := by
  obtain ⟨i, hi, m, hm, σ, hσ, -, e⟩ := hv.exists_coordinates hq
  rw [e]
  exact hv.pos_sectorPoint hi hq.1 hm hσ

/-- The chart is injective on the box. -/
theorem injOn_edgeChart : InjOn (edgeChart A B n v) edgeBox := by
  intro q hq q' hq' h
  obtain ⟨i, hi, m, hm, σ, hσ, hp, e⟩ := hv.exists_coordinates hq
  obtain ⟨i', hi', m', hm', σ', hσ', hp', e'⟩ := hv.exists_coordinates hq'
  obtain ⟨h1, h2⟩ := hv.eq_of_sectorPoint_eq hi hi' hq.1 hq'.1 hm hm' hσ hσ'
    (e.symm.trans (h.trans e'))
  exact Prod.ext h1 (hp.symm.trans (h2.trans hp'))

/-- The chart is continuous on the box. -/
theorem continuousOn_edgeChart : ContinuousOn (edgeChart A B n v) edgeBox := by
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc 0 1
  let G : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun i p => (p.1, edgePlane n i p.2.1 p.2.2)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hG : ∀ i, Continuous (G i) := fun i =>
    continuous_fst.prodMk ((continuous_edgePlane n i).comp continuous_snd)
  have hon : ∀ i : Fin n, ContinuousOn (edgeChart A B n v) (G i '' K) := fun i => by
    refine continuousOn_iff_isClosed.2 fun s hs =>
      ⟨G i '' (K ∩ (fun p => sectorPoint A B v i p.1 p.2.1 p.2.2) ⁻¹' s),
        ((hK.inter_right (hs.preimage (continuous_sectorPoint A B v i))).image (hG i)).isClosed, ?_⟩
    ext q
    constructor
    · rintro ⟨hqs, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by
        rw [mem_preimage, ← hv.edgeChart_apply i.2 hp.2.2.1]
        exact hqs⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hps⟩, rfl⟩, hq⟩
      exact ⟨by rw [mem_preimage, hv.edgeChart_apply i.2 hp.2.2.1]; exact hps, hq⟩
  refine ((locallyFinite_of_finite fun i : Fin n => G i '' K).continuousOn_iUnion
    (fun i => (hK.image (hG i)).isClosed) hon).mono fun q hq => ?_
  obtain ⟨i, hi, m, hm, σ, hσ, hp, -⟩ := hv.exists_coordinates hq
  exact mem_iUnion.2 ⟨⟨i, hi⟩, (q.1, m, σ),
    ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hm, Ico_subset_Icc_self hσ⟩,
    Prod.ext rfl hp⟩

end IsEdgeCycle

end EquivariantSphere
