/-
Triangles and simple closed polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Polygon
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Triangles and simple closed polygons

The inner points of a triangle are inside its boundary.  A simple polygon with at least four
vertices that enters the triangle at three successive vertices has another vertex there, no lower.

## Main results

* `LowDimensionalTopology.Tower.Plane.mem_inside_triangle`.
* `LowDimensionalTopology.Tower.Plane.IsSimple.exists_vertex_of_mem`.
-/

open Set Jordan Metric

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

section Triangle

variable (B : AffineBasis (Fin 3) ℝ ℂ)

/-- A coordinate along a segment. -/
theorem coord_combo (i : Fin 3) (x y : ℂ) {p q : ℝ} (h : p + q = 1) :
    B.coord i (p • x + q • y) = p * B.coord i x + q * B.coord i y := by
  simpa using Convex.combo_affine_apply h (f := B.coord i)

/-- The three coordinates add up to one. -/
theorem coord_sum (x : ℂ) : B.coord 0 x + B.coord 1 x + B.coord 2 x = 1 := by
  rw [← B.sum_coord_apply_eq_one x, Fin.sum_univ_three]

/-- The coordinates determine the point. -/
theorem eq_sum_coord (x : ℂ) :
    B.coord 0 x • B 0 + B.coord 1 x • B 1 + B.coord 2 x • B 2 = x := by
  simpa [Fin.sum_univ_three] using B.linear_combination_coord_eq_self x

/-- The side opposite the first corner. -/
theorem mem_segment_of_coord_zero₀ {x : ℂ} (h : B.coord 0 x = 0) (h₁ : 0 ≤ B.coord 1 x)
    (h₂ : 0 ≤ B.coord 2 x) : x ∈ segment ℝ (B 1) (B 2) :=
  ⟨_, _, h₁, h₂, by linarith [coord_sum B x], by simpa [h] using eq_sum_coord B x⟩

/-- The side opposite the second corner. -/
theorem mem_segment_of_coord_zero₁ {x : ℂ} (h : B.coord 1 x = 0) (h₀ : 0 ≤ B.coord 0 x)
    (h₂ : 0 ≤ B.coord 2 x) : x ∈ segment ℝ (B 0) (B 2) :=
  ⟨_, _, h₀, h₂, by linarith [coord_sum B x], by simpa [h] using eq_sum_coord B x⟩

/-- The side opposite the third corner. -/
theorem mem_segment_of_coord_zero₂ {x : ℂ} (h : B.coord 2 x = 0) (h₀ : 0 ≤ B.coord 0 x)
    (h₁ : 0 ≤ B.coord 1 x) : x ∈ segment ℝ (B 0) (B 1) :=
  ⟨_, _, h₀, h₁, by linarith [coord_sum B x], by simpa [h] using eq_sum_coord B x⟩

/-- A point on the line of a side beyond a corner has the corner between it and the other one. -/
theorem corner_mem_segment₂ {x : ℂ} (h : B.coord 1 x = 0) (h₂ : 1 ≤ B.coord 2 x) :
    B 2 ∈ segment ℝ (B 0) x := by
  have hpos : 0 < B.coord 2 x := by linarith
  refine ⟨1 - (B.coord 2 x)⁻¹, (B.coord 2 x)⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ h₂),
    (inv_pos.2 hpos).le, sub_add_cancel _ _, B.ext_elem fun i => ?_⟩
  rw [coord_combo B i _ _ (sub_add_cancel _ _)]
  have hsum := coord_sum B x
  fin_cases i <;> simp [B.coord_apply, h] <;> field_simp
  linarith

/-- The same at the first corner. -/
theorem corner_mem_segment₀ {x : ℂ} (h : B.coord 1 x = 0) (h₀ : 1 ≤ B.coord 0 x) :
    B 0 ∈ segment ℝ (B 2) x := by
  have hpos : 0 < B.coord 0 x := by linarith
  refine ⟨1 - (B.coord 0 x)⁻¹, (B.coord 0 x)⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀ h₀),
    (inv_pos.2 hpos).le, sub_add_cancel _ _, B.ext_elem fun i => ?_⟩
  rw [coord_combo B i _ _ (sub_add_cancel _ _)]
  have hsum := coord_sum B x
  fin_cases i <;> simp [B.coord_apply, h] <;> field_simp
  linarith

/-- The inner points of a triangle are inside its boundary. -/
theorem mem_inside_triangle {x : ℂ} (hx : ∀ i, 0 < B.coord i x) :
    x ∈ inside (segment ℝ (B 0) (B 1) ∪ segment ℝ (B 1) (B 2) ∪ segment ℝ (B 0) (B 2)) := by
  set J := segment ℝ (B 0) (B 1) ∪ segment ℝ (B 1) (B 2) ∪ segment ℝ (B 0) (B 2) with hJ
  have hseg : ∀ (i : Fin 3) (p q : ℂ), B.coord i p = 0 → B.coord i q = 0 →
      ∀ y ∈ segment ℝ p q, B.coord i y = 0 := by
    rintro i p q hp hq _ ⟨s, t, -, -, hst, rfl⟩
    rw [coord_combo B i p q hst, hp, hq, mul_zero, mul_zero, add_zero]
  have hxJ : x ∉ J := by
    rintro ((h | h) | h)
    · exact (hx 2).ne' (hseg 2 _ _
        (B.coord_apply_ne (by decide)) (B.coord_apply_ne (by decide)) _ h)
    · exact (hx 0).ne' (hseg 0 _ _
        (B.coord_apply_ne (by decide)) (B.coord_apply_ne (by decide)) _ h)
    · exact (hx 1).ne' (hseg 1 _ _
        (B.coord_apply_ne (by decide)) (B.coord_apply_ne (by decide)) _ h)
  refine ⟨hxJ, (isBounded_convexHull.2 (Set.finite_range B).isBounded).subset ?_⟩
  rw [B.convexHull_eq_nonneg_coord]
  have hcont : ∀ i, Continuous (B.coord i) := fun i => (B.coord i).continuous_of_finiteDimensional
  let U : Set ℂ := {y | ∀ i, 0 < B.coord i y}
  let W : Set ℂ := {y | ∃ i, B.coord i y < 0}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hcont i)
  have hW : IsOpen W := by
    simp only [W, ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt (hcont i) continuous_const
  have hcov : Jᶜ ⊆ U ∪ W := fun y hy => by
    by_cases hw : y ∈ W
    · exact .inr hw
    simp only [W, mem_ofPred_eq, not_exists, not_lt] at hw
    refine .inl fun i => (hw i).lt_of_ne' fun h => hy ?_
    fin_cases i
    · exact .inl (.inr (mem_segment_of_coord_zero₀ B h (hw 1) (hw 2)))
    · exact .inr (mem_segment_of_coord_zero₁ B h (hw 0) (hw 2))
    · exact .inl (.inl (mem_segment_of_coord_zero₂ B h (hw 0) (hw 1)))
  refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hW ?_
    ((connectedComponentIn_subset _ _).trans hcov)
    ⟨x, mem_connectedComponentIn hxJ, hx⟩).trans fun y hy i => (hy i).le
  exact disjoint_left.2 fun y hy ⟨i, hi⟩ => lt_asymm (hy i) hi

/-- Three points, none between the others, are the corners of a triangle. -/
theorem exists_affineBasis {a b c : ℂ} (ha : a ∉ segment ℝ b c) (hb : b ∉ segment ℝ a c)
    (hc : c ∉ segment ℝ a b) :
    ∃ B : AffineBasis (Fin 3) ℝ ℂ, B 0 = a ∧ B 1 = b ∧ B 2 = c := by
  have hind : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro h
    rcases Collinear.wbtw_or_wbtw_or_wbtw h with h' | h' | h'
    · exact hb h'.mem_segment
    · exact hc (segment_symm ℝ b a ▸ h'.mem_segment)
    · exact ha (segment_symm ℝ c b ▸ h'.mem_segment)
  exact ⟨⟨![a, b, c], hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2
    (by simp [Complex.finrank_real_complex])⟩, rfl, rfl, rfl⟩

end Triangle

namespace IsSimple

variable {v : ℕ → ℂ} {m : ℕ} (hv : IsSimple m v)

include hv

/-- A vertex lies on its own edges only. -/
theorem eq_or_of_mem_edge {l a : ℕ} (h : v l ∈ segment ℝ (v a) (v (a + 1))) :
    l % m = a % m ∨ l % m = (a + 1) % m := by
  by_contra hne
  push Not at hne
  rcases hv.eq_vertex_of_mem hne.1.symm h (left_mem_segment ℝ _ _) with ⟨-, e⟩ | ⟨e, -⟩
  · exact hne.2 e.symm
  · exact hne.1 (hv.mod_eq_of_apply_eq e)

/-- **A polygon that enters the triangle at three vertices has a vertex in it.** -/
theorem exists_vertex_of_mem (hm : 4 ≤ m) (B : AffineBasis (Fin 3) ℝ ℂ) (h₀ : B 0 = v 0)
    (h₁ : B 1 = v 1) (h₂ : B 2 = v 2) {x : ℂ} (hxT : ∀ i, 0 ≤ B.coord i x)
    (hx : x ∈ chain v 2 m) (hx' : x ∉ chain v 0 2) :
    ∃ j, 3 ≤ j ∧ j < m ∧ (∀ i, 0 ≤ B.coord i (v j)) ∧ B.coord 1 x ≤ B.coord 1 (v j) := by
  have hv0 : v m = v 0 := by simpa using hv.periodic 0
  have hcorner : v 0 ∈ chain v 0 2 ∧ v 2 ∈ chain v 0 2 :=
    ⟨vertex_mem_chain le_rfl two_pos, mem_chain.2 ⟨1, by omega, by omega, right_mem_segment ℝ _ _⟩⟩
  obtain ⟨l, hl₂, hlm, hxl⟩ := mem_chain.1 hx
  obtain ⟨j, j', hj, hj', hxj, hle⟩ : ∃ j j', (j = l ∧ j' = l + 1 ∨ j = l + 1 ∧ j' = l) ∧
      (j = l ∨ j = l + 1) ∧ x ∈ segment ℝ (v j') (v j) ∧
      B.coord 1 (v j') ≤ B.coord 1 (v j) := by
    rcases le_total (B.coord 1 (v l)) (B.coord 1 (v (l + 1))) with h | h
    · exact ⟨l + 1, l, .inr ⟨rfl, rfl⟩, .inr rfl, hxl, h⟩
    · exact ⟨l, l + 1, .inl ⟨rfl, rfl⟩, .inl rfl, segment_symm ℝ (v l) _ ▸ hxl, h⟩
  obtain ⟨p, r, hp, hr, hpr, hxe⟩ := hxj
  have hcx : ∀ i, B.coord i x = p * B.coord i (v j') + r * B.coord i (v j) := fun i => by
    rw [← hxe, coord_combo B i _ _ hpr]
  have hxle : B.coord 1 x ≤ B.coord 1 (v j) := by
    rw [hcx]
    rw [show r = 1 - p by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hle hp]
  have hends : v j ∈ segment ℝ (v l) (v (l + 1)) ∧ v j' ∈ segment ℝ (v l) (v (l + 1)) := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩,
      ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩]
  by_cases hjT : ∀ i, 0 ≤ B.coord i (v j)
  · -- the higher end is in the triangle
    by_cases h3 : 3 ≤ j ∧ j < m
    · exact ⟨j, h3.1, h3.2, hjT, hxle⟩
    have hjc : v j = B 0 ∨ v j = B 2 := by
      rcases (show j = 2 ∨ j = m by omega) with rfl | rfl
      exacts [.inr h₂.symm, .inl (hv0.trans h₀.symm)]
    have hj1 : B.coord 1 (v j) = 0 := by
      rcases hjc with h | h <;> rw [h] <;> exact B.coord_apply_ne (by decide)
    have hxc : x ≠ B 0 ∧ x ≠ B 2 := by
      rw [h₀, h₂]
      exact ⟨fun h => hx' (h ▸ hcorner.1), fun h => hx' (h ▸ hcorner.2)⟩
    have hp0 : 0 < p := hp.lt_of_ne' fun h => by
      rw [h, show r = 1 by linarith, zero_smul, one_smul, zero_add] at hxe
      rcases hjc with h' | h'
      exacts [hxc.1 (hxe.symm.trans h'), hxc.2 (hxe.symm.trans h')]
    have hd1 : B.coord 1 (v j') = 0 := by
      have := hcx 1
      rw [hj1] at this
      nlinarith [hxT 1]
    have hj'3 : 3 ≤ j' ∧ j' < m := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    refine ⟨j', hj'3.1, hj'3.2, ?_, by rw [hd1]; linarith⟩
    -- the other end is between the corners
    have hsum := coord_sum B (v j')
    have hedge : ∀ c : ℕ, v c ∈ segment ℝ (v j) (v j') → c % m = l % m ∨ c % m = (l + 1) % m :=
      fun c hc => hv.eq_or_of_mem_edge ((convex_segment _ _).segment_subset hends.1 hends.2 hc)
    have h2m : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    have hlm' : l % m = l := Nat.mod_eq_of_lt hlm
    have hwrap : l + 1 < m ∧ (l + 1) % m = l + 1 ∨ l + 1 = m ∧ (l + 1) % m = 0 := by
      rcases Nat.lt_or_ge (l + 1) m with h | h
      exacts [.inl ⟨h, Nat.mod_eq_of_lt h⟩, .inr ⟨by omega, by simp [show l + 1 = m by omega]⟩]
    rcases hjc with hc | hc
    · have hd2 : 0 ≤ B.coord 2 (v j') := by
        have := hcx 2
        rw [hc, B.coord_apply_ne (show (2 : Fin 3) ≠ 0 by decide)] at this
        nlinarith [hxT 2]
      have hd0 : 0 ≤ B.coord 0 (v j') := by
        by_contra hneg
        push Not at hneg
        have hmem : B 2 ∈ segment ℝ (v j) (v j') :=
          hc ▸ corner_mem_segment₂ B hd1 (by linarith)
        rw [h₂] at hmem
        rcases hedge 2 hmem with e | e <;> rw [h2m] at e
        · obtain rfl : l = 2 := by omega
          have : j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl
          · exact absurd (B.ind.injective (hc.symm.trans h₂.symm)) (by decide)
          · omega
        · omega
      intro i
      fin_cases i
      exacts [hd0, hd1.ge, hd2]
    · have hd0 : 0 ≤ B.coord 0 (v j') := by
        have := hcx 0
        rw [hc, B.coord_apply_ne (show (0 : Fin 3) ≠ 2 by decide)] at this
        nlinarith [hxT 0]
      have hd2 : 0 ≤ B.coord 2 (v j') := by
        by_contra hneg
        push Not at hneg
        have hmem : B 0 ∈ segment ℝ (v j) (v j') :=
          hc ▸ corner_mem_segment₀ B hd1 (by linarith)
        rw [h₀] at hmem
        rcases hedge 0 hmem with e | e <;> rw [Nat.zero_mod] at e
        · omega
        · obtain ⟨h, h'⟩ | ⟨h, -⟩ := hwrap
          · omega
          · have hj2 := hv.mod_eq_of_apply_eq (hc.trans h₂)
            rw [h2m] at hj2
            rcases hj' with rfl | rfl
            · rw [hlm'] at hj2
              omega
            · rw [h, Nat.mod_self] at hj2
              omega
      intro i
      fin_cases i
      exacts [hd0, hd1.ge, hd2]
  · -- the higher end is out: the way to it leaves through an edge at the vertex `1`
    exfalso
    have hout : min (B.coord 0 (v j)) (B.coord 2 (v j)) < 0 := by
      by_contra h
      push Not at h
      rw [le_min_iff] at h
      refine hjT fun i => ?_
      fin_cases i
      exacts [h.1, (hxT 1).trans hxle, h.2]
    let f : ℝ → ℝ := fun t =>
      min (B.coord 0 ((1 - t) • x + t • v j)) (B.coord 2 ((1 - t) • x + t • v j))
    have hf : Continuous f := by
      have := fun i => (B.coord i).continuous_of_finiteDimensional
      fun_prop
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f 1) (f 0) from
        ⟨by simpa [f] using hout.le, by simpa [f] using And.intro (hxT 0) (hxT 2)⟩)
    set y := (1 - t) • x + t • v j
    have hy1 : 0 ≤ B.coord 1 y := by
      rw [coord_combo B 1 _ _ (sub_add_cancel 1 t)]
      nlinarith [hxT 1, ht.1, ht.2]
    have hy0 : 0 ≤ B.coord 0 y := by rw [← hft]; exact min_le_left _ _
    have hy2 : 0 ≤ B.coord 2 y := by rw [← hft]; exact min_le_right _ _
    have hyl : y ∈ segment ℝ (v l) (v (l + 1)) :=
      (convex_segment _ _).segment_subset hxl hends.1
        ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
    have hyT : y = v 0 ∧ l + 1 = m ∨ y = v 2 ∧ l = 2 := by
      rcases min_choice (B.coord 0 y) (B.coord 2 y) with h | h
      · have hy := mem_segment_of_coord_zero₀ B (h.symm.trans hft) hy1 hy2
        rw [h₁, h₂] at hy
        rcases hv.eq_vertex_of_mem (b := l) (a := 1)
            (by rw [Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt hlm]; omega) hy hyl
          with
          ⟨e, e'⟩ | ⟨-, e'⟩
        · rw [Nat.mod_eq_of_lt (show 1 + 1 < m by omega), Nat.mod_eq_of_lt hlm] at e'
          exact .inr ⟨by rw [e, ← e'], e'.symm⟩
        · rcases Nat.lt_or_ge (l + 1) m with h | h
          · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 1 < m by omega)] at e'; omega
          · rw [show l + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt (show 1 < m by omega)] at e'
            omega
      · have hy := mem_segment_of_coord_zero₂ B (h.symm.trans hft) hy0 hy1
        rw [h₀, h₁] at hy
        rcases hv.eq_vertex_of_mem (b := l) (a := 0)
            (by rw [Nat.zero_mod, Nat.mod_eq_of_lt hlm]; omega) hy hyl with ⟨-, e'⟩ | ⟨e, e'⟩
        · rw [Nat.mod_eq_of_lt (show 0 + 1 < m by omega), Nat.mod_eq_of_lt hlm] at e'; omega
        · rcases Nat.lt_or_ge (l + 1) m with h | h
          · rw [Nat.mod_eq_of_lt h, Nat.zero_mod] at e'; omega
          · exact .inl ⟨e, by omega⟩
    have hyd : y = v j' := by
      have hyc : y ≠ v j := fun e => by
        refine hjT fun i => ?_
        rw [← e]
        fin_cases i
        exacts [hy0, hy1, hy2]
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hyT with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e, e', hv0]
      · exact absurd (e'.symm ▸ e) hyc
      · exact absurd (by rw [e, e', hv0]) hyc
      · rw [e, e']
    -- so `x` is that end
    have hz : ((1 - t) * r + t) • (v j - v j') = 0 := by
      rw [← sub_eq_zero.2 hyd]
      simp only [y, ← hxe, show p = 1 - r by linarith, smul_sub, smul_add, smul_smul, sub_smul,
        add_smul, one_smul]
      abel
    have hne : v j - v j' ≠ 0 := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [sub_ne_zero.2 (hv.apply_ne_succ _), sub_ne_zero.2 (hv.apply_ne_succ _).symm]
    have h0 : (1 - t) * r + t = 0 := (smul_eq_zero.1 hz).resolve_right hne
    have hr0 : r = 0 := by nlinarith [ht.1, ht.2]
    rw [hr0, show p = 1 by linarith, zero_smul, one_smul, add_zero] at hxe
    rcases hyT with ⟨e, -⟩ | ⟨e, -⟩
    · exact hx' (hxe ▸ hyd ▸ e ▸ hcorner.1)
    · exact hx' (hxe ▸ hyd ▸ e ▸ hcorner.2)

end IsSimple

end LowDimensionalTopology.Tower.Plane
