import Canon.Other.Proofs.Lemmas.Knot.Chain.Motion

/-!
# Closing a chain below and above

A chain is closed up by joining each of its boundary points straight to a horizontal plane
`z = h` and, in it, to the point `(0, -1, h)`. The self-pairing of a chain is that of its lift,
closed above at `z = 1`, with the chain closed below at `z = -1`.

## Main definitions

* `Canon.ChainLinking.closeAt`, `Canon.ChainLinking.crossPairing`.

## Main statements

* `Canon.ChainLinking.crossPairing_eq_zero_of_above`: chains of which the first is nowhere below
  the second.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon.ChainLinking

/-- The segment from `p` to `q`, resting at both ends. -/
def segment (p q : V) (t : ℝ) : V := p + flat t • (q - p)

lemma contDiff_segment (p q : V) : ContDiff ℝ 1 (segment p q) :=
  contDiff_const.add (contDiff_flat.smul contDiff_const)

@[simp] lemma segment_zero (p q : V) : segment p q 0 = p := by
  simp [segment, flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]

@[simp] lemma segment_one (p q : V) : segment p q 1 = q := by
  simp [segment, flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]

lemma range_segment_subset (p q : V) : range (segment p q) ⊆ segment p q '' Icc 0 1 := by
  rintro _ ⟨t, rfl⟩
  rcases le_total t 0 with h | h
  · refine ⟨0, by simp, (segment_zero p q).trans ?_⟩
    simp [segment, flat_of_le (h.trans (by norm_num : (0 : ℝ) ≤ 1 / 3))]
  rcases le_total t 1 with h' | h'
  · exact ⟨t, ⟨h, h'⟩, rfl⟩
  · refine ⟨1, by simp, (segment_one p q).trans ?_⟩
    simp [segment, flat_of_ge ((by norm_num : (2 / 3 : ℝ) ≤ 1).trans h')]

/-- The path from `(0, -1, h)` to `p` along the plane `z = h`, first in the second coordinate,
then in the first and last straight in the third. -/
def leg (h : ℝ) (p : V) : Chain :=
  family (fun _ => 1) ![segment !₂[0, -1, h] !₂[0, p 1, h],
    segment !₂[0, p 1, h] !₂[p 0, p 1, h], segment !₂[p 0, p 1, h] p]

lemma isSmooth_leg (h : ℝ) (p : V) : IsSmooth (leg h p) :=
  isSmooth_family fun i => by
    fin_cases i <;> exact ⟨contDiff_segment _ _, range_segment_subset _ _⟩

lemma boundary_leg (h : ℝ) (p : V) :
    boundary (leg h p) = Finsupp.single p 1 - Finsupp.single !₂[0, -1, h] 1 := by
  rw [leg, boundary_family, Fin.sum_univ_three]
  simp

lemma mem_leg {h : ℝ} {p x : V} (hx : x ∈ points (leg h p)) :
    (x 2 = h ∧ (x 0 = 0 ∧ x 1 ∈ uIcc (-1) (p 1) ∨ x 0 ∈ uIcc 0 (p 0) ∧ x 1 = p 1)) ∨
      x 0 = p 0 ∧ x 1 = p 1 ∧ x 2 ∈ uIcc h (p 2) := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (points_family_subset _ _ hx)
  have hu : ∀ a b : ℝ, a + flat t * (b - a) ∈ uIcc a b := fun a b => by
    obtain ⟨h0, h1⟩ := flat_mem_Icc t
    rcases le_total a b with hab | hab
    · rw [uIcc_of_le hab]; constructor <;> nlinarith
    · rw [uIcc_of_ge hab]; constructor <;> nlinarith
  fin_cases i
  · exact .inl ⟨by simp [segment], .inl ⟨by simp [segment],
      by simpa [segment] using hu (-1) (p 1)⟩⟩
  · exact .inl ⟨by simp [segment], .inr ⟨by simpa [segment] using hu 0 (p 0), by simp [segment]⟩⟩
  · exact .inr ⟨by simp [segment], by simp [segment], by simpa [segment] using hu h (p 2)⟩

/-- The chain with each boundary point joined to the plane `z = h`. -/
def closeAt (h : ℝ) : Chain →ₗ[ℤ] Chain :=
  LinearMap.id - (Finsupp.linearCombination ℤ (leg h)).comp boundary

variable {h ε : ℝ} {C D : Chain}

lemma closeAt_of_boundary_eq_zero (hC : boundary C = 0) : closeAt h C = C := by
  simp [closeAt, hC]

lemma boundary_closeAt (h : ℝ) (C : Chain) : boundary (closeAt h C) = 0 := by
  induction C using Finsupp.induction_linear with
  | zero => simp
  | add C D hC hD => rw [map_add, map_add, hC, hD, add_zero]
  | single γ m =>
    have hγ : boundary (Finsupp.single γ m) =
        m • (Finsupp.single (γ 1) (1 : ℤ) - Finsupp.single (γ 0) 1) := by simp [boundary]
    simp only [closeAt, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_comp, comp_apply,
      map_sub, hγ, map_zsmul, Finsupp.linearCombination_single, one_smul, boundary_leg]
    abel_nf

lemma IsSmooth.closeAt (hC : IsSmooth C) (h : ℝ) : IsSmooth (closeAt h C) := by
  classical
  intro γ hγ
  rcases Finset.mem_union.1 (Finsupp.support_sub hγ) with hs | hs
  · exact hC γ hs
  · simp only [LinearMap.coe_comp, comp_apply, Finsupp.linearCombination_apply] at hs
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hs)
    exact isSmooth_leg h p γ (Finsupp.support_smul hp)

lemma boundary_support_subset : ((boundary C).support : Set V) ⊆ points C := by
  classical
  intro p hp
  rw [boundary, Finsupp.linearCombination_apply] at hp
  obtain ⟨γ, hγ, hpγ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hp)
  rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.support_smul hpγ)) with h' | h' <;>
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')]
  exacts [mem_points.2 ⟨γ, hγ, 1, rfl⟩, mem_points.2 ⟨γ, hγ, 0, rfl⟩]

lemma mem_closeAt {x : V} (hx : x ∈ points (closeAt h C)) :
    x ∈ points C ∨ ∃ p ∈ (boundary C).support, x ∈ points (leg h p) := by
  classical
  obtain ⟨γ, hγ, t, rfl⟩ := mem_points.1 hx
  rcases Finset.mem_union.1 (Finsupp.support_sub hγ) with hs | hs
  · exact .inl (mem_points.2 ⟨γ, hs, t, rfl⟩)
  · simp only [LinearMap.coe_comp, comp_apply, Finsupp.linearCombination_apply] at hs
    obtain ⟨p, hp, hpγ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hs)
    exact .inr ⟨p, hp, mem_points.2 ⟨γ, Finsupp.support_smul hpγ, t, rfl⟩⟩

/-- A point of the chain closed at `z = h` is on the chain, on the plane, or straight between a
boundary point and the plane. -/
lemma mem_closeAt_cases {x : V} (hx : x ∈ points (closeAt h C)) :
    x ∈ points C ∨ x 2 = h ∨
      ∃ p ∈ points C, x 0 = p 0 ∧ x 1 = p 1 ∧ x 2 ∈ uIcc h (p 2) := by
  rcases mem_closeAt hx with hx | ⟨p, hp, hx⟩
  · exact .inl hx
  rcases mem_leg hx with ⟨e, -⟩ | hv
  exacts [.inr (.inl e), .inr (.inr ⟨p, boundary_support_subset hp, hv⟩)]

/-- The upward translation by `ε`. -/
def lift (ε : ℝ) (p : V) : V := p + ε • EuclideanSpace.single 2 1

@[simp] lemma lift_apply_zero (ε : ℝ) (p : V) : lift ε p 0 = p 0 := by simp [lift]

@[simp] lemma lift_apply_one (ε : ℝ) (p : V) : lift ε p 1 = p 1 := by simp [lift]

@[simp] lemma lift_apply_two (ε : ℝ) (p : V) : lift ε p 2 = p 2 + ε := by simp [lift]

lemma contDiff_lift (ε : ℝ) : ContDiff ℝ 1 (lift ε) := by unfold lift; fun_prop

/-- The pairing of the lift of the first chain, closed above, with the second, closed below. -/
def crossPairing (ε : ℝ) : Chain →ₗ[ℤ] Chain →ₗ[ℤ] ℝ :=
  ((pairing.comp (closeAt 1)).comp (mapChain (lift ε))).compl₂ (closeAt (-1))

lemma crossPairing_apply (ε : ℝ) (C D : Chain) :
    crossPairing ε C D = pairing (closeAt 1 (mapChain (lift ε) C)) (closeAt (-1) D) :=
  rfl

lemma mem_closeAt_lift {x : V} (hx : x ∈ points (closeAt 1 (mapChain (lift ε) C))) :
    x 2 = 1 ∨ ∃ p ∈ points C, x 0 = p 0 ∧ x 1 = p 1 ∧ x 2 ∈ uIcc (p 2 + ε) 1 := by
  rcases mem_closeAt_cases hx with hx | hx | ⟨p, hp, h0, h1, h2⟩
  · obtain ⟨p, hp, rfl⟩ := points_mapChain_subset hx
    exact .inr ⟨p, hp, by simp, by simp, by simp⟩
  · exact .inl hx
  · obtain ⟨q, hq, rfl⟩ := points_mapChain_subset hp
    exact .inr ⟨q, hq, by simpa using h0, by simpa using h1, by simpa [uIcc_comm] using h2⟩

/-- If, over each point of the plane, the lift of the first chain is above the second, their cross
pairing is zero. -/
theorem crossPairing_eq_zero_of_above (hC : IsSmooth C) (hD : IsSmooth D)
    (hC1 : ∀ p ∈ points C, -1 < p 2 + ε ∧ p 2 + ε ≤ 1) (hD1 : ∀ q ∈ points D, q 2 ∈ Ico (-1) 1)
    (h : ∀ p ∈ points C, ∀ q ∈ points D, p 0 = q 0 → p 1 = q 1 → q 2 < p 2 + ε) :
    crossPairing ε C D = 0 := by
  refine pairing_eq_zero_of_above ((hC.mapChain (contDiff_lift ε)).closeAt 1) (hD.closeAt _)
    (boundary_closeAt _ _) (boundary_closeAt _ _) fun x hx y hy e0 e1 => ?_
  have hy2 : ∀ q ∈ points D, y 2 ∈ uIcc (-1) (q 2) → y 2 ≤ q 2 := fun q hq hm => by
    rw [uIcc_of_le (hD1 q hq).1] at hm
    exact hm.2
  rcases mem_closeAt_lift hx with hx | ⟨p, hp, p0, p1, p2⟩
  · rcases mem_closeAt_cases hy with hy | hy | ⟨q, hq, -, -, q2⟩
    · linarith [(hD1 y hy).2]
    · linarith
    · linarith [(hD1 q hq).2, hy2 q hq q2]
  · rw [uIcc_of_le (hC1 p hp).2] at p2
    rcases mem_closeAt_cases hy with hy | hy | ⟨q, hq, q0, q1, q2⟩
    · linarith [h p hp y hy (by linarith) (by linarith), p2.1]
    · linarith [(hC1 p hp).1, p2.1]
    · linarith [h p hp q hq (by linarith) (by linarith), p2.1, hy2 q hq q2]

end Canon.ChainLinking
