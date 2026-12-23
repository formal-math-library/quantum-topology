import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Refinement
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fans on inscribed polygons of the round circle

For finely spaced times the triangles from the centre on the edges of the inscribed polygon form
a disc that spans it and covers its convex hull.

## Main results

* `Canon.PLDisc.IsPartition.isSpanningDisc_fan`
* `Canon.PLDisc.IsPartition.exists_mem_fan`
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Canon.PLDisc

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The round circle, parametrised by turns. -/
private abbrev circ : ℝ → E := Link.unitCircleAt 0

/-- The coordinates of a point of the round circle. -/
theorem unitCircleAt_zero_apply (t : ℝ) : circ t 0 = Real.cos (2 * Real.pi * t) ∧
    circ t 1 = Real.sin (2 * Real.pi * t) ∧ circ t 2 = 0 := by
  simp [Link.unitCircleAt]

/-- The inner product of two points of the round circle. -/
theorem inner_unitCircleAt (s t : ℝ) : ⟪circ s, circ t⟫ = Real.cos (2 * Real.pi * (t - s)) := by
  rw [mul_sub, Real.cos_sub]
  simp [PiLp.inner_apply, Fin.sum_univ_three, unitCircleAt_zero_apply]
  try ring

/-- The points of the round circle are unit vectors. -/
theorem norm_unitCircleAt (t : ℝ) : ‖circ t‖ = 1 := by
  rw [@norm_eq_sqrt_real_inner, inner_unitCircleAt]; simp

/-- No point of the round circle is the centre. -/
theorem unitCircleAt_ne_zero (t : ℝ) : circ t ≠ 0 := fun e => by
  simpa [e] using norm_unitCircleAt t

/-- The round circle has period one. -/
theorem unitCircleAt_add_int (t : ℝ) (k : ℤ) : circ (t + k) = circ t := by
  ext i
  fin_cases i <;>
    simp [unitCircleAt_zero_apply, mul_add, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Points of the round circle are equal only at times differing by an integer. -/
theorem exists_int_of_unitCircleAt_eq {s t : ℝ} (h : circ s = circ t) : ∃ k : ℤ, t = s + k := by
  have h0 : Real.cos (2 * Real.pi * (t - s)) = 1 := by
    rw [← inner_unitCircleAt, h, inner_unitCircleAt]; simp
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h0
  have := mul_left_cancel₀ Real.two_pi_pos.ne'
    (show 2 * Real.pi * (t - s) = 2 * Real.pi * k by linarith)
  exact ⟨k, by linarith⟩

/-- A point of the circle between two others is in their cone. -/
theorem sin_smul_unitCircleAt (s t φ : ℝ) :
    Real.sin (2 * Real.pi * (t - s)) • circ φ =
      Real.sin (2 * Real.pi * (t - φ)) • circ s + Real.sin (2 * Real.pi * (φ - s)) • circ t := by
  ext i
  fin_cases i <;> simp [unitCircleAt_zero_apply, mul_sub, Real.sin_sub] <;> ring

/-- A point in the cone of two points of the circle points to a time between theirs. -/
theorem exists_time_of_mem_cone {s t a b : ℝ} (hst : s ≤ t) (hgap : t - s ≤ 1 / 8) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    ∃ φ ∈ Icc s t, a • circ s + b • circ t = ‖a • circ s + b • circ t‖ • circ φ := by
  have hpi := Real.pi_pos
  let g : ℝ → ℝ := fun φ =>
    a * Real.sin (2 * Real.pi * (s - φ)) + b * Real.sin (2 * Real.pi * (t - φ))
  have hs : 0 ≤ Real.sin (2 * Real.pi * (t - s)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  obtain ⟨φ, hφ, hg⟩ : (0 : ℝ) ∈ g '' Icc s t := intermediate_value_Icc' hst
    (by fun_prop) ⟨by
      simp only [g, sub_self, mul_zero, Real.sin_zero, add_zero]
      rw [show 2 * Real.pi * (s - t) = -(2 * Real.pi * (t - s)) by ring, Real.sin_neg]
      nlinarith, by simpa [g] using mul_nonneg hb hs⟩
  refine ⟨φ, hφ, ?_⟩
  set z := a • circ s + b • circ t
  set d := a * Real.cos (2 * Real.pi * (s - φ)) + b * Real.cos (2 * Real.pi * (t - φ))
  have hz : z = d • circ φ := by
    have e : ∀ u v : ℝ, Real.cos (2 * Real.pi * u) =
        Real.cos (2 * Real.pi * (u - v)) * Real.cos (2 * Real.pi * v) -
          Real.sin (2 * Real.pi * (u - v)) * Real.sin (2 * Real.pi * v) ∧
        Real.sin (2 * Real.pi * u) =
        Real.sin (2 * Real.pi * (u - v)) * Real.cos (2 * Real.pi * v) +
          Real.cos (2 * Real.pi * (u - v)) * Real.sin (2 * Real.pi * v) := fun u v => by
      rw [← Real.cos_add, ← Real.sin_add, ← mul_add, sub_add_cancel]
      exact ⟨rfl, rfl⟩
    change a * Real.sin (2 * Real.pi * (s - φ)) + b * Real.sin (2 * Real.pi * (t - φ)) = 0 at hg
    ext i
    fin_cases i <;> simp only [z, d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitCircleAt_zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination a * (e s φ).1 + b * (e t φ).1 - Real.sin (2 * Real.pi * φ) * hg
    · linear_combination a * (e s φ).2 + b * (e t φ).2 + Real.cos (2 * Real.pi * φ) * hg
    · ring
  have hd : 0 ≤ d := by
    refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_) <;>
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> nlinarith [hφ.1, hφ.2]
  rw [hz, norm_smul, norm_unitCircleAt, mul_one, Real.norm_eq_abs, abs_of_nonneg hd]

/-- Two cyclic successors of each other need a cycle of length at most two. -/
theorem eq_of_succ_mod_succ {N i j : ℕ} (hN : 3 ≤ N) (hi : i < N) (hj : j < N)
    (hij : j = (i + 1) % N) (hji : i = (j + 1) % N) : False := by
  rcases Nat.lt_or_ge (i + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h] at hij
    rcases Nat.lt_or_ge (j + 1) N with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at hji; omega
    · rw [show j + 1 = N by omega, Nat.mod_self] at hji; omega
  · rw [show i + 1 = N by omega, Nat.mod_self] at hij
    subst hij
    rw [Nat.mod_eq_of_lt (show 0 + 1 < N by omega)] at hji
    omega

/-- Finely spaced times of one period. -/
structure IsPartition (N : ℕ) (τ : ℕ → ℝ) : Prop where
  lt : ∀ k < N, τ k < τ (k + 1)
  period : τ N = τ 0 + 1
  gap_le : ∀ k < N, τ (k + 1) - τ k ≤ 1 / 8

variable {N : ℕ} {τ : ℕ → ℝ}

/-- The triangle from the centre on an edge of the inscribed polygon. -/
def wedge (τ : ℕ → ℝ) (k : ℕ) : Finset E := {0, circ (τ k), circ (τ (k + 1))}

/-- The triangles from the centre on the edges of the inscribed polygon. -/
def fan (N : ℕ) (τ : ℕ → ℝ) : Finset (Finset E) := (Finset.range N).image (wedge τ)

namespace IsPartition

variable (h : IsPartition N τ)
include h

/-- The times increase. -/
theorem le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.lt j (by omega)).le

/-- There are at least eight times. -/
theorem eight_le : 8 ≤ N := by
  have hsum : (Finset.range N).sum (fun k => τ (k + 1) - τ k) = 1 := by
    rw [Finset.sum_range_sub τ, h.period]; ring
  have hle := Finset.sum_le_card_nsmul (Finset.range N) _ _ fun k hk =>
    h.gap_le k (Finset.mem_range.1 hk)
  rw [hsum, Finset.card_range, nsmul_eq_mul] at hle
  by_contra hN
  have : (N : ℝ) ≤ 7 := by exact_mod_cast (by omega : N ≤ 7)
  linarith

/-- The vertices of the inscribed polygon are distinct. -/
theorem eq_of_circ_eq {i j : ℕ} (hi : i < N) (hj : j < N) (e : circ (τ i) = circ (τ j)) :
    i = j := by
  obtain ⟨k, hk⟩ := exists_int_of_unitCircleAt_eq e
  wlog hij : i ≤ j generalizing i j k
  · exact (this hj hi e.symm (-k) (by push_cast; linarith) (by omega)).symm
  by_contra hne
  have h1 : τ i < τ j := (h.lt i hi).trans_le (h.le (show i + 1 ≤ j by omega) hj.le)
  have h2 : τ j < τ 0 + 1 := h.period ▸ (h.lt j hj).trans_le (h.le hj le_rfl)
  have h3 := h.le (Nat.zero_le i) hi.le
  have h4 : (0 : ℝ) < k ∧ (k : ℝ) < 1 := ⟨by linarith, by linarith⟩
  have : 0 < k ∧ k < 1 := by exact_mod_cast h4
  omega

/-- The sine of the angle of an edge is positive. -/
theorem sin_gap_pos {k : ℕ} (hk : k < N) : 0 < Real.sin (2 * Real.pi * (τ (k + 1) - τ k)) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos (sub_pos.2 (h.lt k hk)))
    (by nlinarith [h.gap_le k hk, Real.pi_pos])

/-- The two ends of an edge are independent. -/
theorem coeff_eq {k : ℕ} (hk : k < N) {a b a' b' : ℝ}
    (e : a • circ (τ k) + b • circ (τ (k + 1)) = a' • circ (τ k) + b' • circ (τ (k + 1))) :
    a = a' ∧ b = b' := by
  have e0 := congrArg (fun z : E => z 0) e
  have e1 := congrArg (fun z : E => z 1) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitCircleAt_zero_apply] at e0 e1
  have hs := (h.sin_gap_pos hk).ne'
  rw [mul_sub, Real.sin_sub] at hs
  refine ⟨mul_right_cancel₀ hs ?_, mul_right_cancel₀ hs ?_⟩
  · linear_combination (Real.sin (2 * Real.pi * τ (k + 1))) * e0 -
      (Real.cos (2 * Real.pi * τ (k + 1))) * e1
  · linear_combination (Real.cos (2 * Real.pi * τ k)) * e1 -
      (Real.sin (2 * Real.pi * τ k)) * e0

/-- Equal points of two cones on edges have equal masses at equal ends. -/
theorem cone_eq {i j : ℕ} (hi : i < N) (hj : j < N) {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (e : a • circ (τ i) + b • circ (τ (i + 1)) = a' • circ (τ j) + b' • circ (τ (j + 1)))
    {v : E} : (if v = circ (τ i) then a else 0) + (if v = circ (τ (i + 1)) then b else 0) =
      (if v = circ (τ j) then a' else 0) + if v = circ (τ (j + 1)) then b' else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨rfl, rfl⟩ := h.coeff_eq hi e; rfl
  obtain ⟨φ, hφ, e₁⟩ := exists_time_of_mem_cone (h.lt i hi).le (h.gap_le i hi) ha hb
  obtain ⟨ψ, hψ, e₂⟩ := exists_time_of_mem_cone (h.lt j hj).le (h.gap_le j hj) ha' hb'
  set ρ := ‖a • circ (τ i) + b • circ (τ (i + 1))‖
  rw [← e] at e₂
  change _ = ρ • circ ψ at e₂
  rcases (norm_nonneg _ : 0 ≤ ρ).eq_or_lt with h0 | h0
  · rw [show ρ = 0 from h0.symm, zero_smul] at e₁
    obtain ⟨rfl, rfl⟩ := h.coeff_eq hi (a' := 0) (b' := 0) (by simpa using e₁)
    rw [e₁] at e
    obtain ⟨rfl, rfl⟩ := h.coeff_eq hj (a' := 0) (b' := 0) (by simpa using e.symm)
    simp
  have hcirc : circ φ = circ ψ := smul_right_injective E h0.ne' (e₁.symm.trans e₂)
  -- the common time is an end of both edges
  obtain ⟨v₀, hv₀, hvi, hvj⟩ : ∃ v₀, v₀ = circ φ ∧ (v₀ = circ (τ i) ∨ v₀ = circ (τ (i + 1))) ∧
      (v₀ = circ (τ j) ∨ v₀ = circ (τ (j + 1))) := by
    obtain ⟨k, hk⟩ := exists_int_of_unitCircleAt_eq hcirc
    have bi := h.le (Nat.zero_le i) hi.le
    have bi' := h.le (show i + 1 ≤ N from hi) le_rfl
    have bj := h.le (Nat.zero_le j) hj.le
    have bj' := h.le (show j + 1 ≤ N from hj) le_rfl
    rw [h.period] at bi' bj'
    have hk' : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : (-1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 :=
        ⟨by linarith [hφ.2, hψ.1], by linarith [hφ.1, hψ.2]⟩
      have : -1 ≤ k ∧ k ≤ 1 := by exact_mod_cast h1
      omega
    refine ⟨circ φ, rfl, ?_, ?_⟩ <;> rcases hk' with rfl | rfl | rfl <;> push_cast at hk
    · exact .inr (congrArg _ (le_antisymm hφ.2 (by linarith [hψ.1])))
    · rcases hij.lt_or_gt with hlt | hlt
      · have := h.le (show i + 1 ≤ j from hlt) hj.le
        exact .inr (congrArg _ (le_antisymm hφ.2 (by linarith [hψ.1])))
      · have := h.le (show j + 1 ≤ i from hlt) hi.le
        exact .inl (congrArg _ (le_antisymm (by linarith [hψ.2]) hφ.1))
    · exact .inl (congrArg _ (le_antisymm (by linarith [hψ.2]) hφ.1))
    · rw [hcirc]; exact .inl (congrArg _ (le_antisymm (by linarith [hφ.2]) hψ.1))
    · rw [hcirc]
      rcases hij.lt_or_gt with hlt | hlt
      · have := h.le (show i + 1 ≤ j from hlt) hj.le
        exact .inl (congrArg _ (le_antisymm (by linarith [hφ.2]) hψ.1))
      · have := h.le (show j + 1 ≤ i from hlt) hi.le
        exact .inr (congrArg _ (le_antisymm hψ.2 (by linarith [hφ.1])))
    · rw [hcirc]; exact .inr (congrArg _ (le_antisymm hψ.2 (by linarith [hφ.1])))
  have conc : ∀ k < N, ∀ p q : ℝ, p • circ (τ k) + q • circ (τ (k + 1)) = ρ • v₀ →
      (v₀ = circ (τ k) ∨ v₀ = circ (τ (k + 1))) →
      (if v = circ (τ k) then p else 0) + (if v = circ (τ (k + 1)) then q else 0) =
        if v = v₀ then ρ else 0 := fun k hk p q he hv => by
    rcases hv with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := h.coeff_eq hk (a' := ρ) (b' := 0) (by rw [he, zero_smul, add_zero])
      simp
    · obtain ⟨rfl, rfl⟩ := h.coeff_eq hk (a' := 0) (b' := ρ) (by rw [he, zero_smul, zero_add])
      simp
  rw [conc i hi a b (by rw [hv₀]; exact e₁) hvi,
    conc j hj a' b' (by rw [← e, hv₀]; exact e₁) hvj]

/-- A wedge has three vertices. -/
theorem card_wedge {k : ℕ} (hk : k < N) : (wedge τ k).card = 3 := by
  have h01 : circ (τ k) ≠ circ (τ (k + 1)) := fun e =>
    one_ne_zero (h.coeff_eq hk (a := 1) (b := 0) (a' := 0) (b' := 1) (by simpa using e)).1
  simp [wedge, (unitCircleAt_ne_zero (τ k)).symm, (unitCircleAt_ne_zero (τ (k + 1))).symm, h01]

/-- The point of a weight on a wedge is in its cone. -/
theorem sum_wedge {k : ℕ} (hk : k < N) {W : E → ℝ} (hW : IsWeight (wedge τ k) W) :
    ∑ v ∈ wedge τ k, W v • id v =
      W (circ (τ k)) • circ (τ k) + W (circ (τ (k + 1))) • circ (τ (k + 1)) ∧
    ∀ v ≠ 0, W v = (if v = circ (τ k) then W (circ (τ k)) else 0) +
      if v = circ (τ (k + 1)) then W (circ (τ (k + 1))) else 0 := by
  have h01 : circ (τ k) ≠ circ (τ (k + 1)) := fun e =>
    one_ne_zero (h.coeff_eq hk (a := 1) (b := 0) (a' := 0) (b' := 1) (by simpa using e)).1
  refine ⟨?_, fun v hv0 => ?_⟩
  · simp [wedge, (unitCircleAt_ne_zero (τ k)).symm, (unitCircleAt_ne_zero (τ (k + 1))).symm, h01]
  by_cases hk0 : v = circ (τ k)
  · simp [hk0, h01]
  by_cases hk1 : v = circ (τ (k + 1))
  · simp [hk1, h01.symm]
  simp [hk0, hk1, hW.eq_zero v (by simp [wedge, hv0, hk0, hk1])]

/-- The fan is embedded. -/
theorem isEmbedded_fan : IsEmbedded (fan N τ) id := by
  refine .of_weight_eq (fun t ht => ?_) fun s hs t ht W W' hW hW' e => ?_
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    exact h.card_wedge (Finset.mem_range.1 hk)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
  rw [Finset.mem_range] at hi hj
  obtain ⟨hz, hv⟩ := h.sum_wedge hi hW
  obtain ⟨hz', hv'⟩ := h.sum_wedge hj hW'
  rw [hz, hz'] at e
  have hne : ∀ v ≠ (0 : E), W v = W' v := fun v hv0 => by
    rw [hv v hv0, hv' v hv0]
    exact h.cone_eq hi hj (hW.nonneg _) (hW.nonneg _) (hW'.nonneg _) (hW'.nonneg _) e
  funext v
  rcases eq_or_ne v 0 with rfl | hv0
  · -- the masses at the centre are what is left
    have key : ∀ {k} {U : E → ℝ}, IsWeight (wedge τ k) U →
        U 0 = 1 - ∑ v ∈ (wedge τ i ∪ wedge τ j ∪ wedge τ k).erase 0, U v := by
      intro k U hU
      have h1 := (hU.mono (x := id) (u := wedge τ i ∪ wedge τ j ∪ wedge τ k)
        Finset.subset_union_right).1.sum_eq
      rw [← Finset.add_sum_erase _ _ (show (0 : E) ∈ wedge τ i ∪ wedge τ j ∪ wedge τ k by
        simp [wedge])] at h1
      linarith
    rw [key hW, key hW', Finset.union_right_comm, Finset.union_self, Finset.union_assoc,
      Finset.union_self]
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun v hv => hne v (Finset.ne_of_mem_erase hv))
  · exact hne v hv0

/-- The inscribed polygon is embedded. -/
theorem isEmbedded_polygon : Polygon.IsEmbedded N (fun k => circ (τ k)) := by
  refine ⟨by have := h.eight_le; omega, by
    rw [h.period, show τ 0 + 1 = τ 0 + ((1 : ℤ) : ℝ) by norm_num, unitCircleAt_add_int],
    fun i hi j hj a ha b hb e => ?_⟩
  have e' : (1 - a) • circ (τ i) + a • circ (τ (i + 1)) =
      (1 - b) • circ (τ j) + b • circ (τ (j + 1)) := by
    linear_combination (norm := module) e
  have key := fun v : E => h.cone_eq hi hj (v := v) (sub_nonneg.2 ha.2.le) ha.1
    (sub_nonneg.2 hb.2.le) hb.1 e'
  rcases eq_or_ne i j with rfl | hij
  · exact ⟨rfl, (h.coeff_eq hi e').2⟩
  exfalso
  have h1 := key (circ (τ i))
  have hne : circ (τ i) ≠ circ (τ j) := fun e => hij (h.eq_of_circ_eq hi hj e)
  have hne' : circ (τ i) ≠ circ (τ (i + 1)) := fun e =>
    one_ne_zero (h.coeff_eq hi (a := 1) (b := 0) (a' := 0) (b' := 1) (by simpa using e)).1
  have hne'' : circ (τ j) ≠ circ (τ (j + 1)) := fun e =>
    one_ne_zero (h.coeff_eq hj (a := 1) (b := 0) (a' := 0) (b' := 1) (by simpa using e)).1
  simp only [if_true, if_neg hne, if_neg hne', zero_add, add_zero] at h1
  have h2 := key (circ (τ j))
  simp only [if_true, if_neg hne.symm, if_neg hne'', zero_add, add_zero] at h2
  by_cases h1' : circ (τ i) = circ (τ (j + 1))
  · rw [if_pos h1'] at h1
    by_cases h2' : circ (τ j) = circ (τ (i + 1))
    · -- two edges with both ends in common
      have hN := h.eight_le
      have step : ∀ k < N, ∀ l < N, circ (τ l) = circ (τ (k + 1)) → l = (k + 1) % N := by
        intro k hk l hl e
        rcases Nat.lt_or_ge (k + 1) N with h' | h'
        · rw [Nat.mod_eq_of_lt h']; exact h.eq_of_circ_eq hl h' e
        · obtain rfl : N = k + 1 := by omega
          rw [h.period, show τ 0 + 1 = τ 0 + ((1 : ℤ) : ℝ) by norm_num, unitCircleAt_add_int] at e
          rw [Nat.mod_self]; exact h.eq_of_circ_eq hl (by omega) e
      exact eq_of_succ_mod_succ (by omega) hi hj (step i hi j hj h2') (step j hj i hi h1')
    · rw [if_neg h2'] at h2; linarith [hb.2]
  · rw [if_neg h1'] at h1; linarith [ha.2]

/-- An edge meets the round polygon's index cyclically. -/
theorem circ_succ_eq {j k : ℕ} (hj : j < N) (hk : k < N) :
    circ (τ j) = circ (τ (k + 1)) ↔ j = (k + 1) % N := by
  have hclosed := h.isEmbedded_polygon.closed
  rcases Nat.lt_or_ge (k + 1) N with h' | h'
  · rw [Nat.mod_eq_of_lt h']
    exact ⟨fun e => h.eq_of_circ_eq hj h' e, fun e => by rw [e]⟩
  · obtain rfl : N = k + 1 := by omega
    rw [Nat.mod_self]
    rw [hclosed]
    exact ⟨fun e => h.eq_of_circ_eq hj (by omega) e, fun e => by rw [e]⟩

open TriangleSurface in
/-- The fan spans the inscribed polygon. -/
theorem isSpanningDisc_fan : IsSpanningDisc (fan N τ) id N (fun k => circ (τ k)) := by
  have hN := h.eight_le
  have hcirc : ∀ k, circ (τ k) ≠ (0 : E) := fun k => unitCircleAt_ne_zero _
  have hinj : Set.InjOn (wedge τ) (Finset.range N : Set ℕ) := fun i hi j hj e => by
    have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have m1 : circ (τ i) ∈ wedge τ j := e ▸ by simp [wedge]
    have m2 : circ (τ j) ∈ wedge τ i := e.symm ▸ by simp [wedge]
    simp only [wedge, Finset.mem_insert, Finset.mem_singleton, hcirc, false_or] at m1 m2
    rcases m1 with m1 | m1
    · exact h.eq_of_circ_eq hi hj m1
    rcases m2 with m2 | m2
    · exact (h.eq_of_circ_eq hj hi m2).symm
    exact (eq_of_succ_mod_succ (by omega) hi hj ((h.circ_succ_eq hj hi).1 m2)
      ((h.circ_succ_eq hi hj).1 m1)).elim
  have hpair : ∀ k < N, circ (τ k) ≠ circ (τ (k + 1)) := fun k hk e =>
    one_ne_zero (h.coeff_eq hk (a := 1) (b := 0) (a' := 0) (b' := 1) (by simpa using e)).1
  have hedges : edges (fan N τ) = (Finset.range N).image (fun k => {0, circ (τ k)}) ∪
      (Finset.range N).image fun k => {circ (τ k), circ (τ (k + 1))} := by
    ext e
    simp only [TriangleSurface.mem_edges, fan, Finset.mem_union, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨h2, _, ⟨k, hk, rfl⟩, he⟩
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ wedge τ k, e = (wedge τ k).erase v := by
        obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (wedge τ k \ e).card = 1 by
          rw [Finset.card_sdiff_of_subset he, h.card_wedge hk, h2])
        have hvm : v ∈ wedge τ k \ e := hv.ge (Finset.mem_singleton_self v)
        exact ⟨v, (Finset.mem_sdiff.1 hvm).1, by
          rw [Finset.erase_eq, ← hv, Finset.sdiff_sdiff_eq_self he]⟩
      simp only [wedge, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact .inr ⟨k, hk, by simp [wedge, (hcirc k).symm, (hcirc (k + 1)).symm]⟩
      · refine .inl ⟨(k + 1) % N, Nat.mod_lt _ (by omega), ?_⟩
        rw [(h.circ_succ_eq (Nat.mod_lt _ (by omega)) hk).2 rfl]
        simp [wedge, Finset.erase_insert_of_ne (hcirc k).symm, hpair k hk]
      · refine .inl ⟨k, hk, ?_⟩
        simp [wedge, Finset.erase_insert_of_ne (hcirc (k + 1)).symm,
          Finset.erase_insert_of_ne (hpair k hk)]
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨Finset.card_pair (hcirc k).symm, _, ⟨k, hk, rfl⟩,
          by simp [wedge, Finset.insert_subset_iff]⟩
      · exact ⟨Finset.card_pair (hpair k hk), _, ⟨k, hk, rfl⟩,
          by simp [wedge]⟩
  -- the wedges at an edge
  have hspoke : ∀ k < N, (fan N τ).filter ({0, circ (τ k)} ⊆ ·) =
      {wedge τ k, wedge τ ((k + (N - 1)) % N)} := by
    intro k hk
    have hprev : ((k + (N - 1)) % N + 1) % N = k := by
      rw [Nat.mod_add_mod, show k + (N - 1) + 1 = k + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hk]
    ext t
    simp only [fan, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, he⟩
      have hm : circ (τ k) ∈ wedge τ j := he (by simp)
      simp only [wedge, Finset.mem_insert, Finset.mem_singleton, hcirc, false_or] at hm
      rcases hm with e | e
      · exact .inl (by rw [h.eq_of_circ_eq hk hj e])
      · refine .inr ?_
        rw [h.circ_succ_eq hk hj] at e
        rw [e, Nat.mod_add_mod, show j + 1 + (N - 1) = j + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
    · rintro (rfl | rfl)
      · exact ⟨⟨k, hk, rfl⟩, by simp [wedge, Finset.insert_subset_iff]⟩
      · refine ⟨⟨_, Nat.mod_lt _ (by omega), rfl⟩, ?_⟩
        have := (h.circ_succ_eq hk (Nat.mod_lt (k + (N - 1)) (by omega))).2 hprev.symm
        simp [wedge, Finset.insert_subset_iff, this]
  have hrim : ∀ k < N, (fan N τ).filter ({circ (τ k), circ (τ (k + 1))} ⊆ ·) = {wedge τ k} := by
    intro k hk
    ext t
    simp only [fan, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, he⟩
      simp only [wedge, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, hcirc, false_or] at he
      obtain ⟨e1, e2⟩ := he
      rcases e1 with e1 | e1
      · rw [h.eq_of_circ_eq hk hj e1]
      · -- then the other end cannot be on the same wedge
        have hkj := (h.circ_succ_eq hk hj).1 e1
        rcases e2 with e2 | e2
        · have hjk := (h.circ_succ_eq hj hk).1 e2.symm
          exact (eq_of_succ_mod_succ (by omega) hj hk hkj hjk).elim
        · exact absurd (e1.trans e2.symm) (hpair k hk)
    · rintro rfl
      exact ⟨⟨k, hk, rfl⟩, by simp [wedge]⟩
  have hd : ∀ e ∈ edges (fan N τ), degree (fan N τ) e ≤ 2 := by
    intro e he
    rw [hedges, Finset.mem_union, Finset.mem_image, Finset.mem_image] at he
    obtain ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ := he
    · rw [degree, hspoke k (Finset.mem_range.1 hk)]; exact Finset.card_le_two
    · rw [degree, hrim k (Finset.mem_range.1 hk)]; simp
  have hbd : boundary (fan N τ) =
      (Finset.range N).image fun k => {circ (τ k), circ (τ (k + 1))} := by
    ext e
    simp only [TriangleSurface.boundary, Finset.mem_filter, hedges, Finset.mem_union,
      Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩ | h', h1⟩
      · rw [degree, hspoke k hk, Finset.card_pair fun e => ?_] at h1
        · omega
        · have := hinj (by simpa using hk) (by simpa using Nat.mod_lt _ (by omega)) e
          rcases Nat.lt_or_ge 0 k with h' | h'
          · rw [show k + (N - 1) = k - 1 + N by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at this
            omega
          · rw [show k + (N - 1) = N - 1 by omega, Nat.mod_eq_of_lt (by omega)] at this
            omega
      · exact h'
    · rintro ⟨k, hk, rfl⟩
      exact ⟨.inr ⟨k, hk, rfl⟩, by rw [degree, hrim k hk]; rfl⟩
  have hconn : IsConnected (fan N τ) := by
    have hadj : ∀ k, k + 1 < N → Adj (fan N τ) (fun _ => True) (wedge τ k) (wedge τ (k + 1)) :=
      fun k hk => ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)),
        Finset.mem_image_of_mem _ (Finset.mem_range.2 hk), {0, circ (τ (k + 1))},
        hedges ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem (fun k => {0, circ (τ k)})
          (Finset.mem_range.2 hk)), trivial,
        by simp [wedge, Finset.insert_subset_iff], by simp [wedge, Finset.insert_subset_iff]⟩
    have hto : ∀ k < N,
        Relation.ReflTransGen (Adj (fan N τ) fun _ => True) (wedge τ 0) (wedge τ k) ∧
        Relation.ReflTransGen (Adj (fan N τ) fun _ => True) (wedge τ k) (wedge τ 0) := by
      intro k hk
      induction k with
      | zero => exact ⟨.refl, .refl⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih (by omega)
        obtain ⟨hs, ht, e, he, -, hes, het⟩ := hadj k hk
        exact ⟨h1.tail (hadj k hk), .head ⟨ht, hs, e, he, trivial, het, hes⟩ h2⟩
    refine ⟨⟨wedge τ 0, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))⟩, ?_⟩
    intro s hs t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    exact (hto i (Finset.mem_range.1 hi)).2.trans (hto j (Finset.mem_range.1 hj)).1
  refine ⟨h.isEmbedded_fan, hd, hconn, ?_, ?_⟩
  · refine (isAcyclic_iff_eulerChar_eq_one h.isEmbedded_fan.card_eq hd hconn
      (hbd ▸ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 (show 0 < N by omega))⟩)).2 ?_
    have hV : vertices (fan N τ) = insert 0 ((Finset.range N).image fun k => circ (τ k)) := by
      ext v
      simp only [TriangleSurface.mem_vertices, fan, Finset.mem_image, Finset.mem_range,
        Finset.mem_insert]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, hv⟩
        simp only [wedge, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨k, hk, rfl⟩
        · exact .inr ⟨_, Nat.mod_lt _ (by omega),
            (h.circ_succ_eq (Nat.mod_lt _ (by omega)) hk).2 rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨_, ⟨0, by omega, rfl⟩, by simp [wedge]⟩
        · exact ⟨_, ⟨k, hk, rfl⟩, by simp [wedge]⟩
    rw [eulerChar, hedges, hV, fan, Finset.card_image_of_injOn hinj,
      Finset.card_insert_of_notMem (by simp [hcirc]),
      Finset.card_image_of_injOn fun i hi j hj e => h.eq_of_circ_eq (by simpa using hi)
        (by simpa using hj) e,
      Finset.card_union_of_disjoint ?_, Finset.card_image_of_injOn ?_,
      Finset.card_image_of_injOn ?_]
    · simp only [Finset.card_range]; omega
    · intro i hi j hj e
      refine h.isEmbedded_polygon.injOn_pair (by simpa using hi) (by simpa using hj) ?_
      simpa using congrArg ((↑) : Finset E → Set E) e
    · intro i hi j hj e
      simp only at e
      have : circ (τ i) ∈ ({0, circ (τ j)} : Finset E) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, hcirc, false_or] at this
      exact h.eq_of_circ_eq (by simpa using hi) (by simpa using hj) this
    · refine Finset.disjoint_left.2 fun e he he' => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 he'
      have : (0 : E) ∈ ({circ (τ j), circ (τ (j + 1))} : Finset E) := e ▸ by simp
      simp [(hcirc _).symm] at this
  · rw [hbd, Finset.coe_image, Set.image_image, Finset.coe_range]
    simp only [Finset.coe_pair, Set.image_id]

/-- The middle of an edge's arc is no nearer any vertex than the ends of that edge. -/
theorem inner_middle_le {k l : ℕ} (hk : k < N) (hl : l < N) :
    ⟪circ ((τ k + τ (k + 1)) / 2), circ (τ l)⟫ ≤ Real.cos (Real.pi * (τ (k + 1) - τ k)) := by
  have hpi := Real.pi_pos
  have hgap := h.gap_le k hk
  set μ := (τ k + τ (k + 1)) / 2 with hμ
  rw [inner_unitCircleAt]
  have htot := h.period
  have h0k := h.le (Nat.zero_le k) hk.le
  have hkN := h.le (show k + 1 ≤ N from hk) le_rfl
  rcases Nat.lt_or_ge k l with hkl | hlk
  · have h1 := h.le (show k + 1 ≤ l from hkl) hl.le
    have h2 := h.le (show l ≤ N from hl.le) le_rfl
    rcases le_total (τ l - μ) (1 / 2) with hd | hd
    · refine Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [h.lt k hk]) (by nlinarith) ?_
      nlinarith
    · rw [show 2 * Real.pi * (τ l - μ) = -(2 * Real.pi * (1 - (τ l - μ))) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [h.lt k hk]) (by nlinarith) ?_
      nlinarith
  · have h1 := h.le hlk hk.le
    have h2 := h.le (Nat.zero_le l) hl.le
    rw [show 2 * Real.pi * (τ l - μ) = -(2 * Real.pi * (μ - τ l)) by ring, Real.cos_neg]
    rcases le_total (μ - τ l) (1 / 2) with hd | hd
    · refine Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [h.lt k hk]) (by nlinarith) ?_
      nlinarith
    · rw [show 2 * Real.pi * (μ - τ l) = -(2 * Real.pi * (1 - (μ - τ l))) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by nlinarith [h.lt k hk]) (by nlinarith) ?_
      nlinarith

/-- The fan covers the convex hull of the inscribed polygon. -/
theorem exists_mem_fan {z : E}
    (hz : z ∈ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0})) :
    ∃ t ∈ fan N τ, z ∈ convexHull ℝ (id '' (t : Set E)) := by
  have hN := h.eight_le
  have hz2 : z 2 = 0 := by
    refine convexHull_min (t := {z : E | z 2 = 0}) ?_ ?_ hz
    · rintro _ (⟨k, -, rfl⟩ | rfl) <;> simp [unitCircleAt_zero_apply]
    · intro x (hx : x 2 = 0) y (hy : y 2 = 0) a b _ _ _
      simp [hx, hy]
  -- the direction of the point
  obtain ⟨φ, hφ⟩ : ∃ φ, z = ‖z‖ • circ φ := by
    let w : ℂ := ⟨z 0, z 1⟩
    have hw : ‖w‖ = ‖z‖ := by
      simp [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        hz2, w, sq]
    refine ⟨w.arg / (2 * Real.pi), ?_⟩
    have he : 2 * Real.pi * (w.arg / (2 * Real.pi)) = w.arg := by field_simp
    ext i
    fin_cases i
    · simpa [unitCircleAt_zero_apply, he, hw] using (Complex.norm_mul_cos_arg w).symm
    · simpa [unitCircleAt_zero_apply, he, hw] using (Complex.norm_mul_sin_arg w).symm
    · simp [unitCircleAt_zero_apply, hz2]
  set ψ := τ 0 + Int.fract (φ - τ 0) with hψ
  have hψc : circ ψ = circ φ := by
    rw [hψ, show τ 0 + Int.fract (φ - τ 0) = φ + ((-⌊φ - τ 0⌋ : ℤ) : ℝ) by
      push_cast; rw [Int.fract]; ring, unitCircleAt_add_int]
  obtain ⟨k, hk, hkψ, hψk⟩ : ∃ k < N, τ k ≤ ψ ∧ ψ ≤ τ (k + 1) := by
    classical
    have hlast : ψ ≤ τ N := by rw [h.period]; linarith [Int.fract_lt_one (φ - τ 0)]
    have hex : ∃ k, ψ ≤ τ (k + 1) := ⟨N - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · exact (Nat.find_min' hex (show ψ ≤ τ (N - 1 + 1) by
        rwa [Nat.sub_add_cancel (by omega)])).trans_lt (by omega)
    · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, hψ]; linarith [Int.fract_nonneg (φ - τ 0)]
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel h0] at this
        exact (not_le.1 this).le
  set g := τ (k + 1) - τ k
  have hgap := h.gap_le k hk
  have hpi := Real.pi_pos
  have hs := h.sin_gap_pos hk
  set a := ‖z‖ * Real.sin (2 * Real.pi * (τ (k + 1) - ψ)) / Real.sin (2 * Real.pi * g)
  set b := ‖z‖ * Real.sin (2 * Real.pi * (ψ - τ k)) / Real.sin (2 * Real.pi * g)
  have hrep : z = a • circ (τ k) + b • circ (τ (k + 1)) := by
    rw [hφ, ← hψc]
    simp only [a, b, mul_div_assoc, mul_smul, ← smul_add]
    congr 1
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add,
      ← sin_smul_unitCircleAt, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))) hs.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (norm_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith))) hs.le
  -- the functional of the edge separates the polygon
  set μ := (τ k + τ (k + 1)) / 2 with hμ
  have hcos : 0 < Real.cos (Real.pi * g) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [h.lt k hk], by nlinarith⟩
  have hbound : ∀ y ∈ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0}),
      ⟪circ μ, y⟫ ≤ Real.cos (Real.pi * g) := by
    refine fun y hy => convexHull_min (t := {y | ⟪circ μ, y⟫ ≤ Real.cos (Real.pi * g)}) ?_
      (convex_halfSpace_le (innerₛₗ ℝ (circ μ)).isLinear _) hy
    rintro _ (⟨l, hl, rfl⟩ | rfl)
    · exact h.inner_middle_le hk (mem_Iio.1 hl)
    · simpa using hcos.le
  have hab : a + b ≤ 1 := by
    have hz' := hbound z hz
    rw [hrep, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_unitCircleAt,
      inner_unitCircleAt, show 2 * Real.pi * (τ k - μ) = -(Real.pi * g) by rw [hμ]; ring,
      show 2 * Real.pi * (τ (k + 1) - μ) = Real.pi * g by rw [hμ]; ring, Real.cos_neg,
      ← add_mul] at hz'
    exact le_of_mul_le_mul_right (by linarith) hcos
  refine ⟨wedge τ k, Finset.mem_image_of_mem _ (Finset.mem_range.2 hk), ?_⟩
  rw [Set.image_id]
  have hmem : ∀ v ∈ wedge τ k, v ∈ convexHull ℝ (wedge τ k : Set E) :=
    fun v hv => subset_convexHull ℝ _ hv
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · obtain ⟨ha0, hb0⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    rw [hrep, ha0, hb0, zero_smul, zero_smul, add_zero]
    exact hmem 0 (by simp [wedge])
  · have hp := (convex_convexHull ℝ (wedge τ k : Set E)).add_smul_sub_mem
      (hmem (circ (τ k)) (by simp [wedge])) (hmem (circ (τ (k + 1))) (by simp [wedge]))
      (t := b / (a + b)) ⟨div_nonneg hb h0.le, (div_le_one h0).2 (by linarith)⟩
    have hq := (convex_convexHull ℝ (wedge τ k : Set E)).add_smul_sub_mem
      (hmem 0 (by simp [wedge])) hp (t := a + b) ⟨h0.le, hab⟩
    rw [sub_zero, zero_add, smul_add, smul_smul, mul_div_cancel₀ _ h0.ne'] at hq
    rw [hrep]
    convert hq using 1
    module

end IsPartition

end Canon.PLDisc
