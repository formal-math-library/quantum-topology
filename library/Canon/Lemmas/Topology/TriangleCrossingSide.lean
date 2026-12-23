/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.TriangleCrossing

/-!
# A path from a side of a triangle under a path with both ends on this side

Let `γ` be a path of the triangle, in barycentric coordinates, which joins two points of one
side, and `δ` a path which starts on this side strictly between the two ends of `γ` and ends on
the boundary of the triangle, but not on the side strictly between these ends.  Then the two
paths meet (`stdSimplex.exists_eq_of_interlaced_side`).

If the end of `δ` is not on the side, its two ends lie on a line which separates the ends of
`γ`, and the paths meet by `stdSimplex.exists_eq_of_interlaced`.  If the end of `δ` is on the
side, beyond an end of `γ`, the triangle is first mapped onto itself by a piecewise affine
homeomorphism which bends the side at a point between that end of `γ` and the end of `δ`: it
carries the part of the side before this point onto the whole side and the part beyond it onto
the next side.
-/

open Set

namespace stdSimplex

/-- The coordinates of a point of the triangle add up to `1`. -/
private theorem add_add_eq_one {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    x 0 + x 1 + x 2 = 1 := by
  simpa [Fin.sum_univ_three] using hx.2

/-- The determinant of two points `c`, `x` of the side where the last coordinate vanishes and a
third point `d`. -/
private theorem det_of_side {c d x : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 1)
    (hx : x 0 + x 1 + x 2 = 1) (hc2 : c 2 = 0) (hx2 : x 2 = 0) :
    (Matrix.of ![c, d, x]).det = d 2 * (c 1 - x 1) := by
  have hc0 : c 0 = 1 - c 1 := by linarith
  have hx0 : x 0 = 1 - x 1 := by linarith
  rw [Matrix.det_fin_three]
  simp [hc2, hx2, hc0, hx0]
  ring

/-- The crossing lemma for a path `γ` with both ends on the side where the last coordinate
vanishes and a path `δ` from a point of this side strictly between them to a boundary point off
the side. -/
private theorem exists_eq_of_side_of_pos {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ha : γ 0 2 = 0) (hb : γ 1 2 = 0) (hc : δ 0 2 = 0)
    (hprod : (γ 0 1 - δ 0 1) * (γ 1 1 - δ 0 1) < 0) (hd : ∃ i, δ 1 i = 0)
    (hpos : 0 < δ 1 2) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA := add_add_eq_one (hγm h0)
  have hB := add_add_eq_one (hγm h1)
  have hC := add_add_eq_one (hδm h0)
  have hdA : (Matrix.of ![δ 0, δ 1, γ 0]).det = δ 1 2 * (δ 0 1 - γ 0 1) :=
    det_of_side hC hA hc ha
  have hdB : (Matrix.of ![δ 0, δ 1, γ 1]).det = δ 1 2 * (δ 0 1 - γ 1 1) :=
    det_of_side hC hB hc hb
  rcases mul_neg_iff.1 hprod with ⟨hA1, hB1⟩ | ⟨hA1, hB1⟩
  · -- `γ 1` before `δ 0` before `γ 0`
    obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_interlaced hδ hγ hδm hγm ⟨2, hc⟩ hd ⟨2, ha⟩
      ⟨2, hb⟩ (by rw [hdA]; exact mul_neg_of_pos_of_neg hpos (by linarith))
      (by rw [hdB]; exact mul_pos hpos (by linarith))
    exact ⟨t, ht, s, hs, hst.symm⟩
  · -- `γ 0` before `δ 0` before `γ 1`: the path `γ` is reversed
    have hrev : ContinuousOn (fun s : ℝ => γ (1 - s)) (Icc 0 1) :=
      hγ.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hrevm : MapsTo (fun s : ℝ => γ (1 - s)) (Icc 0 1) (stdSimplex ℝ (Fin 3)) :=
      fun s hs => hγm ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_interlaced hδ hrev hδm hrevm ⟨2, hc⟩ hd
      ⟨2, by simpa using hb⟩ ⟨2, by simpa using ha⟩
      (by
        simp only [sub_zero]
        rw [hdB]
        exact mul_neg_of_pos_of_neg hpos (by linarith))
      (by
        simp only [sub_self]
        rw [hdA]
        exact mul_pos hpos (by linarith))
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, s, hs, hst.symm⟩

/-- The piecewise affine map which bends the side where the last coordinate vanishes at its
point of position `μ`: affine on the two triangles cut off by the segment from this point to the
opposite vertex, it carries the first onto the part of the triangle below the segment from the
vertex `1` to the middle of the opposite side, and the second onto the part above it. -/
private noncomputable def bend (μ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if (1 - μ) * x 1 ≤ μ * x 0 then ![x 0 - x 1 * (1 - μ) / μ + x 2 / 2, x 1 / μ, x 2 / 2]
  else ![x 2 / 2, x 0 / (1 - μ), x 1 - x 0 * μ / (1 - μ) + x 2 / 2]

private theorem continuous_bend {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) : Continuous (bend μ) := by
  have hμ : μ ≠ 0 := h0.ne'
  have hμ' : 1 - μ ≠ 0 := by linarith
  unfold bend
  refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) fun x hx => ?_
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · have e1 : x 1 * (1 - μ) / μ = x 0 := by
      field_simp
      linarith
    have e2 : x 0 * μ / (1 - μ) = x 1 := by
      field_simp
      linarith
    have e3 : x 1 / μ = x 0 / (1 - μ) := by
      field_simp
      linarith
    rw [e1, e2, e3]
    simp

private theorem bend_mem {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) : bend μ x ∈ stdSimplex ℝ (Fin 3) := by
  have hsum := add_add_eq_one hx
  have hx0 := hx.1 0
  have hx1 := hx.1 1
  have hx2 := hx.1 2
  have hμ' : 0 < 1 - μ := by linarith
  unfold bend
  split_ifs with h
  · refine ⟨fun i => ?_, ?_⟩
    · have e : x 1 * (1 - μ) / μ ≤ x 0 := by
        rw [div_le_iff₀ h0]
        linarith
      fin_cases i
      · simp
        linarith
      · simp
        positivity
      · simp
        positivity
    · have hx0' : x 0 = 1 - x 1 - x 2 := by linarith
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hx0']
      field_simp
      ring
  · rw [not_le] at h
    refine ⟨fun i => ?_, ?_⟩
    · have e : x 0 * μ / (1 - μ) ≤ x 1 := by
        rw [div_le_iff₀ hμ']
        linarith
      fin_cases i
      · simp
        positivity
      · simp
        positivity
      · simp
        linarith
    · have hx0' : x 0 = 1 - x 1 - x 2 := by linarith
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hx0']
      field_simp
      ring

private theorem bend_injective {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    Function.Injective (bend μ) := by
  have hμ' : 0 < 1 - μ := by linarith
  -- two points of the two different pieces have different images
  have hLR : ∀ x x' : Fin 3 → ℝ, (1 - μ) * x 1 ≤ μ * x 0 → μ * x' 0 < (1 - μ) * x' 1 →
      bend μ x ≠ bend μ x' := by
    intro x x' h h' heq
    unfold bend at heq
    rw [if_pos h, if_neg (not_le.2 h')] at heq
    have e0 := congrFun heq 0
    have e2 := congrFun heq 2
    simp at e0 e2
    have ea : 0 ≤ x 0 - x 1 * (1 - μ) / μ := by
      rw [sub_nonneg, div_le_iff₀ h0]
      linarith
    have eb : 0 < x' 1 - x' 0 * μ / (1 - μ) := by
      rw [sub_pos, div_lt_iff₀ hμ']
      linarith
    linarith
  intro x x' heq
  by_cases h : (1 - μ) * x 1 ≤ μ * x 0 <;> by_cases h' : (1 - μ) * x' 1 ≤ μ * x' 0
  · unfold bend at heq
    rw [if_pos h, if_pos h'] at heq
    have e0 := congrFun heq 0
    have e1 := congrFun heq 1
    have e2 := congrFun heq 2
    simp at e0 e1 e2
    have k1 : x 1 = x' 1 := by
      field_simp at e1
      linarith
    have k2 : x 2 = x' 2 := by linarith
    have k0 : x 0 = x' 0 := by
      rw [k1, k2] at e0
      linarith
    funext i
    fin_cases i <;> assumption
  · exact absurd heq (hLR x x' h (not_le.1 h'))
  · exact absurd heq.symm (hLR x' x h' (not_le.1 h))
  · unfold bend at heq
    rw [if_neg h, if_neg h'] at heq
    have e0 := congrFun heq 0
    have e1 := congrFun heq 1
    have e2 := congrFun heq 2
    simp at e0 e1 e2
    have k0 : x 0 = x' 0 := by
      field_simp at e1
      linarith
    have k2 : x 2 = x' 2 := by linarith
    have k1 : x 1 = x' 1 := by
      rw [k0, k2] at e2
      linarith
    funext i
    fin_cases i <;> assumption

/-- The crossing lemma for a path `γ` with both ends on the side where the last coordinate
vanishes and a path `δ` from a point of this side strictly between them to a point of the side
beyond both of them, in the direction of the vertex `1`. -/
private theorem exists_eq_of_side_of_lt {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ha : γ 0 2 = 0) (hb : γ 1 2 = 0) (hc : δ 0 2 = 0)
    (hprod : (γ 0 1 - δ 0 1) * (γ 1 1 - δ 0 1) < 0) (hd : δ 1 2 = 0)
    (hda : γ 0 1 < δ 1 1) (hdb : γ 1 1 < δ 1 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA := add_add_eq_one (hγm h0)
  have hB := add_add_eq_one (hγm h1)
  have hC := add_add_eq_one (hδm h0)
  have hD := add_add_eq_one (hδm h1)
  have hA1 := (hγm h0).1 1
  have hD0 := (hδm h1).1 0
  -- the point at which the side is bent
  obtain ⟨μ, hμa, hμb, hμd⟩ : ∃ μ : ℝ, γ 0 1 < μ ∧ γ 1 1 < μ ∧ μ < δ 1 1 :=
    ⟨(max (γ 0 1) (γ 1 1) + δ 1 1) / 2,
      by linarith [le_max_left (γ 0 1) (γ 1 1), max_lt hda hdb],
      by linarith [le_max_right (γ 0 1) (γ 1 1), max_lt hda hdb],
      by linarith [max_lt hda hdb]⟩
  have hμ0 : 0 < μ := lt_of_le_of_lt hA1 hμa
  have hμ1 : μ < 1 := by linarith
  have hμ1' : 0 < 1 - μ := by linarith
  have hμc : δ 0 1 < μ := by
    rcases mul_neg_iff.1 hprod with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  -- the images of the points of the side before the bending point
  have hval : ∀ x : Fin 3 → ℝ, x 0 + x 1 + x 2 = 1 → x 2 = 0 → x 1 ≤ μ →
      bend μ x 2 = 0 ∧ bend μ x 1 = x 1 / μ := by
    intro x hx hx2 hx1
    have hx0 : x 0 = 1 - x 1 := by linarith
    have hle : (1 - μ) * x 1 ≤ μ * x 0 := by
      rw [hx0]
      linarith
    unfold bend
    rw [if_pos hle]
    simp [hx2]
  -- the image of the end of `δ`
  have hD0' : δ 1 0 = 1 - δ 1 1 := by linarith
  have hnle : ¬ (1 - μ) * δ 1 1 ≤ μ * δ 1 0 := by
    rw [hD0', not_le]
    linarith
  have hvD : bend μ (δ 1) 0 = 0 ∧ 0 < bend μ (δ 1) 2 := by
    unfold bend
    rw [if_neg hnle]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      hd, zero_div, add_zero, true_and]
    rw [sub_pos, div_lt_iff₀ hμ1', hD0']
    linarith
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_side_of_pos
    (γ := fun s => bend μ (γ s)) (δ := fun s => bend μ (δ s))
    ((continuous_bend hμ0 hμ1).comp_continuousOn hγ)
    ((continuous_bend hμ0 hμ1).comp_continuousOn hδ)
    (fun s hs => bend_mem hμ0 hμ1 (hγm hs)) (fun s hs => bend_mem hμ0 hμ1 (hδm hs))
    (hval _ hA ha hμa.le).1 (hval _ hB hb hμb.le).1 (hval _ hC hc hμc.le).1
    (by
      rw [(hval _ hA ha hμa.le).2, (hval _ hB hb hμb.le).2, (hval _ hC hc hμc.le).2]
      have e : (γ 0 1 / μ - δ 0 1 / μ) * (γ 1 1 / μ - δ 0 1 / μ) =
          (γ 0 1 - δ 0 1) * (γ 1 1 - δ 0 1) / μ ^ 2 := by
        field_simp
      rw [e]
      exact div_neg_of_neg_of_pos hprod (by positivity))
    ⟨0, hvD.1⟩ hvD.2
  exact ⟨s, hs, t, ht, bend_injective hμ0 hμ1 hst⟩

/-- The crossing lemma for a path `γ` with both ends on the side where the last coordinate
vanishes and a path `δ` from a point of this side strictly between them to a point of the side
beyond both of them, in the direction of the vertex `0`: the case of the vertex `1`, after the
exchange of the first two coordinates. -/
private theorem exists_eq_of_side_of_gt {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ha : γ 0 2 = 0) (hb : γ 1 2 = 0) (hc : δ 0 2 = 0)
    (hprod : (γ 0 1 - δ 0 1) * (γ 1 1 - δ 0 1) < 0) (hd : δ 1 2 = 0)
    (hda : δ 1 1 < γ 0 1) (hdb : δ 1 1 < γ 1 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA := add_add_eq_one (hγm h0)
  have hB := add_add_eq_one (hγm h1)
  have hC := add_add_eq_one (hδm h0)
  have hD := add_add_eq_one (hδm h1)
  have hcont : Continuous fun x : Fin 3 → ℝ => ![x 1, x 0, x 2] := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hmem : ∀ x : Fin 3 → ℝ, x ∈ stdSimplex ℝ (Fin 3) →
      ![x 1, x 0, x 2] ∈ stdSimplex ℝ (Fin 3) := by
    intro x hx
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact hx.1 1
      · exact hx.1 0
      · exact hx.1 2
    · have := add_add_eq_one hx
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linarith
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_side_of_lt
    (γ := fun s => ![γ s 1, γ s 0, γ s 2]) (δ := fun s => ![δ s 1, δ s 0, δ s 2])
    (hcont.comp_continuousOn hγ) (hcont.comp_continuousOn hδ)
    (fun s hs => hmem _ (hγm hs)) (fun s hs => hmem _ (hδm hs))
    (by simpa using ha) (by simpa using hb) (by simpa using hc)
    (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      have e : (γ 0 0 - δ 0 0) * (γ 1 0 - δ 0 0) = (γ 0 1 - δ 0 1) * (γ 1 1 - δ 0 1) := by
        have e1 : γ 0 0 = 1 - γ 0 1 := by linarith
        have e2 : γ 1 0 = 1 - γ 1 1 := by linarith
        have e3 : δ 0 0 = 1 - δ 0 1 := by linarith
        rw [e1, e2, e3]
        ring
      rw [e]
      exact hprod)
    (by simpa using hd)
    (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith)
    (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith)
  refine ⟨s, hs, t, ht, funext fun i => ?_⟩
  have e0 := congrFun hst 0
  have e1 := congrFun hst 1
  have e2 := congrFun hst 2
  simp at e0 e1 e2
  fin_cases i <;> assumption

/-- The crossing lemma for the side where the last coordinate vanishes. -/
private theorem exists_eq_of_interlaced_side_two {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (ha : γ 0 2 = 0) (hb : γ 1 2 = 0) (hc : δ 0 2 = 0)
    (hac : min (γ 0 1) (γ 1 1) < δ 0 1) (hcb : δ 0 1 < max (γ 0 1) (γ 1 1))
    (hd : ∃ i, δ 1 i = 0)
    (hd' : δ 1 2 = 0 → δ 1 1 ≤ min (γ 0 1) (γ 1 1) ∨ max (γ 0 1) (γ 1 1) ≤ δ 1 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hA := add_add_eq_one (hγm h0)
  have hB := add_add_eq_one (hγm h1)
  have hD := add_add_eq_one (hδm h1)
  have hprod : (γ 0 1 - δ 0 1) * (γ 1 1 - δ 0 1) < 0 := by
    rcases le_total (γ 0 1) (γ 1 1) with h | h
    · rw [min_eq_left h] at hac
      rw [max_eq_right h] at hcb
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · rw [min_eq_right h] at hac
      rw [max_eq_left h] at hcb
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  by_cases hD2 : δ 1 2 = 0
  · -- the end of `δ` is on the side
    have key : ∀ x y : Fin 3 → ℝ, x 0 + x 1 + x 2 = 1 → y 0 + y 1 + y 2 = 1 → x 2 = 0 →
        y 2 = 0 → x 1 = y 1 → x = y := by
      intro x y hx hy hx2 hy2 hxy
      funext i
      fin_cases i
      · show x 0 = y 0
        linarith
      · exact hxy
      · show x 2 = y 2
        rw [hx2, hy2]
    rcases hd' hD2 with h | h
    · rcases h.lt_or_eq with hlt | heq
      · exact exists_eq_of_side_of_gt hγ hδ hγm hδm ha hb hc hprod hD2
          (lt_of_lt_of_le hlt (min_le_left _ _)) (lt_of_lt_of_le hlt (min_le_right _ _))
      · rcases min_choice (γ 0 1) (γ 1 1) with hm | hm
        · exact ⟨0, h0, 1, h1, key _ _ hA hD ha hD2 (by rw [heq, hm])⟩
        · exact ⟨1, h1, 1, h1, key _ _ hB hD hb hD2 (by rw [heq, hm])⟩
    · rcases h.lt_or_eq with hlt | heq
      · exact exists_eq_of_side_of_lt hγ hδ hγm hδm ha hb hc hprod hD2
          (lt_of_le_of_lt (le_max_left _ _) hlt) (lt_of_le_of_lt (le_max_right _ _) hlt)
      · rcases max_choice (γ 0 1) (γ 1 1) with hm | hm
        · exact ⟨0, h0, 1, h1, key _ _ hA hD ha hD2 (by rw [← heq, hm])⟩
        · exact ⟨1, h1, 1, h1, key _ _ hB hD hb hD2 (by rw [← heq, hm])⟩
  · exact exists_eq_of_side_of_pos hγ hδ hγm hδm ha hb hc hprod hd
      (lt_of_le_of_ne ((hδm h1).1 2) (Ne.symm hD2))

/-- **A path from a side under a path with both ends on the side.**  Two paths of the closed
triangle, in barycentric coordinates, meet if the first joins two points of the side `k` (the
side where the coordinate `k + 2` vanishes, the position along it being the coordinate `k + 1`),
the second starts on this side strictly between them and ends on the boundary of the triangle,
but not on the side `k` strictly between them. -/
theorem exists_eq_of_interlaced_side {γ δ : ℝ → Fin 3 → ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hδ : ContinuousOn δ (Icc 0 1))
    (hγm : MapsTo γ (Icc 0 1) (stdSimplex ℝ (Fin 3)))
    (hδm : MapsTo δ (Icc 0 1) (stdSimplex ℝ (Fin 3))) {k : Fin 3}
    (ha : γ 0 (k + 2) = 0) (hb : γ 1 (k + 2) = 0) (hc : δ 0 (k + 2) = 0)
    (hac : min (γ 0 (k + 1)) (γ 1 (k + 1)) < δ 0 (k + 1))
    (hcb : δ 0 (k + 1) < max (γ 0 (k + 1)) (γ 1 (k + 1)))
    (hd : ∃ i, δ 1 i = 0)
    (hd' : δ 1 (k + 2) = 0 → δ 1 (k + 1) ≤ min (γ 0 (k + 1)) (γ 1 (k + 1)) ∨
      max (γ 0 (k + 1)) (γ 1 (k + 1)) ≤ δ 1 (k + 1)) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ s = δ t := by
  -- the coordinates are turned so that the side `k` becomes the side `0`
  have hrot : ∀ x : Fin 3 → ℝ, x ∈ stdSimplex ℝ (Fin 3) →
      (fun i => x (i + k)) ∈ stdSimplex ℝ (Fin 3) := by
    intro x hx
    refine ⟨fun i => hx.1 _, ?_⟩
    rw [← hx.2]
    exact Fintype.sum_equiv (Equiv.addRight k) _ _ fun i => rfl
  have e1 : (1 : Fin 3) + k = k + 1 := add_comm _ _
  have e2 : (2 : Fin 3) + k = k + 2 := add_comm _ _
  obtain ⟨s, hs, t, ht, hst⟩ := exists_eq_of_interlaced_side_two
    (γ := fun s i => γ s (i + k)) (δ := fun s i => δ s (i + k))
    (continuousOn_pi.2 fun i => (continuous_apply (i + k)).comp_continuousOn hγ)
    (continuousOn_pi.2 fun i => (continuous_apply (i + k)).comp_continuousOn hδ)
    (fun s hs => hrot _ (hγm hs)) (fun s hs => hrot _ (hδm hs))
    (by rw [e2]; exact ha) (by rw [e2]; exact hb) (by rw [e2]; exact hc)
    (by rw [e1]; exact hac) (by rw [e1]; exact hcb)
    (by
      obtain ⟨i, hi⟩ := hd
      exact ⟨i - k, by rw [sub_add_cancel]; exact hi⟩)
    (by rw [e1, e2]; exact hd')
  refine ⟨s, hs, t, ht, funext fun i => ?_⟩
  have h := congrFun hst (i - k)
  simpa using h

end stdSimplex
