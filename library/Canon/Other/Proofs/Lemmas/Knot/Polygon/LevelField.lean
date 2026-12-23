import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelDirection

/-!
# Polygons with level directions

A polygon whose edges are not vertical and whose shadow turns back at no vertex has a level
direction: at each vertex the sum of the two horizontal unit directions of its edges, in between
the affine interpolation, made unit.

## Main definitions

* `Canon.Polygon.levelSum`, `Canon.Polygon.levelField`

## Main results

* `Canon.Polygon.isLevelDirection_levelField`
-/

noncomputable section

open Set Function
open scoped RealInnerProductSpace

namespace Canon.Polygon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The horizontal part of a vector. -/
private def horizontal (v : Space) : Space := !₂[v 0, v 1, 0]

/-- Against a level vector a vector counts by its horizontal part. -/
private theorem inner_horizontal {w : Space} (hw : w 2 = 0) (v : Space) :
    ⟪w, v⟫ = ⟪w, horizontal v⟫ := by
  simp [inner_eq_sum, hw, horizontal]

/-- Two nonzero vectors, not opposite, are at acute angles to the sum of their directions. -/
private theorem inner_directions_pos {a b : Space} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ∀ c : ℝ, 0 < c → b ≠ -c • a) : 0 < ⟪‖a‖⁻¹ • a + ‖b‖⁻¹ • b, a⟫ := by
  have ha' := norm_pos_iff.2 ha
  have hb' := norm_pos_iff.2 hb
  have e : ⟪‖a‖⁻¹ • a + ‖b‖⁻¹ • b, a⟫ = (‖a‖ * ‖b‖ + ⟪b, a⟫) / ‖b‖ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [e]
  refine div_pos ?_ hb'
  by_contra! h
  have h1 : ⟪b, a⟫ = -(‖b‖ * ‖a‖) := le_antisymm (by linarith)
    (neg_le_of_abs_le (abs_real_inner_le_norm b a))
  have h2 : ‖‖a‖ • b + ‖b‖ • a‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h1,
      norm_norm, norm_norm]
    ring
  rw [sq_eq_zero_iff, norm_eq_zero] at h2
  refine hab (‖b‖ / ‖a‖) (div_pos hb' ha') ?_
  have h3 := congrArg (‖a‖⁻¹ • ·) h2
  simp only [smul_add, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul, smul_zero] at h3
  exact (eq_neg_of_add_eq_zero_left h3).trans (by rw [neg_smul, div_eq_inv_mul])

/-- The horizontal unit direction of the edge after a vertex. -/
def levelEdge (m : ℕ) (p : ℕ → Space) (k : ℕ) : Space :=
  let d : Space := !₂[velocity m p (uniformTime m) k 0, velocity m p (uniformTime m) k 1, 0]
  ‖d‖⁻¹ • d

/-- The sum of the horizontal unit directions of the two edges at a vertex. -/
def levelSum (m : ℕ) (p : ℕ → Space) (k : ℕ) : Space :=
  levelEdge m p k + levelEdge m p (k + (m - 1))

/-- The sums at the vertices, interpolated along the edges and made unit. -/
def levelField (m : ℕ) (p : ℕ → Space) (t : ℝ) : Space :=
  ‖curve m (levelSum m p) (uniformTime m) (max · 0) t‖⁻¹ •
    curve m (levelSum m p) (uniformTime m) (max · 0) t

/-- The sums repeat round the polygon. -/
theorem levelSum_add (m : ℕ) (p : ℕ → Space) (k : ℕ) : levelSum m p (k + m) = levelSum m p k := by
  have hV : ∀ l, velocity m p (uniformTime m) (l + m) = velocity m p (uniformTime m) l :=
    fun l => by simp [velocity]
  have he : ∀ l, levelEdge m p (l + m) = levelEdge m p l := fun l => by simp only [levelEdge, hV]
  simp only [levelSum, show k + m + (m - 1) = k + (m - 1) + m by omega, he]

/-- **A polygon without vertical edges and turning back has a level direction.** -/
theorem isLevelDirection_levelField {m : ℕ} {p : ℕ → Space} (hm : 0 < m)
    (hedge : ∀ j < m, ¬ ((p (j + 1) - p j) 0 = 0 ∧ (p (j + 1) - p j) 1 = 0))
    (hback : ∀ j < m, ∀ c : ℝ, 0 < c →
      ¬ ((p (j + 1) - p j) 0 = -c * (p ((j + (m - 1)) % m + 1) - p ((j + (m - 1)) % m)) 0 ∧
        (p (j + 1) - p j) 1 = -c * (p ((j + (m - 1)) % m + 1) - p ((j + (m - 1)) % m)) 1)) :
    IsLevelDirection m p (levelField m p) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set V := velocity m p (uniformTime m)
  have hV : ∀ k, V k = (m : ℝ) • (p (k % m + 1) - p (k % m)) := fun k => by
    simp only [V, velocity, uniformTime]
    push_cast
    rw [show ((k % m : ℕ) + 1 : ℝ) / m - (k % m : ℕ) / m = (m : ℝ)⁻¹ by ring, inv_inv]
  set d := fun k => horizontal (V k)
  have hd : ∀ k, d k ≠ 0 := fun k e => hedge _ (Nat.mod_lt k hm)
    ⟨by simpa [d, hV, horizontal, hm.ne'] using congr($e 0),
      by simpa [d, hV, horizontal, hm.ne'] using congr($e 1)⟩
  have hturn : ∀ j < m, ∀ c : ℝ, 0 < c → d j ≠ -c • d (j + (m - 1)) := fun j hj c hc e => by
    have h0 := congr($e 0)
    have h1 := congr($e 1)
    simp only [d, hV, horizontal, Nat.mod_eq_of_lt hj] at h0 h1
    simp only [neg_smul, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    refine hback j hj c hc ⟨mul_left_cancel₀ hm'.ne' ?_, mul_left_cancel₀ hm'.ne' ?_⟩
    · linear_combination h0
    · linear_combination h1
  set w := fun k => ‖d k‖⁻¹ • d k + ‖d (k + (m - 1))‖⁻¹ • d (k + (m - 1))
  have hw2 : ∀ k, w k 2 = 0 := fun k => by simp [w, d, horizontal]
  have hws : w = levelSum m p := rfl
  have hwp : ∀ k, w (k + m) = w k := levelSum_add m p
  -- at each vertex the field is acute to both edges
  have hnext : ∀ j < m, 0 < ⟪w j, V j⟫ ∧ 0 < ⟪w j, V (j + (m - 1))⟫ := fun j hj => by
    have e : ∀ k, ⟪w j, V k⟫ = ⟪w j, d k⟫ := fun k => inner_horizontal (hw2 j) _
    rw [e, e]
    refine ⟨inner_directions_pos (hd _) (hd _) fun c hc e => ?_, ?_⟩
    · refine hturn j hj c⁻¹ (inv_pos.2 hc) ?_
      rw [show d (j + (m - 1)) = -c • d j from e, smul_smul,
        show -c⁻¹ * -c = 1 by field_simp, one_smul]
    · simp only [w]
      rw [add_comm (‖d j‖⁻¹ • d j)]
      exact inner_directions_pos (hd _) (hd _) (hturn j hj)
  have hW : IsTimed m w (uniformTime m) :=
    isTimed_uniformTime hm (by simpa using hwp 0)
  set F := curve m w (uniformTime m) (max · 0)
  -- the value on an edge
  have hF : ∀ (q : ℤ) (b : ℝ), b ∈ Icc (0 : ℝ) 1 →
      F ((q + b) / m) = (1 - b) • w (q % m).toNat + b • w ((q % m).toNat + 1) :=
    fun q b hb => curve_max_uniformTime hW q hb
  have hpos : ∀ k < m, ∀ b ∈ Icc (0 : ℝ) 1, 0 < ⟪(1 - b) • w k + b • w (k + 1), V k⟫ := by
    intro k hk b hb
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := (hnext k hk).1
    have h2 : 0 < ⟪w (k + 1), V k⟫ := by
      have e : V ((k + 1) % m + (m - 1)) = V k := by
        have : ((k + 1) % m + (m - 1)) % m = k := by
          rw [Nat.mod_add_mod, show k + 1 + (m - 1) = k + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk]
        rw [hV, hV, this, Nat.mod_eq_of_lt hk]
      have ew : w (k + 1) = w ((k + 1) % m) := by
        rcases (Nat.succ_le_of_lt hk).lt_or_eq with h | h
        · rw [Nat.mod_eq_of_lt h]
        · rw [show k + 1 = 0 + m by omega, hwp, Nat.zero_add, Nat.mod_self]
      rw [ew, ← e]
      exact (hnext _ (Nat.mod_lt _ hm)).2
    rcases hb.1.eq_or_lt with rfl | hb0
    · simpa using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hb.2) h1.le) (mul_pos hb0 h2)
  have hF2 : ∀ t, F t 2 = 0 ∧ F t ≠ 0 := fun t => by
    have hb : Int.fract (m * t) ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have e := hF ⌊(m : ℝ) * t⌋ _ hb
    rw [Int.floor_add_fract, mul_div_cancel_left₀ _ hm'.ne'] at e
    have hk : (⌊(m : ℝ) * t⌋ % m).toNat < m := by
      have := Int.emod_lt_of_pos ⌊(m : ℝ) * t⌋ (show (0 : ℤ) < m by exact_mod_cast hm)
      omega
    refine ⟨by simp [e, hw2], fun h0 => ?_⟩
    have := hpos _ hk _ hb
    rw [← e, h0, inner_zero_left] at this
    exact this.false
  have hfield : levelField m p = fun t => ‖F t‖⁻¹ • F t := by
    funext t; simp only [levelField, F, hws]
  rw [hfield]
  refine ⟨(hW.continuous_curve.norm.inv₀ fun t =>
      norm_ne_zero_iff.2 (hF2 t).2).smul hW.continuous_curve, fun t => ?_, fun t => ?_,
      fun t => by simp [(hF2 t).1], fun j hj x a hx ha hhi hlo => ?_⟩
  · simp only [F, curve_periodic _ t]
  · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hF2 t).2)]
  rw [real_inner_smul_left]
  refine mul_pos (inv_pos.2 (norm_pos_iff.2 (hF2 _).2)) ?_
  have ej : cornerVelocity m p j a = (1 - a) • V (j + (m - 1)) + a • V j := by
    simp only [cornerVelocity, bend, V]; module
  rw [abs_le] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [div_eq_mul_inv, one_mul] at hx1 hx2
  have hxm : -1 ≤ (m : ℝ) * x ∧ (m : ℝ) * x ≤ 1 := by
    constructor
    · calc (-1 : ℝ) = m * -(m : ℝ)⁻¹ := by field_simp
        _ ≤ m * x := by gcongr
    · calc (m : ℝ) * x ≤ m * (m : ℝ)⁻¹ := by gcongr
        _ = 1 := by field_simp
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have e := hF ((j : ℤ) - 1) (1 + m * x) ⟨by linarith, by nlinarith⟩
    have hmod : (((j : ℤ) - 1) % m).toNat = (j + (m - 1)) % m := by
      have : ((j : ℤ) - 1) % m = ((j + (m - 1) : ℕ) : ℤ) % m := by
        rw [show ((j + (m - 1) : ℕ) : ℤ) = (j : ℤ) - 1 + m by omega, Int.add_emod_right]
      rw [this, ← Int.natCast_emod, Int.toNat_natCast]
    rw [hmod, show (((j : ℤ) - 1 : ℤ) + (1 + (m : ℝ) * x)) / m = uniformTime m j + x by
      simp only [uniformTime]; push_cast; field_simp; ring] at e
    rw [e, ej, hlo hx0, sub_zero, one_smul, zero_smul, add_zero,
      show V (j + (m - 1)) = V ((j + (m - 1)) % m) by simp [hV]]
    exact hpos _ (Nat.mod_lt _ hm) _ ⟨by linarith, by nlinarith⟩
  · have e := hF j 0 ⟨le_rfl, zero_le_one⟩
    rw [show ((j : ℤ) % m).toNat = j by
        rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hj],
      show (((j : ℤ) : ℝ) + 0) / m = uniformTime m j by simp [uniformTime], sub_zero,
      one_smul, zero_smul, add_zero] at e
    rw [add_zero, e, ej, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases ha.1.eq_or_lt with rfl | ha0
    · simpa using (hnext j hj).2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) (hnext j hj).2.le)
        (mul_pos ha0 (hnext j hj).1)
  · have e := hF j (m * x) ⟨by positivity, hxm.2⟩
    rw [show ((j : ℤ) % m).toNat = j by
        rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hj],
      show (((j : ℤ) : ℝ) + m * x) / m = uniformTime m j + x by
        simp only [uniformTime]; push_cast; field_simp] at e
    rw [e, ej, hhi hx0, sub_self, zero_smul, zero_add, one_smul]
    exact hpos _ hj _ ⟨by positivity, hxm.2⟩

end Canon.Polygon
