/-
A homeomorphism of the plane which bends a segment.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.ChordHull

/-!
# Bending a chord

The segment from `u` to `v` is pushed along the vector from its middle `q` to a point `z` beside
it, by a tent whose height is one at `q` and zero outside a kite with the corners `u`, `v` and two
points on the line through `q` and `z`.  The segment becomes the two segments through `z`.

* `NormalSurfaces.bend`: the homeomorphism.
* `NormalSurfaces.exists_of_bend_ne`: it moves only points inside the kite.
* `NormalSurfaces.image_bend_inter`: the image of the half beside the segment.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric
open scoped Topology

namespace NormalSurfaces

open ChordHull

variable {u v z x : E₂} {ε : ℝ}

/-- The coordinate along the segment, `-1 / 2` and `1 / 2` at its ends. -/
noncomputable def bendFirst (u v z x : E₂) : ℝ :=
  -side ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) z x / side u v z

/-- The coordinate towards the point, zero on the segment and one at the point. -/
noncomputable def bendSecond (u v z x : E₂) : ℝ := side u v x / side u v z

/-- The tent over the kite. -/
noncomputable def bendHeight (u v z : E₂) (ε : ℝ) (x : E₂) : ℝ :=
  max 0 (min (1 - |2 * bendFirst u v z x| - bendSecond u v z x / (1 + ε))
    (1 - |2 * bendFirst u v z x| + bendSecond u v z x / ε))

/-- The tent of the inverse map. -/
noncomputable def bendBackHeight (u v z : E₂) (ε : ℝ) (x : E₂) : ℝ :=
  max 0 (min ((1 - |2 * bendFirst u v z x| - bendSecond u v z x / (1 + ε)) * (1 + ε) / ε)
    ((1 - |2 * bendFirst u v z x| + bendSecond u v z x / ε) * ε / (1 + ε)))

/-- A point has its two coordinates. -/
theorem eq_add_bendFirst (h0 : side u v z ≠ 0) (x : E₂) :
    x = ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + bendFirst u v z x • (v - u) +
      bendSecond u v z x • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp only [bendFirst, bendSecond, side, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
    field_simp [show (v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0) ≠ 0 from h0] <;>
    ring

/-- Moving along the vector changes the second coordinate only. -/
theorem bendFirst_add (x : E₂) (t : ℝ) :
    bendFirst u v z (x + t • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))) = bendFirst u v z x := by
  simp only [bendFirst, side, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- Moving along the vector adds to the second coordinate. -/
theorem bendSecond_add (h0 : side u v z ≠ 0) (x : E₂) (t : ℝ) :
    bendSecond u v z (x + t • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))) =
      bendSecond u v z x + t := by
  rw [bendSecond, bendSecond, div_add' _ _ _ h0]
  congr 1
  simp only [side, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The two tents undo each other. -/
theorem bendHeight_inverse (hε : 0 < ε) (T y : ℝ) :
    max 0 (min ((T - (y + max 0 (min (T - y / (1 + ε)) (T + y / ε))) / (1 + ε)) * (1 + ε) / ε)
        ((T + (y + max 0 (min (T - y / (1 + ε)) (T + y / ε))) / ε) * ε / (1 + ε))) =
      max 0 (min (T - y / (1 + ε)) (T + y / ε)) ∧
    max 0 (min (T - (y - max 0 (min ((T - y / (1 + ε)) * (1 + ε) / ε)
          ((T + y / ε) * ε / (1 + ε)))) / (1 + ε))
        (T + (y - max 0 (min ((T - y / (1 + ε)) * (1 + ε) / ε)
          ((T + y / ε) * ε / (1 + ε)))) / ε)) =
      max 0 (min ((T - y / (1 + ε)) * (1 + ε) / ε) ((T + y / ε) * ε / (1 + ε))) := by
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have hA : ∀ y, (T - y / (1 + ε)) * (1 + ε) / ε = (T * (1 + ε) - y) / ε := fun y => by
    field_simp
  have hB : ∀ y, (T + y / ε) * ε / (1 + ε) = (T * ε + y) / (1 + ε) := fun y => by
    field_simp
  simp only [hA, hB]
  refine ⟨?_, ?_⟩
  · set a := max 0 (min (T - y / (1 + ε)) (T + y / ε)) with ha
    rcases le_total (min (T - y / (1 + ε)) (T + y / ε)) 0 with hm | hm
    · rw [max_eq_left hm] at ha
      rw [ha, add_zero]
      refine max_eq_left ?_
      rcases min_le_iff.1 hm with h | h
      · refine (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ hε.le)
        rw [sub_nonpos, le_div_iff₀ h1] at h
        linarith
      · refine (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ h1.le)
        have : T * ε + y ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos hε.le h
          rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
          linarith
        exact this
    · rw [max_eq_right hm] at ha
      have hpos : 0 ≤ a := ha ▸ hm
      rcases le_total y 0 with hy | hy
      · have hle : T + y / ε ≤ T - y / (1 + ε) := by
          have := div_nonpos_of_nonpos_of_nonneg hy hε.le
          have := div_nonpos_of_nonpos_of_nonneg hy h1.le
          linarith
        rw [min_eq_right hle] at ha
        rw [ha]
        have e : (T * ε + (y + (T + y / ε))) / (1 + ε) = T + y / ε := by field_simp; ring
        rw [e, min_eq_right, max_eq_right (ha ▸ hpos)]
        rw [le_div_iff₀ hε, add_mul, div_mul_cancel₀ _ hε.ne']
        have := div_nonpos_of_nonpos_of_nonneg hy hε.le
        nlinarith
      · have hle : T - y / (1 + ε) ≤ T + y / ε := by
          have := div_nonneg hy hε.le
          have := div_nonneg hy h1.le
          linarith
        rw [min_eq_left hle] at ha
        rw [ha]
        have e : (T * (1 + ε) - (y + (T - y / (1 + ε)))) / ε = T - y / (1 + ε) := by
          field_simp; ring
        rw [e, min_eq_left, max_eq_right (ha ▸ hpos)]
        rw [le_div_iff₀ h1, sub_mul, div_mul_cancel₀ _ h1.ne']
        have := div_nonneg hy h1.le
        have : y / (1 + ε) ≤ y := div_le_self hy (by linarith)
        nlinarith
  · set b := max 0 (min ((T * (1 + ε) - y) / ε) ((T * ε + y) / (1 + ε))) with hb
    rcases le_total (min ((T * (1 + ε) - y) / ε) ((T * ε + y) / (1 + ε))) 0 with hm | hm
    · rw [max_eq_left hm] at hb
      rw [hb, sub_zero]
      refine max_eq_left ?_
      rcases min_le_iff.1 hm with h | h
      · refine (min_le_left _ _).trans ?_
        rw [sub_nonpos, le_div_iff₀ h1]
        rw [div_le_iff₀ hε, zero_mul] at h
        linarith
      · refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ h1, zero_mul] at h
        have : (T + y / ε) * ε ≤ 0 := by rw [add_mul, div_mul_cancel₀ _ hε.ne']; linarith
        exact nonpos_of_mul_nonpos_left this hε
    · rw [max_eq_right hm] at hb
      have hpos : 0 ≤ b := hb ▸ hm
      rcases le_total y T with hy | hy
      · have hle : (T * ε + y) / (1 + ε) ≤ (T * (1 + ε) - y) / ε := by
          rw [div_le_div_iff₀ h1 hε]
          nlinarith
        rw [min_eq_right hle] at hb
        rw [hb]
        have e : T + (y - (T * ε + y) / (1 + ε)) / ε = (T * ε + y) / (1 + ε) := by
          field_simp; ring
        have hs : y - (T * ε + y) / (1 + ε) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ h1]
          nlinarith
        have := div_nonpos_of_nonpos_of_nonneg hs hε.le
        have := div_nonpos_of_nonpos_of_nonneg hs h1.le
        rw [min_eq_right (by linarith), e, max_eq_right (hb ▸ hpos)]
      · have hle : (T * (1 + ε) - y) / ε ≤ (T * ε + y) / (1 + ε) := by
          rw [div_le_div_iff₀ hε h1]
          nlinarith
        rw [min_eq_left hle] at hb
        rw [hb]
        have e : T - (y - (T * (1 + ε) - y) / ε) / (1 + ε) = (T * (1 + ε) - y) / ε := by
          field_simp; ring
        have hs : 0 ≤ y - (T * (1 + ε) - y) / ε := by
          rw [sub_nonneg, div_le_iff₀ hε]
          nlinarith
        have := div_nonneg hs hε.le
        have := div_nonneg hs h1.le
        rw [min_eq_left (by linarith), e, max_eq_right (hb ▸ hpos)]

/-- **The bend of the segment from `u` to `v` at `z`.** -/
noncomputable def bend (h0 : side u v z ≠ 0) (hε : 0 < ε) : E₂ ≃ₜ E₂ where
  toFun x := x + bendHeight u v z ε x • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))
  invFun x := x + (-bendBackHeight u v z ε x) • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))
  left_inv x := by
    show _ + (-bendBackHeight u v z ε _) • _ = x
    simp only [bendBackHeight, bendFirst_add, bendSecond_add h0]
    simp only [bendHeight]
    rw [(bendHeight_inverse hε _ _).1, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  right_inv x := by
    show _ + bendHeight u v z ε _ • _ = x
    simp only [bendHeight, bendFirst_add, bendSecond_add h0]
    simp only [bendBackHeight]
    rw [← sub_eq_add_neg, (bendHeight_inverse hε _ _).2, add_assoc, ← add_smul, neg_add_cancel,
      zero_smul, add_zero]
  continuous_toFun := by
    unfold bendHeight bendFirst bendSecond side
    fun_prop
  continuous_invFun := by
    unfold bendBackHeight bendFirst bendSecond side
    fun_prop

/-- The value of a bend. -/
theorem bend_apply (h0 : side u v z ≠ 0) (hε : 0 < ε) (x : E₂) :
    bend h0 hε x = x + bendHeight u v z ε x • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) := rfl

/-- A moved point lies between the middle of the segment and a point of the kite. -/
theorem exists_of_bend_ne (h0 : side u v z ≠ 0) (hε : 0 < ε) (hx : bend h0 hε x ≠ x) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ c ∈ convexHull ℝ ({u, v,
      ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) - ε • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)),
      ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + (1 + ε) • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))} :
        Set E₂), x = r • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + (1 - r) • c := by
  set q := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v with hq
  set s := bendFirst u v z x with hs
  set y := bendSecond u v z x with hy
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have hT : 0 < min (1 - |2 * s| - y / (1 + ε)) (1 - |2 * s| + y / ε) := by
    by_contra hle
    push Not at hle
    exact hx (by rw [bend_apply, bendHeight, max_eq_left hle, zero_smul, add_zero])
  obtain ⟨hT1, hT2⟩ := lt_min_iff.1 hT
  set wu := max (-(2 * s)) 0 with hwu
  set wv := max (2 * s) 0 with hwv
  set wp := max (y / (1 + ε)) 0 with hwp
  set wm := max (-(y / ε)) 0 with hwm
  have huv : wu + wv = |2 * s| := by
    rcases le_total 0 (2 * s) with h | h
    · rw [hwu, hwv, max_eq_right (neg_nonpos.2 h), max_eq_left h, abs_of_nonneg h, zero_add]
    · rw [hwu, hwv, max_eq_left (neg_nonneg.2 h), max_eq_right h, abs_of_nonpos h, add_zero]
  have hpm : wp + wm < 1 - |2 * s| ∧ wp * (1 + ε) - wm * ε = y := by
    rcases le_total 0 y with h | h
    · rw [hwp, hwm, max_eq_left (div_nonneg h h1.le),
        max_eq_right (neg_nonpos.2 (div_nonneg h hε.le)), div_mul_cancel₀ _ h1.ne']
      constructor <;> linarith
    · rw [hwp, hwm, max_eq_right (div_nonpos_of_nonpos_of_nonneg h h1.le),
        max_eq_left (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg h hε.le)), neg_mul,
        div_mul_cancel₀ _ hε.ne']
      constructor <;> linarith
  have hsuv : wv - wu = 2 * s := by
    rcases le_total 0 (2 * s) with h | h
    · rw [hwu, hwv, max_eq_right (neg_nonpos.2 h), max_eq_left h, sub_zero]
    · rw [hwu, hwv, max_eq_left (neg_nonneg.2 h), max_eq_right h, sub_neg_eq_add, zero_add]
  set S := wu + wv + wp + wm with hS
  have hx' : x = (1 - S) • q + (wu • u + wv • v + wp • (q + (1 + ε) • (z - q)) +
      wm • (q - ε • (z - q))) := by
    conv_lhs => rw [eq_add_bendFirst h0 x]
    rw [← hs, ← hy, ← hq]
    obtain ⟨-, hy'⟩ := hpm
    rw [← hy', show s = (wv - wu) / 2 by linarith, hS, hq]
    module
  rcases eq_or_lt_of_le (show 0 ≤ S from add_nonneg (add_nonneg (add_nonneg (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) with h | h
  · refine ⟨1, ⟨one_pos, le_rfl⟩, u, subset_convexHull ℝ _ (by simp), ?_⟩
    have hu0 : wu = 0 ∧ wv = 0 ∧ wp = 0 ∧ wm = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [le_max_right (-(2 * s)) (0 : ℝ), le_max_right (2 * s) (0 : ℝ),
          le_max_right (y / (1 + ε)) (0 : ℝ), le_max_right (-(y / ε)) (0 : ℝ)]
    rw [hx', hu0.1, hu0.2.1, hu0.2.2.1, hu0.2.2.2, ← h]
    simp
  · refine ⟨1 - S, ⟨by linarith [hpm.1], by linarith⟩,
      (wu / S) • u + (wv / S) • v + (wp / S) • (q + (1 + ε) • (z - q)) +
        (wm / S) • (q - ε • (z - q)), ?_, ?_⟩
    · have := (convex_convexHull ℝ
        ({u, v, q - ε • (z - q), q + (1 + ε) • (z - q)} : Set E₂)).sum_mem
        (t := (Finset.univ : Finset (Fin 4))) (w := ![wu / S, wv / S, wp / S, wm / S])
        (z := ![u, v, q + (1 + ε) • (z - q), q - ε • (z - q)])
        (fun i _ => by fin_cases i <;> exact div_nonneg (le_max_right _ _) h.le)
        (by simp [Fin.sum_univ_four, ← add_div]; exact div_self h.ne')
        (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
      simpa [Fin.sum_univ_four] using this
    · refine hx'.trans ?_
      rw [show 1 - (1 - S) = S by ring]
      simp only [smul_add S, smul_smul, mul_div_cancel₀ _ h.ne']

/-- A bend moves only points inside a convex set around the kite. -/
theorem mem_interior_of_bend_ne (h0 : side u v z ≠ 0) (hε : 0 < ε) {C : Set E₂} (hC : Convex ℝ C)
    (hu : u ∈ C) (hv : v ∈ C)
    (hm : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) - ε • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) ∈ C)
    (hp : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
      (1 + ε) • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) ∈ C)
    (hq : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ interior C) (hx : bend h0 hε x ≠ x) :
    x ∈ interior C := by
  obtain ⟨r, hr, c, hc, rfl⟩ := exists_of_bend_ne h0 hε hx
  exact hC.combo_interior_closure_mem_interior hq
    (subset_closure (convexHull_min (by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hu, hv, hm, hp⟩) hC hc)) hr.1
    (by linarith [hr.2]) (by ring)

/-- A bend keeps the sign of an affine function that is positive on the kite but at `u` and `v`. -/
theorem side_pos_of_bend_ne (h0 : side u v z ≠ 0) (hε : 0 < ε) {a b : E₂} (hu : 0 ≤ side a b u)
    (hv : 0 ≤ side a b v)
    (hm : 0 < side a b
      (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) - ε • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))))
    (hp : 0 < side a b (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) +
      (1 + ε) • (z - ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v))))
    (hq : 0 < side a b ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v)) (hx : bend h0 hε x ≠ x) :
    0 < side a b x := by
  obtain ⟨r, hr, c, hc, rfl⟩ := exists_of_bend_ne h0 hε hx
  have : 0 ≤ side a b c := convexHull_min
    (by simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hu, hv, hm.le, hp.le⟩)
    (convex_nonneg a b) hc
  rw [side_combo (by ring)]
  nlinarith [mul_pos hr.1 hq, hr.2]

/-- A bend that moves only points of a set carries the set onto itself. -/
theorem image_bend_eq_self {f : E₂ ≃ₜ E₂} {C : Set E₂} (h : ∀ x, f x ≠ x → x ∈ C) :
    f '' C = C := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact hn (by rwa [f.injective (not_not.1 fun e => hn (h _ e))])
  · refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
    by_contra hn
    have := not_not.1 (mt (h (f.symm x)) hn)
    rw [f.apply_symm_apply] at this
    exact hn (this ▸ hx)

/-- **A bend carries the half of a set beside its segment onto the part beside both segments
through `z`.**  The set holds no point behind `u` or behind `v`. -/
theorem image_bend_inter (h0 : 0 < side u v z) (hε : 0 < ε) {U : Set E₂}
    (hU : ∀ x, bend h0.ne' hε x ≠ x → x ∈ U)
    (hbu : ∀ α β : ℝ, α ≤ 0 → β ≤ 0 → α + β < 0 → u + α • (v - u) + β • (z - u) ∉ U)
    (hbv : ∀ α β : ℝ, α ≤ 0 → β ≤ 0 → α + β < 0 → v + α • (u - v) + β • (z - v) ∉ U) :
    bend h0.ne' hε '' (U ∩ {x | side u v x ≤ 0}) =
      U ∩ {x | side u z x ≤ 0 ∧ side z v x ≤ 0} ∧
    bend h0.ne' hε '' (U ∩ {x | side u v x < 0}) =
      U ∩ {x | side u z x < 0 ∧ side z v x < 0} := by
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have key : ∀ x, (side u v x ≤ 0 ↔ bendSecond u v z (bend h0.ne' hε x) ≤
      max 0 (1 - |2 * bendFirst u v z (bend h0.ne' hε x)|)) ∧
      (side u v x < 0 ↔ bendSecond u v z (bend h0.ne' hε x) <
        max 0 (1 - |2 * bendFirst u v z (bend h0.ne' hε x)|)) := by
    intro x
    rw [bend_apply, bendSecond_add h0.ne', bendFirst_add, bendHeight]
    set y := bendSecond u v z x with hy
    set T := 1 - |2 * bendFirst u v z x|
    have hle : side u v x ≤ 0 ↔ y ≤ 0 := by
      rw [hy, bendSecond, div_le_iff₀ h0, zero_mul]
    have hlt : side u v x < 0 ↔ y < 0 := by
      rw [hy, bendSecond, div_lt_iff₀ h0, zero_mul]
    rw [hle, hlt]
    rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
    · have : y + max 0 (min (T - y / (1 + ε)) (T + y / ε)) < max 0 T := by
        have h3 : y + max 0 (min (T - y / (1 + ε)) (T + y / ε)) ≤ y + max 0 T := by
          refine add_le_add le_rfl (max_le_max le_rfl ((min_le_right _ _).trans ?_))
          linarith [div_nonpos_of_nonpos_of_nonneg hy0.le hε.le]
        linarith
      simp only [hy0.le, hy0, this.le, this, and_self]
    · simp [hy0]
    · have : max 0 T < y + max 0 (min (T - y / (1 + ε)) (T + y / ε)) := by
        have hdiv : y / (1 + ε) < y := (div_lt_iff₀ h1).2 (by nlinarith)
        refine max_lt ?_ ?_
        · linarith [le_max_left (0 : ℝ) (min (T - y / (1 + ε)) (T + y / ε))]
        · have : T - y / (1 + ε) ≤ T + y / ε := by
            linarith [div_pos hy0 hε, div_pos hy0 h1]
          rw [min_eq_left this]
          linarith [le_max_right (0 : ℝ) (T - y / (1 + ε))]
      simp only [not_le.2 hy0, not_lt.2 hy0.le, not_le.2 this, not_lt.2 this.le, and_self]
  have hset : ∀ x ∈ U, (bendSecond u v z x ≤ max 0 (1 - |2 * bendFirst u v z x|) ↔
      side u z x ≤ 0 ∧ side z v x ≤ 0) ∧
      (bendSecond u v z x < max 0 (1 - |2 * bendFirst u v z x|) ↔
        side u z x < 0 ∧ side z v x < 0) := by
    intro x hx
    set y := bendSecond u v z x with hy
    set s := bendFirst u v z x with hs
    have e := eq_add_bendFirst h0.ne' x
    rw [← hy, ← hs] at e
    have e1 : side u z x = side u v z * (y - 1 - 2 * s) / 2 := by
      rw [e]; simp [side]; ring
    have e2 : side z v x = side u v z * (y - 1 + 2 * s) / 2 := by
      rw [e]; simp [side]; ring
    have hback : y ≤ 0 → 1 - |2 * s| ≤ y → 1 - |2 * s| < 0 → False := by
      intro hy0 hle hT
      rcases abs_cases (2 * s) with ⟨ha, -⟩ | ⟨ha, -⟩
      · refine hbv (-s + 1 / 2 - y / 2) y (by linarith) hy0 (by linarith) ?_
        convert hx using 1
        rw [e]; module
      · refine hbu (s + 1 / 2 - y / 2) y (by linarith) hy0 (by linarith) ?_
        convert hx using 1
        rw [e]; module
    have h4 : (side u z x ≤ 0 ∧ side z v x ≤ 0) ↔ y ≤ 1 - |2 * s| := by
      rw [e1, e2, div_le_iff₀ two_pos, div_le_iff₀ two_pos, zero_mul,
        le_sub_comm, abs_le]
      constructor
      · rintro ⟨ha, hb⟩
        have := nonpos_of_mul_nonpos_right ha h0
        have := nonpos_of_mul_nonpos_right hb h0
        constructor <;> linarith
      · rintro ⟨ha, hb⟩
        exact ⟨mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith),
          mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith)⟩
    have h5 : (side u z x < 0 ∧ side z v x < 0) ↔ y < 1 - |2 * s| := by
      rw [e1, e2, div_lt_iff₀ two_pos, div_lt_iff₀ two_pos, zero_mul,
        lt_sub_comm, abs_lt]
      constructor
      · rintro ⟨ha, hb⟩
        have := neg_of_mul_neg_right ha h0.le
        have := neg_of_mul_neg_right hb h0.le
        constructor <;> linarith
      · rintro ⟨ha, hb⟩
        exact ⟨mul_neg_of_pos_of_neg h0 (by linarith), mul_neg_of_pos_of_neg h0 (by linarith)⟩
    rw [h4, h5]
    refine ⟨⟨fun h => ?_, fun h => le_max_of_le_right h⟩,
      ⟨fun h => ?_, fun h => lt_max_of_lt_right h⟩⟩ <;> by_contra hne <;> push Not at hne
    · have hy0 := (le_max_iff.1 h).resolve_right (not_le.2 hne)
      exact hback hy0 hne.le (by linarith)
    · have hy0 := (lt_max_iff.1 h).resolve_right (not_lt.2 hne)
      exact hback hy0.le hne (by linarith)
  have hUim := image_bend_eq_self hU
  constructor <;> ext x <;> constructor
  · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
    have hm := hUim.subset (mem_image_of_mem _ hw)
    exact ⟨hm, (hset _ hm).1.1 ((key w).1.1 hwv)⟩
  · rintro ⟨hx, hxz⟩
    obtain ⟨w, hw, rfl⟩ := hUim.superset hx
    exact ⟨w, ⟨hw, (key w).1.2 ((hset _ hx).1.2 hxz)⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
    have hm := hUim.subset (mem_image_of_mem _ hw)
    exact ⟨hm, (hset _ hm).2.1 ((key w).2.1 hwv)⟩
  · rintro ⟨hx, hxz⟩
    obtain ⟨w, hw, rfl⟩ := hUim.superset hx
    exact ⟨w, ⟨hw, (key w).2.2 ((hset _ hx).2.2 hxz)⟩, rfl⟩

end NormalSurfaces
