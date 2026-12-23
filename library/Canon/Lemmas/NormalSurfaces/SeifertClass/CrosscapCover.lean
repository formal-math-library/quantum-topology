/-
The band model covers a non-orientable surface less discs.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapModel

/-!
# The bands and the core cover the surface less discs

The bands avoid the discs, and a point outside the discs that is off the core lies in the band of
a side or of a column.

## Main statements

* `NormalSurfaces.SeifertClass.Crosscap.bandFun_notMem_disc`: the bands avoid the discs.
* `NormalSurfaces.SeifertClass.Crosscap.core_union_iUnion_range_band`: the cover.
-/

open Real Set Metric Function Topology unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass.Crosscap

variable {g m : ℕ} {B : Type*} [TopologicalSpace B] {f : closedBall (0 : ℂ) 1 → B}

variable (hg : 0 < g) (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)

include hg hfib

omit hg hfib [TopologicalSpace B] in
/-- A point of the disc of a hole, in coordinates. -/
theorem apply_holeDisc_castSucc (k : Fin m) (v : EuclideanSpace ℝ (Fin 2)) :
    f (holeDisc g m k.castSucc v) =
      f (point g (1 / 2 + holeRadius m * Surface.radialShrinkTo 2 v 0)
        (holeCentre m k + holeRadius m * Surface.radialShrinkTo 2 v 1)) := by
  rw [holeDisc, Fin.lastCases_castSucc]

omit hg hfib in
/-- The norm of a point of the central disc. -/
theorem norm_holeDisc_last (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(holeDisc g m (Fin.last m) v : ℂ)‖ = 1 / 4 * ‖Surface.radialShrinkTo 2 v‖ := by
  rw [holeDisc, Fin.lastCases_last]
  show ‖((1 / 4 : ℝ) : ℂ) * _‖ = _
  rw [norm_mul, Complex.norm_real, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (by norm_num)]

omit [TopologicalSpace B] in
/-- A point outside the central disc is not in its image. -/
theorem apply_point_notMem_central {r t : ℝ} (hr : r ∈ Icc (1 / 4 : ℝ) 1) :
    f (point g r t) ∉ (fun v => f (holeDisc g m (Fin.last m) v)) '' ball 0 1 := by
  rintro ⟨v, hv, e⟩
  have hw : ‖Surface.radialShrinkTo 2 v‖ < 1 :=
    (Surface.norm_radialShrinkTo_lt_one_iff (by norm_num) v).2 (mem_ball_zero_iff.1 hv)
  have h1 : ‖(holeDisc g m (Fin.last m) v : ℂ)‖ < 1 / 4 := by
    rw [norm_holeDisc_last]
    linarith
  have h2 := eq_of_apply_eq_of_norm_lt hg hfib (by linarith : ‖(_ : ℂ)‖ < 1) e
  rw [h2, norm_point ⟨by linarith [hr.1], hr.2⟩] at h1
  linarith [hr.1]

omit [TopologicalSpace B] in
/-- A point of the surface is in the disc of a hole exactly when it has coordinates inside the
circle of the hole. -/
theorem apply_point_mem_hole_iff (k : Fin m) {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) (2 * g)) :
    f (point g r t) ∈ (fun v => f (holeDisc g m k.castSucc v)) '' ball 0 1 ↔
      |r - 1 / 2| < chordHalf (holeRadius m) (t - holeCentre m k) := by
  obtain ⟨hρ, -⟩ := holeRadius_bounds m
  rw [← sq_add_sq_lt_iff]
  have hsq : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := fun w => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  constructor
  · rintro ⟨v, hv, e⟩
    simp only [apply_holeDisc_castSucc] at e
    obtain ⟨-, -, hr', ht'⟩ := holeCoord_bounds k v
    obtain ⟨rfl, rfl⟩ := eq_of_apply_point_eq_small hg hfib hr
      ⟨by linarith [hr'.1], hr'.2⟩ ht ht' e.symm
    have h1 : ‖Surface.radialShrinkTo 2 v‖ ^ 2 < 1 := by
      rw [pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      exact (Surface.norm_radialShrinkTo_lt_one_iff (by norm_num) v).2 (mem_ball_zero_iff.1 hv)
    rw [hsq] at h1
    rw [add_sub_cancel_left, add_sub_cancel_left]
    nlinarith [mul_lt_mul_of_pos_left h1 (pow_pos hρ 2)]
  · intro h
    have hw : (!₂[(r - 1 / 2) / holeRadius m, (t - holeCentre m k) / holeRadius m] :
        EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hsq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow]
      rw [← add_div, div_lt_one (by positivity)]
      exact h
    rw [← Surface.radialShrinkTo_image_ball (R := 2) (by norm_num)] at hw
    obtain ⟨v, hv, e⟩ := hw
    refine ⟨v, hv, ?_⟩
    simp only [apply_holeDisc_castSucc, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [mul_div_cancel₀ _ hρ.ne', mul_div_cancel₀ _ hρ.ne', add_sub_cancel, add_sub_cancel]

omit [TopologicalSpace B] in
/-- The bands avoid the discs. -/
theorem bandFun_notMem_disc (i : Fin g ⊕ Fin m) (p : I × I) (k : Fin (m + 1)) :
    bandFun f g m i p ∉ (fun v => f (holeDisc g m k v)) '' ball 0 1 := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  intro hk
  have hb := bandCoord_bounds (g := g) i p
  induction k using Fin.lastCases with
  | last => exact apply_point_notMem_central hg hfib hb hk
  | cast l =>
    rcases i with j | k
    · obtain ⟨v, hv, e⟩ := hk
      simp only [bandFun, apply_holeDisc_castSucc] at e
      obtain ⟨-, -, hr', ht'⟩ := holeCoord_bounds l v
      obtain ⟨h1, h2⟩ := exists_side_of_small hg ht'
      have hprop := bandProportion_bounds p
      rw [h2] at e
      obtain ⟨-, e', -⟩ := (apply_point_side_eq_iff hg hfib ⟨by linarith [hr'.1], hr'.2.le⟩
        ⟨by linarith [hb.1], hb.2⟩ h1
        ⟨by linarith [hprop.1], by linarith [hprop.2]⟩).1 e
      linarith [ht'.2, hprop.1]
    · have hp := columnParam_mem k p
      simp only [bandFun, bandCoord] at hk hb
      rw [apply_point_mem_hole_iff hg hfib l ⟨by linarith [hb.1], hb.2⟩
        (show columnParam m k p ∈ Icc (0 : ℝ) (2 * g) from
          ⟨hp.1.le, by linarith [hp.2]⟩)] at hk
      rcases eq_or_ne k l with rfl | hne
      · linarith [(abs_lt.1 hk).1, columnRadius_le k p]
      · have h1 := holeCentre_separated hne
        have h2 := abs_le.1 (columnParam_bounds k p)
        have h3 : holeRadius m ≤ |columnParam m k p - holeCentre m l| := by
          rcases abs_cases (holeCentre m k - holeCentre m l) with ⟨e, -⟩ | ⟨e, -⟩ <;>
            rw [le_abs]
          · left
            linarith
          · right
            linarith
        rw [(chordHalf_eq_zero_iff hρ.le).2 h3] at hk
        linarith [abs_nonneg (columnRadius m k p - 1 / 2)]

omit [TopologicalSpace B] hg hfib in
/-- A point outside the discs is outside the central circle. -/
theorem le_norm_of_notMem_discs {z : closedBall (0 : ℂ) 1}
    (hx : f z ∉ ⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1) : 1 / 4 ≤ ‖(z : ℂ)‖ := by
  by_contra hlt
  refine hx (mem_iUnion.2 ⟨Fin.last m, ?_⟩)
  have hw : Complex.orthonormalBasisOneI.repr (4 * (z : ℂ)) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, norm_mul]
    norm_num
    linarith
  rw [← Surface.radialShrinkTo_image_ball (R := 2) (by norm_num)] at hw
  obtain ⟨v, hv, e⟩ := hw
  refine ⟨v, hv, congrArg f (Subtype.ext ?_)⟩
  simp only [holeDisc, Fin.lastCases_last, e, LinearIsometryEquiv.symm_apply_apply]
  push_cast
  ring

omit [TopologicalSpace B] hfib in
/-- A point off the centre has coordinates. -/
theorem exists_point_eq {z : closedBall (0 : ℂ) 1} (hne : (z : ℂ) ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) (2 * g), z = point g ‖(z : ℂ)‖ t := by
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  set r := ‖(z : ℂ)‖ with hrdef
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective ⟨(z : ℂ) / r, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.2 hne)])⟩
  obtain ⟨θ, hθ, hθe⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos θ₀
  refine ⟨g * θ / π, ⟨by have := hθ.1; positivity, ?_⟩, Subtype.ext ?_⟩
  · rw [div_le_iff₀ pi_pos]
    nlinarith [hθ.2]
  · rw [coe_point ⟨norm_nonneg _, hz1⟩, show π * (g * θ / π) / g = θ by field_simp, ← hθe,
      hθ₀]
    exact (mul_div_cancel₀ _ hr0).symm

omit [TopologicalSpace B] in
/-- A point near a hole and below it, outside the discs, is in the column of the hole. -/
theorem mem_range_column {r t : ℝ} (hz : 1 / 4 ≤ r) (hz1 : r ≤ 1) (ht : t ∈ Icc (0 : ℝ) (2 * g))
    (hx : f (point g r t) ∉ ⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1) {k : Fin m}
    (hk1 : |t - holeCentre m k| < holeRadius m)
    (hk2 : r < 1 / 2 + chordHalf (holeRadius m) (t - holeCentre m k)) :
    f (point g r t) ∈ range (bandFun f g m (Sum.inr k)) := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  have hk3 : r ≤ 1 / 2 - chordHalf (holeRadius m) (t - holeCentre m k) := by
    by_contra hlt
    refine hx (mem_iUnion.2 ⟨k.castSucc, ?_⟩)
    rw [apply_point_mem_hole_iff hg hfib k ⟨by linarith, hz1⟩ ht, abs_lt]
    constructor <;> linarith
  set c := chordHalf (holeRadius m) (t - holeCentre m k) with hcdef
  have hc : 0 ≤ c ∧ c ≤ holeRadius m := chordHalf_bounds hρ.le _
  obtain ⟨ha, hb⟩ := abs_lt.1 hk1
  refine ⟨
    (⟨(r - 1 / 4) / (1 / 4 - c), div_nonneg (by linarith) (by linarith), by
        rw [div_le_one (by linarith)]; linarith⟩,
      ⟨((t - holeCentre m k) / holeRadius m + 1) / 2, by
        have : -1 ≤ (t - holeCentre m k) / holeRadius m := by
          rw [le_div_iff₀ hρ]; linarith
        linarith, by
        have : (t - holeCentre m k) / holeRadius m ≤ 1 := by
          rw [div_le_one hρ]; linarith
        linarith⟩), ?_⟩
  have hcp : ∀ s : I, ∀ u : I, (u : ℝ) = ((t - holeCentre m k) / holeRadius m + 1) / 2 →
      columnParam m k (s, u) = t := fun s u hu => by
    simp only [columnParam, hu]
    field_simp
    ring
  simp only [bandFun, bandCoord, columnRadius]
  rw [hcp _ _ rfl, ← hcdef]
  congr 2
  show 1 / 4 + (1 / 4 - c) * ((r - 1 / 4) / (1 / 4 - c)) = r
  rw [mul_div_cancel₀ _ (by linarith : (1 / 4 : ℝ) - c ≠ 0)]
  ring

omit [TopologicalSpace B] in
/-- A point away from the spokes is in the band of its letter. -/
theorem mem_range_side {r t : ℝ} (hz : 1 / 4 ≤ r) (hz1 : r ≤ 1) (ht : t ∈ Icc (0 : ℝ) (2 * g))
    (hsp : ∀ v : Fin (2 * g + 1), 1 / 4 < |t - (v : ℕ)|) :
    ∃ j, f (point g r t) ∈ range (bandFun f g m (Sum.inl j)) := by
  rcases exists_int_or_side ht with ⟨n, rfl⟩ | ⟨j, a, s, hs, rfl⟩
  · exfalso
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by exact_mod_cast ht.1)
    have hn' : n' ≤ 2 * g := by
      have := ht.2
      push_cast at this
      exact_mod_cast this
    have := hsp ⟨n', by omega⟩
    norm_num at this
  have hj := j.isLt
  have ha2 := a.isLt
  have h1 := hsp ⟨2 * (j : ℕ) + (a : ℕ), by omega⟩
  have h2 := hsp ⟨2 * (j : ℕ) + (a : ℕ) + 1, by omega⟩
  push_cast at h1 h2
  rw [show 2 * ((j : ℕ) : ℝ) + (a : ℕ) + s - (2 * ((j : ℕ) : ℝ) + (a : ℕ)) = s by ring,
    abs_of_pos hs.1] at h1
  rw [show 2 * ((j : ℕ) : ℝ) + (a : ℕ) + s - (2 * ((j : ℕ) : ℝ) + (a : ℕ) + 1) = s - 1 by
    ring, abs_of_neg (by linarith [hs.2])] at h2
  -- the first coordinate of the band
  obtain ⟨x, hx0, hx1⟩ : ∃ x : I, 1 - 3 / 4 * |2 * (x : ℝ) - 1| = r ∧
      (sideOf x = a ∨ r = 1) := by
    fin_cases a
    · refine ⟨⟨(r - 1 / 4) * (2 / 3), by linarith, by linarith⟩, ?_, Or.inl ?_⟩
      · rw [abs_of_nonpos (by simp only; linarith)]
        ring
      · simp only [sideOf, Fin.zero_eta, ite_eq_left_iff]
        intro hh
        linarith
    · by_cases hr1 : r = 1
      · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, by norm_num [hr1], Or.inr hr1⟩
      have hlt : r < 1 := lt_of_le_of_ne hz1 hr1
      refine ⟨⟨1 - (r - 1 / 4) * (2 / 3), by linarith, by linarith⟩, ?_, Or.inl ?_⟩
      · rw [abs_of_nonneg (by simp only; linarith)]
        ring
      · simp only [sideOf, Fin.mk_one, ite_eq_right_iff]
        intro hh
        linarith
  refine ⟨j.rev,
    (x, ⟨2 * (s - 1 / 4), by linarith, by linarith⟩), ?_⟩
  simp only [bandFun, bandCoord, bandRadius, bandProportion, Fin.rev_rev, hx0]
  rw [show 1 / 4 + 2 * (s - 1 / 4) / 2 = s by ring,
    apply_point_side_eq_iff hg hfib ⟨by linarith, hz1⟩ ⟨by linarith, hz1⟩ hs hs]
  exact ⟨rfl, rfl, rfl, hx1⟩

omit [TopologicalSpace B] in
/-- **The cover.**  The core and the bands make up the surface less the open discs. -/
theorem core_union_iUnion_range_band (hsurj : Surjective f) :
    core f g m ∪ ⋃ i, range (bandFun f g m i) =
      (⋃ k, (fun v => f (holeDisc g m k v)) '' ball 0 1)ᶜ := by
  obtain ⟨hρ, hρ'⟩ := holeRadius_bounds m
  apply subset_antisymm
  · intro x hx hx'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    rcases hx with ⟨⟨r, t⟩, ⟨⟨hr, ht⟩, -, hcol⟩, rfl⟩ | hx
    · simp only at hr ht hcol hk
      induction k using Fin.lastCases with
      | last => exact apply_point_notMem_central hg hfib hr hk
      | cast k =>
        rw [apply_point_mem_hole_iff hg hfib k ⟨by linarith [hr.1], hr.2⟩ ht, abs_lt] at hk
        rcases hcol k with h | h
        · rw [(chordHalf_eq_zero_iff hρ.le).2 h] at hk
          linarith
        · linarith
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
      exact bandFun_notMem_disc hg hfib i p k hk
  · intro x hx
    obtain ⟨z, rfl⟩ := hsurj x
    have hz := le_norm_of_notMem_discs hx
    have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    obtain ⟨t, ht, hzp⟩ := exists_point_eq hg (z := z) fun h0 => by simp [h0] at hz; linarith
    rw [hzp] at hx ⊢
    by_cases hsp : ∃ v : Fin (2 * g + 1), |t - (v : ℕ)| ≤ 1 / 4
    · by_cases hcol : ∀ k : Fin m, holeRadius m ≤ |t - holeCentre m k| ∨
          1 / 2 + chordHalf (holeRadius m) (t - holeCentre m k) ≤ ‖(z : ℂ)‖
      · exact Or.inl ⟨(_, t), ⟨⟨⟨hz, hz1⟩, ht⟩, hsp, hcol⟩, rfl⟩
      push Not at hcol
      obtain ⟨k, hk1, hk2⟩ := hcol
      exact Or.inr (mem_iUnion.2 ⟨_, mem_range_column hg hfib hz hz1 ht hx hk1 hk2⟩)
    · push Not at hsp
      obtain ⟨j, hj⟩ := mem_range_side hg hfib (m := m) hz hz1 ht hsp
      exact Or.inr (mem_iUnion.2 ⟨_, hj⟩)

end NormalSurfaces.SeifertClass.Crosscap
