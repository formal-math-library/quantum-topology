import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Floer.Grid.Link
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Straightening the link of a grid diagram

A homeomorphism of `ℝ³` carries the link of a grid diagram to straight segments between two skew
lines: one for each marking, from the point of its column on the upper line to the point of its
row on the lower one. A change of height turns the arcs over the columns and under the rows into
tents, a shear moves the tips of the tents to the two lines and a scaling straightens the markings.

## Main results

* `Canon.GridDiagram.straightening_image_link`
-/

noncomputable section

open Real Set

namespace Canon.GridDiagram

/-- The change of height that turns the smoothed arcs of a grid link into tents. -/
def tentHeight (z : ℝ) : ℝ :=
  2 * smoothTransition (arcsin z / π) - 2 * smoothTransition (-(arcsin z / π)) +
    (max (z - 1) 0 + min (z + 1) 0)

theorem continuous_tentHeight : Continuous tentHeight := by
  have h := smoothTransition.continuous
  have h1 : Continuous fun z => arcsin z / π := continuous_arcsin.div_const π
  unfold tentHeight
  fun_prop

theorem strictMono_tentHeight : StrictMono tentHeight := by
  intro a b hab
  have harc : arcsin a / π ≤ arcsin b / π :=
    div_le_div_of_nonneg_right (monotone_arcsin hab.le) pi_pos.le
  have h1 := smoothTransition.monotone harc
  have h2 := smoothTransition.monotone (neg_le_neg harc)
  have h3 : max (a - 1) 0 ≤ max (b - 1) 0 := max_le_max (by linarith) le_rfl
  have h4 : min (a + 1) 0 ≤ min (b + 1) 0 := min_le_min (by linarith) le_rfl
  simp only [tentHeight]
  by_cases hout : 1 < b ∨ a < -1
  · rcases hout with hb | ha
    · have : max (a - 1) 0 < max (b - 1) 0 := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ b - 1)]
        exact max_lt (by linarith) (by linarith)
      linarith
    · have : min (a + 1) 0 < min (b + 1) 0 := by
        rw [min_eq_left (by linarith : a + 1 ≤ 0)]
        exact lt_min (by linarith) (by linarith)
      linarith
  push Not at hout
  obtain ⟨hb, ha⟩ := hout
  have hlt : arcsin a / π < arcsin b / π := div_lt_div_of_pos_right
    (strictMonoOn_arcsin ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab) pi_pos
  have hbd : ∀ z, |arcsin z / π| ≤ 1 := fun z => by
    rw [abs_div, abs_of_pos pi_pos, div_le_one pi_pos, abs_le]
    constructor <;> linarith [arcsin_le_pi_div_two z, neg_pi_div_two_le_arcsin z, pi_pos]
  rcases le_or_gt (arcsin b / π) 0 with hb0 | hb0
  · have := smoothTransition_strictMonoOn ⟨by linarith, (neg_le.1 (abs_le.1 (hbd b)).1)⟩
      ⟨by linarith, (neg_le.1 (abs_le.1 (hbd a)).1)⟩ (neg_lt_neg hlt)
    linarith
  · rcases le_or_gt (arcsin a / π) 0 with ha0 | ha0
    · have := smoothTransition.pos_of_pos hb0
      rw [smoothTransition.zero_of_nonpos ha0]
      linarith
    · have := smoothTransition_strictMonoOn ⟨ha0.le, (abs_le.1 (hbd a)).2⟩
        ⟨hb0.le, (abs_le.1 (hbd b)).2⟩ hlt
      linarith

theorem surjective_tentHeight : Function.Surjective tentHeight := by
  intro y
  have hB : ∀ z, |tentHeight z - (max (z - 1) 0 + min (z + 1) 0)| ≤ 4 := fun z => by
    simp only [tentHeight, add_sub_cancel_right]
    rw [abs_le]
    constructor <;>
      linarith [smoothTransition.nonneg (arcsin z / π), smoothTransition.le_one (arcsin z / π),
        smoothTransition.nonneg (-(arcsin z / π)), smoothTransition.le_one (-(arcsin z / π))]
  set R := |y| + 6
  have hR : 0 ≤ |y| := abs_nonneg y
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show -R ≤ R by simp only [R]; linarith)
    continuous_tentHeight.continuousOn
    (show y ∈ Icc (tentHeight (-R)) (tentHeight R) by
      have h1 := abs_le.1 (hB R)
      have h2 := abs_le.1 (hB (-R))
      rw [max_eq_left (by simp only [R]; linarith), min_eq_right (by simp only [R]; linarith)] at h1
      rw [max_eq_right (by simp only [R]; linarith), min_eq_left (by simp only [R]; linarith)] at h2
      exact ⟨by simp only [R] at h2 ⊢; linarith [neg_abs_le y],
        by simp only [R] at h1 ⊢; linarith [le_abs_self y]⟩)
  exact ⟨z, hz⟩

/-- The change of height as a homeomorphism. -/
def tentHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_tentHeight.orderIsoOfSurjective _ surjective_tentHeight).toHomeomorph

/-- Along half a turn the height is that of a tent in the time run. -/
theorem tentHeight_sin {f : ℝ} (hf : f ∈ Icc (0 : ℝ) (1 / 2)) :
    tentHeight (sin (2 * π * f)) =
      2 * min (smoothTransition (2 * f)) (1 - smoothTransition (2 * f)) := by
  obtain ⟨h0, h1⟩ := hf
  have hs0 : 0 ≤ sin (2 * π * f) :=
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two_pi_pos.le h0) (by nlinarith [pi_pos])
  have hs1 := sin_le_one (2 * π * f)
  rw [tentHeight, max_eq_right (by linarith), min_eq_right (by linarith)]
  rcases le_or_gt f (1 / 4) with hf | hf
  · rw [arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      show 2 * π * f / π = 2 * f by field_simp, smoothTransition.zero_of_nonpos (x := -(2 * f))
        (by linarith), min_eq_left]
    · ring
    · have := smoothTransition.monotone (show 2 * f ≤ 1 / 2 by linarith)
      rw [smoothTransition_half] at this
      linarith
  · rw [← sin_pi_sub, arcsin_sin (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      show (π - 2 * π * f) / π = 1 - 2 * f by field_simp, smoothTransition_one_sub,
      smoothTransition.zero_of_nonpos (x := -(1 - 2 * f)) (by linarith), min_eq_right]
    · ring
    · have := smoothTransition.monotone (show 1 / 2 ≤ 2 * f by linarith)
      rw [smoothTransition_half] at this
      linarith

/-- The change of height is odd. -/
theorem tentHeight_neg (z : ℝ) : tentHeight (-z) = -tentHeight z := by
  simp only [tentHeight, arcsin_neg, neg_div, neg_neg]
  rw [show -z - 1 = -(z + 1) by ring, show -z + 1 = -(z - 1) by ring, ← neg_zero,
    max_neg_neg, min_neg_neg, neg_zero]
  ring

/-- A height cut off to the unit interval. -/
def unitClamp (z : ℝ) : ℝ := max 0 (min z 1)

theorem continuous_unitClamp : Continuous unitClamp :=
  continuous_const.max (continuous_id.min continuous_const)

variable {n : ℕ}

/-- The function on the line with the given values at the columns, linear between them. -/
def columnSpread (c : Fin n → ℝ) (x : ℝ) : ℝ := ∑ k, c k * max 0 (1 - |x - (k : ℝ)|)

theorem continuous_columnSpread (c : Fin n → ℝ) : Continuous (columnSpread c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs))

theorem columnSpread_apply (c : Fin n → ℝ) (i : Fin n) : columnSpread c i = c i := by
  rw [columnSpread, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have h : (1 : ℝ) ≤ |(i : ℝ) - k| := by
      have h' : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (k : ℕ)| :=
        Int.one_le_abs (sub_ne_zero.2 fun h => hk (Fin.ext (by exact_mod_cast h.symm)))
      exact_mod_cast h'
    rw [max_eq_left (by linarith), mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

variable (G : GridDiagram n)

/-- The middle of the segment of a column. -/
def columnMiddle (i : Fin n) : ℝ := ((G.X i : ℝ) + G.O i) / 2

/-- The middle of the segment of a row. -/
def rowMiddle (j : Fin n) : ℝ := ((G.O.symm j : ℝ) + G.X.symm j) / 2

/-- The straightening of the link of a grid diagram. -/
def straighten (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p 0 - columnSpread G.rowMiddle (p 1) * unitClamp (-tentHeight (p 2))) *
      ((1 + unitClamp (tentHeight (p 2))) / 2),
    (p 1 - columnSpread G.columnMiddle (p 0) * unitClamp (tentHeight (p 2))) *
      ((1 + unitClamp (-tentHeight (p 2))) / 2),
    tentHeight (p 2)]

/-- The inverse of the straightening. -/
def unstraighten (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let x := p 0 / ((1 + unitClamp (p 2)) / 2)
  let y := p 1 / ((1 + unitClamp (-p 2)) / 2)
  !₂[x + columnSpread G.rowMiddle y * unitClamp (-p 2),
    y + columnSpread G.columnMiddle x * unitClamp (p 2), tentHomeomorph.symm (p 2)]

/-- The straightening as a homeomorphism. -/
def straightening : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := G.straighten
  invFun := G.unstraighten
  left_inv p := by
    have hpos : ∀ z, (1 + unitClamp z) / 2 ≠ 0 := fun z => by
      have : 0 ≤ unitClamp z := le_max_left _ _
      positivity
    have hsymm : tentHomeomorph.symm (tentHeight (p 2)) = p 2 :=
      tentHomeomorph.symm_apply_apply _
    rcases le_total (tentHeight (p 2)) 0 with h | h
    · have h0 : unitClamp (tentHeight (p 2)) = 0 := max_eq_left ((min_le_left _ _).trans h)
      ext k
      fin_cases k <;> simp [straighten, unstraighten, mul_div_cancel_right₀ _ (hpos _), h0, hsymm]
    · have h0 : unitClamp (-tentHeight (p 2)) = 0 :=
        max_eq_left ((min_le_left _ _).trans (by linarith))
      ext k
      fin_cases k <;> simp [straighten, unstraighten, mul_div_cancel_right₀ _ (hpos _), h0, hsymm]
  right_inv p := by
    have hpos : ∀ z, (1 + unitClamp z) / 2 ≠ 0 := fun z => by
      have : 0 ≤ unitClamp z := le_max_left _ _
      positivity
    have hsymm : tentHeight (tentHomeomorph.symm (p 2)) = p 2 :=
      tentHomeomorph.apply_symm_apply _
    rcases le_total (p 2) 0 with h | h
    · have h0 : unitClamp (p 2) = 0 := max_eq_left ((min_le_left _ _).trans h)
      ext k
      fin_cases k <;> simp [straighten, unstraighten, div_mul_cancel₀ _ (hpos _), h0, hsymm]
    · have h0 : unitClamp (-p 2) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
      ext k
      fin_cases k <;> simp [straighten, unstraighten, div_mul_cancel₀ _ (hpos _), h0, hsymm]
  continuous_toFun := by
    have h1 := continuous_tentHeight
    have h2 := continuous_unitClamp
    have h3 := continuous_columnSpread G.rowMiddle
    have h4 := continuous_columnSpread G.columnMiddle
    unfold straighten
    fun_prop
  continuous_invFun := by
    have h1 : Continuous fun z => tentHomeomorph.symm z := tentHomeomorph.symm.continuous
    have h2 := continuous_unitClamp
    have h5 : ∀ z, (1 + unitClamp z) / 2 ≠ 0 := fun z => by
      have : 0 ≤ unitClamp z := le_max_left _ _
      positivity
    have hx : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 / ((1 + unitClamp (p 2)) / 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => h5 _
    have hy : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 / ((1 + unitClamp (-p 2)) / 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => h5 _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp
    · exact hx.add (((continuous_columnSpread G.rowMiddle).comp hy).mul (by fun_prop))
    · exact hy.add (((continuous_columnSpread G.columnMiddle).comp hx).mul (by fun_prop))
    · fun_prop

/-- The point at the parameter `s` of the segment of the marking in column `i` and row `j`. -/
def markPoint (i j : Fin n) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - s) * (i : ℝ), s * (j : ℝ), 1 - 2 * s]

/-- The upper half of a unit of time goes to the segments of the markings of its column. -/
theorem straighten_strand_upper (i : Fin n) {f : ℝ} (hf : f ∈ Icc (0 : ℝ) (1 / 2)) :
    G.straighten (G.strand i f) =
      if smoothTransition (2 * f) ≤ 1 / 2 then
        markPoint i (G.X i) (1 / 2 - smoothTransition (2 * f))
      else markPoint i (G.O i) (smoothTransition (2 * f) - 1 / 2) := by
  have hfl : ⌊f⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hf.1, by linarith [hf.2]⟩
  have h := smoothTransition.zero_of_nonpos (show 2 * f - 1 ≤ 0 by linarith [hf.2])
  have hv0 := smoothTransition.nonneg (2 * f)
  have hv1 := smoothTransition.le_one (2 * f)
  have hs : G.strand i f = !₂[(i : ℝ),
      (G.X i : ℝ) + ((G.O i : ℝ) - G.X i) * smoothTransition (2 * f), sin (2 * π * f)] := by
    ext k
    fin_cases k <;> simp [strand, columnAt, hfl, Int.fract, h]
  rw [hs]
  have hz := tentHeight_sin hf
  set v := smoothTransition (2 * f)
  split_ifs with hv
  · rw [min_eq_left (by linarith)] at hz
    have hc : unitClamp (2 * v) = 2 * v := by
      rw [unitClamp, min_eq_left (by linarith), max_eq_right (by linarith)]
    have hc' : unitClamp (-(2 * v)) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
    ext k
    fin_cases k <;> simp [straighten, markPoint, hz, hc, hc', columnSpread_apply, columnMiddle] <;>
      ring
  · push Not at hv
    rw [min_eq_right (by linarith)] at hz
    have hc : unitClamp (2 * (1 - v)) = 2 * (1 - v) := by
      rw [unitClamp, min_eq_left (by linarith), max_eq_right (by linarith)]
    have hc' : unitClamp (-(2 * (1 - v))) = 0 :=
      max_eq_left ((min_le_left _ _).trans (by linarith))
    ext k
    fin_cases k <;> simp [straighten, markPoint, hz, hc, hc', columnSpread_apply, columnMiddle] <;>
      ring

/-- The lower half of a unit of time goes to the segments of the markings of its row. -/
theorem straighten_strand_lower (i : Fin n) {f : ℝ} (hf : f ∈ Ico (1 / 2 : ℝ) 1) :
    G.straighten (G.strand i f) =
      if smoothTransition (2 * f - 1) ≤ 1 / 2 then
        markPoint i (G.O i) (1 / 2 + smoothTransition (2 * f - 1))
      else markPoint (G.componentPerm i) (G.O i) (3 / 2 - smoothTransition (2 * f - 1)) := by
  have hfl : ⌊f⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hf.1], hf.2⟩
  have h := smoothTransition.one_of_one_le (show 1 ≤ 2 * f by linarith [hf.1])
  have hf' : f - 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hf.1], by linarith [hf.2]⟩
  have hv0 := smoothTransition.nonneg (2 * f - 1)
  have hv1 := smoothTransition.le_one (2 * f - 1)
  have hsin : sin (2 * π * f) = -sin (2 * π * (f - 1 / 2)) := by
    rw [show 2 * π * f = 2 * π * (f - 1 / 2) + π by ring, sin_add_pi]
  have hs : G.strand i f = !₂[(i : ℝ) +
      ((G.componentPerm i : ℝ) - i) * smoothTransition (2 * f - 1), (G.O i : ℝ),
      sin (2 * π * f)] := by
    ext k
    fin_cases k <;> simp [strand, columnAt, hfl, Int.fract, h]
  have hrow : G.rowMiddle (G.O i) = ((i : ℝ) + G.componentPerm i) / 2 := by
    simp [rowMiddle, componentPerm]
  have hz : tentHeight (sin (2 * π * f)) =
      -(2 * min (smoothTransition (2 * f - 1)) (1 - smoothTransition (2 * f - 1))) := by
    rw [hsin, tentHeight_neg, tentHeight_sin hf', show 2 * (f - 1 / 2) = 2 * f - 1 by ring]
  rw [hs]
  set w := smoothTransition (2 * f - 1)
  split_ifs with hw
  · rw [min_eq_left (by linarith)] at hz
    have hc : unitClamp (2 * w) = 2 * w := by
      rw [unitClamp, min_eq_left (by linarith), max_eq_right (by linarith)]
    have hc' : unitClamp (-(2 * w)) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
    ext k
    fin_cases k <;> simp [straighten, markPoint, hz, hc, hc', columnSpread_apply, hrow] <;> ring
  · push Not at hw
    rw [min_eq_right (by linarith)] at hz
    have hc : unitClamp (2 * (1 - w)) = 2 * (1 - w) := by
      rw [unitClamp, min_eq_left (by linarith), max_eq_right (by linarith)]
    have hc' : unitClamp (-(2 * (1 - w))) = 0 :=
      max_eq_left ((min_le_left _ _).trans (by linarith))
    ext k
    fin_cases k <;> simp [straighten, markPoint, hz, hc, hc', columnSpread_apply, hrow] <;> ring

/-- The link is the union of the units of time of its columns. -/
theorem link_image_eq : G.link.image = ⋃ i, G.strand i '' Ico (0 : ℝ) 1 := by
  ext p
  constructor
  · intro hp
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
    set b := Quotient.out ((Fintype.equivFin G.Component).symm k)
    set s := Function.minimalPeriod G.componentPerm b * t
    refine mem_iUnion.2 ⟨G.columnAt b s, Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
    have hsin : sin (2 * π * Int.fract s) = sin (2 * π * s) := by
      rw [Int.fract, mul_sub, show 2 * π * (⌊s⌋ : ℝ) = ⌊s⌋ * (2 * π) by ring,
        sin_sub_int_mul_two_pi]
    show G.strand _ _ = G.strand b s
    simp [strand, columnAt, hsin]
  · intro hp
    obtain ⟨i, f, hf, rfl⟩ := mem_iUnion.1 hp
    set c := G.component i
    obtain ⟨m, hm⟩ := (G.component_eq_iff (i := Quotient.out c) (j := i)).1 (Quotient.out_eq c)
    refine mem_iUnion.2 ⟨Fintype.equivFin G.Component c,
      ((m : ℝ) + f) / Function.minimalPeriod G.componentPerm (Quotient.out c), ?_⟩
    show G.componentCurve _ _ = _
    have hfl : ⌊f⌋ = 0 := Int.floor_eq_zero_iff.2 hf
    have hsin : sin (2 * π * ((m : ℝ) + f)) = sin (2 * π * f) := by
      rw [mul_add, show 2 * π * (m : ℝ) = m * (2 * π) by ring, add_comm, sin_add_int_mul_two_pi]
    rw [componentCurve, Equiv.symm_apply_apply,
      mul_div_cancel₀ _ (by exact_mod_cast (G.minimalPeriod_pos _).ne')]
    simp [strand, columnAt, hfl, hsin, hm]

/-- **The straightened link.** It consists of the straight segments of the markings. -/
theorem straightening_image_link : G.straightening '' G.link.image =
    {p | ∃ (i j : Fin n) (s : ℝ), (j = G.X i ∨ j = G.O i) ∧ s ∈ Icc (0 : ℝ) 1 ∧
      p = markPoint i j s} := by
  rw [link_image_eq]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := mem_iUnion.1 hq
    show G.straighten _ ∈ _
    rcases le_or_gt f (1 / 2) with h | h
    · rw [G.straighten_strand_upper i ⟨hf.1, h⟩]
      have h0 := smoothTransition.nonneg (2 * f)
      have h1 := smoothTransition.le_one (2 * f)
      split_ifs with hv
      · exact ⟨i, _, _, .inl rfl, ⟨by linarith, by linarith⟩, rfl⟩
      · push Not at hv
        exact ⟨i, _, _, .inr rfl, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [G.straighten_strand_lower i ⟨h.le, hf.2⟩]
      have h0 := smoothTransition.nonneg (2 * f - 1)
      have h1 := smoothTransition.le_one (2 * f - 1)
      split_ifs with hw
      · exact ⟨i, _, _, .inr rfl, ⟨by linarith, by linarith⟩, rfl⟩
      · push Not at hw
        exact ⟨_, _, _, .inl (by simp [componentPerm]), ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨i, j, s, hj, hs, rfl⟩
    have hst : ∀ v ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, smoothTransition u = v := fun v hv => by
      simpa [smoothTransition.zero, smoothTransition.one] using
        intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
          (show v ∈ Icc (smoothTransition 0) (smoothTransition 1) by
            rwa [smoothTransition.zero, smoothTransition.one])
    -- the time at which a point of a marking is passed, in the upper or in the lower half
    have upper : ∀ v ∈ Icc (0 : ℝ) 1, ∃ f ∈ Ico (0 : ℝ) 1, G.straighten (G.strand i f) =
        if v ≤ 1 / 2 then markPoint i (G.X i) (1 / 2 - v) else markPoint i (G.O i) (v - 1 / 2) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := hst v hv
      refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [G.straighten_strand_upper i ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        show 2 * (u / 2) = u by ring]
    have lower : ∀ i' (w : ℝ), 0 ≤ w → w < 1 → ∃ f ∈ Ico (0 : ℝ) 1,
        G.straighten (G.strand i' f) = if w ≤ 1 / 2 then markPoint i' (G.O i') (1 / 2 + w)
          else markPoint (G.componentPerm i') (G.O i') (3 / 2 - w) := by
      intro i' w hw0 hw1
      obtain ⟨u, hu, rfl⟩ := hst w ⟨hw0, hw1.le⟩
      have hu1 : u < 1 := hu.2.lt_of_ne fun h => by simp [h] at hw1
      refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith⟩, ?_⟩
      rw [G.straighten_strand_lower i' ⟨by linarith [hu.1], by linarith⟩,
        show 2 * ((u + 1) / 2) - 1 = u by ring]
    have use : ∀ {i'} {f : ℝ}, f ∈ Ico (0 : ℝ) 1 → G.straighten (G.strand i' f) = markPoint i j s →
        markPoint i j s ∈ G.straightening '' ⋃ i, G.strand i '' Ico (0 : ℝ) 1 :=
      fun {i' f} hf he => ⟨_, mem_iUnion.2 ⟨i', f, hf, rfl⟩, he⟩
    rcases hj with rfl | rfl
    · rcases le_or_gt s (1 / 2) with h | h
      · obtain ⟨f, hf, he⟩ := upper (1 / 2 - s) ⟨by linarith, by linarith [hs.1]⟩
        rw [if_pos (by linarith [hs.1]), sub_sub_cancel] at he
        exact use hf he
      · rcases hs.2.eq_or_lt with rfl | h1
        · -- the lower end is passed at the middle of the row
          obtain ⟨f, hf, he⟩ := lower (G.componentPerm.symm i) (1 / 2) (by norm_num) (by norm_num)
          rw [if_pos le_rfl, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
            show G.O (G.componentPerm.symm i) = G.X i by simp [componentPerm]] at he
          refine use hf (he.trans ?_)
          ext k
          fin_cases k <;> simp [markPoint]
        · obtain ⟨f, hf, he⟩ := lower (G.componentPerm.symm i) (3 / 2 - s) (by linarith)
            (by linarith)
          rw [if_neg (by linarith), sub_sub_cancel, Equiv.apply_symm_apply,
            show G.O (G.componentPerm.symm i) = G.X i by simp [componentPerm]] at he
          exact use hf he
    · rcases le_or_gt s (1 / 2) with h | h
      · rcases hs.1.eq_or_lt with rfl | h0
        · obtain ⟨f, hf, he⟩ := upper (1 / 2) ⟨by norm_num, by norm_num⟩
          rw [if_pos le_rfl, sub_self] at he
          refine use hf (he.trans ?_)
          ext k
          fin_cases k <;> simp [markPoint]
        · obtain ⟨f, hf, he⟩ := upper (1 / 2 + s) ⟨by linarith, by linarith⟩
          rw [if_neg (by linarith), add_sub_cancel_left] at he
          exact use hf he
      · obtain ⟨f, hf, he⟩ := lower i (s - 1 / 2) (by linarith) (by linarith [hs.2])
        rw [if_pos (by linarith [hs.2]), add_sub_cancel] at he
        exact use hf he

end Canon.GridDiagram

end
