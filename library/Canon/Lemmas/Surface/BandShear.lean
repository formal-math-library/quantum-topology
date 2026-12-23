/-
Crossed bands and lone bands give homeomorphic thickened surfaces.
-/
import Canon.Lemmas.Surface.LoneBandModel
import Canon.Lemmas.Topology.CylinderBall

/-!
# Crossed bands and lone bands, thickened

In the band model with `g + g` handles let the piece `A` be the disc with both bands of the first
`g` handles, of type `(g, 1, 0)`, and `B` the disc with the band `H` of every handle, of type
`(0, 2 g + 1, 0)`.  The products of `A` and `B` with an interval are homeomorphic: the feet of the
bands `H` are pushed down on the side of the solid cylinder and those of the bands `V` up, the
upper feet are turned until those of `V i` stand where the band `H` of the handle `g + i` has
its feet, and all feet are stretched again.

* `Surface.BandModel.isOfType_crossed`, `Surface.BandModel.isOfType_separate`: the two types.
* `Surface.BandModel.exists_homeomorph_crossed_separate`: the homeomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Real

noncomputable section

namespace Surface.BandModel

/-- The first `g` of `g + g` handles. -/
abbrev firstHandles (g : ℕ) : List (Fin (g + g)) := (List.finRange g).map (Fin.castAdd g)

/-- The disc with both bands of the first `g` handles has genus `g` and one boundary circle. -/
theorem isOfType_crossed {g : ℕ} (hg : 0 < g) :
    IsOfType ↥(partialCarrier (g + g) (firstHandles g)) g 1 0 := by
  have hd := isMarked_range_disc (Nat.add_pos_left hg g)
  rw [finRange_add, List.flatMap_append] at hd
  have h := isMarked_partialCarrier_append_rest (firstHandles g) []
    (((List.finRange g).map (Fin.natAdd g)).flatMap (rawArcs (g + g)))
    (by simpa using List.nodup_finRange g |>.map (Fin.castAdd_injective g g))
    (by simpa [partialCarrier_nil] using hd)
  simpa using h.isOfType

/-- The disc with the band `H` of each of the `g + g` handles is planar with `2 g + 1` boundary
circles. -/
theorem isOfType_separate {g : ℕ} (hg : 0 < g) :
    IsOfType ↥(mixedCarrier (g + g) [] (List.finRange (g + g))) 0 (2 * g + 1) 0 := by
  have h := LoneState.append (G := g + g) [] (List.finRange (g + g)) [] [] 0
    (by simpa using List.nodup_finRange (g + g)) (by simp)
    ⟨by simpa [mixedCarrier_nil, partialCarrier_nil] using
        isMarked_range_disc (Nat.add_pos_left hg g), by simp, by simp, by simp⟩
  simpa [two_mul] using h.outer.isOfType

/-- The handle of `B` to which a band of `A` goes. -/
def shearIndex (g : ℕ) : Fin g ⊕ Fin g → Fin (g + g) :=
  Sum.elim (Fin.natAdd g) (Fin.castAdd g)

/-- Every handle of `B` receives exactly one band of `A`. -/
theorem bijective_shearIndex (g : ℕ) : Bijective (shearIndex g) := by
  have h : shearIndex g = finSumFinEquiv ∘ Equiv.sumComm _ _ := by
    funext x
    cases x <;> simp [shearIndex]
  rw [h]
  exact finSumFinEquiv.bijective.comp (Equiv.bijective _)

/-- The angle about which a band of `A` is drawn. -/
def sourceMiddle (g : ℕ) : Fin g ⊕ Fin g → ℝ :=
  Sum.elim (fun i => step (g + g) * (8 * i + 9 / 2)) fun i => step (g + g) * (8 * i + 5 / 2)

/-- The angle about which the band of `B` corresponding to a band of `A` is drawn. -/
def targetMiddle (g : ℕ) (x : Fin g ⊕ Fin g) : ℝ :=
  step (g + g) * (8 * (shearIndex g x : ℕ) + 5 / 2)

/-- Where a band ends, its angle is the middle moved by a number of steps in `[3/2, 5/2]`. -/
theorem exists_bandAngle_eq (G : ℕ) {p : unitInterval × unitInterval}
    (hp : p.2 = 0 ∨ p.2 = 1) :
    ∃ a ∈ Icc (-5 / 2 : ℝ) (-3 / 2) ∪ Icc (3 / 2 : ℝ) (5 / 2),
      ∀ m, bandAngle G m p = m + a * step G := by
  rcases hp with h | h
  · refine ⟨-(3 / 2 + p.1), Or.inl ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, fun m => ?_⟩
    simp [bandAngle, h]
    ring
  · exact ⟨3 / 2 + p.1, Or.inr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩, fun m => by
      simp [bandAngle, h]⟩

/-- Where a band ends, its distance from the circle is zero. -/
theorem bandHeight_eq_zero (G : ℕ) {p : unitInterval × unitInterval}
    (hp : p.2 = 0 ∨ p.2 = 1) : bandHeight G p = 0 := by
  rcases hp with h | h <;> simp [bandHeight, h]

/-- The number `sin x` is at least `sin s` for `s ≤ x ≤ π - s`. -/
theorem sin_le_sin_of_mem_Icc {s x : ℝ} (hs : 0 ≤ s) (h : x ∈ Icc s (π - s)) : sin s ≤ sin x := by
  rcases le_total x (π / 2) with hx | hx
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx h.1
  · rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith [h.2])

/-- A function on the circle that is `-1` on the feet of the bands `H` of `A` and `1` on those of
the bands `V`. -/
def sourceLevel (g : ℕ) (u : Circle) : ℝ :=
  max (-1) (min 1 (-((((u : ℂ)) ^ (4 * g)).re + ((u : ℂ) ^ (4 * g)).im)))

/-- A function on the circle that is `-1` on the feet of the first half of the bands of `B` and
`1` on those of the second half. -/
def targetLevel (g : ℕ) (u : Circle) : ℝ :=
  max (-1) (min 1 (-((u : ℂ) * Complex.exp ((step (g + g) : ℂ) * Complex.I)).im /
    sin (step (g + g))))

/-- The level of a band: low for `H`, high for `V`. -/
def bandLevel (g : ℕ) : Fin g ⊕ Fin g → ℝ := Sum.elim (fun _ => 1) fun _ => -1

/-- The source level at the feet. -/
theorem sourceLevel_end {g : ℕ} (hg : 0 < g) (x : Fin g ⊕ Fin g)
    {p : unitInterval × unitInterval} (hp : p.2 = 0 ∨ p.2 = 1) :
    sourceLevel g (Circle.exp (bandAngle (g + g) (sourceMiddle g x) p)) = bandLevel g x := by
  obtain ⟨a, ha, he⟩ := exists_bandAngle_eq (g + g) hp
  rw [he]
  obtain ⟨φ, hφ, hcos, hsin⟩ : ∃ φ : ℝ, φ ∈ Icc 0 (π / 2) ∧
      cos (↑(4 * g) * (sourceMiddle g x + a * step (g + g))) = -bandLevel g x * cos φ ∧
        sin (↑(4 * g) * (sourceMiddle g x + a * step (g + g))) = -bandLevel g x * sin φ := by
    have hstep : (4 * g : ℝ) * step (g + g) = π / 2 := by
      have : (g : ℝ) ≠ 0 := by positivity
      rw [step]
      push_cast
      field_simp
      ring
    have hk : ∀ (i : ℕ) (b : ℝ), ↑(4 * g) * (step (g + g) * (8 * i + b) + a * step (g + g)) =
        π / 2 * (b + a) + (2 * i : ℕ) * (2 * π) := fun i b => by
      push_cast
      linear_combination (8 * (i : ℝ) + b + a) * hstep
    rcases x with i | i <;> simp only [sourceMiddle, bandLevel, Sum.elim_inl, Sum.elim_inr] <;>
      rw [hk, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
    · rcases ha with ha | ha
      · refine ⟨π / 2 * (9 / 2 + a) - π, ?_, ?_, ?_⟩
        · constructor <;> nlinarith [pi_pos, ha.1, ha.2]
        · rw [cos_sub_pi]; ring
        · rw [sin_sub_pi]; ring
      · refine ⟨π / 2 * (9 / 2 + a) - π - 2 * π, ?_, ?_, ?_⟩
        · constructor <;> nlinarith [pi_pos, ha.1, ha.2]
        · rw [cos_sub_two_pi, cos_sub_pi]; ring
        · rw [sin_sub_two_pi, sin_sub_pi]; ring
    · rcases ha with ha | ha
      · refine ⟨π / 2 * (5 / 2 + a), ?_, ?_, ?_⟩
        · constructor <;> nlinarith [pi_pos, ha.1, ha.2]
        · ring
        · ring
      · refine ⟨π / 2 * (5 / 2 + a) - 2 * π, ?_, ?_, ?_⟩
        · constructor <;> nlinarith [pi_pos, ha.1, ha.2]
        · rw [cos_sub_two_pi]; ring
        · rw [sin_sub_two_pi]; ring
  have hc := cos_nonneg_of_mem_Icc (show φ ∈ Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [hφ.1, pi_pos], hφ.2⟩)
  have hs := sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, pi_pos])
  have hge : 1 ≤ cos φ + sin φ := by
    nlinarith [sin_sq_add_cos_sq φ, mul_nonneg hc hs]
  rw [sourceLevel, Circle.coe_exp, ← Complex.exp_nat_mul,
    show ((4 * g : ℕ) : ℂ) * (((sourceMiddle g x + a * step (g + g) : ℝ) : ℂ) * Complex.I) =
      ((↑(4 * g) * (sourceMiddle g x + a * step (g + g)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin]
  rcases x with i | i <;> simp only [bandLevel, Sum.elim_inl, Sum.elim_inr]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- The target level at the feet. -/
theorem targetLevel_end {g : ℕ} (hg : 0 < g) (x : Fin g ⊕ Fin g)
    {p : unitInterval × unitInterval} (hp : p.2 = 0 ∨ p.2 = 1) :
    targetLevel g (Circle.exp (bandAngle (g + g) (targetMiddle g x) p)) = bandLevel g x := by
  obtain ⟨a, ha, he⟩ := exists_bandAngle_eq (g + g) hp
  rw [he]
  set s := step (g + g) with hs
  have hs0 : 0 < s := step_pos (Nat.add_pos_left hg g)
  have hsπ : 8 * (g : ℝ) * s = π := by
    have : (g : ℝ) ≠ 0 := by positivity
    rw [hs, step]
    push_cast
    field_simp
    ring
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hsin : 0 < sin s := sin_pos_of_pos_of_lt_pi hs0 (by nlinarith)
  obtain ⟨j, hj, hm⟩ : ∃ j : ℕ, j < g ∧ targetMiddle g x =
      s * (8 * j + 5 / 2) + π * ((bandLevel g x + 1) / 2) := by
    rcases x with i | i
    · refine ⟨i, i.2, ?_⟩
      simp only [targetMiddle, shearIndex, bandLevel, Sum.elim_inl, Fin.val_natAdd, ← hs]
      push_cast
      linear_combination hsπ
    · refine ⟨i, i.2, ?_⟩
      simp [targetMiddle, shearIndex, bandLevel, ← hs]
  have hj' : (j : ℝ) + 1 ≤ g := by exact_mod_cast hj
  have hy : s * (8 * j + 5 / 2) + a * s + s ∈ Icc s (π - s) := by
    rcases ha with ha | ha <;>
      constructor <;> nlinarith [ha.1, ha.2, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hle := sin_le_sin_of_mem_Icc hs0.le hy
  rw [targetLevel, Circle.coe_exp, ← hs, ← Complex.exp_add,
    show ((targetMiddle g x + a * s : ℝ) : ℂ) * Complex.I + (s : ℂ) * Complex.I =
      ((targetMiddle g x + a * s + s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, hm]
  rcases x with i | i <;> simp only [bandLevel, Sum.elim_inl, Sum.elim_inr]
  · rw [show s * (8 * j + 5 / 2) + π * ((1 + 1) / 2) + a * s + s =
      s * (8 * j + 5 / 2) + a * s + s + π by ring, sin_add_pi, neg_neg,
      min_eq_left ((one_le_div hsin).2 hle), max_eq_right (by norm_num)]
  · rw [show π * (((-1 : ℝ) + 1) / 2) = 0 by ring, add_zero, neg_div,
      min_eq_right (by linarith [(one_le_div hsin).2 hle]),
      max_eq_left (by linarith [(one_le_div hsin).2 hle])]

/-- The homeomorphism of the solid cylinder which carries the feet of `A`, thickened, onto those
of `B`. -/
theorem exists_cylinder_shear {g : ℕ} (hg : 0 < g) :
    ∃ Φ : closedBall (0 : ℂ × ℝ) 1 ≃ₜ closedBall (0 : ℂ × ℝ) 1,
      ∀ (x : Fin g ⊕ Fin g) (p : unitInterval × unitInterval), (p.2 = 0 ∨ p.2 = 1) →
        ∀ a : closedBall (0 : ℂ × ℝ) 1,
          (a : ℂ × ℝ).1 = (Circle.exp (bandAngle (g + g) (sourceMiddle g x) p) : ℂ) →
            (Φ a : ℂ × ℝ) =
              ((Circle.exp (bandAngle (g + g) (targetMiddle g x) p) : ℂ), (a : ℂ × ℝ).2) := by
  have hb : ∀ r : ℝ, |max (-1) (min 1 r)| ≤ 1 := fun r =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hc₁ : Continuous (sourceLevel g) := by unfold sourceLevel; fun_prop
  have hc₂ : Continuous (targetLevel g) := by unfold targetLevel; fun_prop
  obtain ⟨F, hF0, hF1, hF⟩ := CylinderBall.exists_level hc₁ fun u => hb _
  obtain ⟨T, hT0, hT1, hT⟩ := CylinderBall.exists_level hc₂ fun u => hb _
  obtain ⟨Sh, hSh2, hShlow, hShhigh⟩ :=
    CylinderBall.exists_shear (step (g + g) * (8 * g - 2))
  let ψ := (F.trans Sh).trans T.symm
  have hψ : ∀ x, T (ψ x) = Sh (F x) := fun x => T.apply_symm_apply _
  obtain ⟨Φ, hΦ⟩ := CylinderBall.exists_homeomorph ψ
    (fun x => by rw [← hT0, hψ, hSh2, hF0]) (fun x => by rw [← hT1, hψ, hSh2, hF1])
  refine ⟨Φ, fun x p hp a ha => ?_⟩
  have hz : |(a : ℂ × ℝ).2| ≤ 1 :=
    (norm_snd_le (a : ℂ × ℝ)).trans (mem_closedBall_zero_iff.1 a.2)
  set u := Circle.exp (bandAngle (g + g) (sourceMiddle g x) p) with hu
  set v := Circle.exp (bandAngle (g + g) (targetMiddle g x) p) with hv
  let z : Icc (-2 : ℝ) 2 :=
    ⟨(a : ℂ × ℝ).2, by constructor <;> linarith [(abs_le.1 hz).1, (abs_le.1 hz).2]⟩
  have hψuz : ψ (u, z) = (v, z) := by
    apply T.injective
    rw [hψ]
    obtain ⟨e1, e2⟩ := hF (u, z) hz
    obtain ⟨e3, e4⟩ := hT (v, z) hz
    rw [sourceLevel_end hg x hp] at e2
    rw [targetLevel_end hg x hp] at e4
    have hFT : (F (u, z)).2 = (T (v, z)).2 := Subtype.ext (e2.trans e4.symm)
    refine Prod.ext ?_ ((hSh2 _).trans hFT)
    rw [e3]
    have hz' := abs_le.1 hz
    rcases x with i | i <;> simp only [bandLevel, Sum.elim_inl, Sum.elim_inr] at e2
    · rw [hShhigh _ (by rw [e2]; linarith [hz'.1]), e1, hu, hv, ← Circle.exp_add]
      congr 1
      simp only [bandAngle, sourceMiddle, targetMiddle, shearIndex, Sum.elim_inl, Fin.val_natAdd]
      push_cast
      ring
    · rw [hShlow _ (by rw [e2]; linarith [hz'.2]), e1, hu, hv]
      simp [sourceMiddle, targetMiddle, shearIndex]
  have hpt : ∀ w : Circle, CylinderBall.point (w, z) = ((w : ℂ), (a : ℂ × ℝ).2) := fun w =>
    CylinderBall.point_of_abs_le (x := (w, z)) hz
  rw [hΦ (u, z) a (by rw [hpt]; exact Prod.ext ha rfl), hψuz, hpt]

/-- The thickened disc and bands, mapped into `(ℂ × ℝ) × ℝ` by a choice of the bands. -/
def thicken {g : ℕ} (b : Fin g ⊕ Fin g → C(unitInterval × unitInterval, ℂ × ℝ)) :
    closedBall (0 : ℂ × ℝ) 1 ⊕
        (Fin g ⊕ Fin g) × (unitInterval × unitInterval) × Icc (-1 : ℝ) 1 → (ℂ × ℝ) × ℝ :=
  Sum.elim (fun a => (((a : ℂ × ℝ).1, 0), (a : ℂ × ℝ).2)) fun q => (b q.1 q.2.1, q.2.2)

/-- The thickening is continuous. -/
theorem continuous_thicken {g : ℕ}
    (b : Fin g ⊕ Fin g → C(unitInterval × unitInterval, ℂ × ℝ)) : Continuous (thicken b) := by
  refine Continuous.sumElim (by fun_prop) ?_
  refine ((continuous_prod_of_discrete_left
    (f := fun q : (Fin g ⊕ Fin g) × (unitInterval × unitInterval) × Icc (-1 : ℝ) 1 =>
      (b q.1 q.2.1, (q.2.2 : ℝ)))).2 fun x => ?_)
  fun_prop

/-- The thickened disc and bands cover the product of their union with the interval. -/
theorem range_thicken {g : ℕ} (b : Fin g ⊕ Fin g → C(unitInterval × unitInterval, ℂ × ℝ)) :
    range (thicken b) = (range disc ∪ ⋃ x, range (b x)) ×ˢ Icc (-1 : ℝ) 1 := by
  ext y
  simp only [mem_range, mem_prod, mem_union, mem_iUnion]
  constructor
  · rintro ⟨a | ⟨x, p, z⟩, rfl⟩
    · have ha := mem_closedBall_zero_iff.1 a.2
      exact ⟨Or.inl ⟨⟨(a : ℂ × ℝ).1, mem_closedBall_zero_iff.2
        ((norm_fst_le (a : ℂ × ℝ)).trans ha)⟩, rfl⟩,
        abs_le.1 ((norm_snd_le (a : ℂ × ℝ)).trans ha)⟩
    · exact ⟨Or.inr ⟨x, p, rfl⟩, z.2⟩
  · rintro ⟨⟨w, hw⟩ | ⟨x, p, hp⟩, hz⟩
    · refine ⟨Sum.inl ⟨((w : ℂ), y.2), mem_closedBall_zero_iff.2 ?_⟩, Prod.ext hw rfl⟩
      rw [Prod.norm_def]
      exact max_le (mem_closedBall_zero_iff.1 w.2) (abs_le.2 hz)
    · exact ⟨Sum.inr (x, p, ⟨y.2, hz⟩), Prod.ext hp rfl⟩

/-- The band of `A` of a given index. -/
abbrev crossedBand (g : ℕ) (x : Fin g ⊕ Fin g) : C(unitInterval × unitInterval, ℂ × ℝ) :=
  loneBand g g (Sum.inl x)

/-- The band of `B` of a given index. -/
abbrev separateBand (g : ℕ) (x : Fin g ⊕ Fin g) : C(unitInterval × unitInterval, ℂ × ℝ) :=
  bandH (g + g) (shearIndex g x)

/-- Where a band ends it lies on the circle, at the angle of the band. -/
theorem crossedBand_end (g : ℕ) (x : Fin g ⊕ Fin g) {p : unitInterval × unitInterval}
    (hp : p.2 = 0 ∨ p.2 = 1) :
    crossedBand g x p = ((Circle.exp (bandAngle (g + g) (sourceMiddle g x) p) : ℂ), 0) := by
  rcases x with i | i
  · simp [crossedBand, loneBand, bandV, sourceMiddle, bandHeight_eq_zero _ hp]
  · simp [crossedBand, loneBand, bandH, sourceMiddle, bandHeight_eq_zero _ hp]

/-- Where a band of `B` ends it lies on the circle, at the angle of the band. -/
theorem separateBand_end (g : ℕ) (x : Fin g ⊕ Fin g) {p : unitInterval × unitInterval}
    (hp : p.2 = 0 ∨ p.2 = 1) :
    separateBand g x p = ((Circle.exp (bandAngle (g + g) (targetMiddle g x) p) : ℂ), 0) := by
  simp [bandH, targetMiddle, bandHeight_eq_zero _ hp]

/-- A band meets the disc exactly where it ends. -/
theorem apply_mem_range_disc_iff {b : C(unitInterval × unitInterval, ℂ × ℝ)}
    (hi : Injective b) (hd : range b ∩ range disc = b '' {p | p.2 = 0 ∨ p.2 = 1})
    (p : unitInterval × unitInterval) : b p ∈ range disc ↔ p.2 = 0 ∨ p.2 = 1 := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := hd.subset ⟨⟨p, rfl⟩, h⟩
    exact hi he ▸ hq
  · exact fun h => (hd.symm.subset ⟨p, h, rfl⟩).2

/-- The bands of `A` with the disc make up `A`. -/
theorem union_crossedBand (g : ℕ) :
    range disc ∪ ⋃ x, range (crossedBand g x) = partialCarrier (g + g) (firstHandles g) := by
  ext y
  simp only [partialCarrier, mem_union, mem_iUnion, List.mem_map, List.mem_finRange, true_and,
    exists_prop]
  constructor
  · rintro (h | ⟨i | i, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ⟨i, rfl⟩, Or.inr h⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, Or.inl h⟩
  · rintro (h | ⟨_, ⟨i, rfl⟩, h | h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Sum.inr i, h⟩
    · exact Or.inr ⟨Sum.inl i, h⟩

/-- The bands of `B` with the disc make up `B`. -/
theorem union_separateBand (g : ℕ) :
    range disc ∪ ⋃ x, range (separateBand g x) =
      mixedCarrier (g + g) [] (List.finRange (g + g)) := by
  rw [(bijective_shearIndex g).2.iUnion_comp fun j => range (bandH (g + g) j)]
  ext y
  simp [mixedCarrier, partialCarrier]

/-- A point of the disc times the interval, as a point of the thickened disc. -/
theorem fst_mem_range_disc (a : closedBall (0 : ℂ × ℝ) 1) :
    ((a : ℂ × ℝ).1, (0 : ℝ)) ∈ range disc :=
  ⟨⟨_, mem_closedBall_zero_iff.2
    ((norm_fst_le _).trans (mem_closedBall_zero_iff.1 a.2))⟩, rfl⟩

/-- A band meets the thickened disc of `A` exactly over the points where the corresponding band
meets that of `B`. -/
theorem thicken_inl_eq_inr_iff {g : ℕ} {Φ : closedBall (0 : ℂ × ℝ) 1 ≃ₜ closedBall (0 : ℂ × ℝ) 1}
    (hΦ : ∀ (x : Fin g ⊕ Fin g) (p : unitInterval × unitInterval), (p.2 = 0 ∨ p.2 = 1) →
      ∀ a : closedBall (0 : ℂ × ℝ) 1,
        (a : ℂ × ℝ).1 = (Circle.exp (bandAngle (g + g) (sourceMiddle g x) p) : ℂ) →
          (Φ a : ℂ × ℝ) =
            ((Circle.exp (bandAngle (g + g) (targetMiddle g x) p) : ℂ), (a : ℂ × ℝ).2))
    (a : closedBall (0 : ℂ × ℝ) 1) (x : Fin g ⊕ Fin g) (p : unitInterval × unitInterval)
    (z : Icc (-1 : ℝ) 1) :
    thicken (crossedBand g) (Sum.inl a) = thicken (crossedBand g) (Sum.inr (x, p, z)) ↔
      thicken (separateBand g) (Sum.inl (Φ a)) = thicken (separateBand g) (Sum.inr (x, p, z)) := by
  simp only [thicken, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hp := (apply_mem_range_disc_iff (injective_loneBand g g _)
      (range_loneBand_inter_range_disc g g _) p).1 (h1 ▸ fst_mem_range_disc a)
    rw [crossedBand_end g x hp, Prod.mk.injEq] at h1
    rw [hΦ x p hp a h1.1, separateBand_end g x hp]
    exact ⟨rfl, h2⟩
  · rintro ⟨h1, h2⟩
    have hp := (apply_mem_range_disc_iff (injective_bandH _ _)
      (range_bandH_inter_range_disc _ _) p).1 (h1 ▸ fst_mem_range_disc (Φ a))
    rw [separateBand_end g x hp, Prod.mk.injEq] at h1
    let a' : closedBall (0 : ℂ × ℝ) 1 :=
      ⟨((Circle.exp (bandAngle (g + g) (sourceMiddle g x) p) : ℂ), (z : ℝ)),
        mem_closedBall_zero_iff.2 (max_le (Circle.norm_coe _).le (abs_le.2 z.2))⟩
    have hf := hΦ x p hp a' rfl
    have ha : a = a' := Φ.injective (Subtype.ext (Prod.ext
      (h1.1.trans (congrArg Prod.fst hf).symm) (h2.trans (congrArg Prod.snd hf).symm)))
    rw [ha, crossedBand_end g x hp]
    exact ⟨rfl, rfl⟩

/-- Two points of bands of either family coincide together. -/
theorem band_eq_band_iff {g : ℕ} (x x' : Fin g ⊕ Fin g) (p p' : unitInterval × unitInterval) :
    crossedBand g x p = crossedBand g x' p' ↔ separateBand g x p = separateBand g x' p' := by
  constructor
  · intro h
    obtain rfl : x = x' := by
      by_contra hne
      exact disjoint_left.1 (disjoint_range_loneBand g g fun e => hne (Sum.inl_injective e))
        ⟨p, rfl⟩ ⟨p', h.symm⟩
    rw [injective_loneBand g g _ h]
  · intro h
    obtain rfl : x = x' := by
      by_contra hne
      exact disjoint_left.1 (disjoint_range_bandH _ fun e => hne ((bijective_shearIndex g).1 e))
        ⟨p, rfl⟩ ⟨p', h.symm⟩
    rw [injective_bandH _ _ h]

/-- **The thickened pieces are homeomorphic.** -/
theorem exists_homeomorph_crossed_separate {g : ℕ} (hg : 0 < g) :
    Nonempty (↥(partialCarrier (g + g) (firstHandles g) ×ˢ Icc (-1 : ℝ) 1) ≃ₜ
      ↥(mixedCarrier (g + g) [] (List.finRange (g + g)) ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨Φ, hΦ⟩ := exists_cylinder_shear hg
  have hA : range (thicken (crossedBand g)) =
      partialCarrier (g + g) (firstHandles g) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [range_thicken, union_crossedBand]
  have hB : range (thicken (separateBand g) ∘ Sum.map Φ id) =
      mixedCarrier (g + g) [] (List.finRange (g + g)) ×ˢ Icc (-1 : ℝ) 1 := by
    rw [(Sum.map_surjective.2 ⟨Φ.surjective, surjective_id⟩).range_comp, range_thicken,
      union_separateBand]
  have hA' : ∀ a, thicken (crossedBand g) a ∈
      partialCarrier (g + g) (firstHandles g) ×ˢ Icc (-1 : ℝ) 1 := fun a => hA.subset ⟨a, rfl⟩
  have hB' : ∀ a, (thicken (separateBand g) ∘ Sum.map Φ id) a ∈
      mixedCarrier (g + g) [] (List.finRange (g + g)) ×ˢ Icc (-1 : ℝ) 1 := fun a =>
    hB.subset ⟨a, rfl⟩
  obtain ⟨e, -⟩ := exists_homeomorph_of_apply_eq_iff
    ((continuous_thicken (crossedBand g)).subtype_mk hA')
    (((continuous_thicken (separateBand g)).comp
      (Φ.continuous.sumMap continuous_id)).subtype_mk hB')
    (fun y => (hA.symm.subset y.2).imp fun _ h => Subtype.ext h)
    (fun y => (hB.symm.subset y.2).imp fun _ h => Subtype.ext h) fun a b => by
    simp only [Subtype.mk.injEq, comp_apply]
    rcases a with a | ⟨x, p, z⟩ <;> rcases b with b | ⟨x', p', z'⟩ <;>
      simp only [Sum.map_inl, Sum.map_inr, id]
    · simp only [thicken, Sum.elim_inl, Prod.mk.injEq, and_true, ← Prod.ext_iff, ← Subtype.ext_iff,
        Φ.injective.eq_iff]
    · exact thicken_inl_eq_inr_iff hΦ a x' p' z'
    · rw [eq_comm, thicken_inl_eq_inr_iff hΦ b x p z, eq_comm]
    · simp only [thicken, Sum.elim_inr, Prod.mk.injEq]
      exact and_congr_left' (band_eq_band_iff x x' p p')
  exact ⟨e⟩

end Surface.BandModel
