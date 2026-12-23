import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSurface

/-!
# Positions of the points of the surface of a gluing pattern

The surface of a gluing pattern is cut along the cocores of its bands and laid out in the plane: a
point of the disc stays, a point of a band at height at most zero is put on the lower leg, prolonged
down to height `-2`, and any other on the upper one. The image is closed under moving up, and the
inverse is continuous on it.

## Main definitions

* `Canon.GluingPattern.position`: the position of a point.
* `Canon.GluingPattern.cocore`: the middle of a band.
* `Canon.GluingPattern.unfold`: the point with a given position.

## Main results

* `Canon.GluingPattern.injective_position`: positions determine points.
* `Canon.GluingPattern.continuousAt_position`: off the cocores the position is continuous.
* `Canon.GluingPattern.eventually_position_mem_union`: near a cocore it is near one of two places.
* `Canon.GluingPattern.add_mul_I_mem_range_position`: the image is closed under moving up.
* `Canon.GluingPattern.continuousOn_unfold`: the inverse is continuous on the image.
-/

open Set Topology Filter Complex

noncomputable section

namespace Canon

/-- Above height `-1` the column of a leg lies in the disc. -/
theorem mem_gluingDisc_of_column {n : ℕ} (k : Fin (2 * n)) {z : ℂ} (h₁ : 2 * (k : ℝ) < z.re)
    (h₂ : z.re < 2 * k + 1) (h₃ : -1 < z.im) : z ∈ gluingDisc n := by
  rcases lt_or_ge z.im 1 with h | h
  · exact Or.inr (mem_iUnion.2 ⟨k, ⟨h₁, h₂⟩, h₃, h⟩)
  · exact Or.inl (show 0 < z.im by linarith)

/-- The disc of a gluing pattern is closed under moving up. -/
theorem add_mul_I_mem_gluingDisc {n : ℕ} {z : ℂ} (hz : z ∈ gluingDisc n) {s : ℝ} (hs : 0 ≤ s) :
    z + s * I ∈ gluingDisc n := by
  rcases hz with h | h
  · refine Or.inl ?_
    simp only [mem_ofPred_eq] at h ⊢
    simp
    linarith
  · obtain ⟨k, ⟨h₁, h₂⟩, h₃, -⟩ := mem_iUnion.1 h
    exact mem_gluingDisc_of_column k (by simpa using h₁) (by simpa using h₂) (by simp; linarith)

theorem neg_one_lt_im_of_mem_gluingDisc {n : ℕ} {z : ℂ} (hz : z ∈ gluingDisc n) : -1 < z.im := by
  rcases hz with h | h
  · simp only [mem_ofPred_eq] at h
    linarith
  · obtain ⟨k, -, h₃, -⟩ := mem_iUnion.1 h
    exact h₃

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

theorem continuous_lowerEnd (i : Fin n) : Continuous (P.lowerEnd i) := by
  unfold lowerEnd
  fun_prop

theorem continuous_upperEnd (i : Fin n) : Continuous (P.upperEnd i) := by
  unfold upperEnd
  fun_prop

/-- The lower end is a half turn, so its own inverse. -/
theorem lowerEnd_lowerEnd (i : Fin n) (w : ℂ) : P.lowerEnd i (P.lowerEnd i w) = w := by
  simp [lowerEnd]
  ring

/-- The position of a point of a band. -/
def bandPosition (i : Fin n) (w : ℂ) : ℂ :=
  if w.im ≤ 0 then P.lowerEnd i w else P.upperEnd i w

/-- The position of a point: in the disc the point itself, in a band its place on the lower leg at
height at most zero, and else on the upper one. -/
def position : P.Surface → ℂ :=
  Quot.lift (Sum.elim (fun z => (z : ℂ)) fun p => P.bandPosition p.1 p.2) <| by
    rintro _ _ ⟨i, w, z, rfl, rfl, ⟨hw, hz⟩ | ⟨hw, hz⟩⟩
    · simp only [Sum.elim_inr, Sum.elim_inl, bandPosition, if_pos (show (w : ℂ).im ≤ 0 by linarith)]
      exact hz.symm
    · simp only [Sum.elim_inr, Sum.elim_inl, bandPosition,
        if_neg (show ¬(w : ℂ).im ≤ 0 by linarith)]
      exact hz.symm

@[simp]
theorem position_discMap (z : gluingDisc n) : P.position (P.discMap z) = z :=
  rfl

@[simp]
theorem position_bandMap (p : Fin n × handleBand) :
    P.position (P.bandMap p) = P.bandPosition p.1 p.2 :=
  rfl

theorem bandPosition_of_nonpos {i : Fin n} {w : ℂ} (h : w.im ≤ 0) :
    P.bandPosition i w = P.lowerEnd i w :=
  if_pos h

theorem bandPosition_of_pos {i : Fin n} {w : ℂ} (h : 0 < w.im) :
    P.bandPosition i w = P.upperEnd i w :=
  if_neg (not_le.2 h)

theorem injective_position : Function.Injective P.position := by
  have hdisc : ∀ (z : gluingDisc n) i (w : handleBand),
      P.position (P.discMap z) = P.position (P.bandMap (i, w)) →
        P.discMap z = P.bandMap (i, w) := fun z i w h => by
    rw [position_discMap, position_bandMap] at h
    have hz := neg_one_lt_im_of_mem_gluingDisc z.2
    refine ((P.bandMap_eq_discMap_iff).2 ?_).symm
    rcases le_or_gt (w : ℂ).im 0 with hw | hw
    · rw [P.bandPosition_of_nonpos hw] at h
      have := congrArg Complex.im h
      simp [lowerEnd] at this
      exact .inl ⟨by linarith, h⟩
    · rw [P.bandPosition_of_pos hw] at h
      have := congrArg Complex.im h
      simp [upperEnd] at this
      exact .inr ⟨by linarith, h⟩
  intro x y h
  rcases P.exists_discMap_or_bandMap x with ⟨a, rfl⟩ | ⟨i, v, rfl⟩ <;>
    rcases P.exists_discMap_or_bandMap y with ⟨b, rfl⟩ | ⟨j, w, rfl⟩
  · exact congrArg _ (Subtype.ext h)
  · exact hdisc a j w h
  · exact (hdisc b i v h.symm).symm
  · simp only [position_bandMap] at h
    have er := congrArg Complex.re h
    have := v.2.1.1
    have := v.2.1.2
    have := w.2.1.1
    have := w.2.1.2
    have hp : ∀ {p q : Fin n × Bool},
        (-1 : ℝ) < 2 * (P.place p : ℕ) - 2 * (P.place q : ℕ) →
        (2 * (P.place p : ℕ) - 2 * (P.place q : ℕ) : ℝ) < 1 → p = q :=
      fun h₁ h₂ => P.place_eq_of_abs_sub_lt (abs_lt.2 ⟨h₁, h₂⟩)
    rcases le_or_gt (v : ℂ).im 0 with hv | hv <;> rcases le_or_gt (w : ℂ).im 0 with hw | hw <;>
      first
      | rw [P.bandPosition_of_nonpos hv] at h er
      | rw [P.bandPosition_of_pos hv] at h er
    all_goals first
      | rw [P.bandPosition_of_nonpos hw] at h er
      | rw [P.bandPosition_of_pos hw] at h er
    all_goals simp [lowerEnd, upperEnd] at er
    · obtain rfl : i = j :=
        congrArg Prod.fst (hp (p := (i, false)) (q := (j, false)) (by linarith) (by linarith))
      have e := congrArg (P.lowerEnd i) h
      rw [lowerEnd_lowerEnd, lowerEnd_lowerEnd] at e
      rw [Subtype.ext e]
    · exact absurd (hp (p := (i, false)) (q := (j, true)) (by linarith) (by linarith)) (by simp)
    · exact absurd (hp (p := (i, true)) (q := (j, false)) (by linarith) (by linarith)) (by simp)
    · obtain rfl : i = j :=
        congrArg Prod.fst (hp (p := (i, true)) (q := (j, true)) (by linarith) (by linarith))
      simp [upperEnd] at h
      rw [Subtype.ext h]

/-- The cocore of a band: its points at height zero. -/
def cocore (i : Fin n) : Set P.Surface :=
  (fun w : handleBand => P.bandMap (i, w)) '' {w | (w : ℂ).im = 0}

/-- Off the cocores the position is continuous. -/
theorem continuousAt_position {x : P.Surface} (hx : ∀ i, x ∉ P.cocore i) :
    ContinuousAt P.position x := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact P.isOpenEmbedding_discMap.continuousAt_iff.1 continuous_subtype_val.continuousAt
  · refine (P.isOpenEmbedding_band i).continuousAt_iff.1 ?_
    have hw : (w : ℂ).im ≠ 0 := fun h => hx i ⟨w, h, rfl⟩
    show ContinuousAt (fun v : handleBand => P.bandPosition i v) w
    have hc : Continuous fun v : handleBand => (v : ℂ).im := by fun_prop
    rcases hw.lt_or_gt with h | h
    · exact ((P.continuous_lowerEnd i).comp continuous_subtype_val).continuousAt.congr
        (((isOpen_lt hc continuous_const).eventually_mem h).mono
          fun v hv => (P.bandPosition_of_nonpos (le_of_lt hv)).symm)
    · exact ((P.continuous_upperEnd i).comp continuous_subtype_val).continuousAt.congr
        (((isOpen_lt continuous_const hc).eventually_mem h).mono
          fun v hv => (P.bandPosition_of_pos hv).symm)

/-- Near a point of a band the position is near one of its places at the two ends. At a cocore
these are the bottom of the lower leg and the point below the upper leg. -/
theorem eventually_position_mem_union (i : Fin n) (w : handleBand)
    {U V : Set ℂ} (hU : U ∈ 𝓝 (P.lowerEnd i w)) (hV : V ∈ 𝓝 (P.upperEnd i w)) :
    ∀ᶠ y in 𝓝 (P.bandMap (i, w)), P.position y ∈ U ∪ V := by
  rw [← (P.isOpenEmbedding_band i).map_nhds_eq w]
  refine eventually_map.2 ?_
  have hl := (P.continuous_lowerEnd i).comp (continuous_subtype_val (p := (· ∈ handleBand)))
  have hu := (P.continuous_upperEnd i).comp (continuous_subtype_val (p := (· ∈ handleBand)))
  filter_upwards [hl.continuousAt.eventually_mem hU, hu.continuousAt.eventually_mem hV]
    with v hv hv'
  rcases le_or_gt (v : ℂ).im 0 with h | h
  · exact Or.inl (by simpa [P.bandPosition_of_nonpos h] using hv)
  · exact Or.inr (by simpa [P.bandPosition_of_pos h] using hv')

theorem neg_two_le_im_position (x : P.Surface) : -2 ≤ (P.position x).im := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rw [position_discMap]
    linarith [neg_one_lt_im_of_mem_gluingDisc z.2]
  · have := w.2.2.1
    rw [position_bandMap]
    rcases le_or_gt (w : ℂ).im 0 with h | h
    · simp [P.bandPosition_of_nonpos h, lowerEnd]
      linarith
    · simp [P.bandPosition_of_pos h, upperEnd]
      linarith

/-- Lifted by three, every position is in the upper half plane. -/
theorem im_position_add_pos (x : P.Surface) : 0 < (P.position x + 3 * I).im := by
  simp
  linarith [P.neg_two_le_im_position x]

/-- The image of the position is closed under moving up. -/
theorem add_mul_I_mem_range_position (x : P.Surface) {s : ℝ} (hs : 0 ≤ s) :
    P.position x + s * I ∈ range P.position := by
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact ⟨P.discMap ⟨_, add_mul_I_mem_gluingDisc z.2 hs⟩, rfl⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := w.2
  rw [position_bandMap]
  rcases le_or_gt (w : ℂ).im 0 with h | h
  · rw [P.bandPosition_of_nonpos h]
    rcases lt_or_ge (-2) ((w : ℂ).im - s) with hy | hy
    · refine ⟨P.bandMap (i, ⟨w - s * I, ⟨by simpa using h₁, by simpa using h₂⟩, by simpa using hy,
        by simp; linarith⟩), ?_⟩
      rw [position_bandMap, P.bandPosition_of_nonpos (by simp; linarith)]
      simp [lowerEnd]
      ring
    · exact ⟨P.discMap ⟨_, mem_gluingDisc_of_column (P.fst i) (by simp [lowerEnd]; linarith)
        (by simp [lowerEnd]; linarith) (by simp [lowerEnd]; linarith)⟩, rfl⟩
  · rw [P.bandPosition_of_pos h]
    rcases lt_or_ge ((w : ℂ).im + s) 2 with hy | hy
    · refine ⟨P.bandMap (i, ⟨w + s * I, ⟨by simpa using h₁, by simpa using h₂⟩, by simp; linarith,
        by simpa using hy⟩), ?_⟩
      rw [position_bandMap, P.bandPosition_of_pos (by simp; linarith)]
      simp [upperEnd]
      ring
    · exact ⟨P.discMap ⟨_, mem_gluingDisc_of_column (P.snd i) (by simp [upperEnd]; linarith)
        (by simp [upperEnd]; linarith) (by simp [upperEnd]; linarith)⟩, rfl⟩

/-- The point of the surface with a given position. -/
def unfold : ℂ → P.Surface := Function.invFun P.position

@[simp]
theorem unfold_position (x : P.Surface) : P.unfold (P.position x) = x :=
  Function.leftInverse_invFun P.injective_position x

theorem position_unfold {z : ℂ} (hz : z ∈ range P.position) : P.position (P.unfold z) = z :=
  Function.invFun_eq hz

theorem unfold_of_mem_gluingDisc {z : ℂ} (hz : z ∈ gluingDisc n) :
    P.unfold z = P.discMap ⟨z, hz⟩ :=
  P.unfold_position (P.discMap ⟨z, hz⟩)

/-- The inverse of the position is continuous on the image. -/
theorem continuousOn_unfold : ContinuousOn P.unfold (range P.position) := by
  have hdisc : ∀ z ∈ gluingDisc n, ContinuousAt P.unfold z := fun z hz => by
    refine (P.discChart.continuousAt_symm (x := z) ?_).congr
      (((isOpen_gluingDisc n).eventually_mem hz).mono fun y hy => ?_)
    · rwa [discChart, planeChart_target]
    · rw [P.unfold_of_mem_gluingDisc hy]
      exact P.discChart_symm_apply ⟨y, hy⟩
  rintro _ ⟨x, rfl⟩
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact (hdisc _ z.2).continuousWithinAt
  have hw := w.2
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := w.2
  have hband : (P.bandChart i).target = handleBand := planeChart_target _ _
  rw [position_bandMap]
  rcases le_or_gt (w : ℂ).im 0 with h | h
  · rw [P.bandPosition_of_nonpos h]
    let O : Set ℂ := Ioo (2 * (P.fst i : ℕ) : ℝ) (2 * (P.fst i : ℕ) + 1) ×ℂ Iio 0
    have hz : P.lowerEnd i w ∈ O := by
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [lowerEnd] <;> linarith
    refine (((P.bandChart i).continuousAt_symm (x := P.lowerEnd i (P.lowerEnd i w)) ?_).comp
      (P.continuous_lowerEnd i).continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · rwa [lowerEnd_lowerEnd, hband]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo.reProdIm isOpen_Iio).mem_nhds hz)] with y hy hyO
      obtain ⟨⟨r₁, r₂⟩, r₃⟩ := hyO
      obtain ⟨x', rfl⟩ := hy
      have := P.neg_two_le_im_position x'
      simp only [mem_preimage, mem_Iio] at r₁ r₂ r₃
      have hm : P.lowerEnd i (P.position x') ∈ handleBand := by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [lowerEnd] <;> linarith
      rw [unfold_position]
      refine P.injective_position ?_
      rw [Function.comp_apply, P.bandChart_symm_apply i ⟨_, hm⟩, position_bandMap,
        P.bandPosition_of_nonpos (by simp [lowerEnd]; linarith), lowerEnd_lowerEnd]
    · rw [Function.comp_apply, lowerEnd_lowerEnd, P.bandChart_symm_apply i w,
        ← P.bandPosition_of_nonpos h]
      exact P.unfold_position (P.bandMap (i, w))
  · rw [P.bandPosition_of_pos h]
    let c : ℂ := (2 * (P.snd i : ℕ) : ℝ) - 2 * I
    have hc : ∀ y, P.upperEnd i (y - c) = y := fun y => by simp [upperEnd, c]
    have hc' : ∀ y, P.upperEnd i y - c = y := fun y => by simp [upperEnd, c]
    let O : Set ℂ := Ioo (2 * (P.snd i : ℕ) : ℝ) (2 * (P.snd i : ℕ) + 1) ×ℂ Ioo (-2) 0
    have hz : P.upperEnd i w ∈ O := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [upperEnd] <;> linarith
    refine (((P.bandChart i).continuousAt_symm (x := P.upperEnd i w - c) ?_).comp
      (f := fun y => y - c) (by fun_prop)).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · rwa [hc', hband]
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz)] with y hy hyO
      obtain ⟨⟨r₁, r₂⟩, r₃, r₄⟩ := hyO
      obtain ⟨x', rfl⟩ := hy
      have hm : P.position x' - c ∈ handleBand := by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [c] <;> linarith
      rw [unfold_position]
      refine P.injective_position ?_
      rw [Function.comp_apply, P.bandChart_symm_apply i ⟨_, hm⟩, position_bandMap,
        P.bandPosition_of_pos (by simp [c]; linarith), hc]
    · rw [Function.comp_apply, hc', P.bandChart_symm_apply i w, ← P.bandPosition_of_pos h]
      exact P.unfold_position (P.bandMap (i, w))

end GluingPattern

end Canon

end
