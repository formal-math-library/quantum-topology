/-
Coordinates of the necks of the capped profiles and their comparison.
-/
import Canon.Lemmas.Manifold.CoordinateMapIntegral
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Coordinates
import Canon.Lemmas.SeibergWitten.Cylinder.EndTransfer
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.Stretched
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The coordinates of the necks of the capped profiles

In coordinates of a collar the necks of the capped profiles of parameter `n` are slabs of half
width `neckLength n`.  The depth `neckLength n - |s|` of a point at arclength `s` outside the strip
`|τ| ≤ 1 / n` does not depend on `n`, so there the coordinates of two necks differ by a shift.
One period of a slab parametrises its image, with the volume of the stretched frame.

## Main definitions

* `SeibergWitten.Cylinder.IsNeckCoordinates`: coordinates of a collar with their periods.
* `SeibergWitten.Cylinder.neckLength`, `SeibergWitten.Cylinder.stripDepth`: lengths of necks.
* `SeibergWitten.Cylinder.neckChart`: the coordinates of a neck.

## Main results

* `SeibergWitten.Cylinder.neckLength_sub_abs_arcLength`: the depth.
* `SeibergWitten.Cylinder.neckChart_shift`: the shift.
* `SeibergWitten.Cylinder.IsNeckCoordinates.setIntegral_band_eq`: integrals over bands.
* `SeibergWitten.Cylinder.IsTorusCollar.exists_periodEquiv`: equivalences carrying the unit
  periods to the periods.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

/-- The capped profiles are even. -/
theorem cappedProfile_neg (n t : ℝ) : cappedProfile n (-t) = cappedProfile n t := by
  rw [cappedProfile, cappedProfile, abs_neg, neckBump.neg t]

/-- Their arclengths are odd. -/
theorem arcLength_cappedProfile_neg (n t : ℝ) :
    arcLength (cappedProfile n) (-t) = -arcLength (cappedProfile n) t := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (f := cappedProfile n)
  simp only [cappedProfile_neg, neg_zero] at h
  rw [arcLength, arcLength, intervalIntegral.integral_symm, ← h]

/-- Half the arclength of the neck of parameter `n` over `|τ| ≤ 1 / 4`. -/
def neckLength (n : ℝ) : ℝ := arcLength (cappedProfile n) (1 / 4)

/-- The depth of the strip `|τ| ≤ 1 / n` in the necks. -/
def stripDepth (n : ℝ) : ℝ := endCoord (1 / n) - endCoord (1 / 4)

/-- The arclength is at most half the length in absolute value on `|τ| ≤ 1 / 4`. -/
theorem abs_arcLength_cappedProfile_lt (n : ℝ) {t : ℝ} :
    |arcLength (cappedProfile n) t| < neckLength n ↔ |t| < 1 / 4 := by
  have h := strictMono_arcLength (isNeckProfile_cappedProfile n)
  rw [abs_lt, abs_lt, neckLength, ← arcLength_cappedProfile_neg, h.lt_iff_lt, h.lt_iff_lt]

/-- The time of an arclength within the neck is within `1 / 4`. -/
theorem abs_neckTime_lt (n : ℝ) {s : ℝ} :
    |neckTime (cappedProfile n) s| < 1 / 4 ↔ |s| < neckLength n := by
  rw [← abs_arcLength_cappedProfile_lt n, arcLength_neckTime (isNeckProfile_cappedProfile n)]

/-- **The depth** of a point outside the strip does not depend on the neck. -/
theorem neckLength_sub_abs_arcLength {n t : ℝ} (hn : 0 < n) (h : 1 / n ≤ |t|) (h4 : |t| ≤ 1 / 4) :
    neckLength n - |arcLength (cappedProfile n) t| = endCoord t - endCoord (1 / 4) := by
  have hρ := isNeckProfile_cappedProfile n
  have key : ∀ s, 1 / n ≤ s → s ≤ 1 / 4 →
      arcLength (cappedProfile n) (1 / 4) - arcLength (cappedProfile n) s =
        endCoord s - endCoord (1 / 4) := fun s hs hs4 => by
    have hpos : ∀ x ∈ Icc s (1 / 4), 0 < x := fun x hx =>
      (div_pos one_pos hn).trans_le (hs.trans hx.1)
    have hd : ∀ x ∈ Icc s (1 / 4),
        HasDerivAt (fun x => arcLength (cappedProfile n) x + endCoord x) 0 x := fun x hx => by
      have hx0 := hpos x hx
      refine ((hasDerivAt_arcLength hρ x).add (hasDerivAt_endCoord hx0.ne')).congr_deriv ?_
      rw [cappedProfile_eq hn (by rw [abs_of_pos hx0]; exact hs.trans hx.1),
        endProfile_of_le_quarter (by rw [abs_of_pos hx0]; exact hx.2), sign_pos hx0]
      simp
    have hc := constant_of_has_deriv_right_zero (a := s) (b := 1 / 4)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (1 / 4) ⟨hs4, le_rfl⟩
    linarith
  have he : endCoord |t| = endCoord t := by simp [endCoord, Real.log_abs]
  have ha : |arcLength (cappedProfile n) t| = arcLength (cappedProfile n) |t| := by
    have h0 : arcLength (cappedProfile n) 0 = 0 := intervalIntegral.integral_same
    have hm := (strictMono_arcLength hρ).monotone
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (h0.symm.trans_le (hm ht))]
    · rw [abs_of_nonpos ht, arcLength_cappedProfile_neg,
        abs_of_nonpos ((hm ht).trans_eq h0)]
  rw [ha, ← he]
  exact key |t| h h4

/-- Half the length is at least the depth of the strip. -/
theorem stripDepth_le_neckLength {n : ℝ} (hn : 4 ≤ n) : stripDepth n ≤ neckLength n := by
  have h0 : (0 : ℝ) < n := by linarith
  have h := neckLength_sub_abs_arcLength h0 (t := 1 / n)
    (le_of_eq (abs_of_pos (by positivity)).symm)
    ((abs_of_pos (by positivity : (0 : ℝ) < 1 / n)).trans_le (one_div_le_one_div_of_le four_pos hn))
  rw [stripDepth, ← h]
  linarith [abs_nonneg (arcLength (cappedProfile n) (1 / n))]

/-- The strips get deeper as they get thinner. -/
theorem stripDepth_le_stripDepth {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) :
    stripDepth m ≤ stripDepth n := by
  have hn : 0 < n := hm.trans_le hmn
  refine sub_le_sub_right (endCoord_le_endCoord (by positivity) ?_) _
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / n), abs_of_pos (by positivity : (0 : ℝ) < 1 / m)]
  exact one_div_le_one_div_of_le hm hmn

/-- The strips get arbitrarily deep. -/
theorem tendsto_stripDepth : Tendsto stripDepth atTop atTop := by
  have h : Tendsto (fun n => Real.log n - 1 - endCoord (1 / 4)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ Real.tendsto_log_atTop)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
  have h1 : |1 / n| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ hn (by linarith)
  simp only [stripDepth, endCoord, one_div, Real.log_inv] at h1 ⊢
  linarith

/-- The necks get arbitrarily long. -/
theorem tendsto_neckLength : Tendsto neckLength atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop 4).mono fun _ hn => stripDepth_le_neckLength hn)
    tendsto_stripDepth

/-- At depths up to that of the strip the points are outside it. -/
theorem one_div_le_abs_neckTime {n s : ℝ} (hn : 4 ≤ n) (h : neckLength n - |s| ≤ stripDepth n) :
    1 / n ≤ |neckTime (cappedProfile n) s| := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hρ := isNeckProfile_cappedProfile n
  set t := neckTime (cappedProfile n) s with ht
  by_contra hlt
  rw [not_le] at hlt
  have h14 : 1 / n ≤ 1 / 4 := one_div_le_one_div_of_le four_pos hn
  have hd := neckLength_sub_abs_arcLength hn0 (t := 1 / n)
    (le_of_eq (abs_of_pos (by positivity)).symm)
    ((abs_of_pos (by positivity : (0 : ℝ) < 1 / n)).trans_le h14)
  have hlt' : |arcLength (cappedProfile n) t| < arcLength (cappedProfile n) (1 / n) := by
    rw [abs_lt, ← arcLength_cappedProfile_neg]
    exact ⟨strictMono_arcLength hρ (abs_lt.1 hlt).1, strictMono_arcLength hρ (abs_lt.1 hlt).2⟩
  rw [ht, arcLength_neckTime hρ] at hlt'
  rw [abs_of_nonneg ((abs_nonneg s).trans hlt'.le)] at hd
  rw [stripDepth, ← hd] at h
  linarith

/-- **The shift of the times**: at the arclengths of two necks which differ by the difference of
the lengths, on the side of the sign, the times are the same outside both strips. -/
theorem neckTime_shift {m n s : ℝ} (hm : 0 < m) (hn : 0 < n) (hs : |s| < neckLength m)
    (h : 1 / m ≤ |neckTime (cappedProfile m) s|) (h' : 1 / n ≤ |neckTime (cappedProfile m) s|) :
    neckTime (cappedProfile n) (s + (if 0 ≤ s then 1 else -1) * (neckLength n - neckLength m)) =
      neckTime (cappedProfile m) s := by
  set t := neckTime (cappedProfile m) s with ht
  have h4 : |t| ≤ 1 / 4 := ((abs_neckTime_lt m).2 hs).le
  have h1 := neckLength_sub_abs_arcLength hm h h4
  have h2 := neckLength_sub_abs_arcLength hn h' h4
  have hst : arcLength (cappedProfile m) t = s :=
    arcLength_neckTime (isNeckProfile_cappedProfile m) s
  have h0 : ∀ k, arcLength (cappedProfile k) 0 = 0 := fun k => intervalIntegral.integral_same
  have hmono := fun k => (strictMono_arcLength (isNeckProfile_cappedProfile k)).monotone
  rw [← neckTime_arcLength (isNeckProfile_cappedProfile n) t]
  congr 1
  rw [hst] at h1
  rcases le_total 0 t with ht0 | ht0
  · have hs0 : 0 ≤ s := (h0 m).symm.trans_le ((hmono m ht0).trans_eq hst)
    rw [abs_of_nonneg hs0] at h1
    rw [abs_of_nonneg ((h0 n).symm.trans_le (hmono n ht0))] at h2
    rw [if_pos hs0]
    linarith
  · have hne : t ≠ 0 := abs_pos.1 ((div_pos one_pos hm).trans_le h)
    have hs0 : s < 0 :=
      hst.symm.trans_lt ((strictMono_arcLength (isNeckProfile_cappedProfile m)
        (lt_of_le_of_ne ht0 hne)).trans_eq (h0 m))
    rw [abs_of_neg hs0] at h1
    rw [abs_of_nonpos ((hmono n ht0).trans_eq (h0 n))] at h2
    rw [if_neg (not_le.2 hs0)]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinates of the neck of parameter `n`. -/
def neckChart (Φ : (Fin 3 → ℝ) → M) (n : ℝ) : (Fin 3 → ℝ) → M :=
  stretchedCoordinates Φ (cappedProfile n)

omit [TopologicalSpace M] in
/-- **The shift**: outside both strips the coordinates of two necks differ by a shift. -/
theorem neckChart_shift (Φ : (Fin 3 → ℝ) → M) {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    {y : Fin 3 → ℝ} (hy : |y 2| < neckLength m)
    (h : 1 / m ≤ |neckTime (cappedProfile m) (y 2)|)
    (h' : 1 / n ≤ |neckTime (cappedProfile m) (y 2)|) :
    neckChart Φ n
        (y + Pi.single 2 ((if 0 ≤ y 2 then 1 else -1) * (neckLength n - neckLength m))) =
      neckChart Φ m y := by
  simp only [neckChart, stretchedCoordinates, Pi.add_apply, Pi.single_eq_same,
    neckTime_shift hm hn hy h h']
  congr 1
  funext i
  by_cases hi : i = 2
  · subst hi
    simp
  · simp [hi]

/-- Periods of the collar are the images of the unit periods under an equivalence which keeps the
coordinate across and its field. -/
theorem IsTorusCollar.exists_periodEquiv {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
    {ℓ : ℝ} (hΦ : IsTorusCollar I Φ L ℓ) :
    ∃ A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), (∀ y, A y 2 = y 2) ∧
      A (Pi.single 2 1) = Pi.single 2 1 ∧
      ∀ l, l ∈ L ↔ ∃ k : Fin 2 → ℤ,
        l = A ((k 0 : ℝ) • Pi.single 0 1 + (k 1 : ℝ) • Pi.single 1 1) := by
  obtain ⟨b, hb, hL⟩ := hΦ.exists_basis
  have hmem : ∀ i, b i ∈ L := fun i => (hL _).2 ⟨Pi.single i 1, by fin_cases i <;> simp⟩
  obtain ⟨T, h0, h1, h2, hT, -⟩ := exists_planeEquiv (b 0) (b 1) (hΦ.horizontal _ (hmem 0))
    (hΦ.horizontal _ (hmem 1)) hb
  refine ⟨T, hT, h2, fun l => (hL l).trans (exists_congr fun k => ?_)⟩
  rw [map_add, map_smul, map_smul, h0, h1]

variable [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} {U V : Set M} {τ : M → ℝ}

/-- Coordinates of the part `|τ| < 1 / 4` of a seam `U`, a component of a collar, whose fields are
the turned fields, with an equivalence `A` carrying the unit horizontal periods to generators of
the periods. -/
structure IsNeckCoordinates (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (U : Set M) (τ : M → ℝ) (Φ : (Fin 3 → ℝ) → M) (L : AddSubgroup (Fin 3 → ℝ))
    (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : Prop extends IsTorusCollar I Φ L (1 / 4) where
  /-- They lie in the collar. -/
  mapsTo : MapsTo Φ (slab (1 / 4)) U
  /-- The coordinate across is the last one. -/
  coord_eq : ∀ y ∈ slab (1 / 4), τ (Φ y) = y 2
  /-- They cover the part `|τ| < 1 / 4` of the collar. -/
  surjOn : ∀ x ∈ U, |τ x| < 1 / 4 → x ∈ Φ '' slab (1 / 4)
  /-- Their fields are the turned fields. -/
  mfderiv_eq : ∀ y ∈ slab (1 / 4), ∀ k,
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) = flatField he u k (Φ y)
  /-- The equivalence keeps the coordinate across. -/
  apply_two : ∀ y, A y 2 = y 2
  /-- It keeps the field across. -/
  apply_single_two : A (Pi.single 2 1) = Pi.single 2 1
  /-- It generates the periods. -/
  mem_periods : ∀ l, l ∈ L ↔
    ∃ k : Fin 2 → ℤ, l = A ((k 0 : ℝ) • Pi.single 0 1 + (k 1 : ℝ) • Pi.single 1 1)

namespace IsNeckCoordinates

variable {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}
  {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hΦ : IsNeckCoordinates he u U τ Φ L A)
include hΦ

theorem single_mem_periods {i : Fin 3} (hi : i ≠ 2) : A (Pi.single i 1) ∈ L := by
  rw [hΦ.mem_periods]
  fin_cases i
  · exact ⟨![1, 0], by simp⟩
  · exact ⟨![0, 1], by simp⟩
  · exact absurd rfl hi

/-- The coordinate field across is kept at every height. -/
theorem apply_add_single (y : Fin 3 → ℝ) (c : ℝ) :
    A (y + Pi.single 2 c) = A y + Pi.single 2 c := by
  rw [map_add, show (Pi.single 2 c : Fin 3 → ℝ) = c • Pi.single 2 1 by simp [← Pi.single_smul],
    map_smul, hΦ.apply_single_two]

/-- The coordinates of the necks are collars of the torus. -/
theorem isTorusCollar_neckChart (n : ℝ) : IsTorusCollar I (neckChart Φ n) L (neckLength n) :=
  hΦ.toIsTorusCollar.stretchedCoordinates (isNeckProfile_cappedProfile n) le_rfl
    (by rw [arcLength_cappedProfile_neg, neg_neg]; exact le_rfl)

/-- They lie in the collar, at the time of the last coordinate. -/
theorem neckChart_mem {n : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ slab (neckLength n)) :
    neckChart Φ n y ∈ U ∧ τ (neckChart Φ n y) = neckTime (cappedProfile n) (y 2) := by
  have h : Function.update y 2 (neckTime (cappedProfile n) (y 2)) ∈ slab (1 / 4) := by
    rw [mem_slab, Function.update_self, abs_neckTime_lt]
    exact hy
  exact ⟨hΦ.mapsTo h, (hΦ.coord_eq _ h).trans (Function.update_self _ _ _)⟩

/-- The arclength there is the last coordinate. -/
theorem arcLength_neckChart {n : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ slab (neckLength n)) :
    arcLength (cappedProfile n) (τ (neckChart Φ n y)) = y 2 := by
  rw [(hΦ.neckChart_mem hy).2, arcLength_neckTime (isNeckProfile_cappedProfile n)]

/-- Their fields are the turned fields of the stretched frame. -/
theorem mfderiv_neckChart [FiniteDimensional ℝ E] (hU : IsCollar he u V τ) (hUV : U ⊆ V) {n : ℝ}
    {y : Fin 3 → ℝ} (hy : y ∈ slab (neckLength n)) (k : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (neckChart Φ n) y (Pi.single k 1) =
      flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u k
        (neckChart Φ n y) :=
  hU.mfderiv_stretchedCoordinates hΦ.toIsTorusCollar (hΦ.mapsTo.mono_right hUV) hΦ.coord_eq
    hΦ.mfderiv_eq (isNeckProfile_cappedProfile n) le_rfl
    (by rw [arcLength_cappedProfile_neg, neg_neg]) hy k

/-- They cover the collar. -/
theorem exists_neckChart_eq (n : ℝ) {x : M} (hx : x ∈ U) (h4 : |τ x| < 1 / 4) :
    ∃ y ∈ slab (neckLength n), neckChart Φ n y = x := by
  obtain ⟨z, hz, rfl⟩ := hΦ.surjOn x hx h4
  rw [hΦ.coord_eq z hz] at h4
  refine ⟨Function.update z 2 (arcLength (cappedProfile n) (z 2)), ?_, ?_⟩
  · rw [mem_slab, Function.update_self]
    exact (abs_arcLength_cappedProfile_lt n).2 h4
  · simp [neckChart, stretchedCoordinates, neckTime_arcLength (isNeckProfile_cappedProfile n)]

/-- A band of one period parametrises the band of the collar. -/
theorem image_band {n a b : ℝ} (ha : -neckLength n < a) (hb : b < neckLength n) :
    (fun y => neckChart Φ n (A y)) ''
        {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Ico (0 : ℝ) 1 ∧ y 2 ∈ Icc a b} =
      {x ∈ U | |τ x| < 1 / 4 ∧ arcLength (cappedProfile n) (τ x) ∈ Icc a b} ∧
    InjOn (fun y => neckChart Φ n (A y))
        {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Ico (0 : ℝ) 1 ∧ y 2 ∈ Icc a b} := by
  have hT := hΦ.isTorusCollar_neckChart n
  have hs : ∀ {y : Fin 3 → ℝ}, y 2 ∈ Icc a b → A y ∈ slab (neckLength n) := fun hy => by
    rw [mem_slab, hΦ.apply_two, abs_lt]
    exact ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
  refine ⟨Subset.antisymm ?_ fun x hx => ?_, ?_⟩
  · rintro _ ⟨y, ⟨-, -, hy⟩, rfl⟩
    refine ⟨(hΦ.neckChart_mem (hs hy)).1, ?_, ?_⟩
    · rw [(hΦ.neckChart_mem (hs hy)).2, abs_neckTime_lt]
      exact hs hy
    · rwa [hΦ.arcLength_neckChart (hs hy), hΦ.apply_two]
  · obtain ⟨hxU, h4, hab⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hΦ.exists_neckChart_eq n hxU h4
    rw [hΦ.arcLength_neckChart hz] at hab
    set w := A.symm z
    have hw2 : w 2 = z 2 := by rw [← hΦ.apply_two w, A.apply_symm_apply]
    set k : Fin 2 → ℤ := ![⌊w 0⌋, ⌊w 1⌋]
    set l := A ((k 0 : ℝ) • Pi.single 0 1 + (k 1 : ℝ) • Pi.single 1 1) with hl
    refine ⟨w - ((k 0 : ℝ) • Pi.single 0 1 + (k 1 : ℝ) • Pi.single 1 1), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp [k, hw2, hab.1, hab.2, Int.fract_lt_one]
    · show neckChart Φ n (A _) = _
      rw [map_sub, A.apply_symm_apply, ← hl, sub_eq_add_neg]
      exact hT.apply_add (neg_mem ((hΦ.mem_periods l).2 ⟨k, hl⟩)) hz
  · intro y hy y' hy' heq
    obtain ⟨k, hk⟩ := (hΦ.mem_periods _).1 ((hT.eq_iff _ (hs hy.2.2) _ (hs hy'.2.2)).1 heq)
    rw [← map_sub] at hk
    have hk' := A.injective hk
    have h0 := congrFun hk' 0
    have h1 := congrFun hk' 1
    have h2 := congrFun hk' 2
    simp at h0 h1 h2
    have e : ∀ (j : ℤ) (p q : ℝ), p ∈ Ico (0 : ℝ) 1 → q ∈ Ico (0 : ℝ) 1 → q - p = j → q = p :=
      fun j p q hp hq hj => by
      have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by
        have : |(j : ℝ)| < 1 := by
          rw [← hj, abs_lt]
          constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
        exact_mod_cast this)
      rw [hj0, Int.cast_zero, sub_eq_zero] at hj
      exact hj
    funext i
    fin_cases i
    · exact (e _ _ _ hy.1 hy'.1 h0).symm
    · exact (e _ _ _ hy.2.1 hy'.2.1 h1).symm
    · exact (sub_eq_zero.1 h2).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **Integrals over bands** of a neck are integrals over one period of the slab. -/
theorem setIntegral_band_eq (hU : IsCollar he u V τ) (hUV : U ⊆ V) {n a b : ℝ}
    (ha : -neckLength n < a) (hb : b < neckLength n) {g : M → ℝ}
    (hg : AEStronglyMeasurable g (frameVolume (stretchFrame V τ (cappedProfile n) e))) :
    ∫ x in {x ∈ U | |τ x| < 1 / 4 ∧ arcLength (cappedProfile n) (τ x) ∈ Icc a b}, g x
        ∂frameVolume (stretchFrame V τ (cappedProfile n) e) =
      |LinearMap.det (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| *
        ∫ y in neckBox a b, g (neckChart Φ n (A y)) := by
  classical
  have hρ := isNeckProfile_cappedProfile n
  set S : Set (Fin 3 → ℝ) := {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Ico (0 : ℝ) 1 ∧ y 2 ∈ Icc a b}
  obtain ⟨himg, hinj⟩ := hΦ.image_band ha hb
  have hS : MeasurableSet S := (measurableSet_Ico.preimage (measurable_pi_apply 0)).inter
    ((measurableSet_Ico.preimage (measurable_pi_apply 1)).inter
      (measurableSet_Icc.preimage (measurable_pi_apply 2)))
  have hAS : MeasurableSet (A '' S) := A.toHomeomorph.measurableEmbedding.measurableSet_image.2 hS
  have hsub : A '' S ⊆ slab (neckLength n) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_slab, hΦ.apply_two, abs_lt]
    exact ⟨ha.trans_le hy.2.2.1, hy.2.2.2.trans_lt hb⟩
  have hR := hU.isRotatedFlatRegion_stretchFrame hρ
  set P : M → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if x ∈ V then axisTurn (direction (hU.isLocalFrameOn_stretchFrame hρ) u x) else 1
  have hP : ∀ x, |(P x).det| = 1 := fun x => by
    simp only [P]
    split_ifs with hx
    · simp [(axisTurn_orthogonal (hR.direction_two x hx) (hR.sum_direction_sq x hx)).2]
    · simp
  rw [← himg, ← image_image (g := neckChart Φ n) (f := A),
    setIntegral_image_of_coordinateMap (hU.isLocalFrameOn_stretchFrame hρ) (isOpen_slab _)
      (fun y hy => ((hΦ.isTorusCollar_neckChart n).contMDiffAt hy).mdifferentiableAt (by simp))
      hP (fun y hy i => (hΦ.mfderiv_neckChart hU hUV hy i).trans (by
        simp only [P, if_pos (hUV (hΦ.neckChart_mem hy).1)]
        rfl)) hAS hsub (InjOn.image_of_comp hinj) hg.restrict,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS
      (fun x _ => A.hasFDerivAt.hasFDerivWithinAt) A.injective.injOn]
  simp only [smul_eq_mul]
  rw [integral_const_mul]
  refine congrArg _ (setIntegral_congr_set ?_)
  have h : ∀ y : Fin 3 → ℝ, y ∈ S ↔
      y ∈ univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1, Icc a b] := fun y => by
    simp [S, Fin.forall_fin_succ]
  rw [show S = univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1, Icc a b] from ext h,
    show neckBox a b = univ.pi ![Icc (0 : ℝ) 1, Icc (0 : ℝ) 1, Icc a b] from ext fun y => by
      simp [mem_neckBox, Fin.forall_fin_succ]]
  refine Measure.ae_eq_set_pi fun i _ => ?_
  fin_cases i
  · exact Ico_ae_eq_Icc
  · exact Ico_ae_eq_Icc
  · exact EventuallyEq.rfl

end IsNeckCoordinates

end SeibergWitten.Cylinder

end
