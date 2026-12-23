/-
The primitive of the slices in a chart, as a function on pairs of points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Symmetric.RadialPrimitive
import Canon.Lemmas.FieldTheoryResults.BV.RegularForms

/-!
# The slice primitive in a chart

The primitive in the coordinates `(X, ρ, w)`, cut off in the ratio `|Y - X| / X₀`, is a function
on pairs of distinct points of a chart box which is smooth on the blown-up pairs up to the
boundary and vanishes when one of the points is on the boundary.

## Main definitions

* `QuantisationTheory.BVBFV.chartPrimitive`: the function.

## Main results

* `QuantisationTheory.BVBFV.isAdmissible_chartPrimitive`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BV

variable {n : ℕ}

/-- The slice coordinates of a pair. -/
def pairSlice (z : Coord n × Coord n) : SlicePoint n :=
  (z.1, ‖z.2 - z.1‖ / z.1 0, NormedSpace.normalize (z.2 - z.1))

/-- One for small ratios, zero from `ε / 2` on. -/
def separationCutoff (ε ρ : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * ρ / ε)

theorem separationCutoff_eq_zero {ε ρ : ℝ} (hε : 0 < ε) (h : ε / 2 ≤ ρ) :
    separationCutoff ε ρ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 4 * ρ / ε := by rw [le_div_iff₀ hε]; linarith
    linarith)

theorem separationCutoff_eq_one {ε ρ : ℝ} (hε : 0 < ε) (h : ρ ≤ ε / 4) :
    separationCutoff ε ρ = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : 4 * ρ / ε ≤ 1 := by rw [div_le_iff₀ hε]; linarith
    linarith)

theorem contDiff_separationCutoff (ε : ℝ) : ContDiff ℝ ∞ (separationCutoff ε) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ε))

variable (ε : ℝ) (L : SlicePoint n → SlicePoint n →L[ℝ] ℝ) (u₀ v : Coord n)

/-- The cut-off primitive in the coordinates of a pair. -/
def chartValue (z : Coord n × Coord n) : ℝ :=
  if 0 < z.1 0 then
    separationCutoff ε (pairSlice z).2.1 * slicePrimitive L u₀ v (pairSlice z)
  else 0

/-- The same in the coordinates of nearby pairs. -/
def nearbyValue (c : NearbyPair n) : ℝ :=
  if 0 < c.2.2.1 0 then
    separationCutoff ε (c.2.2.2.1 * ‖c.2.2.2.2‖ / c.2.2.1 0) * slicePrimitive L u₀ v
      ((nearbyPairMap c).1, c.2.2.2.1 * ‖c.2.2.2.2‖ / c.2.2.1 0,
        NormedSpace.normalize c.2.2.2.2)
  else 0

variable (P : PolarisedManifold n) (x₀ : P.M)

/-- **The primitive of the slices in a chart.** -/
def chartPrimitive : P.PairForm 0 :=
  Manifold.LocalCohomology.chartForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) fun z =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord n × Coord n) (Fin 0) (chartValue ε L u₀ v z)

/-- The base points of the chart box. -/
def boxBase (r : ℝ) : Set (Coord n) :=
  ball (extChartAt (𝓡∂ (n + 1)) x₀ x₀) r ∩ range (𝓡∂ (n + 1))

variable {ε L u₀ v P x₀}

theorem boxBase_props {r : ℝ} :
    Convex ℝ (boxBase P x₀ r) ∧ UniqueDiffOn ℝ (boxBase P x₀ r) := by
  refine ⟨(convex_ball _ _).inter (𝓡∂ (n + 1)).convex_range, ?_⟩
  rw [boxBase, inter_comm]
  exact (𝓡∂ (n + 1)).uniqueDiffOn.inter isOpen_ball

/-- Two cases: the cut-off vanishes nearby, or the height is positive and the ratio small. -/
theorem contDiffWithinAt_cutoff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {B : Set (Coord n)} {a d : E → ℝ} {X w : E → Coord n} {f : E → ℝ} {z : E}
    (hε : 0 < ε) (ha : ContDiffWithinAt ℝ ∞ a S z) (hd : ContDiffWithinAt ℝ ∞ d S z)
    (hX : ContDiffWithinAt ℝ ∞ X S z) (hw : ContDiffWithinAt ℝ ∞ w S z)
    (hz : z ∈ S) (hpos : 0 < a z ∨ 0 < d z) (hd0 : ∀ y ∈ S, 0 ≤ d y) (hXB : ∀ y ∈ S, X y ∈ B)
    (hw0 : ∀ y ∈ S, ‖w y‖ = 1)
    (hβ : ContDiffOn ℝ ∞ (slicePrimitive L u₀ v) (sliceSet B ε))
    (hf : ∀ y ∈ S, f y = if 0 < a y then
      separationCutoff ε (d y / a y) * slicePrimitive L u₀ v (X y, d y / a y, w y) else 0) :
    ContDiffWithinAt ℝ ∞ f S z := by
  rcases lt_or_ge (ε * a z) (2 * d z) with h | h
  · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, (((hd.continuousWithinAt.const_mul 2).sub
        (ha.continuousWithinAt.const_mul ε)).eventually (eventually_gt_nhds (sub_pos.2 h)))]
        with y hy hlt
      rw [hf y hy]
      split_ifs with hay
      · have hlt' : 0 < 2 * d y - ε * a y := hlt
        rw [separationCutoff_eq_zero hε (by rw [le_div_iff₀ hay]; linarith), zero_mul]
      · rfl
    · rw [hf z hz]
      split_ifs with hay
      · rw [separationCutoff_eq_zero hε (by rw [le_div_iff₀ hay]; linarith), zero_mul]
      · rfl
  have ha0 : 0 < a z := by
    rcases hpos with hp | hp
    · exact hp
    · nlinarith
  have hρ : ContDiffWithinAt ℝ ∞ (fun y => d y / a y) S z := hd.div ha ha0.ne'
  set T := {y | 0 < a y ∧ d y / a y < ε}
  have hT : T ∈ 𝓝[S] z := Filter.Eventually.and
    (ha.continuousWithinAt.eventually (eventually_gt_nhds ha0))
    (hρ.continuousWithinAt.eventually (eventually_lt_nhds (by
      rw [div_lt_iff₀ ha0]
      nlinarith)))
  have hmaps : MapsTo (fun y => ((X y, d y / a y, w y) : SlicePoint n)) (S ∩ T) (sliceSet B ε) :=
    fun y ⟨hy, hay, hr⟩ => ⟨hXB y hy, div_nonneg (hd0 y hy) hay.le, fun h0 => by
      simpa [show w y = 0 from h0] using hw0 y hy, by simpa [hw0 y hy] using hr⟩
  have hzT : z ∈ S ∩ T := ⟨hz, ha0, by rw [div_lt_iff₀ ha0]; nlinarith⟩
  have hmain := (((contDiff_separationCutoff ε).contDiffAt.comp_contDiffWithinAt z hρ).mono
    (inter_subset_left (t := T))).mul ((hβ _ (hmaps hzT)).comp z
      ((hX.prodMk (hρ.prodMk hw)).mono inter_subset_left) hmaps)
  refine ((hmain.congr (fun y hy => ?_) ?_).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin hT))
  · rw [hf y hy.1, if_pos hy.2.1]
    rfl
  · rw [hf z hz, if_pos ha0]
    rfl

/-- A zero-form in a chart by its values. -/
theorem contDiffWithinAt_constForm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {S : Set E} {z : E}
    (hf : ContDiffWithinAt ℝ ∞ f S z) :
    ContDiffWithinAt ℝ ∞
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ F (Fin 0) (f y)) S z :=
  (hf.smul (contDiffWithinAt_const
    (c := ContinuousAlternatingMap.constOfIsEmpty ℝ F (Fin 0) (1 : ℝ)))).congr
    (fun y _ => ContinuousAlternatingMap.ext fun u => by simp)
    (ContinuousAlternatingMap.ext fun u => by simp)

variable {r : ℝ}

theorem isOpen_boxPairs : IsOpen (chartBox P x₀ r ×ˢ chartBox P x₀ r) :=
  isOpen_chartBox.prod isOpen_chartBox

theorem boxBase_nonneg {X : Coord n} (hX : X ∈ boxBase P x₀ r) : 0 ≤ X 0 := by
  have h := hX.2
  rwa [range_modelWithCornersEuclideanHalfSpace] at h

theorem extChartAt_mem_boxBase {x : P.M} (hx : x ∈ chartBox P x₀ r) :
    extChartAt (𝓡∂ (n + 1)) x₀ x ∈ boxBase P x₀ r :=
  ⟨hx.2, extChartAt_target_subset_range x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).map_source hx.1)⟩

theorem contDiff_apply_zero : ContDiff ℝ ∞ fun y : Coord n => y 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff

/-- The primitive is smooth at the pairs of distinct points of the box. -/
theorem contDiffWithinAt_chartPrimitive (hε : 0 < ε)
    (hβ : ContDiffOn ℝ ∞ (slicePrimitive L u₀ v) (sliceSet (boxBase P x₀ r) ε)) {p : P.M × P.M}
    (hp : p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r ∧ p.1 ≠ p.2) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
      (chartPrimitive ε L u₀ v P x₀)) (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p p) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀ with hφ
  have hps : p ∈ (extChartAt II (x₀, x₀)).source := by
    rw [extChartAt_prod]; exact ⟨hp.1.1.1, hp.1.2.1⟩
  have hne : φ p.1 ≠ φ p.2 := fun h => hp.2 (φ.injOn hp.1.1.1 hp.1.2.1 h)
  have hz : extChartAt II (x₀, x₀) p = (φ p.1, φ p.2) := by rw [extChartAt_prod]; rfl
  have key : ContDiffWithinAt ℝ ∞ (chartValue ε L u₀ v) (range II) (φ p.1, φ p.2) := by
    set S : Set (Coord n × Coord n) := range II ∩ {z | z.1 ∈ ball (φ x₀) r ∧ z.1 ≠ z.2}
    have hS : S ∈ 𝓝[range II] (φ p.1, φ p.2) := inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (((isOpen_ball.preimage continuous_fst).inter
        (isOpen_ne_fun continuous_fst continuous_snd)).mem_nhds ⟨hp.1.1.2, hne⟩))
    have hzS : (φ p.1, φ p.2) ∈ S := ⟨by
      rw [← hz]; exact extChartAt_target_subset_range _ ((extChartAt II (x₀, x₀)).map_source hps),
      hp.1.1.2, hne⟩
    have hsub : ContDiff ℝ ∞ fun z : Coord n × Coord n => z.2 - z.1 := by fun_prop
    have hne' : φ p.2 - φ p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hd : ContDiffWithinAt ℝ ∞ (fun z : Coord n × Coord n => ‖z.2 - z.1‖) S (φ p.1, φ p.2) :=
      ((hsub.contDiffAt.norm ℝ hne').contDiffWithinAt)
    have hw : ContDiffWithinAt ℝ ∞ (fun z : Coord n × Coord n =>
        NormedSpace.normalize (z.2 - z.1)) S (φ p.1, φ p.2) :=
      ((PuncturedSpaceForms.contDiffAt_normalize (x := φ p.2 - φ p.1) hne').comp
        (f := fun z : Coord n × Coord n => z.2 - z.1) (φ p.1, φ p.2)
        hsub.contDiffAt).contDiffWithinAt
    refine (contDiffWithinAt_cutoff_mul (E := Coord n × Coord n) (S := S)
      (z := (φ p.1, φ p.2)) (B := boxBase P x₀ r) (a := fun z => z.1 0)
      (X := fun z => z.1) hε (contDiff_apply_zero.comp contDiff_fst).contDiffWithinAt hd
      contDiffWithinAt_fst hw hzS (Or.inr (norm_pos_iff.2 hne')) (fun _ _ => norm_nonneg _)
      (fun z hz => ⟨hz.2.1, ?_⟩)
      (fun z hz => NormedSpace.norm_normalize (sub_ne_zero.2 (Ne.symm hz.2.2))) hβ
      fun z _ => rfl).mono_of_mem_nhdsWithin hS
    have h := hz.1
    rw [ModelWithCorners.range_prod] at h
    exact h.1
  have key' : ContDiffWithinAt ℝ ∞ (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (Coord n × Coord n) (Fin 0) (chartValue ε L u₀ v y)) (range II) (extChartAt II (x₀, x₀) p) :=
    hz ▸ contDiffWithinAt_constForm key
  exact Manifold.LocalCohomology.contDiffWithinAt_chartForm hps key'

theorem contDiffWithinAt_nearbyValue (hε : 0 < ε)
    (hβ : ContDiffOn ℝ ∞ (slicePrimitive L u₀ v) (sliceSet (boxBase P x₀ r) ε)) {c : NearbyPair n}
    (hc : c ∈ regionDomain P (chartBox P x₀ r ×ˢ chartBox P x₀ r) x₀) :
    ContDiffWithinAt ℝ ∞ (nearbyValue ε L u₀ v)
      (regionDomain P (chartBox P x₀ r ×ˢ chartBox P x₀ r) x₀) c := by
  have hw : c.2.2.2.2 ≠ 0 := hc.1.2.2.1
  have hX : ∀ y ∈ regionDomain P (chartBox P x₀ r ×ˢ chartBox P x₀ r) x₀,
      (nearbyPairMap y).1 ∈ boxBase P x₀ r := fun y hy => by
    have h := extChartAt_mem_boxBase hy.2.1
    simp only [nearbyPoints] at h
    rwa [(extChartAt (𝓡∂ (n + 1)) x₀).right_inv hy.1.2.2.2.2.2.2.1] at h
  refine contDiffWithinAt_cutoff_mul (B := boxBase P x₀ r) (a := fun c => c.2.2.1 0)
    (d := fun c => c.2.2.2.1 * ‖c.2.2.2.2‖) (X := fun c => (nearbyPairMap c).1)
    (w := fun c => NormedSpace.normalize c.2.2.2.2) hε
    (contDiff_apply_zero.comp contDiff_snd.snd.fst).contDiffWithinAt
    ((contDiff_snd.snd.snd.fst.contDiffAt.mul
      (contDiff_snd.snd.snd.snd.contDiffAt.norm ℝ hw)).contDiffWithinAt)
    (contDiff_fst.comp contDiff_nearbyPairMap).contDiffWithinAt
    (((PuncturedSpaceForms.contDiffAt_normalize hw).comp c
      contDiff_snd.snd.snd.snd.contDiffAt).contDiffWithinAt) hc ?_
    (fun y hy => mul_nonneg hy.1.2.1 (norm_nonneg _)) hX
    (fun y hy => NormedSpace.norm_normalize hy.1.2.2.1) hβ fun y _ => rfl
  exact hc.1.2.2.2.2.2.1.imp id fun h => mul_pos h (norm_pos_iff.2 hw)

theorem nearbyReading_chartPrimitive {c : NearbyPair n}
    (hc : c ∈ regionDomain P (chartBox P x₀ r ×ˢ chartBox P x₀ r) x₀) (ht : 0 < c.2.1)
    (hr : 0 < c.2.2.2.1) :
    nearbyReading P x₀ (chartPrimitive ε L u₀ v P x₀) c =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (NearbyPair n) (Fin 0)
        (nearbyValue ε L u₀ v c) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hread : Manifold.formInChartB II (x₀, x₀) (chartPrimitive ε L u₀ v P x₀) (nearbyPairMap c) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord n × Coord n) (Fin 0)
        (chartValue ε L u₀ v (nearbyPairMap c)) :=
    Manifold.LocalCohomology.formInChartB_chartForm _ _ (nearbyPairMap_mem_target hc.1)
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [nearbyReading, hread]
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h0 : (nearbyPairMap c).1 0 = c.2.1 * c.2.2.1 0 := by
    rw [nearbyPairMap_eq]; simp [horizontalLift_apply_zero]
  have hsub : (nearbyPairMap c).2 - (nearbyPairMap c).1 =
      (c.2.1 * c.2.2.2.1) • c.2.2.2.2 := by
    rw [nearbyPairMap_eq]; simp only [smul_add, smul_smul]; abel
  rw [nearbyValue, chartValue]
  simp only [pairSlice, hsub, norm_smul, Real.norm_of_nonneg (mul_pos ht hr).le,
    NormedSpace.normalize_smul_of_pos (mul_pos ht hr), h0, mul_assoc,
    mul_div_mul_left _ _ ht.ne', mul_pos_iff_of_pos_left ht]

theorem vanishesOnParts_chartPrimitive (hε : 0 < ε) (hε1 : ε ≤ 2) :
    VanishesOnParts P (chartBox P x₀ r ×ˢ chartBox P x₀ r) (chartPrimitive ε L u₀ v P x₀) := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀ with hφ
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hval : ∀ p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r, p.1 ≠ p.2 → φ p.1 0 = 0 ∨ φ p.2 0 = 0 →
      chartValue ε L u₀ v (φ p.1, φ p.2) = 0 := by
    intro p hp hne h
    rw [chartValue]
    split_ifs with hX
    · have h2 : φ p.2 0 = 0 := h.resolve_left hX.ne'
      refine mul_eq_zero_of_left (separationCutoff_eq_zero hε ?_) _
      have habs : φ p.1 0 ≤ ‖φ p.2 - φ p.1‖ := by
        refine le_trans ?_ (PiLp.norm_apply_le (φ p.2 - φ p.1) 0)
        rw [PiLp.sub_apply, h2, zero_sub, norm_neg, Real.norm_of_nonneg hX.le]
      show ε / 2 ≤ ‖φ p.2 - φ p.1‖ / φ p.1 0
      rw [le_div_iff₀ hX]
      nlinarith
    · rfl
  have hbd : ∀ z : P.N, P.incl z ∈ chartBox P x₀ r → φ (P.incl z) 0 = 0 := fun z hz =>
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hz.1).1 (isBoundaryPoint_incl P z)
  have hvalue : ∀ p ∈ chartBox P x₀ r ×ˢ chartBox P x₀ r, p.1 ≠ p.2 → φ p.1 0 = 0 ∨ φ p.2 0 = 0 →
      chartPrimitive ε L u₀ v P x₀ p = 0 := fun p hp hne h => by
    refine ContinuousAlternatingMap.ext fun u => ?_
    show chartValue ε L u₀ v (extChartAt II (x₀, x₀) p) = 0
    rw [extChartAt_prod]
    exact hval p hp hne h
  exact vanishesOnParts_iff.2
    ⟨fun z _ y hne hm u _ => DFunLike.congr_fun (hvalue _ hm hne (Or.inl (hbd z hm.1))) u,
      fun z _ x hne hm u _ => DFunLike.congr_fun (hvalue _ hm hne (Or.inr (hbd z hm.2))) u⟩

/-- **The primitive is smooth on the blown-up pairs of the box and vanishes on the boundary.** -/
theorem isAdmissible_chartPrimitive (hε : 0 < ε) (hε1 : ε ≤ 2)
    (hL : ContDiffOn ℝ ∞ L (sliceSet (boxBase P x₀ r) ε)) (hu : ‖u₀‖ = 1)
    (hv : ⟪v, u₀⟫_ℝ = 0) (hv0 : v ≠ 0) :
    IsAdmissible P (chartBox P x₀ r ×ˢ chartBox P x₀ r) (chartPrimitive ε L u₀ v P x₀) :=
  have hβ := contDiffOn_slicePrimitive boxBase_props.1 boxBase_props.2 hε hL hu hv hv0
  ⟨isSmoothOnTwoPointsIn_of_chart (x₀ := x₀) isOpen_boxPairs (fun _ hz => ⟨hz.1.1, hz.2.1⟩)
    (fun _ hp => contDiffWithinAt_chartPrimitive hε hβ hp)
    (fun _ hc => contDiffWithinAt_constForm (contDiffWithinAt_nearbyValue hε hβ hc))
    (fun _ hc ht hr => (nearbyReading_chartPrimitive hc ht hr).symm),
    vanishesOnParts_chartPrimitive hε hε1⟩

end QuantisationTheory.BVBFV

end
