/-
Primitives along the directions and along the separation of nearby points.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.PairModel
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A primitive in the coordinates of a slice

In the coordinates `(X, ρ, w)` of the pair `(X, X + X₀ ρ w)` we integrate a form of degree one
along segments in the direction `w` at `ρ = 0`, from two opposite directions glued by a cut-off,
and then in `ρ`.  The result is smooth up to `ρ = 0` and up to the boundary of the base points,
with no hypothesis on the form.  Where the directional part of the form at `ρ = 0` is the
derivative of a function it is this function less its value at the first direction.

## Main definitions

* `QuantisationTheory.BVBFV.slicePair`, `QuantisationTheory.BVBFV.sliceNearby`: the coordinates.
* `QuantisationTheory.BVBFV.spherePrimitive`, `QuantisationTheory.BVBFV.slicePrimitive`.

## Main results

* `QuantisationTheory.BVBFV.contDiffOn_slicePrimitive`
* `QuantisationTheory.BVBFV.spherePrimitive_eq`

This file contains lemmas and auxiliary definitions only.
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- Coordinates `(X, ρ, w)` of a pair of points. -/
abbrev SlicePoint (n : ℕ) : Type := Coord n × ℝ × Coord n

variable {n : ℕ}

/-- The pair `(X, X + X₀ ρ w)`. -/
def slicePair (c : SlicePoint n) : Coord n × Coord n :=
  (c.1, c.1 + (c.1 0 * c.2.1) • c.2.2)

/-- The coordinates of nearby pairs of this pair. -/
def sliceNearby (c : SlicePoint n) : NearbyPair n :=
  (WithLp.toLp 2 fun i => c.1 i.succ, c.1 0, normalVector n, c.2.1, c.2.2)

/-- The slice points over `B` of small separation. -/
def sliceSet (B : Set (Coord n)) (ε : ℝ) : Set (SlicePoint n) :=
  {c | c.1 ∈ B ∧ 0 ≤ c.2.1 ∧ c.2.2 ≠ 0 ∧ c.2.1 * ‖c.2.2‖ < ε}

theorem nearbyPairMap_sliceNearby (c : SlicePoint n) :
    nearbyPairMap (sliceNearby c) = slicePair c := by
  refine Prod.ext ?_ ?_ <;> ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [nearbyPairMap, sliceNearby, slicePair, mul_assoc]

theorem contDiff_slicePair : ContDiff ℝ ∞ (slicePair (n := n)) := by
  have h0 : ContDiff ℝ ∞ fun c : SlicePoint n => c.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp contDiff_fst
  exact contDiff_fst.prodMk
    (contDiff_fst.add ((h0.mul contDiff_snd.fst).smul contDiff_snd.snd))

theorem contDiff_sliceNearby : ContDiff ℝ ∞ (sliceNearby (n := n)) := by
  have h : ∀ i, ContDiff ℝ ∞ fun c : SlicePoint n => c.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  exact (contDiff_piLp' 2 fun i : Fin n => h i.succ).prodMk ((h 0).prodMk
    (contDiff_const.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)))

/-- The integral along the segment from `u₀` to `w` of the directional part at `ρ = 0`. -/
def lineTerm (L : SlicePoint n → SlicePoint n →L[ℝ] ℝ) (u₀ : Coord n) (z : Coord n × Coord n) : ℝ :=
  ∫ t in (0 : ℝ)..1, L (z.1, 0, u₀ + t • (z.2 - u₀)) (0, 0, z.2 - u₀)

/-- One away from the directions opposite to `u₀`, zero near them. -/
def directionCutoff (u₀ w : Coord n) : ℝ :=
  Real.smoothTransition (2 * ⟪w, u₀⟫_ℝ / ‖w‖ + 1)

/-- The primitive along the directions, zero at `u₀`; the two halves are matched at `v`. -/
def spherePrimitive (L : SlicePoint n → SlicePoint n →L[ℝ] ℝ) (u₀ v : Coord n)
    (z : Coord n × Coord n) : ℝ :=
  directionCutoff u₀ z.2 * lineTerm L u₀ z + (1 - directionCutoff u₀ z.2) *
    (lineTerm L (-u₀) z + (lineTerm L u₀ (z.1, v) - lineTerm L (-u₀) (z.1, v)))

/-- The integral in `ρ`. -/
def radialTerm (L : SlicePoint n → SlicePoint n →L[ℝ] ℝ) (c : SlicePoint n) : ℝ :=
  ∫ t in (0 : ℝ)..1, L (c.1, t * c.2.1, c.2.2) (0, c.2.1, 0)

/-- **The primitive in the coordinates of a slice.** -/
def slicePrimitive (L : SlicePoint n → SlicePoint n →L[ℝ] ℝ) (u₀ v : Coord n)
    (c : SlicePoint n) : ℝ :=
  spherePrimitive L u₀ v (c.1, c.2.2) + radialTerm L c

variable {B : Set (Coord n)} {ε : ℝ} {L : SlicePoint n → SlicePoint n →L[ℝ] ℝ} {u₀ v : Coord n}

/-- A segment from a unit vector stays off zero unless it ends opposite to it. -/
theorem segment_ne_zero (hu : ‖u₀‖ = 1) {w : Coord n} (hw : -‖w‖ < ⟪w, u₀⟫_ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : u₀ + t • (w - u₀) ≠ 0 := by
  intro h
  have e : t • w = (t - 1) • u₀ := by
    rw [← sub_eq_zero, ← h]
    module
  have hi : t * ⟪w, u₀⟫_ℝ = t - 1 := by
    have := congrArg (fun x => ⟪x, u₀⟫_ℝ) e
    simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] using this
  have hn : t * ‖w‖ = 1 - t := by
    have := congrArg norm e
    rw [norm_smul, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonpos (by linarith [ht.2])] at this
    linarith
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0] at hi
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hw h0]

theorem contDiffWithinAt_lineTerm (hB : Convex ℝ B) (hu' : UniqueDiffOn ℝ B) (hε : 0 < ε)
    (hL : ContDiffOn ℝ ∞ L (sliceSet B ε)) (hu : ‖u₀‖ = 1) {z : Coord n × Coord n}
    (hz : z.1 ∈ B) (hw : -‖z.2‖ < ⟪z.2, u₀⟫_ℝ) :
    ContDiffWithinAt ℝ ∞ (lineTerm L u₀) (B ×ˢ univ) z := by
  have hT : IsOpen {w : Coord n | -‖w‖ < ⟪w, u₀⟫_ℝ} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨a, ha, hball⟩ := isOpen_iff.1 hT z.2 hw
  have hγ : ContDiff ℝ ∞ fun p : (Coord n × Coord n) × ℝ =>
      ((p.1.1, (0 : ℝ), u₀ + p.2 • (p.1.2 - u₀)) : SlicePoint n) := by fun_prop
  have hd : ContDiff ℝ ∞ fun p : (Coord n × Coord n) × ℝ =>
      (((0 : Coord n), (0 : ℝ), p.1.2 - u₀) : SlicePoint n) := by fun_prop
  have h := ConvexPrimitive.contDiffOn_parametric_integral (S := B ×ˢ ball z.2 a)
    (hB.prod (convex_ball _ _)) (hu'.prod isOpen_ball.uniqueDiffOn)
    (f := fun p => L (p.1.1, 0, u₀ + p.2 • (p.1.2 - u₀)) (0, 0, p.1.2 - u₀))
    ((hL.comp hγ.contDiffOn fun p hp => ⟨hp.1.1, le_rfl,
      segment_ne_zero hu (hball hp.1.2) hp.2, by simpa using hε⟩).clm_apply hd.contDiffOn)
  refine (h z ⟨hz, mem_ball_self ha⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨univ ×ˢ ball z.2 a, isOpen_univ.prod isOpen_ball,
    ⟨mem_univ _, mem_ball_self ha⟩, fun p hp => ⟨hp.2.1, hp.1.2⟩⟩

theorem contDiffAt_directionCutoff {w : Coord n} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (directionCutoff u₀) w :=
  Real.smoothTransition.contDiff.contDiffAt.comp w (((contDiffAt_const.mul
    (contDiffAt_id.inner ℝ contDiffAt_const)).div (contDiffAt_id.norm ℝ hw)
      (norm_ne_zero_iff.2 hw)).add contDiffAt_const)

theorem directionCutoff_eq_zero {w : Coord n} (hw : w ≠ 0) (h : ⟪w, u₀⟫_ℝ ≤ -(‖w‖ / 2)) :
    directionCutoff u₀ w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 * ⟪w, u₀⟫_ℝ / ‖w‖ ≤ -1 := by
    rw [div_le_iff₀ (norm_pos_iff.2 hw)]
    linarith
  linarith

theorem directionCutoff_eq_one {w : Coord n} (h : 0 ≤ ⟪w, u₀⟫_ℝ) : directionCutoff u₀ w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 0 ≤ 2 * ⟪w, u₀⟫_ℝ / ‖w‖ := by positivity
  linarith

/-- **The primitive along the directions is smooth up to the boundary of the base points.** -/
theorem contDiffOn_spherePrimitive (hB : Convex ℝ B) (hu' : UniqueDiffOn ℝ B) (hε : 0 < ε)
    (hL : ContDiffOn ℝ ∞ L (sliceSet B ε)) (hu : ‖u₀‖ = 1) (hv : ⟪v, u₀⟫_ℝ = 0) (hv0 : v ≠ 0) :
    ContDiffOn ℝ ∞ (spherePrimitive L u₀ v) (B ×ˢ {w : Coord n | w ≠ 0}) := by
  rintro z ⟨hz, hz0⟩
  have hu₂ : ‖-u₀‖ = 1 := by rwa [norm_neg]
  have hz0' : 0 < ‖z.2‖ := norm_pos_iff.2 hz0
  have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hφ : ContDiffWithinAt ℝ ∞ (fun p : Coord n × Coord n => directionCutoff u₀ p.2)
      (B ×ˢ univ) z :=
    ((contDiffAt_directionCutoff hz0).comp z contDiffAt_snd).contDiffWithinAt
  have hpt : ∀ {u : Coord n}, ‖u‖ = 1 → ⟪v, u⟫_ℝ = 0 →
      ContDiffWithinAt ℝ ∞ (fun p : Coord n × Coord n => lineTerm L u (p.1, v))
        (B ×ˢ univ) z := fun h1 h2 =>
    ((contDiffWithinAt_lineTerm (z := (z.1, v)) hB hu' hε hL h1 hz
      (by rw [h2]; linarith)).comp (f := fun p : Coord n × Coord n => (p.1, v))
        (s := B ×ˢ (univ : Set (Coord n))) z (contDiffWithinAt_fst.prodMk contDiffWithinAt_const)
        (fun p (hp : p ∈ B ×ˢ (univ : Set (Coord n))) => ⟨hp.1, mem_univ _⟩))
  have hc := (hpt hu hv).sub (hpt hu₂ (by rw [inner_neg_right, hv, neg_zero]))
  refine ContDiffWithinAt.mono ?_ (prod_mono_right (subset_univ _))
  refine ContDiffWithinAt.add ?_ ?_
  · rcases lt_or_ge (-‖z.2‖) ⟪z.2, u₀⟫_ℝ with h | h
    · exact hφ.mul (contDiffWithinAt_lineTerm hB hu' hε hL hu hz h)
    · have hev : ∀ᶠ p : Coord n × Coord n in 𝓝 z, directionCutoff u₀ p.2 = 0 := by
        have ho : IsOpen {p : Coord n × Coord n | ⟪p.2, u₀⟫_ℝ < -(‖p.2‖ / 2)} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        filter_upwards [ho.mem_nhds (show ⟪z.2, u₀⟫_ℝ < -(‖z.2‖ / 2) by linarith),
          (isOpen_ne_fun continuous_snd continuous_const).mem_nhds (x := z) hz0] with p hp hp0
        exact directionCutoff_eq_zero hp0 hp.le
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hev.filter_mono nhdsWithin_le_nhds).mono fun p hp => by simp [hp])
        (by simp [hev.self_of_nhds])
  · rcases lt_or_ge ⟪z.2, u₀⟫_ℝ ‖z.2‖ with h | h
    · exact (contDiffWithinAt_const.sub hφ).mul
        ((contDiffWithinAt_lineTerm hB hu' hε hL hu₂ hz (by rw [inner_neg_right]; linarith)).add hc)
    · have hev : ∀ᶠ p : Coord n × Coord n in 𝓝 z, directionCutoff u₀ p.2 = 1 := by
        have ho : IsOpen {p : Coord n × Coord n | 0 < ⟪p.2, u₀⟫_ℝ} :=
          isOpen_lt (by fun_prop) (by fun_prop)
        filter_upwards [ho.mem_nhds (show 0 < ⟪z.2, u₀⟫_ℝ by linarith)] with p hp
        exact directionCutoff_eq_one hp.le
      exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hev.filter_mono nhdsWithin_le_nhds).mono fun p hp => by simp [hp])
        (by simp [hev.self_of_nhds])

theorem contDiffOn_radialTerm (hB : Convex ℝ B) (hu' : UniqueDiffOn ℝ B)
    (hL : ContDiffOn ℝ ∞ L (sliceSet B ε)) : ContDiffOn ℝ ∞ (radialTerm L) (sliceSet B ε) := by
  rintro c ⟨hc, hρ, hw, hsmall⟩
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (c.2.1 + a) * (‖c.2.2‖ + a) < ε ∧ a < ‖c.2.2‖ := by
    refine Filter.Eventually.and ?_ (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (norm_pos_iff.2 hw)))
    refine eventually_nhdsWithin_of_eventually_nhds ((Continuous.tendsto' (by fun_prop) 0
      (c.2.1 * ‖c.2.2‖) (by simp)).eventually (eventually_lt_nhds hsmall))
  obtain ⟨a, ha, ha1, ha2⟩ :=
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and hev).exists
  have ha0 : (0 : ℝ) < a := ha
  set S : Set (SlicePoint n) := B ×ˢ (Ico 0 (c.2.1 + a) ×ˢ ball c.2.2 a)
  have hS : Convex ℝ S := hB.prod ((convex_Ico _ _).prod (convex_ball _ _))
  have hSu : UniqueDiffOn ℝ S :=
    hu'.prod ((uniqueDiffOn_Ico _ _).prod isOpen_ball.uniqueDiffOn)
  have hmaps : ∀ p ∈ S ×ˢ Icc (0 : ℝ) 1,
      ((p.1.1, p.2 * p.1.2.1, p.1.2.2) : SlicePoint n) ∈ sliceSet B ε := by
    rintro ⟨⟨X, ρ, w⟩, t⟩ ⟨⟨hX, ⟨hρ0, hρa⟩, hwa⟩, ht0, ht1⟩
    rw [mem_ball_iff_norm] at hwa
    have hn : ‖w‖ ≤ ‖c.2.2‖ + a := by linarith [norm_sub_norm_le w c.2.2]
    refine ⟨hX, mul_nonneg ht0 hρ0, fun h => ?_, ?_⟩
    · rw [show w = (0 : Coord n) from h, zero_sub, norm_neg] at hwa
      linarith
    · calc t * ρ * ‖w‖ ≤ 1 * (c.2.1 + a) * (‖c.2.2‖ + a) := by gcongr
        _ < ε := by rw [one_mul]; exact ha1
  have hγ : ContDiff ℝ ∞ fun p : SlicePoint n × ℝ =>
      ((p.1.1, p.2 * p.1.2.1, p.1.2.2) : SlicePoint n) := by fun_prop
  have hd : ContDiff ℝ ∞ fun p : SlicePoint n × ℝ =>
      (((0 : Coord n), p.1.2.1, (0 : Coord n)) : SlicePoint n) := by fun_prop
  have h := ConvexPrimitive.contDiffOn_parametric_integral hS hSu
    (f := fun p => L (p.1.1, p.2 * p.1.2.1, p.1.2.2) (0, p.1.2.1, 0))
    ((hL.comp hγ.contDiffOn hmaps).clm_apply hd.contDiffOn)
  refine (h c ⟨hc, ⟨hρ, by linarith⟩, mem_ball_self ha0⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨univ ×ˢ (Iio (c.2.1 + a) ×ˢ ball c.2.2 a),
    isOpen_univ.prod (isOpen_Iio.prod isOpen_ball),
    ⟨mem_univ _, by show c.2.1 < _; linarith, mem_ball_self ha0⟩,
    fun p hp => ⟨hp.2.1, ⟨hp.2.2.1, hp.1.2.1⟩, hp.1.2.2⟩⟩

/-- **The primitive of a slice is smooth up to `ρ = 0` and up to the boundary.** -/
theorem contDiffOn_slicePrimitive (hB : Convex ℝ B) (hu' : UniqueDiffOn ℝ B) (hε : 0 < ε)
    (hL : ContDiffOn ℝ ∞ L (sliceSet B ε)) (hu : ‖u₀‖ = 1) (hv : ⟪v, u₀⟫_ℝ = 0) (hv0 : v ≠ 0) :
    ContDiffOn ℝ ∞ (slicePrimitive L u₀ v) (sliceSet B ε) :=
  ((contDiffOn_spherePrimitive hB hu' hε hL hu hv hv0).comp
    (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn fun _ hc => ⟨hc.1, hc.2.2.1⟩).add
    (contDiffOn_radialTerm hB hu' hL)

/-- **Where the directional part is exact the primitive is the function less its first value.** -/
theorem spherePrimitive_eq (hu : ‖u₀‖ = 1) (hv : ⟪v, u₀⟫_ℝ = 0) (hv0 : v ≠ 0) {X : Coord n}
    {H : Coord n → ℝ}
    (hH : ∀ w : Coord n, w ≠ 0 → ∀ d : Coord n,
      HasDerivAt (fun s : ℝ => H (w + s • d)) (L (X, 0, w) (0, 0, d)) 0)
    (hc : ContinuousOn (fun w => L (X, 0, w)) {w : Coord n | w ≠ 0}) {w : Coord n} (hw : w ≠ 0) :
    spherePrimitive L u₀ v (X, w) = H w - H u₀ := by
  have hline : ∀ {u : Coord n}, ‖u‖ = 1 → ∀ {y : Coord n}, -‖y‖ < ⟪y, u⟫_ℝ →
      lineTerm L u (X, y) = H y - H u := by
    intro u h1 y h2
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => H (u + s • (y - u)))
        (L (X, 0, u + t • (y - u)) (0, 0, y - u)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have h0 : HasDerivAt (fun s : ℝ => H (u + t • (y - u) + s • (y - u)))
          (L (X, 0, u + t • (y - u)) (0, 0, y - u)) (t - t) := by
        rw [sub_self]
        exact hH _ (segment_ne_zero h1 h2 ht) (y - u)
      refine (h0.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show H (u + s • (y - u)) = H (u + t • (y - u) + (s - t) • (y - u))
      congr 1
      rw [sub_smul]
      abel
    have hi : ContinuousOn (fun t : ℝ => L (X, 0, u + t • (y - u)) (0, 0, y - u)) (Icc 0 1) :=
      (hc.comp (Continuous.continuousOn (by fun_prop))
        fun t ht => segment_ne_zero h1 h2 ht).clm_apply continuousOn_const
    rw [lineTerm, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hi.intervalIntegrable_of_Icc zero_le_one)]
    simp
  have hu₂ : ‖-u₀‖ = 1 := by rwa [norm_neg]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : directionCutoff u₀ w * lineTerm L u₀ (X, w) =
      directionCutoff u₀ w * (H w - H u₀) := by
    rcases lt_or_ge (-‖w‖) ⟪w, u₀⟫_ℝ with h | h
    · rw [hline hu h]
    · rw [directionCutoff_eq_zero hw (by linarith), zero_mul, zero_mul]
  have h2 : (1 - directionCutoff u₀ w) * lineTerm L (-u₀) (X, w) =
      (1 - directionCutoff u₀ w) * (H w - H (-u₀)) := by
    rcases lt_or_ge ⟪w, u₀⟫_ℝ ‖w‖ with h | h
    · rw [hline hu₂ (by rw [inner_neg_right]; linarith)]
    · rw [directionCutoff_eq_one (by linarith), sub_self, zero_mul, zero_mul]
  simp only [spherePrimitive]
  rw [mul_add (1 - directionCutoff u₀ w), h1, h2, hline hu (by rw [hv]; linarith),
    hline hu₂ (by rw [inner_neg_right, hv]; linarith)]
  ring

end QuantisationTheory.BVBFV

end
