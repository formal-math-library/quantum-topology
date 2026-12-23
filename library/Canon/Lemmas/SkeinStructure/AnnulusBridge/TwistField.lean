/-
A flat strip of bands in a cube, twisted, in the skein of a plane region.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Upright
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Value
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Lemmas.Homfly.Writhe.Twist

/-!
# The twist of a flat strip

Let bands over a plane region run through a cube over the region as the flat strip, forward.  The
strip surgery by the twisted strip keeps the centre lines.  A field that turns once in the cube
and is the mixed field of the flat bands elsewhere shows the positive curl, so the element of the
twisted bands is `v⁻¹` times that of the flat ones.

## Main results

* `SkeinStructure.BandBridge.isBandsIn_twisted`: the twisted bands.
* `SkeinStructure.BandBridge.bandValue_twisted`: the relation.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein SelfLinkingOrder Filter Topology
open Skein.StripSurgery (IsWide coord)
open Knot.BallCurve (vec)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {F : Set ℂ} {b : Fin n → ℝ × ℝ → R3} {φ J : R3 → R3} {χ : R3 → ℝ} {i₀ : Fin n}
  {t₀ c e : ℝ}

/-- The bands with the flat strip replaced by the twisted one. -/
def twisted (b : Fin n → ℝ × ℝ → R3) (φ : R3 → R3) (i₀ : Fin n) (t₀ c e : ℝ) :
    Fin n → ℝ × ℝ → R3 :=
  StripSurgery.strip b φ i₀ t₀ c e twistedStrip

/-- The twisted strip is the flat one for `2 ≤ |t|`. -/
theorem twistedStrip_flat {t : ℝ} (ht : 2 ≤ |t|) (s : ℝ) :
    twistedStrip (t, s) = !₂[t, s / 4, 0] :=
  (StripSurgery.isStripOn_twistedStrip Fin.elim0).flat t s ht

/-- Vectors with independent images are independent. -/
theorem det3E_ne_zero_of_map (L : R3 →L[ℝ] R3) {T S W : R3}
    (h : det3E (L T) (L S) (L W) ≠ 0) : det3E T S W ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have e : w 0 • T + w 1 • S + w 2 • W = 0 := by
    ext k
    have := congrFun hv k
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h3 := eq_zero_of_det3E_ne_zero h (x := w 0) (y := w 1) (z := w 2)
    (by rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, e, map_zero])
  refine hw (funext fun i => ?_)
  fin_cases i
  exacts [h3.1, h3.2.1, h3.2.2]

section

variable (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c e)
include h

/-- The twisted bands are a family of bands. -/
theorem isBandFamily_twisted : IsBandFamily (𝓡 3) (twisted b φ i₀ t₀ c e) := by
  have h1 := (StripSurgery.isBandFamily_surgery h
    (StripSurgery.isStripOn_twistedStrip Fin.elim0)).reindex (Fin.castAdd_injective n 0)
  simp only [StripSurgery.surgery_castAdd] at h1
  exact h1

/-- The twisted bands cover the old ones outside the cube and the twisted strip in it. -/
theorem bandSet_twisted : bandSet (twisted b φ i₀ t₀ c e) =
    (bandSet b \ φ '' standardBall) ∪
      φ '' (twistedStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  have h1 := StripSurgery.bandSet_surgery h (StripSurgery.isStripOn_twistedStrip Fin.elim0)
  rw [StripSurgery.stripSet, iUnion_of_empty, union_empty] at h1
  rw [← h1]
  ext x
  constructor
  · rintro ⟨i, τ, s, hs, rfl⟩
    exact ⟨Fin.castAdd 0 i, τ, s, hs, congrFun (StripSurgery.surgery_castAdd i) (τ, s)⟩
  · rintro ⟨i, τ, s, hs, rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨i, τ, s, hs, (congrFun (StripSurgery.surgery_castAdd i) (τ, s)).symm⟩
    | right j => exact j.elim0

/-- The twisted bands lie over the region with the cube. -/
theorem isBandsIn_twisted (hb : IsBandsIn F b) (hball : φ '' standardBall ⊆ thickening F) :
    IsBandsIn F (twisted b φ i₀ t₀ c e) := by
  refine ⟨isBandFamily_twisted h, ?_⟩
  rw [bandSet_twisted h]
  refine union_subset (sdiff_subset.trans hb.2) ((image_mono ?_).trans hball)
  rintro p ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
  exact (StripSurgery.isStripOn_twistedStrip Fin.elim0).mem t ht s (abs_le.2 hs)

/-- The twisted bands have the centre lines of the old ones. -/
theorem twisted_zero (i : Fin n) (τ : ℝ) : twisted b φ i₀ t₀ c e i (τ, 0) = b i (τ, 0) := by
  rcases StripSurgery.strip_cases h (fun t s ht => twistedStrip_flat ht s) i τ
    (s := 0) (by simp) with ⟨rfl, hτ, heq⟩ | ⟨heq, -, -⟩
  · rw [twisted, heq, h.apply_eq hτ (by simp)]
    simp [twistedStrip]
  · exact heq

/-- A centre line meets the cube only along the axis of the strip. -/
theorem centre_mem_iff (i : Fin n) (τ : ℝ) :
    b i (τ, 0) ∈ φ '' standardBall ↔ i = i₀ ∧ |coord t₀ c τ| ≤ 3 := by
  refine ⟨h.of_mem_image (by simp), ?_⟩
  rintro ⟨rfl, hτ⟩
  rw [h.apply_eq hτ (by simp)]
  exact mem_image_of_mem φ (StripSurgery.flat_mem_standardBall hτ (by simp))

/-- On the window the centre line is the axis in the cube. -/
theorem centre_eq_axis {τ : ℝ} (hτ : |coord t₀ c τ| ≤ 3) :
    b i₀ (τ, 0) = φ (axisStrand (coord t₀ c τ)) := by
  rw [h.apply_eq hτ (by simp)]
  simp [axisStrand, AxisStrands.toLp_eq_vec]

end

/-- The slices of the flat and of the twisted strip. -/
theorem deriv_twist_slices (x : ℝ) :
    deriv (fun y => flatStrip (y, 0)) x = vec 1 0 0 ∧
      deriv (fun s => flatStrip (x, s)) 0 = vec 0 (1 / 4) 0 ∧
      HasDerivAt (fun s => twistedStrip (x, s))
        (vec 0 (Real.cos (twistAngle x) / 4) (Real.sin (twistAngle x) / 4)) 0 := by
  have hq : HasDerivAt (fun s : ℝ => s / 4) (1 / 4) 0 := (hasDerivAt_id' (0 : ℝ)).div_const 4
  have k0 := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun y => flatStrip (y, 0)) = axisStrand from
      funext fun y => by simp [flatStrip, axisStrand, AxisStrands.toLp_eq_vec]]
    exact deriv_axisStrand x
  · rw [show (fun s => flatStrip (x, s)) = fun s => vec x (s / 4) 0 from
      funext fun s => by simp [flatStrip, AxisStrands.toLp_eq_vec]]
    exact (Knot.BallCurve.hasDerivAt_vec (hasDerivAt_const (0 : ℝ) x) hq k0).deriv
  · rw [show (fun s => twistedStrip (x, s)) = fun s => vec x (s / 4 * Real.cos (twistAngle x))
      (s / 4 * Real.sin (twistAngle x)) from
      funext fun s => by simp [twistedStrip, AxisStrands.toLp_eq_vec]]
    convert Knot.BallCurve.hasDerivAt_vec (hasDerivAt_const (0 : ℝ) x) (hq.mul_const _)
      (hq.mul_const _) using 2 <;> ring

/-- The length of the upward field of a chart seen through the chart. -/
def upScale (J : R3 → R3) (p : R3) : ℝ :=
  fderiv ℝ J p (upField J p) 2

/-- The field which makes `k` turns in the cube. -/
def turnField (J φ : R3 → R3) (k : ℤ) (p : R3) (x : ℝ) : R3 :=
  upScale J p • fderiv ℝ φ (axisStrand x) (twistFrame k x)

/-- Inside the cube the upward field is the scaled image of the vertical. -/
theorem upField_eq_scale (hC : IsCubeChart J φ) {x : R3} (hx : x ∈ standardBall) :
    0 < upScale J (φ x) ∧ upField J (φ x) = upScale J (φ x) • fderiv ℝ φ x vertical := by
  have e : upScale J (φ x) = (fderiv ℝ J (φ x)).det := by
    rw [upScale, fderiv_upField]
    simp [vertical]
  refine ⟨e ▸ hC.det_pos _, hC.injective_fderiv (φ x) ?_⟩
  rw [fderiv_upField, map_smul, hC.fderiv_left_inv x hx, e]

/-- The field of the twisted bands: turning in the window, mixed elsewhere. -/
def spinField (χ : R3 → ℝ) (J φ : R3 → R3) (b : Fin n → ℝ × ℝ → R3) (i₀ : Fin n) (t₀ c : ℝ)
    (i : Fin n) (s : ℝ) : R3 :=
  open Classical in
  if i = i₀ ∧ |coord t₀ c s| ≤ 9 / 4 then turnField J φ 1 (b i (s, 0)) (coord t₀ c s)
  else mixField χ J b i s

section

variable (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c 1)
  (hC : IsCubeChart J φ)
include h hC

/-- The flat bands are upright in the cube when they run forward. -/
theorem standsUp_flat (hb : IsBandsIn F b) (hc : 0 < c) :
    StandsUp J (φ '' standardBall) b := by
  intro i s hs
  obtain ⟨rfl, hτ⟩ := (centre_mem_iff h i s).1 hs
  obtain ⟨-, -, eA, eS⟩ := hC.piece_data (σ := flatStrip) hb (contDiff_euclidean.2 fun k => by
      fin_cases k <;> simp [flatStrip]
      exacts [contDiff_fst, contDiff_snd.div_const 4, contDiff_const])
    (fun y hy => StripSurgery.flat_mem_standardBall (abs_le.2 hy) (by simp)) h.c_ne one_ne_zero
    h.strip (abs_le.1 hτ) (k := round (s - t₀)) (StripSurgery.mul_coord h.c_ne t₀ s).symm
  rw [(deriv_twist_slices _).1] at eA
  rw [(deriv_twist_slices _).2.1] at eS
  rw [area, flatArea, eA, eS]
  simp [hc]

/-- On the window the velocity of the centre line is along the axis. -/
theorem centre_deriv (hb : IsBandsIn F b) {τ : ℝ} (hτ : |coord t₀ c τ| ≤ 3) :
    deriv (level b 0 i₀) τ =
      c⁻¹ • fderiv ℝ φ (axisStrand (coord t₀ c τ)) (deriv axisStrand (coord t₀ c τ)) := by
  obtain ⟨-, eT, -, -⟩ := hC.piece_data (σ := flatStrip) hb (contDiff_euclidean.2 fun k => by
      fin_cases k <;> simp [flatStrip]
      exacts [contDiff_fst, contDiff_snd.div_const 4, contDiff_const])
    (fun y hy => StripSurgery.flat_mem_standardBall (abs_le.2 hy) (by simp)) h.c_ne one_ne_zero
    h.strip (abs_le.1 hτ) (k := round (τ - t₀)) (StripSurgery.mul_coord h.c_ne t₀ τ).symm
  rw [(deriv_twist_slices _).1] at eT
  rw [eT, deriv_axisStrand]
  simp [flatStrip, axisStrand, AxisStrands.toLp_eq_vec]

omit hC in
/-- Framed curves along the centre lines with a field that makes `k` turns in the cube show the
strand with `k` turns. -/
theorem showsPicture_turns (hb : IsBandsIn F b) (hC : IsCubeChart J φ) (hc : 0 < c) {k : ℤ}
    {W : Fin n → ℝ → R3} (hW : ∀ τ, |coord t₀ c τ| ≤ 3 →
      W i₀ τ = turnField J φ k (b i₀ (τ, 0)) (coord t₀ c τ)) :
    ShowsPicture φ (twistedStrand k) (closedCurves (level b 0) W) := by
  rw [ShowsPicture, points_closedCurves,
    show twistedStrand k = framedPointsOn axisStrand (twistFrame k) univ by
      rw [twistedStrand, show (fun t : ℝ => (!₂[t, 0, 0] : R3)) = axisStrand from
        funext fun t => AxisStrands.toLp_eq_vec t 0 0]]
  ext q
  constructor
  · rintro ⟨hq, hqK⟩
    obtain ⟨i, τ, -, x, y, w, hx, hy, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨rfl, hτ⟩ := (centre_mem_iff h i τ).1 hqK
    have hxb := (axisStrand_mem_iff _).2 (abs_le.1 hτ)
    obtain ⟨hμ, -⟩ := upField_eq_scale hC hxb
    have e := centre_eq_axis h hτ
    refine ⟨(axisStrand (coord t₀ c τ), (x / c) • deriv axisStrand (coord t₀ c τ),
      (y * upScale J (b i (τ, 0))) • twistFrame k (coord t₀ c τ) +
        (w / c) • deriv axisStrand (coord t₀ c τ)),
      ⟨⟨_, mem_univ _, _, _, _, div_pos hx hc, mul_pos hy (e ▸ hμ), rfl⟩, hxb⟩, ?_⟩
    refine Prod.ext e.symm (Prod.ext ?_ ?_)
    · simp only [map_smul, centre_deriv h hC hb hτ, smul_smul, div_eq_mul_inv]
    · simp only [map_add, map_smul, centre_deriv h hC hb hτ, hW τ hτ, turnField, smul_smul,
        div_eq_mul_inv]
  · rintro ⟨p, ⟨⟨x, -, a, y, w, ha, hy, rfl⟩, hpb⟩, rfl⟩
    have hx := abs_le.2 ((axisStrand_mem_iff x).1 hpb)
    have hco : coord t₀ c (t₀ + c * x) = x := by
      have hct : |c * x| < 1 / 2 := by
        rw [abs_mul]
        nlinarith [h.abs_c_lt, abs_nonneg c, abs_nonneg x]
      simpa using StripSurgery.coord_apply h.c_ne t₀ hct 0
    have hτ : |coord t₀ c (t₀ + c * x)| ≤ 3 := by rwa [hco]
    have e := centre_eq_axis h hτ
    have hT := centre_deriv h hC hb hτ
    have hWx := hW _ hτ
    rw [hco] at e hT hWx
    have hμ : 0 < upScale J (b i₀ (t₀ + c * x, 0)) := e ▸ (upField_eq_scale hC hpb).1
    refine ⟨mem_iUnion.2 ⟨i₀, t₀ + c * x, mem_univ _, a * c, y / upScale J (b i₀ (t₀ + c * x, 0)),
      w * c, mul_pos ha hc, div_pos hy hμ, ?_⟩, mem_image_of_mem φ hpb⟩
    refine Prod.ext e.symm (Prod.ext ?_ ?_)
    · simp only [map_smul, hT, smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    · simp only [map_add, map_smul, hT, hWx, turnField, smul_smul, mul_assoc,
        mul_inv_cancel₀ hc.ne', mul_one, div_mul_cancel₀ _ hμ.ne']

variable (hK : ∀ x ∈ φ '' standardBall, χ x = 1)
include hK

/-- In the cube the mixed field is the field without turns. -/
theorem mixField_eq_turnField {τ : ℝ} (hτ : |coord t₀ c τ| ≤ 3) :
    mixField χ J b i₀ τ = turnField J φ 0 (b i₀ (τ, 0)) (coord t₀ c τ) := by
  have hx := (axisStrand_mem_iff _).2 (abs_le.1 hτ)
  have e := centre_eq_axis h hτ
  rw [mixField, turnField, hK _ (e ▸ mem_image_of_mem φ hx), sub_self, zero_smul, zero_add,
    one_smul, e, (upField_eq_scale hC hx).2]
  simp [twistFrame, vertical]

/-- Beyond the turn the field of the twisted bands is the mixed field. -/
theorem spinField_eq_mixField {i : Fin n} {τ : ℝ} (hτ : i = i₀ → 2 ≤ |coord t₀ c τ|) :
    spinField χ J φ b i₀ t₀ c i τ = mixField χ J b i τ := by
  unfold spinField
  split_ifs with hi
  · obtain ⟨rfl, hle⟩ := hi
    rw [mixField_eq_turnField h hC hK (by linarith), turnField, turnField,
      AxisStrands.twistFrame_far _ (hτ rfl), AxisStrands.twistFrame_far _ (hτ rfl)]
  · rfl

/-- On the window the field of the twisted bands makes one turn. -/
theorem spinField_eq_turnField {τ : ℝ} (hτ : |coord t₀ c τ| ≤ 3) :
    spinField χ J φ b i₀ t₀ c i₀ τ = turnField J φ 1 (b i₀ (τ, 0)) (coord t₀ c τ) := by
  by_cases h1 : |coord t₀ c τ| ≤ 9 / 4
  · rw [spinField, if_pos ⟨rfl, h1⟩]
  · rw [spinField_eq_mixField h hC hK fun _ => by linarith, mixField_eq_turnField h hC hK hτ,
      turnField, turnField, AxisStrands.twistFrame_far _ (by linarith),
      AxisStrands.twistFrame_far _ (by linarith)]

variable (hb : IsBandsIn F b) (hχ : IsBump J (φ '' standardBall) b χ)
include hb hχ

/-- The field of the twisted bands is smooth and periodic. -/
theorem spinField_regular (i : Fin n) :
    ContDiff ℝ ∞ (spinField χ J φ b i₀ t₀ c i) ∧ Periodic (spinField χ J φ b i₀ t₀ c i) 1 := by
  have hm := mixField_regular hC.contDiff_inv hb hχ i
  refine ⟨contDiff_iff_contDiffAt.2 fun τ => ?_, fun τ => ?_⟩
  · by_cases hi : i = i₀ ∧ |coord t₀ c τ| < 5 / 2
    · obtain ⟨rfl, hτ⟩ := hi
      have hs : ContDiff ℝ ∞ fun u : ℝ => turnField J φ 1 (b i (u, 0))
          ((u - t₀ - round (τ - t₀)) / c) := by
        have hx : ContDiff ℝ ∞ fun u : ℝ => (u - t₀ - round (τ - t₀)) / c := by fun_prop
        have hp : ContDiff ℝ ∞ fun u : ℝ => b i (u, 0) :=
          (hb.contDiff i).comp (contDiff_id.prodMk contDiff_const)
        have hax : ContDiff ℝ ∞ axisStrand :=
          Knot.BallCurve.contDiff_vec contDiff_id contDiff_const contDiff_const
        have hJ := hC.contDiff_inv
        have hμ : ContDiff ℝ ∞ fun u : ℝ => upScale J (b i (u, 0)) :=
          contDiff_euclidean.1 (((hJ.fderiv_right (by simp)).comp hp).clm_apply
            ((contDiff_upField hJ).comp hp)) 2
        exact hμ.smul (((hC.contDiff.fderiv_right (by simp)).comp (hax.comp hx)).clm_apply
          ((AxisStrands.contDiff_twistFrame 1).comp hx))
      refine hs.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(StripSurgery.continuous_abs_coord t₀).continuousAt.eventually
          (gt_mem_nhds hτ), StripSurgery.eventually_coord_eq h (τ₀ := τ) (by linarith)]
        with u hu hu'
      rw [spinField_eq_turnField h hC hK (by linarith), hu']
    · refine hm.1.contDiffAt.congr_of_eventuallyEq ?_
      by_cases hi' : i = i₀
      · have hτ : 2 < |coord t₀ c τ| := by
          have := not_lt.1 fun hlt => hi ⟨hi', hlt⟩
          linarith
        filter_upwards [(StripSurgery.continuous_abs_coord t₀).continuousAt.eventually
          (lt_mem_nhds hτ)] with u hu
        exact spinField_eq_mixField h hC hK fun _ => hu.le
      · exact Eventually.of_forall fun u => spinField_eq_mixField h hC hK fun e => absurd e hi'
  · simp only [spinField, StripSurgery.coord_add_one, hb.1.2.1 i τ 0, hm.2 τ]

/-- The field of the twisted bands is transverse to them. -/
theorem det_spinField_ne_zero (hc : 0 < c) (hT : IsBandsIn F (twisted b φ i₀ t₀ c 1)) (i : Fin n)
    (τ : ℝ) : det3E (deriv (level (twisted b φ i₀ t₀ c 1) 0 i) τ)
      (side (twisted b φ i₀ t₀ c 1) 0 i τ) (spinField χ J φ b i₀ t₀ c i τ) ≠ 0 := by
  have hl : level (twisted b φ i₀ t₀ c 1) 0 i = level b 0 i := funext (twisted_zero h i)
  rw [hl]
  by_cases hi : i = i₀ ∧ |coord t₀ c τ| < 5 / 2
  · obtain ⟨rfl, hτ⟩ := hi
    set x := coord t₀ c τ with hxdef
    have hxb := (axisStrand_mem_iff x).2 (abs_le.1 (hτ.le.trans (by norm_num)))
    have hside : side (twisted b φ i t₀ c 1) 0 i τ = fderiv ℝ φ (axisStrand x)
        (vec 0 (Real.cos (twistAngle x) / 4) (Real.sin (twistAngle x) / 4)) := by
      have h1 : HasDerivAt (fun s => twisted b φ i t₀ c 1 i (τ, s))
          (fderiv ℝ φ (axisStrand x)
            (vec 0 (Real.cos (twistAngle x) / 4) (Real.sin (twistAngle x) / 4))) 0 := by
        have e0 : twistedStrip (x, 0) = axisStrand x := by
          simp [twistedStrip, axisStrand, AxisStrands.toLp_eq_vec]
        have hd : HasFDerivAt φ (fderiv ℝ φ (axisStrand x)) (twistedStrip (x, 0)) := by
          rw [e0]
          exact (hC.contDiff.differentiable (by simp) (axisStrand x)).hasFDerivAt
        refine (hd.comp_hasDerivAt 0 (deriv_twist_slices x).2.2).congr_of_eventuallyEq ?_
        filter_upwards [((Continuous.prodMk_right τ).continuousAt (x := 0)).eventually
          (StripSurgery.strip_eventuallyEq_of_lt h (fun t s ht => twistedStrip_flat ht s)
            (s := 0) hτ (by simp))] with s hs
        rw [twisted, hs, comp_apply, one_mul, hxdef, coord]
        congr 3
        ring
      exact h1.unique (((hT.contDiff i).differentiable (by simp) (τ, 0)).hasFDerivAt.comp_hasDerivAt
        0 ((hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id' 0))) |>.symm
    rw [hside, centre_deriv h hC hb (hτ.le.trans (by norm_num)), deriv_axisStrand,
      spinField_eq_turnField h hC hK (hτ.le.trans (by norm_num)), turnField,
      centre_eq_axis h (hτ.le.trans (by norm_num)), ← hxdef]
    refine det3E_ne_zero_of_map (fderiv ℝ J (φ (axisStrand x))) ?_
    simp only [map_smul, hC.fderiv_left_inv _ hxb]
    have hμ := (upField_eq_scale hC hxb).1
    have : det3E (c⁻¹ • vec 1 0 0)
        (vec 0 (Real.cos (twistAngle x) / 4) (Real.sin (twistAngle x) / 4))
        (upScale J (φ (axisStrand x)) • twistFrame 1 x) =
          c⁻¹ * upScale J (φ (axisStrand x)) / 4 := by
      simp [det3E, Matrix.det_fin_three, twistFrame, twistAngle]
      linear_combination c⁻¹ * upScale J (φ (axisStrand x)) / 4 *
        Real.cos_sq_add_sin_sq (2 * Real.pi * Real.smoothTransition ((x + 1) / 2))
    rw [this]
    positivity
  · have hτ : i = i₀ → 2 < |coord t₀ c τ| := fun e => by
      have := not_lt.1 fun hlt => hi ⟨e, hlt⟩
      linarith
    have hs : side (twisted b φ i₀ t₀ c 1) 0 i τ = side b 0 i τ :=
      congrArg (fun A : ℝ × ℝ →L[ℝ] R3 => A (0, 1))
        (StripSurgery.strip_eventuallyEq_of_gt h (fun t s ht => twistedStrip_flat ht s)
          hτ (by simp)).fderiv_eq
    rw [hs, spinField_eq_mixField h hC hK fun e => (hτ e).le]
    exact (det_mixField_pos hb hb hχ follows_self i τ).ne'

end

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R}

/-- **The twisted bands**: their element is `v⁻¹` times that of the flat ones. -/
theorem bandValue_twisted (h : IsWide (𝓡 3) (Manifold.Orientation.euclidean 3) b φ i₀ t₀ c 1)
    (hc : 0 < c) (hb : IsBandsIn F b) (hball : φ '' standardBall ⊆ thickening F) :
    bandValue F v z (twisted b φ i₀ t₀ c 1) (isBandsIn_twisted h hb hball) =
      (↑v⁻¹ : R) • bandValue F v z b hb := by
  obtain ⟨J, hC⟩ := exists_isCubeChart h.isOrientedBall
  obtain ⟨χ, hχ⟩ := exists_bump hC.contDiff_inv hb hC.isClosed_cube (standsUp_flat h hC hb hc)
  have hK : ∀ x ∈ φ '' standardBall, χ x = 1 := hχ.2.1
  have hT := isBandsIn_twisted h hb hball
  have hl : level (twisted b φ i₀ t₀ c 1) 0 = level b 0 :=
    funext fun i => funext (twisted_zero h i)
  have hreg := spinField_regular h hC hK hb hχ
  have hcT := hT.isCurvesIn_transverse (fun i => (hreg i).1) (fun i => (hreg i).2)
    (det_spinField_ne_zero h hC hK hb hχ hc hT)
  have hcT' : IsCurvesIn F (level b 0) (spinField χ J φ b i₀ t₀ c) := hl ▸ hcT
  have hcls : bandClass F (twisted b φ i₀ t₀ c 1) hT = curveClass F (level b 0) _ hcT' :=
    (bandClass_eq_of_transverse hT (fun i => (hreg i).1) (fun i => (hreg i).2)
      (det_spinField_ne_zero h hC hK hb hχ hc hT)).trans (curveClass_congr hl rfl)
  have hcb : IsCurvesIn F (level b 0) (mixField χ J b) :=
    isCurvesIn_mixField hC.contDiff_inv hb hb hχ follows_self
  have hoff : AgreeOff φ (closedCurves (level b 0) (spinField χ J φ b i₀ t₀ c))
      (closedCurves (level b 0) (mixField χ J b)) := by
    have he : ∀ i τ, b i (τ, 0) ∉ φ '' standardBall →
        spinField χ J φ b i₀ t₀ c i τ = mixField χ J b i τ := fun i τ hn =>
      spinField_eq_mixField h hC hK fun e => by
        by_contra hlt
        exact hn ((centre_mem_iff h i τ).2 ⟨e, by linarith [not_le.1 hlt]⟩)
    rw [AgreeOff, points_closedCurves, points_closedCurves]
    ext q
    simp only [Set.mem_sdiff, mem_iUnion, mem_preimage]
    constructor
    all_goals
      rintro ⟨⟨i, τ, hu, x, y, w, hx, hy, rfl⟩, hq⟩
      refine ⟨⟨i, τ, hu, x, y, w, hx, hy, ?_⟩, hq⟩
      rw [he i τ hq]
  rw [bandValue_eq_mk hcls,
    bandValue_eq_mk (bandClass_eq_mixField hC.contDiff_inv hb hb hχ follows_self)]
  show ClosedSkein.proj F 1 v z _ = (↑v⁻¹ : R) • ClosedSkein.proj F 1 v z _
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ClosedSkein.proj_eq_proj_iff]
  refine Submodule.subset_span (Or.inl (Or.inr ⟨φ, ⟨_, hcT'.isSurfaceTangle⟩,
    ⟨_, hcb.isSurfaceTangle⟩, ⟨h.isOrientedBall, hball⟩,
    showsPicture_turns h hb hC hc fun τ hτ => spinField_eq_turnField h hC hK hτ,
    showsPicture_turns h hb hC hc fun τ hτ => mixField_eq_turnField h hC hK hτ, hoff, ?_⟩))
  rw [Units.val_one, one_mul]

end SkeinStructure.BandBridge
