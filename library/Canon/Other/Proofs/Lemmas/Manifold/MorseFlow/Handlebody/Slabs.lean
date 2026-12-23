import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBands
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Slabs about the descending discs of the saddles of index one

Below a level of the collar the points whose orbits pass close to a saddle of index one form a
slab, the product of a disc and an interval: in the chart a flat disc across the branches, and
from its rim on the orbits up to the level, taken a little further from the saddle the later they
are. So orbits enter a slab through its two faces and never leave it below the level.

## Main definitions

* `HeegaardFlow.MiddleSurface.SaddleBands.IsAboveTubes`: a time above all the tubes;
* `HeegaardFlow.MiddleSurface.SaddleBands.slab`: the parametrised slab of a saddle.

## Main results

* `HeegaardFlow.MiddleSurface.SaddleBands.slab_eq_collar`: the slab off its axis in the collar;
* `HeegaardFlow.MiddleSurface.SaddleBands.slab_injective`: slabs are embedded and disjoint.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- A point of space with the given first coordinate and plane part. -/
def axialPoint (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[σ, v 0, v 1]

/-- Its first coordinate. -/
@[simp]
theorem axialPoint_zero (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : axialPoint σ v 0 = σ := by
  simp [axialPoint]

/-- The point depends continuously on its two parts. -/
@[fun_prop]
theorem continuous_axialPoint :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => axialPoint p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
  fin_cases l <;> simp <;> fun_prop

/-- The two parts are determined by the point. -/
theorem axialPoint_injective {σ σ' : ℝ} {v v' : EuclideanSpace ℝ (Fin 2)}
    (h : axialPoint σ v = axialPoint σ' v') : σ = σ' ∧ v = v' := by
  refine ⟨by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h, PiLp.ext fun l => ?_⟩
  fin_cases l
  · simpa [axialPoint] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  · simpa [axialPoint] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h

/-- The linear flow of index one acts on the two parts. -/
theorem linFlow_axialPoint (t σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    linFlow 1 t (axialPoint σ v) = axialPoint (exp (-t) * σ) (exp t • v) := by
  ext l; fin_cases l <;> simp [axialPoint, morseSign]

/-- A point lies in a cube when both parts are small. -/
theorem axialPoint_mem_coordBox {r σ : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hσ : |σ| ≤ r)
    (hv : ‖v‖ ≤ r) : axialPoint σ v ∈ coordBox r := fun l => by
  fin_cases l
  · simpa [axialPoint] using hσ
  · simpa [axialPoint] using (PiLp.norm_apply_le v 0).trans hv
  · simpa [axialPoint] using (PiLp.norm_apply_le v 1).trans hv

/-- A point near the ring is on the tube. -/
theorem exists_saddleTube_eq_axialPoint {r η σ : ℝ} (hr : 0 < r) (hσ : |σ| ≤ η) (hη : 0 < η)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = r / 2) :
    ∃ x, saddleTube r η (x, tan (σ / η)) = axialPoint σ v := by
  have hmem : axialPoint 0 v ∈ saddleRing r := by
    refine ⟨by simp, ?_⟩
    rw [← hv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [radialSq, axialPoint]
  obtain ⟨x, hx⟩ := exists_saddleTube_eq (η := η) hr hmem
  have ha : arctan (tan (σ / η)) = σ / η := by
    have h1 : |σ / η| ≤ 1 := by rwa [abs_div, abs_of_pos hη, div_le_one hη]
    refine arctan_tan ?_ ?_ <;> linarith [abs_le.1 h1, pi_gt_three]
  refine ⟨x, ?_⟩
  ext l
  fin_cases l
  · simp [saddleTube, axialPoint, ha]
    field_simp
  · simpa [saddleTube, axialPoint] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) hx
  · simpa [saddleTube, axialPoint] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) hx

/-- A point of the closed disc times the interval. -/
abbrev SlabDomain := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1

namespace HeegaardFlow.MiddleSurface.SaddleBands

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}
  (B : m.SaddleBands) (q : H.zeros 1)

/-- The point of the manifold with the given axial parts in the chart of a saddle. -/
def chartPoint (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : M.carrier :=
  (B.chart q).symm (axialPoint σ v)

/-- The time of a point on the tube, counted from the middle surface. -/
def tubeTime (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (m.coords (B.chartPoint q σ v)).2

/-- The time `c` is above all the tubes of thickness at most the thickness of the bands. -/
def IsAboveTubes (c : ℝ) : Prop :=
  ∀ q σ v, |σ| ≤ B.thickness → ‖v‖ = B.radius q / 2 → B.tubeTime q σ v < c

/-- The unit of height of a slab: half the thickness of the bands. -/
def slabHeight : ℝ := B.thickness / 2

/-- The radial vector of length half the radius. -/
def rimVector (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (B.radius q / 2 / ‖z‖) • z

/-- The slab of a saddle below the time `c`. -/
def slab (c : ℝ) (w : SlabDomain) : M.carrier :=
  if ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 then
    B.chartPoint q (w.2 * B.slabHeight) (B.radius q • (w.1 : EuclideanSpace ℝ (Fin 2)))
  else
    let σ := w.2 * B.slabHeight * (1 / 2 + ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)
    H.flow ((2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ - 1) * (c - B.tubeTime q σ (B.rimVector q w.1)))
      (B.chartPoint q σ (B.rimVector q w.1))

theorem slabHeight_pos : 0 < B.slabHeight := half_pos B.thickness_pos

theorem norm_rimVector {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) :
    ‖B.rimVector q z‖ = B.radius q / 2 := by
  rw [rimVector, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (half_pos (B.radius_pos q))
    (norm_pos_iff.2 hz)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]

theorem abs_le_radius {σ : ℝ} (hσ : |σ| ≤ B.thickness) : |σ| ≤ B.radius q := by
  linarith [B.two_mul_thickness_le q, B.thickness_pos]

/-- The tube in axial coordinates lies off both graphs. -/
theorem axialPoint_mem_chartDomain {σ : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hσ : |σ| ≤ B.thickness) (hv : ‖v‖ = B.radius q / 2) :
    axialPoint σ v ∈ m.chartDomain (B.chart q) := by
  obtain ⟨x, hx⟩ := exists_saddleTube_eq_axialPoint (B.radius_pos q) hσ B.thickness_pos hv
  exact hx ▸ B.tube_mem q _

/-- Feet on the tubes determine the saddle and both parts. -/
theorem foot_chartPoint_injective {q' : H.zeros 1} {σ σ' : ℝ}
    {v v' : EuclideanSpace ℝ (Fin 2)} (hσ : |σ| ≤ B.thickness) (hv : ‖v‖ = B.radius q / 2)
    (hσ' : |σ'| ≤ B.thickness) (hv' : ‖v'‖ = B.radius q' / 2)
    (h : m.foot (B.chartPoint q σ v) = m.foot (B.chartPoint q' σ' v')) :
    q = q' ∧ σ = σ' ∧ v = v' := by
  obtain ⟨x, hx⟩ := exists_saddleTube_eq_axialPoint (B.radius_pos q) hσ B.thickness_pos hv
  obtain ⟨x', hx'⟩ := exists_saddleTube_eq_axialPoint (B.radius_pos q') hσ' B.thickness_pos hv'
  simp only [chartPoint, ← hx, ← hx'] at h
  obtain rfl : q = q' := by_contra fun hne =>
    disjoint_left.1 (B.disjoint hne) ⟨(x, _), h⟩ ⟨(x', _), rfl⟩
  obtain ⟨e, k, hk⟩ := (B.isAnnularBand q).injective_mod (x, tan (σ / B.thickness))
    (x', tan (σ' / B.thickness)) h
  refine ⟨rfl, axialPoint_injective ?_⟩
  simp only at e hk
  rw [← hx, ← hx', e, hk]
  have hper :
      Periodic (fun a => saddleTube (B.radius q) B.thickness (a, tan (σ' / B.thickness))) 1 :=
    fun a => saddleTube_add_one a _
  simpa using (hper.int_mul k x).symm

/-- The orbit of a point of the lid meets the tube, later. -/
theorem flow_chartPoint_lid {σ : ℝ} {z : EuclideanSpace ℝ (Fin 2)} (hσ : |σ| ≤ B.thickness)
    (hz : z ≠ 0) (hz2 : ‖z‖ ≤ 1 / 2) :
    H.flow (-log (2 * ‖z‖)) (B.chartPoint q σ (B.radius q • z)) =
      B.chartPoint q (2 * ‖z‖ * σ) (B.rimVector q z) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hr := B.radius_pos q
  have e : linFlow 1 (-log (2 * ‖z‖)) (axialPoint σ (B.radius q • z)) =
      axialPoint (2 * ‖z‖ * σ) (B.rimVector q z) := by
    rw [linFlow_axialPoint, neg_neg, exp_neg, exp_log (by positivity), rimVector, smul_smul]
    congr 2
    field_simp
  have h0 : axialPoint σ (B.radius q • z) ∈ coordBox (B.radius q) :=
    axialPoint_mem_coordBox (B.abs_le_radius q hσ) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; nlinarith)
  have h1 : linFlow 1 (-log (2 * ‖z‖)) (axialPoint σ (B.radius q • z)) ∈ coordBox (B.radius q) := by
    rw [e]
    refine axialPoint_mem_coordBox (le_trans ?_ (B.abs_le_radius q hσ))
      (by rw [B.norm_rimVector q hz]; linarith)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ‖z‖)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  exact ((B.isLinearChart q).flow_symm H.isFlow H.contMDiff_field (B.box_subset q) h0 h1).trans
    (congrArg (B.chart q).symm e)

/-- The first part of the place on the tube of the orbit of a point of the slab. -/
def slabLevel (w : SlabDomain) : ℝ :=
  w.2 * B.slabHeight * if ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 then
    2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ else 1 / 2 + ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖

/-- The time at which the orbit of a point of the slab meets it, counted from the tube. -/
def slabTime (c : ℝ) (w : SlabDomain) : ℝ :=
  if ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 then log (2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)
  else (2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ - 1) *
    (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1))

theorem abs_slabLevel_le (w : SlabDomain) : |B.slabLevel w| ≤ 3 / 2 * B.slabHeight := by
  have hz := mem_closedBall_zero_iff.1 w.1.2
  have hs := abs_le.2 ⟨w.2.2.1, w.2.2.2⟩
  have hn := norm_nonneg (w.1 : EuclideanSpace ℝ (Fin 2))
  have hd := B.slabHeight_pos
  rw [slabLevel, abs_mul, abs_mul, abs_of_pos hd]
  have : |(if ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 then
      2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ else 1 / 2 + ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)| ≤
      3 / 2 := by
    split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  calc |(w.2 : ℝ)| * B.slabHeight * _ ≤ 1 * B.slabHeight * (3 / 2) := by gcongr
    _ = _ := by ring

theorem abs_slabLevel_le_thickness (w : SlabDomain) : |B.slabLevel w| ≤ B.thickness :=
  (B.abs_slabLevel_le w).trans (by rw [slabHeight]; linarith [B.thickness_pos])

/-- Off its axis a slab lies in the collar, over the feet of the tube. -/
theorem slab_eq_collar (c : ℝ) {w : SlabDomain} (hw : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    B.slab q c w = m.collar (m.foot (B.chartPoint q (B.slabLevel w) (B.rimVector q w.1)),
      B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) + B.slabTime q c w) := by
  set σ := B.slabLevel w with hσ
  have hP : B.chartPoint q σ (B.rimVector q w.1) ∈ range m.collar :=
    (B.axialPoint_mem_chartDomain q (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hw)).2
  have key : ∀ t, H.flow t (B.chartPoint q σ (B.rimVector q w.1)) =
      m.collar (m.foot (B.chartPoint q σ (B.rimVector q w.1)),
        B.tubeTime q σ (B.rimVector q w.1) + t) := fun t => by
    rw [← m.collar_coords (m.flow_mem_range hP t), m.coords_flow hP, add_comm t]
    rfl
  rw [← key, slab, slabTime]
  split_ifs with h
  · have hd : |(w.2 : ℝ) * B.slabHeight| ≤ B.thickness := by
      rw [abs_mul, abs_of_pos B.slabHeight_pos, slabHeight]
      nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, B.thickness_pos]
    have e := B.flow_chartPoint_lid q hd hw h
    rw [hσ, slabLevel, if_pos h, mul_comm ((w.2 : ℝ) * B.slabHeight) (2 * _), ← e,
      ← H.isFlow.map_add, add_neg_cancel, H.isFlow.map_zero]
  · rw [hσ, slabLevel, if_neg h]

/-- The axis of a slab lies in the lower graph and tends to the saddle. -/
theorem slab_tendsto_atTop (c : ℝ) {w : SlabDomain} (hw : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0) :
    Tendsto (fun t => H.flow t (B.slab q c w)) atTop (𝓝 q.1) := by
  have hd : |(w.2 : ℝ) * B.slabHeight| ≤ B.radius q := B.abs_le_radius q (by
    rw [abs_mul, abs_of_pos B.slabHeight_pos, slabHeight]
    nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, B.thickness_pos])
  have hb : axialPoint ((w.2 : ℝ) * B.slabHeight) (0 : EuclideanSpace ℝ (Fin 2)) ∈
      coordBox (B.radius q) := axialPoint_mem_coordBox hd (by simp [(B.radius_pos q).le])
  refine ((B.isLinearChart q).tendsto_atTop_iff H.isFlow H.contMDiff_field (B.radius_pos q)
    (B.box_subset q)).2 ⟨0, ?_⟩
  simp only [slab, hw, norm_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, ↓reduceIte, smul_zero,
    H.isFlow.map_zero, chartPoint, (B.chart q).right_inv (B.box_subset q hb)]
  refine ⟨(B.chart q).map_target (B.box_subset q hb), hb, fun l hl => ?_⟩
  rw [morseSign_eq_one_iff] at hl
  fin_cases l
  · simp at hl
  all_goals simp [axialPoint]

/-- The axis of a slab misses the collar. -/
theorem slab_mem_lowGraph (c : ℝ) {w : SlabDomain} (hw : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0) :
    B.slab q c w ∈ H.lowGraph :=
  .inr ⟨q.1, q.2, B.slab_tendsto_atTop q c hw⟩

theorem slabTime_nonpos_of_le {c : ℝ} {w : SlabDomain}
    (hw : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2) : B.slabTime q c w ≤ 0 := by
  rw [slabTime, if_pos hw]
  exact log_nonpos (by positivity) (by linarith)

theorem slabTime_pos {c : ℝ} (hc : B.IsAboveTubes c) {w : SlabDomain}
    (hw : ¬‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2) : 0 < B.slabTime q c w := by
  have h0 : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun e => hw (by simp [e])
  rw [slabTime, if_neg hw]
  exact mul_pos (by linarith) (sub_pos.2
    (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q h0)))

/-- Slabs are injective, and those of different saddles disjoint. -/
theorem slab_injective {c : ℝ} (hc : B.IsAboveTubes c) {q' : H.zeros 1} {w w' : SlabDomain}
    (h : B.slab q c w = B.slab q' c w') : q = q' ∧ w = w' := by
  have axis : ∀ {q q' : H.zeros 1} {w w' : SlabDomain}, (w.1 : EuclideanSpace ℝ (Fin 2)) = 0 →
      B.slab q c w = B.slab q' c w' → (w'.1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    intro q q' w w' hw h
    by_contra hw'
    rw [B.slab_eq_collar q' c hw'] at h
    exact (m.mem_range_iff.1 (h ▸ mem_range_self _)).1 (B.slab_mem_lowGraph q c hw)
  by_cases hw : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
  · have hw' := axis hw h
    obtain rfl : q = q' := Subtype.ext (tendsto_nhds_unique (B.slab_tendsto_atTop q c hw)
      (h ▸ B.slab_tendsto_atTop q' c hw'))
    refine ⟨rfl, Prod.ext (Subtype.ext (hw.trans hw'.symm)) (Subtype.ext ?_)⟩
    have hmem : ∀ w : SlabDomain, axialPoint ((w.2 : ℝ) * B.slabHeight)
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ (B.chart q).target := fun w =>
      B.box_subset q (axialPoint_mem_coordBox (B.abs_le_radius q (by
        rw [abs_mul, abs_of_pos B.slabHeight_pos, slabHeight]
        nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, B.thickness_pos]))
        (by simp [(B.radius_pos q).le]))
    simp only [slab, hw, hw', norm_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, ↓reduceIte,
      smul_zero, chartPoint] at h
    exact mul_right_cancel₀ B.slabHeight_pos.ne'
      (axialPoint_injective ((B.chart q).symm.injOn (hmem w) (hmem w') h)).1
  have hw' : (w'.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun e => hw (axis e h.symm)
  rw [B.slab_eq_collar q c hw, B.slab_eq_collar q' c hw'] at h
  have := m.connectedSpace
  obtain ⟨hf, ht⟩ := Prod.ext_iff.1 (m.injective h)
  obtain ⟨rfl, hσ, hv⟩ := B.foot_chartPoint_injective q (B.abs_slabLevel_le_thickness w)
    (B.norm_rimVector q hw) (B.abs_slabLevel_le_thickness w') (B.norm_rimVector q' hw') hf
  simp only at ht
  rw [hσ, hv, add_right_inj] at ht
  have hcase : (‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2) ↔
      ‖(w'.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 := by
    constructor <;> intro h1 <;> by_contra h2
    · linarith [B.slabTime_nonpos_of_le q (c := c) h1, B.slabTime_pos q hc h2]
    · linarith [B.slabTime_nonpos_of_le q (c := c) h1, B.slabTime_pos q hc h2]
  have hn : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = ‖(w'.1 : EuclideanSpace ℝ (Fin 2))‖ := by
    simp only [slabTime, hσ, hv, hcase] at ht
    split_ifs at ht with h1
    · have := log_injOn_pos (by simpa using hw) (by simpa using hw') ht
      linarith
    · have hT : 0 < c - B.tubeTime q (B.slabLevel w') (B.rimVector q w'.1) := sub_pos.2
        (hc q _ _ (B.abs_slabLevel_le_thickness w') (B.norm_rimVector q hw'))
      linarith [mul_right_cancel₀ hT.ne' ht]
  have hz : w.1 = w'.1 := Subtype.ext (smul_right_injective _
    (div_ne_zero (half_pos (B.radius_pos q)).ne' (norm_ne_zero_iff.2 hw')) (by
      simpa [rimVector, hn] using hv))
  refine ⟨rfl, Prod.ext hz (Subtype.ext ?_)⟩
  have hn0 : 0 < ‖(w'.1 : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.2 hw'
  simp only [slabLevel, hz] at hσ
  exact mul_right_cancel₀ B.slabHeight_pos.ne'
    (mul_right_cancel₀ (by split_ifs <;> positivity) hσ)

/-- Some time is above all tubes. -/
theorem exists_isAboveTubes : ∃ c, B.IsAboveTubes c := by
  have hK : ∀ q, ∃ c, ∀ σ v, |σ| ≤ B.thickness → ‖v‖ = B.radius q / 2 →
      B.tubeTime q σ v < c := fun q => by
    set K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      Icc (-B.thickness) B.thickness ×ˢ sphere 0 (B.radius q / 2)
    have hmap : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => axialPoint p.1 p.2) K
        (m.chartDomain (B.chart q)) := fun p hp =>
      B.axialPoint_mem_chartDomain q (abs_le.2 hp.1) (mem_sphere_zero_iff_norm.1 hp.2)
    have hcont : ContinuousOn (fun p => B.tubeTime q p.1 p.2) K := fun p hp =>
      ((m.contMDiffAt_coords (hmap hp).2).continuousAt.snd.comp_of_eq
        (((B.chart q).continuousAt_symm (hmap hp).1).comp_of_eq
          continuous_axialPoint.continuousAt rfl) rfl).continuousWithinAt
    obtain ⟨b, hb⟩ := ((isCompact_Icc.prod (isCompact_sphere _ _)).image_of_continuousOn
      hcont).bddAbove
    exact ⟨b + 1, fun σ v hσ hv => (hb ⟨(σ, v), ⟨abs_le.1 hσ,
      mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩).trans_lt (lt_add_one b)⟩
  choose c hc using hK
  obtain ⟨b, hb⟩ := (finite_range c).bddAbove
  exact ⟨b, fun q σ v hσ hv => (hc q σ v hσ hv).trans_le (hb ⟨q, rfl⟩)⟩

end HeegaardFlow.MiddleSurface.SaddleBands

end Canon
