import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Slabs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourceBasin
import Canon.Other.Proofs.Lemmas.Topology.StarBody

/-!
# Off the slabs a side of a Heegaard flow is a ball

Below a time above all tubes the points outside the open slabs form a compact part of the basin of
the source which is strictly star-shaped in the coordinates of the basin: a point of it flowed
backwards is an interior point. So it is a closed ball.

## Main definitions

* `HeegaardFlow.MiddleSurface.sideBelow m c`: the closed side below the time `c`;
* `HeegaardFlow.MiddleSurface.SaddleBands.slabFreePart`: this side without the open slabs.

## Main results

* `HeegaardFlow.MiddleSurface.SaddleBands.exists_homeomorph_slabFreePart`.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- The width of a slab against the time from the tube, `T` being the time left at the tube. -/
def slabWidth (T t : ℝ) : ℝ := if t ≤ 0 then exp t else 1 + t / (2 * T)

theorem slabWidth_pos {T : ℝ} (hT : 0 < T) (t : ℝ) : 0 < slabWidth T t := by
  unfold slabWidth
  split_ifs with h
  · exact exp_pos t
  · linarith [div_pos (not_le.1 h) (by positivity : (0 : ℝ) < 2 * T)]

theorem slabWidth_strictMono {T : ℝ} (hT : 0 < T) : StrictMono (slabWidth T) := fun t t' h => by
  unfold slabWidth
  split_ifs with h1 h2 h3
  · exact exp_lt_exp.2 h
  · linarith [exp_le_one_iff.2 h1, div_pos (not_le.1 h2) (by positivity : (0 : ℝ) < 2 * T)]
  · linarith
  · gcongr

theorem continuousOn_slabWidth :
    ContinuousOn (fun p : ℝ × ℝ => slabWidth p.1 p.2) {p | 0 < p.1} := by
  unfold slabWidth
  refine ContinuousOn.if (fun p hp => ?_) (by fun_prop) ?_
  · have h2 : p.2 = 0 := frontier_le_subset_eq continuous_snd continuous_const hp.2
    simp [h2]
  · exact continuousOn_const.add (continuousOn_snd.div (continuousOn_const.mul continuousOn_fst)
      fun p hp => (mul_pos two_pos hp.1).ne')

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- The closed side below the time `c`: the lower graph and the times up to `c`. -/
def sideBelow (m : H.MiddleSurface) (c : ℝ) : Set M.carrier :=
  H.lowGraph ∪ m.collar '' (univ ×ˢ Iic c)

variable (m : H.MiddleSurface)

theorem flow_mem_image_collar_iff {x : M.carrier} {s : Set ℝ} (t : ℝ) :
    H.flow t x ∈ m.collar '' (univ ×ˢ s) ↔ x ∈ m.collar '' (univ ×ˢ ((fun u => t + u) ⁻¹' s)) := by
  constructor
  · rintro ⟨⟨p, u⟩, ⟨-, hu⟩, e⟩
    refine ⟨(p, -t + u), ⟨trivial, by simpa using hu⟩, ?_⟩
    rw [← m.flow_collar, e, H.isFlow.neg_apply]
  · rintro ⟨⟨p, u⟩, ⟨-, hu⟩, rfl⟩
    exact ⟨(p, t + u), ⟨trivial, hu⟩, (m.flow_collar p u t).symm⟩

/-- The side below a time is the closure of the lower side, moved by the flow. -/
theorem sideBelow_eq (c : ℝ) :
    m.sideBelow c = H.flow (-c) ⁻¹' closure m.lowSide := by
  have hcl : closure m.lowSide = H.lowGraph ∪ m.collar '' (univ ×ˢ Iic 0) := by
    rw [← compl_compl (closure m.lowSide), m.closure_lowSide.2]
    ext x
    have hd := m.isTame.disjoint
    by_cases hx : x ∈ range m.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hx
      have hn := m.mem_range_iff.1 (mem_range_self (f := m.collar) (p, t))
      have := m.connectedSpace
      simp [highSide, hn.1, hn.2, m.injective.eq_iff]
    · have hg : x ∈ H.lowGraph ∪ H.highGraph := not_not.1 (m.range_eq ▸ hx :
        x ∉ (H.lowGraph ∪ H.highGraph)ᶜ)
      have hi : ∀ S, x ∉ m.collar '' S := fun S h => hx (image_subset_range _ _ h)
      simp only [highSide, mem_compl_iff, mem_union, hi, or_false]
      exact ⟨fun h => hg.resolve_right h, fun h h' => disjoint_left.1 hd h h'⟩
  ext x
  rw [mem_preimage, hcl, sideBelow, mem_union, mem_union, H.flow_mem_lowGraph_iff,
    m.flow_mem_image_collar_iff]
  simp [preimage, Iic]

/-- The open side below a time. -/
theorem isOpen_lowSide_shift (c : ℝ) :
    IsOpen (H.lowGraph ∪ m.collar '' (univ ×ˢ Iio c)) := by
  have h : H.lowGraph ∪ m.collar '' (univ ×ˢ Iio c) = H.flow (-c) ⁻¹' m.lowSide := by
    ext x
    rw [mem_preimage, lowSide, mem_union, mem_union, H.flow_mem_lowGraph_iff,
      m.flow_mem_image_collar_iff]
    simp [preimage, Iio]
  exact h ▸ m.isOpen_lowSide.preimage
    (H.isFlow.continuous.comp (continuous_const.prodMk continuous_id))

theorem isCompact_sideBelow (c : ℝ) : IsCompact (m.sideBelow c) := by
  rw [m.sideBelow_eq]
  exact (isClosed_closure.preimage
    (H.isFlow.continuous.comp (continuous_const.prodMk continuous_id))).isCompact

theorem notMem_highGraph_of_mem_sideBelow {c : ℝ} {x : M.carrier} (hx : x ∈ m.sideBelow c) :
    x ∉ H.highGraph := by
  rcases hx with h | ⟨z, -, rfl⟩
  · exact disjoint_left.1 m.isTame.disjoint h
  · exact (m.mem_range_iff.1 (mem_range_self z)).2

theorem collar_mem_sideBelow_iff {c : ℝ} {z : m.surface.carrier × ℝ} :
    m.collar z ∈ m.sideBelow c ↔ z.2 ≤ c := by
  have := m.connectedSpace
  simp [sideBelow, (m.mem_range_iff.1 (mem_range_self (f := m.collar) z)).1,
    m.injective.mem_set_image]

namespace SaddleBands

variable {m} (B : m.SaddleBands)

/-- The points of a slab strictly between its faces. -/
def openSlab (q : H.zeros 1) (c : ℝ) : Set M.carrier :=
  B.slab q c '' {w | |(w.2 : ℝ)| < 1}

/-- The side below the time `c` without the open slabs. -/
def slabFreePart (c : ℝ) : Set M.carrier := m.sideBelow c \ ⋃ q, B.openSlab q c

variable {c : ℝ} (hc : B.IsAboveTubes c)
include hc

theorem slabLevel_eq (q : H.zeros 1) {w : SlabDomain}
    (hw : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    B.slabLevel w = w.2 * (B.slabHeight *
      slabWidth (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1)) (B.slabTime q c w)) := by
  have hT : 0 < c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) :=
    sub_pos.2 (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hw))
  have hn : 0 < ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ := norm_pos_iff.2 hw
  rcases le_or_gt ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ (1 / 2) with h | h
  · rw [slabWidth, if_pos (B.slabTime_nonpos_of_le q h), slabTime, if_pos h,
      exp_log (by positivity),
      slabLevel, if_pos h]
    ring
  · rw [slabWidth, if_neg (B.slabTime_pos q hc h.not_ge).not_ge]
    conv_lhs => rw [slabLevel, if_neg h.not_ge]
    rw [slabTime, if_neg h.not_ge, mul_div_assoc, div_mul_cancel_right₀ hT.ne']
    ring

theorem slabTime_le (q : H.zeros 1) {w : SlabDomain}
    (hw : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    B.slabTime q c w ≤ c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) := by
  have hT : 0 < c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) :=
    sub_pos.2 (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hw))
  by_cases h : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2
  · exact (B.slabTime_nonpos_of_le q h).trans hT.le
  · rw [slabTime, if_neg h]
    exact mul_le_of_le_one_left hT.le (by linarith [mem_closedBall_zero_iff.1 w.1.2])

theorem slab_mem_sideBelow (q : H.zeros 1) (w : SlabDomain) :
    B.slab q c w ∈ m.sideBelow c := by
  by_cases hw : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
  · exact .inl (B.slab_mem_lowGraph q c hw)
  · rw [B.slab_eq_collar q c hw, m.collar_mem_sideBelow_iff]
    linarith [B.slabTime_le hc q hw]

/-- A point over a tube, low enough and close enough to the saddle, lies in the slab. -/
theorem exists_slab_eq (q : H.zeros 1) {σ t : ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = B.radius q / 2) (ht : t ≤ c - B.tubeTime q σ v)
    (hσ : |σ| ≤ B.thickness)
    (hσw : |σ| ≤ B.slabHeight * slabWidth (c - B.tubeTime q σ v) t) :
    ∃ w, B.slab q c w = m.collar (m.foot (B.chartPoint q σ v), B.tubeTime q σ v + t) ∧
      |(w.2 : ℝ)| * (B.slabHeight * slabWidth (c - B.tubeTime q σ v) t) = |σ| := by
  set T := c - B.tubeTime q σ v
  have hT : 0 < T := sub_pos.2 (hc q σ v hσ hv)
  have hr := B.radius_pos q
  have hW := mul_pos B.slabHeight_pos (slabWidth_pos hT t)
  -- The distance from the axis of the disc.
  set ρ := if t ≤ 0 then exp t / 2 else 1 / 2 + t / (2 * T) with hρ
  have hρ0 : 0 < ρ := by
    rw [hρ]; split_ifs with h
    · positivity
    · linarith [div_pos (not_le.1 h) (by positivity : (0 : ℝ) < 2 * T)]
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]; split_ifs with h
    · linarith [exp_le_one_iff.2 h]
    · have : t / (2 * T) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  set z : EuclideanSpace ℝ (Fin 2) := (ρ / (B.radius q / 2)) • v
  have hz : ‖z‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0 (half_pos hr)), hv,
      div_mul_cancel₀ _ (half_pos hr).ne']
  have hs : |σ / (B.slabHeight * slabWidth T t)| ≤ 1 := by
    rwa [abs_div, abs_of_pos hW, div_le_one hW]
  refine ⟨(⟨z, mem_closedBall_zero_iff.2 (hz.le.trans hρ1)⟩,
    ⟨σ / (B.slabHeight * slabWidth T t), abs_le.1 hs⟩), ?_, ?_⟩
  · have hz0 : z ≠ 0 := fun e => hρ0.ne' (by rw [← hz, e, norm_zero])
    have hv' : B.rimVector q z = v := by
      rw [rimVector, hz, smul_smul, div_mul_div_cancel₀ hρ0.ne', div_self (half_pos hr).ne',
        one_smul]
    have hle : ρ ≤ 1 / 2 ↔ t ≤ 0 := by
      rw [hρ]
      split_ifs with h
      · exact iff_of_true (by linarith [exp_le_one_iff.2 h]) h
      · have := div_pos (not_le.1 h) (by positivity : (0 : ℝ) < 2 * T)
        simp only [h, iff_false, not_le]
        linarith
    have hlev : ∀ s : Icc (-1 : ℝ) 1, (s : ℝ) = σ / (B.slabHeight * slabWidth T t) →
        B.slabLevel (⟨z, mem_closedBall_zero_iff.2 (hz.le.trans hρ1)⟩, s) = σ := by
      intro s hs'
      have e : (if ρ ≤ 1 / 2 then 2 * ρ else 1 / 2 + ρ) = slabWidth T t := by
        by_cases h : t ≤ 0
        · rw [if_pos (hle.2 h), hρ, if_pos h, slabWidth, if_pos h]; ring
        · rw [if_neg (fun e => h (hle.1 e)), hρ, if_neg h, slabWidth, if_neg h]; ring
      simp only [slabLevel, hz, hs', e]
      rw [mul_assoc, div_mul_cancel₀ _ hW.ne']
    set w : SlabDomain := (⟨z, mem_closedBall_zero_iff.2 (hz.le.trans hρ1)⟩,
      ⟨σ / (B.slabHeight * slabWidth T t), abs_le.1 hs⟩) with hw
    have hlw : B.slabLevel w = σ := hlev _ rfl
    rw [B.slab_eq_collar q c hz0, hlw, hv']
    congr 2
    have hwn : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = ρ := hz
    simp only [slabTime, hlw, hv', show (w.1 : EuclideanSpace ℝ (Fin 2)) = z from rfl, hz]
    by_cases h : t ≤ 0
    · rw [if_pos (hle.2 h), hρ, if_pos h, mul_div_cancel₀ _ two_ne_zero, log_exp]
    · rw [if_neg (fun e => h (hle.1 e)), hρ, if_neg h]
      field_simp
      ring
  · simp only [abs_div, abs_of_pos hW]
    exact div_mul_cancel₀ _ hW.ne'

/-- The open slab is the trace on the side of an open set. -/
theorem exists_isOpen_openSlab (q : H.zeros 1) :
    ∃ W, IsOpen W ∧ B.openSlab q c = W ∩ m.sideBelow c := by
  have hr := B.radius_pos q
  have hd := B.slabHeight_pos
  have hdη : B.slabHeight * 2 = B.thickness := by rw [slabHeight]; ring
  set v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p =>
    !₂[B.radius q / 2 * cos (2 * π * p.1), B.radius q / 2 * sin (2 * π * p.1)]
  have hv : ∀ p, ‖v p‖ = B.radius q / 2 := fun p => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    simp only [v, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (B.radius q / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * p.1)
  have hpt : ∀ p : ℝ × ℝ, saddleTube (B.radius q) B.thickness p =
      axialPoint (B.thickness * arctan p.2) (v p) := fun p => by
    ext l; fin_cases l <;> simp [saddleTube, axialPoint, v]
  -- Where the foot of a tube point, at a time, lies in the open slab.
  set V : Set ((ℝ × ℝ) × ℝ) := {p | |B.thickness * arctan p.1.2| < B.thickness ∧
    |B.thickness * arctan p.1.2| < B.slabHeight * slabWidth
      (c - B.tubeTime q (B.thickness * arctan p.1.2) (v p.1))
      (p.2 - B.tubeTime q (B.thickness * arctan p.1.2) (v p.1))}
  have hV : IsOpen V := by
    set τ : (ℝ × ℝ) × ℝ → ℝ := fun p => B.tubeTime q (B.thickness * arctan p.1.2) (v p.1)
    have hτ : Continuous τ := by
      have h : τ = fun p => (m.coords ((B.chart q).symm
          (saddleTube (B.radius q) B.thickness p.1))).2 :=
        funext fun p => by simp only [τ, tubeTime, chartPoint, hpt]
      rw [h]
      exact continuous_snd.comp ((B.contMDiff_coords_tube q).continuous.comp continuous_fst)
    have hS : IsOpen {p : (ℝ × ℝ) × ℝ | |B.thickness * arctan p.1.2| < B.thickness} :=
      isOpen_lt (by fun_prop) continuous_const
    have hcw : ContinuousOn (fun p => B.slabHeight * slabWidth (c - τ p) (p.2 - τ p))
        {p : (ℝ × ℝ) × ℝ | |B.thickness * arctan p.1.2| < B.thickness} :=
      continuousOn_const.mul (continuousOn_slabWidth.comp
        ((continuous_const.sub hτ).prodMk (continuous_snd.sub hτ)).continuousOn
        fun p hp => sub_pos.2 (hc q _ _ (le_of_lt hp) (hv _)))
    exact (hcw.sub (f := fun p => B.slabHeight * slabWidth (c - τ p) (p.2 - τ p))
      (g := fun p : (ℝ × ℝ) × ℝ => |B.thickness * arctan p.1.2|) (by fun_prop))
      |>.isOpen_inter_preimage hS (isOpen_Ioi (a := (0 : ℝ))) |> fun h => by
        convert h using 1
        ext p
        simp [V, τ]
  set L : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | |y 0| < B.slabHeight ∧ ‖(!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2))‖ < B.radius q / 2}
  have hL : IsOpen L :=
    (isOpen_lt (f := fun y : EuclideanSpace ℝ (Fin 3) => |y 0|) (by fun_prop)
      continuous_const).inter (isOpen_lt
      (f := fun y : EuclideanSpace ℝ (Fin 3) => ‖(!₂[y 1, y 2] : EuclideanSpace ℝ (Fin 2))‖)
      (by fun_prop) continuous_const)
  have hLax : ∀ y : EuclideanSpace ℝ (Fin 3), axialPoint (y 0) !₂[y 1, y 2] = y := fun y => by
    ext l; fin_cases l <;> simp [axialPoint]
  have hLt : L ⊆ (B.chart q).target := fun y hy => by
    rw [← hLax y]
    exact B.box_subset q (axialPoint_mem_coordBox
      (B.abs_le_radius q (by linarith [hy.1]))
      (by linarith [hy.2]))
  refine ⟨m.collar '' (Prod.map (fun p => m.chartFoot (B.chart q)
      (saddleTube (B.radius q) B.thickness p)) id '' V) ∪ (B.chart q).symm '' L,
    (m.isLocalDiffeomorph.isOpenMap _ (((B.isAnnularBand q).isLocalDiffeomorph.isOpenMap.prodMap
      IsOpenMap.id) V hV)).union ((B.chart q).symm.isOpen_image_of_subset_source hL hLt), ?_⟩
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, B.slab_mem_sideBelow hc q w⟩
    by_cases hz : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
    · refine .inr ⟨axialPoint (w.2 * B.slabHeight) 0, ⟨?_, ?_⟩, ?_⟩
      · simpa [abs_mul, abs_of_pos hd] using (mul_lt_mul_of_pos_right hw hd).trans_eq (one_mul _)
      · have e : (!₂[(axialPoint (w.2 * B.slabHeight) 0) 1, (axialPoint (w.2 * B.slabHeight) 0) 2] :
            EuclideanSpace ℝ (Fin 2)) = 0 := by ext l; fin_cases l <;> simp [axialPoint]
        rw [e, norm_zero]; exact half_pos hr
      · simp [slab, hz, chartPoint]
    · rw [B.slab_eq_collar q c hz]
      obtain ⟨a, ha⟩ := exists_saddleTube_eq_axialPoint hr (B.abs_slabLevel_le_thickness w)
        B.thickness_pos (B.norm_rimVector q hz)
      obtain ⟨h1, h2⟩ := axialPoint_injective ((hpt _).symm.trans ha)
      have hlt : |B.slabLevel w| < B.slabHeight *
          slabWidth (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1)) (B.slabTime q c w) := by
        have hT := sub_pos.2
          (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hz))
        conv_lhs => rw [B.slabLevel_eq hc q hz]
        rw [abs_mul, abs_of_pos (mul_pos hd (slabWidth_pos hT _))]
        exact mul_lt_of_lt_one_left (mul_pos hd (slabWidth_pos hT _)) hw
      refine .inl ⟨_, ⟨((a, tan (B.slabLevel w / B.thickness)),
        B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) + B.slabTime q c w), ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [h1]
        exact (B.abs_slabLevel_le w).trans_lt (by linarith)
      · simp only [h1, h2, add_sub_cancel_left]
        exact hlt
      · simp [chartFoot, chartPoint, ha]
  · rintro ⟨⟨-, ⟨⟨p, h⟩, ⟨hp1, hp2⟩, rfl⟩, rfl⟩ | ⟨y, ⟨hy1, hy2⟩, rfl⟩, hU⟩
    · rw [m.collar_mem_sideBelow_iff] at hU
      simp only [Prod.map_apply, id_eq] at hU ⊢
      have hT := sub_pos.2 (hc q _ _ hp1.le (hv p))
      obtain ⟨w, hw, hws⟩ := B.exists_slab_eq hc q (σ := B.thickness * arctan p.2)
        (t := h - B.tubeTime q (B.thickness * arctan p.2) (v p)) (hv p) (by linarith) hp1.le hp2.le
      refine ⟨w, ?_, hw.trans ?_⟩
      · by_contra hge
        have := le_mul_of_one_le_left (mul_pos hd (slabWidth_pos hT
          (h - B.tubeTime q (B.thickness * arctan p.2) (v p)))).le (not_lt.1 hge)
        exact absurd hp2 (not_lt.2 (this.trans hws.le))
      · simp only [chartFoot, chartPoint, hpt, add_sub_cancel]
    · set z : EuclideanSpace ℝ (Fin 2) := (B.radius q)⁻¹ • !₂[y 1, y 2]
      have hz : ‖z‖ ≤ 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
        linarith
      refine ⟨(⟨z, mem_closedBall_zero_iff.2 (by linarith)⟩, ⟨y 0 / B.slabHeight,
        abs_le.1 (by rw [abs_div, abs_of_pos hd, div_le_one hd]; exact hy1.le)⟩), ?_, ?_⟩
      · simpa [abs_div, abs_of_pos hd, div_lt_one hd] using hy1
      · simp only [slab, if_pos hz, chartPoint, div_mul_cancel₀ _ hd.ne', z,
          smul_inv_smul₀ hr.ne', hLax]

theorem isCompact_slabFreePart : IsCompact (B.slabFreePart c) := by
  choose W hW hWeq using fun q => B.exists_isOpen_openSlab hc q
  have h : B.slabFreePart c = m.sideBelow c \ ⋃ q, W q := by
    ext x
    simp only [slabFreePart, hWeq, Set.mem_sdiff, mem_iUnion, Set.mem_inter_iff, not_exists]
    exact ⟨fun h => ⟨h.1, fun q hq => h.2 q ⟨hq, h.1⟩⟩, fun h => ⟨h.1, fun q hq => h.2 q hq.1⟩⟩
  exact h ▸ (m.isCompact_sideBelow c).diff (isOpen_iUnion hW)

omit hc in
theorem continuous_slab (q : H.zeros 1) : Continuous (B.slab q c) := by
  have hr := B.radius_pos q
  have hn : Continuous fun w : SlabDomain => ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ := by fun_prop
  have hd : ∀ w : SlabDomain, |(w.2 : ℝ) * B.slabHeight| ≤ B.thickness := fun w => by
    rw [abs_mul, abs_of_pos B.slabHeight_pos, slabHeight]
    nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, B.thickness_pos]
  refine continuous_if_le hn continuous_const ?_ ?_ fun w hw => ?_
  · refine (B.chart q).continuousOn_symm.comp (f := fun w : SlabDomain =>
      axialPoint (w.2 * B.slabHeight) (B.radius q • (w.1 : EuclideanSpace ℝ (Fin 2))))
      (by fun_prop) fun w hw => B.box_subset q ?_
    refine axialPoint_mem_coordBox (B.abs_le_radius q (hd w)) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 w.1.2)
  · set S : Set SlabDomain := {w | 1 / 2 ≤ ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖}
    set pt : SlabDomain → EuclideanSpace ℝ (Fin 3) := fun w => axialPoint
      (w.2 * B.slabHeight * (1 / 2 + ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖)) (B.rimVector q w.1)
    have hmem : MapsTo pt S (m.chartDomain (B.chart q)) := fun w hw => by
      refine B.axialPoint_mem_chartDomain q ?_ (B.norm_rimVector q fun e => ?_)
      · have hle := mem_closedBall_zero_iff.1 w.1.2
        have hn0 := norm_nonneg (w.1 : EuclideanSpace ℝ (Fin 2))
        rw [abs_mul, abs_mul, abs_of_pos B.slabHeight_pos,
          abs_of_pos (by linarith : 0 < 1 / 2 + ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖), slabHeight]
        calc |(w.2 : ℝ)| * (B.thickness / 2) * _ ≤ 1 * (B.thickness / 2) * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.2 ⟨w.2.2.1, w.2.2.2⟩)
                (by linarith [B.thickness_pos])) (by linarith) (by linarith)
                (by linarith [B.thickness_pos])
          _ = _ := by ring
      · simp only [S, Set.mem_ofPred_eq, e, norm_zero] at hw
        linarith
    have hpt : ContinuousOn pt S := by
      refine continuous_axialPoint.comp_continuousOn (ContinuousOn.prodMk (by fun_prop) ?_)
      refine (continuousOn_const.div hn.continuousOn fun w hw => ?_).smul (by fun_prop)
      exact (lt_of_lt_of_le (by norm_num) hw).ne'
    have hsymm : ContinuousOn (fun w => (B.chart q).symm (pt w)) S :=
      (B.chart q).continuousOn_symm.comp hpt fun w hw => (hmem hw).1
    have hco : ContinuousOn (fun w => (m.coords ((B.chart q).symm (pt w))).2) S := fun w hw =>
      (((m.contMDiffAt_coords (hmem hw).2).continuousAt).snd).comp_continuousWithinAt_of_eq
        (hsymm w hw) rfl
    exact H.isFlow.continuous.comp_continuousOn
      (ContinuousOn.prodMk ((by fun_prop : ContinuousOn (fun w : SlabDomain =>
        2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ - 1) S).mul (continuousOn_const.sub hco)) hsymm)
  · simp only [hw, rimVector]
    norm_num [H.isFlow.map_zero]
    congr 2
    ring

/-- Every point of the slab-free part comes from the source. -/
theorem slabFreePart_subset_basin {x : M.carrier} (hx : x ∈ B.slabFreePart c) :
    Tendsto (fun t => H.flow t x) atBot (𝓝 H.source) := by
  refine (H.exists_tendsto_atBot_of_mem_lowPart
    (H.mem_lowPart_iff.2 (m.notMem_highGraph_of_mem_sideBelow hx.1))).resolve_right ?_
  rintro ⟨q', hq', hlim⟩
  let q : H.zeros 1 := ⟨q', hq'⟩
  have hr := B.radius_pos q
  have hδ := B.slabHeight_pos
  obtain ⟨s, hs1, hs2, hs3⟩ := ((B.isLinearChart q).tendsto_atBot_iff H.isFlow H.contMDiff_field
    (half_pos (half_pos hr)) fun y hy => B.box_subset q fun l => (hy l).trans (by linarith)).1 hlim
  set y := B.chart q (H.flow s x) with hy
  set u : EuclideanSpace ℝ (Fin 2) := !₂[y 1, y 2] with hu
  have hy0 : y 0 = 0 := hs3 0 (morseSign_eq_neg_one_iff.2 (by norm_num))
  have hyu : y = axialPoint 0 u := by
    ext l; fin_cases l <;> simp [axialPoint, hy0, hu]
  have hu2 : ‖u‖ ≤ B.radius q / 2 := by
    have a1 := hs2 1
    have a2 := hs2 2
    rw [hu, EuclideanSpace.norm_eq, Fin.sum_univ_two, sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [abs_nonneg (y 1), abs_nonneg (y 2)]
  have hfx : H.flow s x = B.chartPoint q 0 u := by
    rw [chartPoint, ← hyu, hy, (B.chart q).left_inv hs1]
  refine hx.2 (mem_iUnion.2 ⟨q, ?_⟩)
  by_cases hu0 : u = 0
  · refine ⟨(⟨0, by simp⟩, ⟨0, by simp⟩), by simp, ?_⟩
    rw [hu0] at hfx
    have e : B.chartPoint q 0 0 = q.1 := by
      rw [chartPoint, show axialPoint 0 (0 : EuclideanSpace ℝ (Fin 2)) = 0 by
        ext l; fin_cases l <;> simp [axialPoint], ← (B.isLinearChart q).map_center,
        (B.chart q).left_inv (B.isLinearChart q).mem_source]
    rw [e] at hfx
    have hxq : x = q.1 := by
      rw [← H.isFlow.neg_apply s x, hfx, H.toLinearZeroFlow.flow_zero_eq q.2]
    simp [slab, e, hxq]
  · set z : EuclideanSpace ℝ (Fin 2) := (B.radius q)⁻¹ • u with hz
    have hz2 : ‖z‖ ≤ 1 / 2 := by
      rw [hz, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
      linarith
    have e := B.flow_chartPoint_lid q (σ := 0) (by simp [B.thickness_pos.le])
      (smul_ne_zero (inv_ne_zero hr.ne') hu0) hz2
    rw [← hz] at e
    simp only [mul_zero, smul_inv_smul₀ hr.ne', hz] at e
    have hzn : (B.radius q)⁻¹ • u ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hu0
    set v := B.rimVector q ((B.radius q)⁻¹ • u)
    have hv : ‖v‖ = B.radius q / 2 := B.norm_rimVector q hzn
    have hP : B.chartPoint q 0 v ∈ range m.collar :=
      (B.axialPoint_mem_chartDomain q (by simp [B.thickness_pos.le]) hv).2
    rw [← hfx, ← H.isFlow.map_add] at e
    set a := -log (2 * ‖(B.radius q)⁻¹ • u‖) + s
    have hxe : x = H.flow (-a) (B.chartPoint q 0 v) := by rw [← e, H.isFlow.neg_apply]
    have hxc : x = m.collar (m.foot (B.chartPoint q 0 v), -a + B.tubeTime q 0 v) := by
      rw [hxe, ← m.collar_coords (m.flow_mem_range hP _), m.coords_flow hP]; rfl
    have ht : -a + B.tubeTime q 0 v ≤ c := m.collar_mem_sideBelow_iff.1 (hxc ▸ hx.1)
    obtain ⟨w, hw, hws⟩ := B.exists_slab_eq hc q (σ := 0) (t := -a) hv (by linarith)
      (by simp [B.thickness_pos.le])
      (by simpa using (mul_pos hδ (slabWidth_pos (sub_pos.2 (hc q 0 v (by
        simp [B.thickness_pos.le]) hv)) (-a))).le)
    refine ⟨w, ?_, hw.trans (hxc.trans (by rw [add_comm])).symm⟩
    rw [abs_zero, mul_eq_zero] at hws
    have := hws.resolve_right (mul_pos hδ (slabWidth_pos (sub_pos.2 (hc q 0 v (by
      simp [B.thickness_pos.le]) hv)) (-a))).ne'
    simp [this]

/-- A point of the slab-free part flowed backwards is an interior point. -/
theorem flow_neg_mem_interior {x : M.carrier} (hx : x ∈ B.slabFreePart c) {t : ℝ} (ht : 0 < t) :
    H.flow (-t) x ∈ interior (B.slabFreePart c) := by
  set y := H.flow (-t) x with hy
  have hxy : H.flow t y = x := H.isFlow.apply_neg t x
  set O : Set M.carrier :=
    (H.lowGraph ∪ m.collar '' (univ ×ˢ Iio c)) ∩ (⋃ q, range (B.slab q c))ᶜ
  have hO : IsOpen O := (m.isOpen_lowSide_shift c).inter
    (isClosed_iUnion_of_finite fun q => (isCompact_range (B.continuous_slab q)).isClosed
      ).isOpen_compl
  have hOsub : O ⊆ B.slabFreePart c := by
    rintro z ⟨hz | ⟨u, hu, rfl⟩, hz'⟩ <;> refine ⟨?_, fun h => hz' ?_⟩
    · exact .inl hz
    · exact iUnion_mono (fun q => image_subset_range _ _) h
    · exact .inr ⟨u, ⟨trivial, le_of_lt (show u.2 < c from hu.2)⟩, rfl⟩
    · exact iUnion_mono (fun q => image_subset_range _ _) h
  refine interior_maximal hOsub hO ⟨?_, fun h => ?_⟩
  · rcases hx.1 with h | ⟨⟨p, u⟩, ⟨-, hu⟩, rfl⟩
    · exact .inl ((H.flow_mem_lowGraph_iff _).2 h)
    · rw [hy, m.flow_collar]
      exact .inr ⟨_, ⟨trivial, by simp at hu ⊢; linarith⟩, rfl⟩
  · obtain ⟨q, w, hw⟩ := mem_iUnion.1 h
    refine hx.2 (mem_iUnion.2 ⟨q, ?_⟩)
    have hd : |(w.2 : ℝ) * B.slabHeight| ≤ B.thickness := by
      rw [abs_mul, abs_of_pos B.slabHeight_pos, slabHeight]
      nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, B.thickness_pos]
    by_cases hz : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
    · have he : exp (-t) < 1 := exp_lt_one_iff.2 (by linarith)
      refine ⟨(w.1, ⟨exp (-t) * w.2, abs_le.1 (by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_one₀ he.le (abs_nonneg _) (abs_le.2 ⟨w.2.2.1, w.2.2.2⟩))⟩), ?_, ?_⟩
      · change |exp (-t) * (w.2 : ℝ)| < 1
        rw [abs_mul, abs_of_pos (exp_pos _)]
        nlinarith [abs_le.2 ⟨w.2.2.1, w.2.2.2⟩, abs_nonneg (w.2 : ℝ), exp_pos (-t)]
      · rw [← hxy, ← hw]
        have hb : ∀ a : ℝ, |a| ≤ B.thickness → axialPoint a (0 : EuclideanSpace ℝ (Fin 2)) ∈
            coordBox (B.radius q) := fun a ha =>
          axialPoint_mem_coordBox (B.abs_le_radius q ha) (by simp [(B.radius_pos q).le])
        simp only [slab, hz, norm_zero, one_div, inv_nonneg, Nat.ofNat_nonneg, ↓reduceIte,
          smul_zero, chartPoint]
        rw [(B.isLinearChart q).flow_symm H.isFlow H.contMDiff_field (B.box_subset q) (hb _ hd),
          linFlow_axialPoint, smul_zero, mul_assoc]
        rw [linFlow_axialPoint, smul_zero]
        refine hb _ (le_trans ?_ hd)
        rw [abs_mul (exp (-t)), abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) he.le
    · set σ := B.slabLevel w
      set v := B.rimVector q w.1
      have hxc : x = m.collar (m.foot (B.chartPoint q σ v),
          B.tubeTime q σ v + (B.slabTime q c w + t)) := by
        rw [← hxy, ← hw, B.slab_eq_collar q c hz, m.flow_collar]
        congr 2
        ring
      have hT : 0 < c - B.tubeTime q σ v :=
        sub_pos.2 (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hz))
      have hle : B.tubeTime q σ v + (B.slabTime q c w + t) ≤ c :=
        m.collar_mem_sideBelow_iff.1 (hxc ▸ hx.1)
      have hlev := B.slabLevel_eq hc q hz
      have hlt : |σ| < B.slabHeight *
          slabWidth (c - B.tubeTime q σ v) (B.slabTime q c w + t) := by
        refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (slabWidth_strictMono hT
          (show B.slabTime q c w < B.slabTime q c w + t by linarith)) B.slabHeight_pos)
        rw [show |σ| = |(w.2 : ℝ) * (B.slabHeight *
          slabWidth (c - B.tubeTime q σ v) (B.slabTime q c w))| from congrArg _ hlev, abs_mul]
        rw [abs_of_pos (mul_pos B.slabHeight_pos (slabWidth_pos hT _))]
        exact mul_le_of_le_one_left (mul_pos B.slabHeight_pos (slabWidth_pos hT _)).le
          (abs_le.2 ⟨w.2.2.1, w.2.2.2⟩)
      obtain ⟨w', hw', hws⟩ := B.exists_slab_eq hc q (B.norm_rimVector q hz) (by linarith)
        (B.abs_slabLevel_le_thickness w) hlt.le
      refine ⟨w', ?_, hw'.trans hxc.symm⟩
      change |(w'.2 : ℝ)| < 1
      by_contra h
      exact absurd hlt (not_lt.2 ((le_mul_of_one_le_left
        (mul_pos B.slabHeight_pos (slabWidth_pos hT _)).le (not_lt.1 h)).trans hws.le))

/-- The source is interior to the slab-free part. -/
theorem source_mem_interior_slabFreePart : H.source ∈ interior (B.slabFreePart c) := by
  have hsl : H.source ∈ H.lowGraph := .inl (H.mem_zeros_zero_iff.2 rfl)
  have hn : ∀ q w, B.slab q c w ≠ H.source := fun q w h => by
    by_cases hz : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
    · have := B.slab_tendsto_atTop q c hz
      simp only [h, H.flow_source] at this
      exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one q.2
        (tendsto_nhds_unique tendsto_const_nhds this ▸ H.mem_zeros_zero_iff.2 rfl)
    · exact (m.mem_range_iff.1 (h ▸ (B.slab_eq_collar q c hz) ▸ mem_range_self _)).1 hsl
  have hx : H.source ∈ B.slabFreePart c :=
    ⟨.inl hsl, fun h => by
      obtain ⟨q, w, -, e⟩ := mem_iUnion.1 h
      exact hn q w e⟩
  simpa [H.flow_source] using B.flow_neg_mem_interior hc hx one_pos

/-- The slab-free part is a closed ball in the coordinates of the basin, the inside of the ball
going to interior points and each point staying on its ray. -/
theorem exists_homeomorph_slabFreePart {E : EuclideanSpace ℝ (Fin 3) → M.carrier}
    (hE : H.IsBasinChart E) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ B.slabFreePart c,
      (∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1 →
        (φ x : M.carrier) ∈ interior (B.slabFreePart c)) ∧
      ∀ x, ∃ a : ℝ, 0 < a ∧ (φ x : M.carrier) = E (a • (x : EuclideanSpace ℝ (Fin 3))) := by
  have hsub : B.slabFreePart c ⊆ range E :=
    fun x hx => hE.mem_range_iff.2 (B.slabFreePart_subset_basin hc hx)
  have hEo : Topology.IsOpenEmbedding E := .of_continuous_injective_isOpenMap
    hE.isLocalDiffeomorph.contMDiff.continuous hE.injective hE.isLocalDiffeomorph.isOpenMap
  have hint : ∀ y, E y ∈ interior (B.slabFreePart c) →
      y ∈ interior (E ⁻¹' B.slabFreePart c) := fun y hy =>
    preimage_interior_subset_interior_preimage hEo.continuous hy
  have hK : IsCompact (E ⁻¹' B.slabFreePart c) :=
    hEo.toIsInducing.isCompact_preimage' (B.isCompact_slabFreePart hc) hsub
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (E ⁻¹' B.slabFreePart c) :=
    hint 0 (hE.map_zero.symm ▸ B.source_mem_interior_slabFreePart hc)
  obtain ⟨ψ, hfr, hray⟩ := exists_homeomorph_closedBall_of_strictStar hK h0 fun y hy a ha ha1 => by
    rcases ha.eq_or_lt with rfl | ha0
    · rwa [zero_smul]
    refine hint _ ?_
    rw [← exp_log ha0, hE.map_exp_smul, ← neg_neg (log a)]
    exact B.flow_neg_mem_interior hc hy (neg_pos.2 (log_neg ha0 ha1))
  refine ⟨ψ.trans ((hEo.toIsEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hsub))), fun x hx => ?_, fun x => ?_⟩
  · have hm : (ψ x : EuclideanSpace ℝ (Fin 3)) ∈ interior (E ⁻¹' B.slabFreePart c) :=
      not_not.1 fun h => hx.ne ((hfr x).1 (hK.isClosed.frontier_eq.symm ▸ ⟨(ψ x).2, h⟩))
    rw [← hEo.isOpenMap.preimage_interior_eq_interior_preimage hEo.continuous] at hm
    exact hm
  obtain ⟨a, ha, he⟩ := hray x
  exact ⟨a, ha, congrArg E he⟩

end SaddleBands

end HeegaardFlow.MiddleSurface

end Canon
