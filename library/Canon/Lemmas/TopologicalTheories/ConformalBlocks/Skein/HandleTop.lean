/-
The top collar of the space of a handle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleQuotient
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleSlit

/-!
# The top of the space of a handle

The glued surface runs over the top of the space of a handle.  About its seam, in the coordinates
`ρ + θ i`, the collar at the depth `η` is the slit map followed by the coordinates about the arc;
away from the seam it is `(η, y) ↦ (1 - η, collapse y)`.

## Main definitions

* `FarTopology.ConformalBlocks.SeamDiscs.flatTop`: the collar in coordinates about the arc.
* `FarTopology.ConformalBlocks.SeamDiscs.top K`: the collar.

## Main results

* `top_of_far`: away from the seam the collar is straight.
* `continuousOn_top`, `injOn_top`: it is continuous and injective.
* `image_top_mem_nhds`: it covers neighbourhoods of the boundary points it reaches.
* `isLocalDiffeomorphAt_flatTop`: it is regular below the boundary.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.SeamDiscs

open HandleSlit

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} (K : SeamDiscs G)

/-- The first disc is centred at the first point. -/
theorem P_zero : K.P 0 = p := K.isGlueingDiscs.1.1

/-- The second disc is centred at the second point. -/
theorem Q_zero : K.Q 0 = q := K.isGlueingDiscs.2.1.1

/-- The coordinates about the seam are continuous. -/
theorem continuous_coord : Continuous K.coord :=
  continuous_iff_continuousAt.2 fun ζ => (K.regular_coord ζ).contMDiffAt.continuousAt

/-- The seam is closed. -/
theorem isClosed_seam (G : S.Glueing p q c S') : IsClosed (range G.seam) := by
  have he : range G.seam = (fun y => pinchMap (p : S.surface.carrier) q (G.collapse y)) ⁻¹'
      {pinchMap (p : S.surface.carrier) q p} := by
    ext y
    refine ⟨fun ⟨u, hu⟩ => ?_, fun h => by_contra fun hy => ?_⟩
    · rw [mem_preimage, ← hu, G.collapse_seam]
      exact mem_singleton _
    · obtain h1 := G.bijOn_collapse.mapsTo hy
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h1
      rcases (pinchMap_eq_iff _ _ _ _).1 (mem_singleton_iff.1 (mem_preimage.1 h)) with e | e | e
      · exact h1.1 e
      · exact h1.1 e.1
      · exact h1.2 e.1
  rw [he]
  refine IsClosed.preimage G.continuous_pinch ?_
  refine (isQuotientMap_quot_mk (X := S.surface.carrier)
    (r := ⇑(pinchSetoid (p : S.surface.carrier) q))).isClosed_preimage.1 ?_
  have he' : Quot.mk _ ⁻¹' {pinchMap (p : S.surface.carrier) q p} =
      ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set S.surface.carrier) := by
    ext x
    refine Iff.trans (pinchMap_eq_iff (p : S.surface.carrier) q x p) ⟨?_, ?_⟩
    · rintro (e | e | e)
      · exact Or.inl e
      · exact Or.inl e.1
      · exact Or.inr e.1
    · rintro (e | e)
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨e, rfl⟩)
  exact (congrArg IsClosed he').mpr (toFinite _).isClosed

/-- Off the seam the collapse is continuous. -/
theorem continuousAt_collapse (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) : ContinuousAt G.collapse y :=
  (G.contMDiffOn_collapse.continuousOn y hy).continuousAt
    ((isClosed_seam G).isOpen_compl.mem_nhds hy)

/-- The coordinates are on the seam exactly on the imaginary axis. -/
theorem coord_mem_seam_iff {ζ : ℂ} : K.coord ζ ∈ range G.seam ↔ ζ.re = 0 := by
  refine ⟨fun ⟨u, hu⟩ => ?_, K.coord_mem_seam ζ⟩
  rcases lt_trichotomy ζ.re 0 with h | h | h
  · have h1 := K.collapse_neg ζ h
    rw [← hu, G.collapse_seam, ← K.P_zero] at h1
    exact absurd h1 (K.P_ne_Q _ _)
  · exact h
  · have h1 := K.collapse_pos ζ h
    rw [← hu, G.collapse_seam, ← K.P_zero] at h1
    have h2 := norm_seamTurn ζ
    rw [← K.injective_P h1, norm_zero, abs_of_pos h] at h2
    exact h2.symm

/-- Coordinates with the same image have the same signed radius and direction. -/
theorem eq_of_coord_eq {ζ ζ' : ℂ} (h : K.coord ζ = K.coord ζ') :
    ζ.re = ζ'.re ∧ Complex.exp (ζ.im * Complex.I) = Complex.exp (ζ'.im * Complex.I) := by
  have hz : ζ.re = 0 ↔ ζ'.re = 0 := by rw [← K.coord_mem_seam_iff, ← K.coord_mem_seam_iff, h]
  rcases eq_or_ne ζ.re 0 with h0 | h0
  · exact ⟨h0.trans (hz.1 h0).symm, K.exp_eq_of_coord_eq ζ ζ' h0 (hz.1 h0) h⟩
  have h0' : ζ'.re ≠ 0 := fun e => h0 (hz.2 e)
  have hc := congrArg G.collapse h
  rcases lt_or_gt_of_ne h0 with hs | hs <;> rcases lt_or_gt_of_ne h0' with hs' | hs'
  · rw [K.collapse_neg _ hs, K.collapse_neg _ hs'] at hc
    have e := (starRingEnd ℂ).injective (neg_inj.1 (K.injective_Q hc))
    have hr : ζ.re = ζ'.re := by
      have := congrArg norm e
      rw [norm_seamTurn, norm_seamTurn, abs_of_neg hs, abs_of_neg hs'] at this
      linarith
    refine ⟨hr, ?_⟩
    rw [seamTurn, seamTurn, hr] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0') e
  · rw [K.collapse_neg _ hs, K.collapse_pos _ hs'] at hc
    exact absurd hc.symm (K.P_ne_Q _ _)
  · rw [K.collapse_pos _ hs, K.collapse_neg _ hs'] at hc
    exact absurd hc (K.P_ne_Q _ _)
  · rw [K.collapse_pos _ hs, K.collapse_pos _ hs'] at hc
    have e := K.injective_P hc
    have hr : ζ.re = ζ'.re := by
      have := congrArg norm e
      rwa [norm_seamTurn, norm_seamTurn, abs_of_pos hs, abs_of_pos hs'] at this
    refine ⟨hr, ?_⟩
    rw [seamTurn, seamTurn, hr] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0') e

/-- The signed radius and the direction determine the point. -/
theorem coord_congr {ζ ζ' : ℂ} (hr : ζ.re = ζ'.re)
    (he : Complex.exp (ζ.im * Complex.I) = Complex.exp (ζ'.im * Complex.I)) :
    K.coord ζ = K.coord ζ' := by
  have key : ∀ ζ ζ' : ℂ, ζ.re ≠ 0 → ζ.re = ζ'.re →
      Complex.exp (ζ.im * Complex.I) = Complex.exp (ζ'.im * Complex.I) →
      K.coord ζ = K.coord ζ' := by
    intro ζ ζ' h0 hr he
    have hs : seamTurn ζ = seamTurn ζ' := by rw [seamTurn, seamTurn, hr, he]
    refine G.bijOn_collapse.injOn (fun h => h0 (K.coord_mem_seam_iff.1 h))
      (fun h => h0 (hr.trans (K.coord_mem_seam_iff.1 h))) ?_
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [K.collapse_neg _ h, K.collapse_neg _ (hr ▸ h), hs]
    · rw [K.collapse_pos _ h, K.collapse_pos _ (hr ▸ h), hs]
  rcases eq_or_ne ζ.re 0 with h0 | h0
  · have hl : ∀ z : ℂ, Tendsto (fun e : ℝ => K.coord (z + e)) (𝓝[≠] 0) (𝓝 (K.coord z)) :=
      fun z => by
        have hc : Continuous fun e : ℝ => K.coord (z + e) :=
          K.continuous_coord.comp (continuous_const.add Complex.continuous_ofReal)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    refine tendsto_nhds_unique_of_eventuallyEq (hl ζ) (hl ζ') ?_
    filter_upwards [self_mem_nhdsWithin] with e (he' : e ≠ 0)
    refine key _ _ ?_ ?_ ?_
    · simp [h0, he']
    · simp [hr]
    · simpa using he
  · exact key ζ ζ' h0 hr he

/-- A point over the first disc has coordinates. -/
theorem coord_eq_of_collapse_P {y : S'.surface.carrier} (hy : y ∉ range G.seam) {z : ℂ}
    (h : G.collapse y = K.P z) : K.coord ⟨‖z‖, Complex.arg z⟩ = y := by
  have hz : z ≠ 0 := fun e => by
    have := G.bijOn_collapse.mapsTo hy
    rw [h, e, K.P_zero] at this
    exact this (Or.inl rfl)
  have hr : 0 < (⟨‖z‖, Complex.arg z⟩ : ℂ).re := norm_pos_iff.2 hz
  refine G.bijOn_collapse.injOn (fun e => hr.ne' (K.coord_mem_seam_iff.1 e)) hy ?_
  rw [K.collapse_pos _ hr, h]
  exact congrArg K.P (Complex.norm_mul_exp_arg_mul_I z)

/-- A point over the second disc has coordinates. -/
theorem coord_eq_of_collapse_Q {y : S'.surface.carrier} (hy : y ∉ range G.seam) {z : ℂ}
    (h : G.collapse y = K.Q z) : K.coord ⟨-‖z‖, -Complex.arg z⟩ = y := by
  have hz : z ≠ 0 := fun e => by
    have := G.bijOn_collapse.mapsTo hy
    rw [h, e, K.Q_zero] at this
    exact this (Or.inr rfl)
  have hr : (⟨-‖z‖, -Complex.arg z⟩ : ℂ).re < 0 := neg_neg_of_pos (norm_pos_iff.2 hz)
  refine G.bijOn_collapse.injOn (fun e => hr.ne (K.coord_mem_seam_iff.1 e)) hy ?_
  rw [K.collapse_neg _ hr, h]
  refine congrArg K.Q ?_
  rw [seamTurn]
  simp only [Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal, neg_mul, neg_neg,
    ← Complex.exp_conj, Complex.conj_I, mul_neg]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Off the seam and the coordinates about it a point lies over neither disc. -/
theorem collapse_notMem_of_notMem {y : S'.surface.carrier} (hy : y ∉ range K.coord) :
    y ∉ range G.seam ∧ G.collapse y ∉ range K.P ∧ G.collapse y ∉ range K.Q := by
  have hs : y ∉ range G.seam := by
    rintro ⟨u, hu⟩
    obtain ⟨θ, hθ⟩ := K.exists_coord_eq u
    exact hy ⟨_, hθ.trans hu⟩
  exact ⟨hs, fun ⟨z, hz⟩ => hy ⟨_, K.coord_eq_of_collapse_P hs hz.symm⟩,
    fun ⟨z, hz⟩ => hy ⟨_, K.coord_eq_of_collapse_Q hs hz.symm⟩⟩

/-- The point of the plane to which the collar takes coordinates at a depth. -/
def slitPoint (η : ℝ) (ζ : ℂ) : ℂ :=
  (1 + width η ζ.re : ℝ) * Complex.exp (ζ.im * Complex.I)

/-- The collar in coordinates about the arc. -/
def flatTop (v : ℝ × ℂ) : ℝ × ℂ :=
  (1 - side v.1 v.2.re, slitPoint v.1 v.2)

/-- The collar at given coordinates about the seam. -/
def slitValue (η : ℝ) (ζ : ℂ) : K.Space :=
  if 0 ≤ ζ.re then K.place (1 - side η ζ.re) (K.P (slitPoint η ζ))
  else K.place (1 + side η ζ.re) (K.Q (conj (slitPoint η ζ)))

open Classical in
/-- The collar of the top. -/
def top (η : ℝ) (y : S'.surface.carrier) : K.Space :=
  if h : ∃ ζ, K.coord ζ = y then K.slitValue η h.choose else K.place (1 - η) (G.collapse y)

/-- The length of the point of the plane. -/
theorem norm_slitPoint {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (ζ : ℂ) :
    ‖slitPoint η ζ‖ = 1 + width η ζ.re := by
  rw [slitPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
    Real.norm_of_nonneg (by linarith [neg_le_width hη ζ.re])]

/-- In coordinates about the seam the collar is the slit map. -/
theorem top_coord (η : ℝ) (ζ : ℂ) : K.top η (K.coord ζ) = K.slitValue η ζ := by
  have h : ∃ ζ', K.coord ζ' = K.coord ζ := ⟨ζ, rfl⟩
  rw [top, dif_pos h]
  obtain ⟨hr, he⟩ := K.eq_of_coord_eq h.choose_spec
  simp only [slitValue, slitPoint, hr, he]

/-- Off the coordinates about the seam the collar is straight. -/
theorem top_of_notMem (η : ℝ) {y : S'.surface.carrier} (hy : y ∉ range K.coord) :
    K.top η y = K.place (1 - η) (G.collapse y) :=
  dif_neg hy

/-- Below the boundary the collar is the coordinates about the arc of the flat collar. -/
theorem slitValue_eq_arc {η : ℝ} (hη : 0 < η) (ζ : ℂ) :
    K.slitValue η ζ = K.arc (flatTop (η, ζ)) := by
  rw [slitValue]
  rcases le_or_gt 0 ζ.re with h | h
  · rw [if_pos h, K.arc_of_le]
    · rfl
    · show 1 - side η ζ.re ≤ 1
      rcases h.eq_or_lt with h' | h'
      · rw [(side_eq_zero hη).2 h'.symm, sub_zero]
      · linarith [side_pos hη h']
  · rw [if_neg (not_le.2 h), K.arc_of_gt]
    · show _ = K.place (2 - (1 - side η ζ.re)) _
      congr 1
      ring
    · show 1 < 1 - side η ζ.re
      have := side_pos hη (neg_pos.2 h)
      rw [side_neg] at this
      linarith

/-- Away from the seam the collar is straight. -/
theorem top_of_far {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 8) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam)
    (hfar : G.collapse y ∉ K.P '' ball 0 2 ∪ K.Q '' ball 0 2) :
    K.top η y = K.place (1 - η) (G.collapse y) := by
  by_cases hc : y ∈ range K.coord
  · obtain ⟨ζ, rfl⟩ := hc
    have h0 : ζ.re ≠ 0 := fun e => hy (K.coord_mem_seam ζ e)
    have h2 : 2 ≤ |ζ.re| := by
      by_contra h
      rcases lt_or_gt_of_ne h0 with hs | hs
      · exact hfar (Or.inr ⟨_, by
          rw [mem_ball_zero_iff, norm_neg, Complex.norm_conj, norm_seamTurn]; linarith,
          (K.collapse_neg ζ hs).symm⟩)
      · exact hfar (Or.inl ⟨_, by rw [mem_ball_zero_iff, norm_seamTurn]; linarith,
          (K.collapse_pos ζ hs).symm⟩)
    have hpt : slitPoint η ζ = (|ζ.re| : ℝ) * Complex.exp (ζ.im * Complex.I) := by
      rw [slitPoint, width_of_two_le hη (by linarith) h2, add_sub_cancel]
    rw [K.top_coord, slitValue, hpt]
    rcases lt_or_gt_of_ne h0 with hs | hs
    · rw [if_neg (not_le.2 hs), K.collapse_neg ζ hs, ← neg_neg ζ.re, side_neg,
        side_of_le hη (by rw [abs_of_neg hs] at h2; linarith), abs_neg, abs_of_pos (neg_pos.2 hs),
        ← sub_eq_add_neg]
      simp [seamTurn]
    · rw [if_pos hs.le, K.collapse_pos ζ hs, side_of_le hη (by rw [abs_of_pos hs] at h2; linarith),
        abs_of_pos hs]
      rfl
  · exact K.top_of_notMem η hc

/-- The collar in coordinates is continuous. -/
theorem continuousOn_slitValue :
    ContinuousOn (fun v : ℝ × ℂ => K.slitValue v.1 v.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hs : ContinuousOn (fun v : ℝ × ℂ => side v.1 v.2.re) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_side.comp (continuous_fst.prodMk
      (Complex.continuous_re.comp continuous_snd)).continuousOn fun v hv => hv.1.1
  have hw : ContinuousOn (fun v : ℝ × ℂ => slitPoint v.1 v.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add
      (continuousOn_width.comp (continuous_fst.prodMk
        (Complex.continuous_re.comp continuous_snd)).continuousOn fun v hv => hv.1.1)))).mul
      (((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd)).mul
        continuous_const).cexp).continuousOn
  have h₁ : ContinuousOn (fun v : ℝ × ℂ => K.place (1 - side v.1 v.2.re)
      (K.P (slitPoint v.1 v.2))) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    K.continuous_place.comp_continuousOn
      ((continuousOn_const.sub hs).prodMk (K.continuous_P.comp_continuousOn hw))
  have h₂ : ContinuousOn (fun v : ℝ × ℂ => K.place (1 + side v.1 v.2.re)
      (K.Q (conj (slitPoint v.1 v.2)))) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    K.continuous_place.comp_continuousOn ((continuousOn_const.add hs).prodMk
      (K.continuous_Q.comp_continuousOn (Complex.continuous_conj.comp_continuousOn hw)))
  refine ContinuousOn.if ?_ (h₁.mono inter_subset_left) (h₂.mono inter_subset_left)
  rintro ⟨η, ζ⟩ ⟨⟨⟨hη, hη'⟩, -⟩, hfr⟩
  replace hη : 0 ≤ η := hη
  replace hη' : η ≤ 1 := hη'
  have h0 : (0 : ℝ) = ζ.re := frontier_le_subset_eq continuous_const
    (Complex.continuous_re.comp continuous_snd) hfr
  have hle : width η 0 ≤ 0 := by
    rcases hη.eq_or_lt with h | h
    · rw [← h, width_zero_left, topWidth_of_le (by norm_num), abs_zero, zero_div]
    · rw [width_of_pos h, reach, zero_mul, bend]
      have hu : (0 - 2) / (2 * η) + 1 ≤ 0 := by
        have h' : η * (2 * η)⁻¹ ≤ 1 := by field_simp; norm_num
        rw [div_eq_mul_inv]
        nlinarith [inv_pos.2 (show 0 < 2 * η by linarith),
          mul_inv_cancel₀ (show 2 * η ≠ 0 by positivity)]
      rw [Real.smoothTransition.zero_of_nonpos hu]
      linarith
  have hside : side η ζ.re = 0 := by
    rcases hη.eq_or_lt with h | h
    · rw [← h, side_zero_left]
    · exact (side_eq_zero h).2 h0.symm
  show K.place (1 - side η ζ.re) _ = K.place (1 + side η ζ.re) _
  rw [hside, sub_zero, add_zero]
  refine K.place_one_eq (mem_closedBall_zero_iff.2 ?_)
  rw [norm_slitPoint hη hη', ← h0]
  linarith

/-- The collar is continuous. -/
theorem continuousOn_top :
    ContinuousOn (uncurry K.top) (Icc (0 : ℝ) (1 / 8) ×ˢ univ) := by
  rintro ⟨η, y⟩ ⟨hη, -⟩
  replace hη : η ∈ Icc (0 : ℝ) (1 / 8) := hη
  by_cases hc : y ∈ range K.coord
  · obtain ⟨ζ, rfl⟩ := hc
    obtain ⟨Φ, hζ, hΦ⟩ := K.regular_coord ζ
    have hsymm : ∀ᶠ y in 𝓝 (K.coord ζ), K.coord (Φ.symm y) = y := by
      rw [hΦ hζ]
      filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hζ)] with y hy
      exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    have hc' : ContinuousAt Φ.symm (K.coord ζ) := by
      rw [hΦ hζ]
      exact (Φ.symm.contMDiffOn.continuousOn _ (Φ.map_source hζ)).continuousAt
        (Φ.open_target.mem_nhds (Φ.map_source hζ))
    have hinv : Φ.symm (K.coord ζ) = ζ := by rw [hΦ hζ]; exact Φ.left_inv hζ
    have h1 : ContinuousWithinAt (fun a : ℝ × S'.surface.carrier =>
        K.slitValue a.1 (Φ.symm a.2)) (Icc (0 : ℝ) (1 / 8) ×ˢ univ) (η, K.coord ζ) := by
      refine ContinuousWithinAt.comp (g := fun v : ℝ × ℂ => K.slitValue v.1 v.2)
        (f := fun a : ℝ × S'.surface.carrier => (a.1, Φ.symm a.2))
        (t := Icc (0 : ℝ) 1 ×ˢ univ) ?_ ?_ fun a ha => ⟨⟨ha.1.1, by linarith [ha.1.2]⟩, trivial⟩
      · rw [hinv]
        exact K.continuousOn_slitValue _ ⟨⟨hη.1, by linarith [hη.2]⟩, trivial⟩
      · exact (continuousAt_fst.prodMk (ContinuousAt.comp (x := (η, K.coord ζ)) hc'
          continuousAt_snd)).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.continuousAt (x := (η, K.coord ζ))).eventually hsymm)] with a ha
      show K.top a.1 a.2 = K.slitValue a.1 (Φ.symm a.2)
      rw [← K.top_coord, ha]
    · show K.top η (K.coord ζ) = K.slitValue η (Φ.symm (K.coord ζ))
      rw [hinv, K.top_coord]
  · obtain ⟨hs, hP, hQ⟩ := K.collapse_notMem_of_notMem hc
    have hcl : IsClosed (K.P '' closedBall 0 2 ∪ K.Q '' closedBall 0 2) :=
      ((isCompact_closedBall _ _).image K.continuous_P).isClosed.union
        ((isCompact_closedBall _ _).image K.continuous_Q).isClosed
    have hev : ∀ᶠ y' in 𝓝 y, y' ∉ range G.seam ∧
        G.collapse y' ∉ K.P '' closedBall 0 2 ∪ K.Q '' closedBall 0 2 :=
      (((isClosed_seam G).isOpen_compl).eventually_mem hs).and
        ((continuousAt_collapse G hs).eventually (hcl.isOpen_compl.eventually_mem
          fun h => h.elim (fun ⟨z, _, hz⟩ => hP ⟨z, hz⟩) fun ⟨z, _, hz⟩ => hQ ⟨z, hz⟩))
    have h1 : ContinuousAt (fun a : ℝ × S'.surface.carrier =>
        K.place (1 - a.1) (G.collapse a.2)) (η, y) :=
      K.continuous_place.continuousAt.comp
        ((continuousAt_const.sub continuousAt_fst).prodMk
          (ContinuousAt.comp (continuousAt_collapse G hs) continuousAt_snd))
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (K.top_of_notMem η hc)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually hev)] with a ha ha'
    exact K.top_of_far ha.1.1 ha.1.2 ha'.1 fun h => ha'.2
      (h.imp (fun h => image_mono ball_subset_closedBall h)
        fun h => image_mono ball_subset_closedBall h)

/-- A point of the collar over the coordinates about the seam, as a point of the cylinder. -/
theorem exists_slitValue_eq {η : ℝ} (hη : 0 ≤ η) (ζ : ℂ) :
    ∃ x, K.slitValue η ζ = K.place (1 - |side η ζ.re|) x ∧
      (0 ≤ ζ.re ∧ x = K.P (slitPoint η ζ) ∨ ζ.re < 0 ∧ x = K.Q (conj (slitPoint η ζ))) := by
  have hs : ∀ r, 0 ≤ r → 0 ≤ side η r := fun r hr => by
    rcases hη.eq_or_lt with h | h
    · rw [← h, side_zero_left]
    · rcases hr.eq_or_lt with h' | h'
      · rw [← h', (side_eq_zero h).2 rfl]
      · exact (side_pos h h').le
  rcases le_or_gt 0 ζ.re with h | h
  · exact ⟨_, by rw [slitValue, if_pos h, abs_of_nonneg (hs _ h)], Or.inl ⟨h, rfl⟩⟩
  · refine ⟨_, ?_, Or.inr ⟨h, rfl⟩⟩
    have h1 := hs _ (neg_pos.2 h).le
    rw [side_neg] at h1
    rw [slitValue, if_neg (not_le.2 h), abs_of_nonpos (by linarith), sub_neg_eq_add]

/-- The collar is injective. -/
theorem injOn_top : InjOn (uncurry K.top) (Icc (0 : ℝ) (1 / 8) ×ˢ univ) := by
  have hmem : ∀ {η r : ℝ}, 0 ≤ η → η ≤ 1 / 8 → 1 - |side η r| ∈ Icc (0 : ℝ) 1 :=
    fun {η r} h h' => ⟨by linarith [abs_side_le h r], by linarith [abs_nonneg (side η r)]⟩
  have hmem' : ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 / 8 → 1 - η ∈ Icc (0 : ℝ) 1 :=
    fun {η} h h' => ⟨by linarith, by linarith⟩
  have mixed : ∀ {η η' : ℝ}, 0 ≤ η → η ≤ 1 / 8 → 0 ≤ η' → η' ≤ 1 / 8 →
      ∀ {y : S'.surface.carrier}, y ∉ range K.coord → ∀ ζ,
      K.place (1 - η) (G.collapse y) ≠ K.slitValue η' ζ := by
    intro η η' h h1 h' h1' y hy ζ he
    obtain ⟨-, hP, hQ⟩ := K.collapse_notMem_of_notMem hy
    obtain ⟨x, hx, hcase⟩ := K.exists_slitValue_eq h' ζ
    rw [hx] at he
    rcases (K.place_eq_iff (hmem' h h1) (hmem h' h1') _ _).1 he with ⟨-, e⟩ | ⟨-, -, z, -, e⟩
    · rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hP ⟨_, e.symm⟩
      · exact hQ ⟨_, e.symm⟩
    · rcases e with ⟨e, -⟩ | ⟨e, -⟩
      · exact hP ⟨_, e.symm⟩
      · exact hQ ⟨_, e.symm⟩
  rintro ⟨η, y⟩ ⟨⟨hη, hη'⟩, -⟩ ⟨ξ, y'⟩ ⟨⟨hξ, hξ'⟩, -⟩ he
  replace hη : 0 ≤ η := hη
  replace hη' : η ≤ 1 / 8 := hη'
  replace hξ : 0 ≤ ξ := hξ
  replace hξ' : ξ ≤ 1 / 8 := hξ'
  simp only [uncurry_apply_pair] at he
  by_cases hc : y ∈ range K.coord <;> by_cases hc' : y' ∈ range K.coord
  rotate_left
  · obtain ⟨ζ, rfl⟩ := hc
    rw [K.top_coord, K.top_of_notMem ξ hc'] at he
    exact absurd he.symm (mixed hξ hξ' hη hη' hc' ζ)
  · obtain ⟨ζ, rfl⟩ := hc'
    rw [K.top_of_notMem η hc, K.top_coord] at he
    exact absurd he (mixed hη hη' hξ hξ' hc ζ)
  · rw [K.top_of_notMem η hc, K.top_of_notMem ξ hc'] at he
    obtain ⟨hs, hP, hQ⟩ := K.collapse_notMem_of_notMem hc
    rcases (K.place_eq_iff (hmem' hη hη') (hmem' hξ hξ') _ _).1 he with
      ⟨e, e'⟩ | ⟨-, -, z, -, e⟩
    · exact Prod.ext (by linarith [e]) (G.bijOn_collapse.injOn hs
        (K.collapse_notMem_of_notMem hc').1 e')
    · rcases e with ⟨e, -⟩ | ⟨e, -⟩
      · exact absurd ⟨_, e.symm⟩ hP
      · exact absurd ⟨_, e.symm⟩ hQ
  obtain ⟨ζ, rfl⟩ := hc
  obtain ⟨ζ', rfl⟩ := hc'
  rw [K.top_coord, K.top_coord] at he
  obtain ⟨x, hx, hcase⟩ := K.exists_slitValue_eq hη ζ
  obtain ⟨x', hx', hcase'⟩ := K.exists_slitValue_eq hξ ζ'
  rw [hx, hx'] at he
  have hsgn : ∀ {η r : ℝ}, 0 < η → r < 0 → side η r < 0 := fun {η r} h hr => by
    have := side_pos h (neg_pos.2 hr)
    rw [side_neg] at this
    linarith
  have hsgn' : ∀ {η r : ℝ}, 0 ≤ η → 0 ≤ r → 0 ≤ side η r := fun {η r} h hr => by
    rcases h.eq_or_lt with h0 | h0
    · rw [← h0, side_zero_left]
    · rcases hr.eq_or_lt with h' | h'
      · rw [← h', (side_eq_zero h0).2 rfl]
      · exact (side_pos h0 h').le
  have hsgn'' : ∀ {η r : ℝ}, 0 ≤ η → r < 0 → side η r ≤ 0 := fun {η r} h hr => by
    rcases h.eq_or_lt with h0 | h0
    · rw [← h0, side_zero_left]
    · exact (hsgn h0 hr).le
  -- same values of the slit map and, when they lie on different sides, a closed unit disc
  obtain ⟨hs, hw, hdiff⟩ : side η ζ.re = side ξ ζ'.re ∧ slitPoint η ζ = slitPoint ξ ζ' ∧
      (¬(0 ≤ ζ.re ↔ 0 ≤ ζ'.re) → ‖slitPoint η ζ‖ ≤ 1) := by
    rcases hcase with ⟨hr, rfl⟩ | ⟨hr, rfl⟩ <;> rcases hcase' with ⟨hr', rfl⟩ | ⟨hr', rfl⟩ <;>
      rcases (K.place_eq_iff (hmem hη hη') (hmem hξ hξ') _ _).1 he with
        ⟨e, e'⟩ | ⟨e, e', z, hz, hzz⟩
    · rw [abs_of_nonneg (hsgn' hη hr), abs_of_nonneg (hsgn' hξ hr')] at e
      exact ⟨by linarith, K.injective_P e', fun h => absurd (iff_of_true hr hr') h⟩
    · rcases hzz with ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd e (K.P_ne_Q _ _)
      · exact absurd e (K.P_ne_Q _ _)
    · exact absurd e' (K.P_ne_Q _ _)
    · rcases hzz with ⟨e₁, e₂⟩ | ⟨e₁, -⟩
      · rw [← K.injective_P e₁] at hz e₂
        refine ⟨?_, ((starRingEnd ℂ).injective (K.injective_Q e₂)).symm,
          fun _ => mem_closedBall_zero_iff.1 hz⟩
        rw [abs_eq_zero.1 (by linarith : |side η ζ.re| = 0),
          abs_eq_zero.1 (by linarith : |side ξ ζ'.re| = 0)]
      · exact absurd e₁ (K.P_ne_Q _ _)
    · exact absurd e'.symm (K.P_ne_Q _ _)
    · rcases hzz with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
      · exact absurd e₁.symm (K.P_ne_Q _ _)
      · have h1 := (starRingEnd ℂ).injective (K.injective_Q e₁)
        have h2 := K.injective_P e₂
        refine ⟨?_, h1.trans h2.symm, fun _ => by rw [h1]; exact mem_closedBall_zero_iff.1 hz⟩
        rw [abs_eq_zero.1 (by linarith : |side η ζ.re| = 0),
          abs_eq_zero.1 (by linarith : |side ξ ζ'.re| = 0)]
    · rw [abs_of_nonpos (hsgn'' hη hr), abs_of_nonpos (hsgn'' hξ hr')] at e
      exact ⟨by linarith, (starRingEnd ℂ).injective (K.injective_Q e'),
        fun h => absurd (iff_of_false (not_le.2 hr) (not_le.2 hr')) h⟩
    · rcases hzz with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd e.symm (K.P_ne_Q _ _)
      · exact absurd e.symm (K.P_ne_Q _ _)
  have hwn := congrArg norm hw
  rw [norm_slitPoint hη (by linarith), norm_slitPoint hξ (by linarith), add_right_inj] at hwn
  have hexp : Complex.exp (ζ.im * Complex.I) = Complex.exp (ζ'.im * Complex.I) := by
    rw [slitPoint, slitPoint, hwn] at hw
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [neg_le_width hξ ζ'.re])) hw
  have hneg : ∀ {a : ℝ}, 0 < a → a ≤ 1 / 2 → width a 0 < 0 := fun {a} h h' => by
    have := width_lt_of_lt h h' (ρ := 0) (by rwa [abs_zero])
    rw [(side_eq_zero h).2 rfl, abs_zero] at this
    linarith
  suffices η = ξ ∧ ζ.re = ζ'.re from Prod.ext this.1 (K.coord_congr this.2 hexp)
  rcases hη.eq_or_lt with h0 | h0 <;> rcases hξ.eq_or_lt with h0' | h0'
  · refine ⟨h0.symm.trans h0', ?_⟩
    rw [← h0, ← h0', width_zero_left, width_zero_left] at hwn
    have habs := abs_eq_of_topWidth_eq hwn
    rcases abs_eq_abs.1 habs with e | e
    · exact e
    by_contra hne
    have hz : ζ.re ≠ 0 := fun h => hne (by rw [h] at e ⊢; linarith)
    have h1 := hdiff (by
      intro hi
      rcases lt_or_gt_of_ne hz with h | h
      · exact absurd (hi.2 (by linarith)) (not_le.2 h)
      · exact absurd (hi.1 h.le) (by linarith))
    rw [norm_slitPoint hη (by linarith), ← h0, width_zero_left] at h1
    have := abs_pos.2 hz
    rw [topWidth] at h1
    linarith [le_max_right (|ζ.re| / 2 - 1) 0]
  · rw [← h0, side_zero_left] at hs
    rw [← h0, width_zero_left, (side_eq_zero h0').1 hs.symm] at hwn
    linarith [hneg h0' (by linarith), topWidth_nonneg ζ.re]
  · rw [← h0', side_zero_left] at hs
    rw [← h0', width_zero_left, (side_eq_zero h0).1 hs] at hwn
    linarith [hneg h0 (by linarith), topWidth_nonneg ζ'.re]
  · exact eq_of_side_width h0 (by linarith) h0' (by linarith) hs hwn

/-- On the boundary the collar lies at the height `1`, outside the open unit discs. -/
theorem exists_top_zero_eq (y : S'.surface.carrier) :
    ∃ x, K.top 0 y = K.place 1 x ∧ x ∉ K.P '' ball 0 1 ∧ x ∉ K.Q '' ball 0 1 := by
  by_cases hc : y ∈ range K.coord
  · obtain ⟨ζ, rfl⟩ := hc
    obtain ⟨x, hx, hcase⟩ := K.exists_slitValue_eq le_rfl ζ
    rw [side_zero_left, abs_zero, sub_zero] at hx
    refine ⟨x, (K.top_coord 0 ζ).trans hx, ?_⟩
    have hn : 1 ≤ ‖slitPoint 0 ζ‖ := by
      rw [norm_slitPoint le_rfl zero_le_one, width_zero_left]
      linarith [topWidth_nonneg ζ.re]
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨fun ⟨z, hz, e⟩ => by
        rw [K.injective_P e] at hz; exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 hn),
        fun ⟨z, _, e⟩ => K.P_ne_Q _ _ e.symm⟩
    · exact ⟨fun ⟨z, _, e⟩ => K.P_ne_Q _ _ e, fun ⟨z, hz, e⟩ => by
        rw [K.injective_Q e, mem_ball_zero_iff, Complex.norm_conj] at hz; linarith⟩
  · obtain ⟨-, hP, hQ⟩ := K.collapse_notMem_of_notMem hc
    refine ⟨G.collapse y, ?_, fun h => hP (image_subset_range _ _ h),
      fun h => hQ (image_subset_range _ _ h)⟩
    rw [K.top_of_notMem 0 hc, sub_zero]

/-- The collar reaches the points near the top outside the smaller discs. -/
theorem exists_top_eq {γ b : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 8) (hb : 0 ≤ b) (hb' : b < γ / 4)
    {x : S.surface.carrier} (hP : x ∉ K.P '' closedBall 0 (1 - γ / 4))
    (hQ : x ∉ K.Q '' closedBall 0 (1 - γ / 4)) :
    ∃ η y, 0 ≤ η ∧ η < γ ∧ K.top η y = K.place (1 - b) x := by
  have hpos : ∀ {z : ℂ}, z ∉ closedBall (0 : ℂ) (1 - γ / 4) →
      -(γ / 4) < ‖z‖ - 1 ∧ ∀ {ρ η : ℝ}, width η ρ = ‖z‖ - 1 → ∀ θ : ℝ,
        slitPoint η ⟨ρ, θ⟩ = ‖z‖ * Complex.exp (θ * Complex.I) := fun {z} hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    refine ⟨by linarith, fun {ρ η} h θ => ?_⟩
    rw [slitPoint]
    show ((1 + width η ρ : ℝ) : ℂ) * _ = _
    rw [h, add_sub_cancel]
  by_cases hxP : x ∈ range K.P
  · obtain ⟨z, rfl⟩ := hxP
    obtain ⟨ha, hpt⟩ := hpos fun h => hP (mem_image_of_mem _ h)
    obtain ⟨η, ρ, hη, hle, hρ, hs, hw⟩ := exists_side_width (a := ‖z‖ - 1) hb (by linarith)
      (by linarith)
    refine ⟨η, K.coord ⟨ρ, Complex.arg z⟩, hη,
      hle.trans_lt (max_lt (by linarith) (by linarith)), ?_⟩
    rw [K.top_coord, slitValue, hpt hw, Complex.norm_mul_exp_arg_mul_I]
    show (if 0 ≤ ρ then _ else _) = _
    rw [if_pos hρ, hs]
  by_cases hxQ : x ∈ range K.Q
  · obtain ⟨z, rfl⟩ := hxQ
    obtain ⟨ha, hpt⟩ := hpos fun h => hQ (mem_image_of_mem _ h)
    obtain ⟨η, ρ, hη, hle, hρ, hs, hw⟩ := exists_side_width (a := ‖z‖ - 1) hb (by linarith)
      (by linarith)
    have hlt : η < γ := hle.trans_lt (max_lt (by linarith) (by linarith))
    refine ⟨η, K.coord ⟨-ρ, -Complex.arg z⟩, hη, hlt, ?_⟩
    have hval : slitPoint η ⟨-ρ, -Complex.arg z⟩ = conj z := by
      rw [hpt (by rw [width_neg, hw])]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
    rw [K.top_coord, slitValue, hval]
    show (if 0 ≤ -ρ then K.place (1 - side η (-ρ)) _ else K.place (1 + side η (-ρ)) _) = _
    rw [side_neg, hs]
    rcases hρ.eq_or_lt with h0 | h0
    · subst h0
      rw [neg_zero, if_pos le_rfl]
      rcases hη.eq_or_lt with h | h
      · subst h
        rw [side_zero_left] at hs
        subst hs
        rw [neg_zero, sub_zero, K.place_one_eq, Complex.conj_conj]
        rw [mem_closedBall_zero_iff, Complex.norm_conj]
        rw [width_zero_left, topWidth_of_le (by norm_num), abs_zero, zero_div] at hw
        linarith
      · rw [(side_eq_zero h).2 rfl] at hs
        subst hs
        rw [neg_zero, sub_zero, K.place_one_eq, Complex.conj_conj]
        rw [mem_closedBall_zero_iff, Complex.norm_conj]
        have := width_lt_of_lt h (show η ≤ 1 / 2 by linarith) (ρ := 0) (by rwa [abs_zero])
        rw [hw, (side_eq_zero h).2 rfl, abs_zero] at this
        linarith
    · rw [if_neg (by linarith), Complex.conj_conj, ← sub_eq_add_neg]
  have hne : x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)}ᶜ : Set S.surface.carrier) := by
    rintro (rfl | rfl)
    · exact hxP ⟨0, K.P_zero⟩
    · exact hxQ ⟨0, K.Q_zero⟩
  obtain ⟨y, hy, rfl⟩ := G.bijOn_collapse.surjOn hne
  refine ⟨b, y, hb, by linarith, K.top_of_far hb (by linarith) hy ?_⟩
  exact fun h => h.elim (fun h => hxP (image_subset_range _ _ h))
    fun h => hxQ (image_subset_range _ _ h)

/-- **The collar covers neighbourhoods of the boundary points it reaches.** -/
theorem image_top_mem_nhds {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 8) (y : S'.surface.carrier) :
    uncurry K.top '' (Ico 0 γ ×ˢ univ) ∈ 𝓝 (K.top 0 y) := by
  obtain ⟨x, hx, hxP, hxQ⟩ := K.exists_top_zero_eq y
  rw [hx]
  refine K.mem_nhds_place fun t ht x' he => ?_
  have key : t = 1 ∧ x' ∉ K.P '' ball 0 1 ∧ x' ∉ K.Q '' ball 0 1 := by
    rcases (K.place_eq_iff ht (right_mem_Icc.2 zero_le_one) _ _).1 he with
      ⟨h, rfl⟩ | ⟨h, -, z, hz, e⟩
    · exact ⟨h, hxP, hxQ⟩
    refine ⟨h, ?_⟩
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun ⟨w, hw, e⟩ => ?_, fun ⟨w, _, e⟩ => K.P_ne_Q _ _ e.symm⟩
      rw [K.injective_P e] at hw
      exact hxQ ⟨conj z, by simpa using hw, rfl⟩
    · refine ⟨fun ⟨w, _, e⟩ => K.P_ne_Q _ _ e, fun ⟨w, hw, e⟩ => ?_⟩
      rw [K.injective_Q e, mem_ball_zero_iff, Complex.norm_conj] at hw
      exact hxP ⟨z, mem_ball_zero_iff.2 hw, rfl⟩
  obtain ⟨rfl, hP', hQ'⟩ := key
  have hsub : closedBall (0 : ℂ) (1 - γ / 4) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hcl : IsClosed (K.P '' closedBall 0 (1 - γ / 4) ∪ K.Q '' closedBall 0 (1 - γ / 4)) :=
    ((isCompact_closedBall _ _).image K.continuous_P).isClosed.union
      ((isCompact_closedBall _ _).image K.continuous_Q).isClosed
  have hev : ∀ᶠ a : ℝ × S.surface.carrier in 𝓝 (1, x'),
      a.2 ∉ K.P '' closedBall 0 (1 - γ / 4) ∪ K.Q '' closedBall 0 (1 - γ / 4) :=
    continuousAt_snd.eventually (hcl.isOpen_compl.eventually_mem fun h =>
      h.elim (fun h => hP' (image_mono hsub h)) fun h => hQ' (image_mono hsub h))
  have hev' : ∀ᶠ a : ℝ × S.surface.carrier in 𝓝 (1, x'), 1 - γ / 4 < a.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hev.and hev')] with a ha ha'
  obtain ⟨η, y', h0, h1, e⟩ := K.exists_top_eq hγ hγ' (b := 1 - a.1) (by linarith [ha.1.2])
    (by linarith [ha'.2]) (fun h => ha'.1 (Or.inl h)) fun h => ha'.1 (Or.inr h)
  exact ⟨(η, y'), ⟨⟨h0, h1⟩, trivial⟩, by rwa [sub_sub_cancel] at e⟩

/-- **Below the boundary the flat collar is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_flatTop {v : ℝ × ℂ} (hv : 0 < v.1) (hv' : v.1 < 1 / 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ flatTop v := by
  have hre : ContDiff ℝ ∞ fun u : ℝ × ℂ => (u.1, u.2.re) :=
    contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)
  have hexp : ContDiff ℝ ∞ fun u : ℝ × ℂ => Complex.exp (u.2.im * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const).cexp
  have hsm : ∀ u : ℝ × ℂ, 0 < u.1 → ContDiffAt ℝ ∞ flatTop u := fun u hu =>
    (contDiffAt_const.sub ((contDiffAt_side (p := (u.1, u.2.re)) hu).comp u
      hre.contDiffAt)).prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp u
      (contDiffAt_const.add ((contDiffAt_width (p := (u.1, u.2.re)) hu).comp u
        hre.contDiffAt))).mul hexp.contDiffAt)
  set Ds := fderiv ℝ (fun z : ℝ × ℝ => side z.1 z.2) (v.1, v.2.re)
  set Dw := fderiv ℝ (fun z : ℝ × ℝ => width z.1 z.2) (v.1, v.2.re)
  set L : ℝ × ℂ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hs := ((contDiffAt_side (p := (v.1, v.2.re)) hv).differentiableAt
    (by simp)).hasFDerivAt.comp v L.hasFDerivAt
  have hw := ((contDiffAt_width (p := (v.1, v.2.re)) hv).differentiableAt
    (by simp)).hasFDerivAt.comp v L.hasFDerivAt
  have hi : HasFDerivAt (fun u : ℝ × ℂ => (u.2.im : ℂ) * Complex.I)
      (Complex.I • Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      v := by
    have := (Complex.ofRealCLM.comp
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt.mul_const Complex.I
      (x := v)
    simpa using this
  have hd := (hs.const_sub (1 : ℝ)).prodMk
    ((Complex.ofRealCLM.hasFDerivAt.comp v (hw.const_add (1 : ℝ))).mul hi.cexp)
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective ?_ hd ?_
  · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hv)] with u hu
    exact hsm u hu
  refine (fun hinj => LinearMap.injective_iff_surjective.1 hinj |> fun hsurj => ⟨hinj, hsurj⟩)
    ((injective_iff_map_eq_zero _).2 fun h e => ?_)
  · have e1 : -Ds (h.1, h.2.re) = 0 := congrArg Prod.fst e
    have e2 : ((1 + width v.1 v.2.re : ℝ) : ℂ) *
        (Complex.exp (v.2.im * Complex.I) * (Complex.I * (h.2.im : ℂ))) +
        Complex.exp (v.2.im * Complex.I) * (Dw (h.1, h.2.re) : ℂ) = 0 := by
      simpa [L] using congrArg Prod.snd e
    have hpos : 0 < 1 + width v.1 v.2.re := by linarith [neg_le_width hv.le v.2.re]
    have e3 : Complex.exp (v.2.im * Complex.I) *
        ((Dw (h.1, h.2.re) : ℂ) + ((1 + width v.1 v.2.re) * h.2.im : ℝ) * Complex.I) = 0 := by
      rw [← e2]
      push_cast
      ring
    have e4 := (mul_eq_zero.1 e3).resolve_left (Complex.exp_ne_zero _)
    have hr : Dw (h.1, h.2.re) = 0 := by simpa using congrArg Complex.re e4
    have him : (1 + width v.1 v.2.re) * h.2.im = 0 := by simpa using congrArg Complex.im e4
    have h0 := eq_zero_of_fderiv (p := (v.1, v.2.re)) (v := (h.1, h.2.re)) hv hv'
      (neg_eq_zero.1 e1) hr
    exact Prod.ext (Prod.mk_eq_zero.1 h0).1 (Complex.ext (Prod.mk_eq_zero.1 h0).2
      ((mul_eq_zero.1 him).resolve_left hpos.ne'))

end FarTopology.ConformalBlocks.SeamDiscs

end
