import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Capping
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Topology.LoopsThroughCover

/-!
# One side of a curve, closed with a disc

A band with a function that is the height in it cuts off the piece where the function is less than
one. Gluing a disc along the upper half of the band closes this piece, and collapsing the rest of
the surface to the centre of the disc is continuous. So when maps constant on the rest kill all
loops of the surface, the capped piece is simply connected.

## Main definitions

* `Canon.SideBand`: the band and the function;
* `Canon.SideBand.Capped`: the piece with the disc;
* `Canon.SideBand.collapse`: the map of the surface onto it.

## Main results

* `Canon.SideBand.simplyConnectedSpace_capped`: the capped piece is simply connected.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A band in a surface with a function on the surface that is the height in the band and lies in
the open interval only there. -/
structure SideBand (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] where
  /-- The band. -/
  band : ℝ × ℝ → M
  /-- The function. -/
  level : C(M, ℝ)
  isAnnularBand_band : IsAnnularBand (𝓡 2) band
  level_band : ∀ t s, |s| ≤ 1 → level (band (t, s)) = s
  exists_eq : ∀ x, |level x| < 1 → ∃ t, band (t, level x) = x

namespace SideBand

variable (c : SideBand M)

/-- The piece cut off. -/
def piece : Opens M := ⟨{x | c.level x < 1}, isOpen_lt c.level.continuous continuous_const⟩

/-- The open strip of the band as a band. -/
def strip (q : ℝ × ℝ) : M := c.band (q.1, squeezeLine 1 q.2)

lemma level_strip (q : ℝ × ℝ) : c.level (c.strip q) = squeezeLine 1 q.2 :=
  c.level_band _ _ (abs_squeezeLine_lt one_pos _).le

lemma strip_mem_piece (q : ℝ × ℝ) : c.strip q ∈ c.piece :=
  (c.level_strip q).trans_lt (abs_lt.1 (abs_squeezeLine_lt one_pos _)).2

lemma exists_strip_eq {x : M} (hx : |c.level x| < 1) :
    ∃ q, c.strip q = x ∧ squeezeLine 1 q.2 = c.level x := by
  obtain ⟨t, ht⟩ := c.exists_eq x hx
  exact ⟨(t, Real.tan (c.level x * Real.pi / (2 * 1))),
    by rw [strip, squeezeLine_tan one_pos hx, ht], squeezeLine_tan one_pos hx⟩

lemma zero_lt_squeezeLine {s : ℝ} : 0 < squeezeLine 1 s ↔ 0 < s := by
  conv_lhs => rw [← squeezeLine_zero 1]
  exact (strictMono_squeezeLine one_pos).lt_iff_lt

lemma deriv_squeezeLine_ne_zero (s : ℝ) : deriv (squeezeLine 1) s ≠ 0 := by
  rw [show deriv (squeezeLine 1) s = 1 * (2 / Real.pi) * (1 / (1 + s ^ 2)) from
    ((Real.hasDerivAt_arctan s).const_mul (1 * (2 / Real.pi))).deriv]
  positivity

lemma isAnnularBand_strip : IsAnnularBand (𝓡 2) c.strip :=
  c.isAnnularBand_band.comp_height (contDiff_squeezeLine 1)
    (strictMono_squeezeLine one_pos).injective deriv_squeezeLine_ne_zero

/-- The open disc which is glued to the piece. -/
def disc : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := EndSystem.planeCoord ⁻¹' ball 0 1
  is_open' := isOpen_ball.preimage EndSystem.planeCoord.continuous

/-- The coordinate on the disc. -/
def discPoint (b : disc) : ℂ := EndSystem.planeCoord (b : EuclideanSpace ℝ (Fin 2))

lemma norm_discPoint_lt (b : disc) : ‖discPoint b‖ < 1 := mem_ball_zero_iff.1 b.2

lemma continuous_discPoint : Continuous discPoint :=
  EndSystem.planeCoord.continuous.comp continuous_subtype_val

lemma injective_discPoint : Injective discPoint :=
  EndSystem.planeCoord.injective.comp Subtype.val_injective

/-- The point of the disc with a coordinate of norm less than one. -/
def toDisc (z : ℂ) (hz : ‖z‖ < 1) : disc :=
  ⟨EndSystem.planeCoord.symm z, show EndSystem.planeCoord
    (EndSystem.planeCoord.symm z) ∈ ball 0 1 by
    simpa using hz⟩

lemma discPoint_toDisc (z : ℂ) (hz : ‖z‖ < 1) : discPoint (toDisc z hz) = z :=
  EndSystem.planeCoord.apply_symm_apply z

instance : Nonempty disc := ⟨toDisc 0 (by simp)⟩

/-- The point of the piece to which a point of the punctured disc is glued. -/
def attach (b : disc) : c.piece := ⟨c.strip (planeBandCoord (discPoint b)), c.strip_mem_piece _⟩

lemma isLocalDiffeomorphAt_attach (b : disc) (hb : discPoint b ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.attach b := by
  have he := c.isAnnularBand_strip
  have hζ : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ EndSystem.planeCoord
      (b : EuclideanSpace ℝ (Fin 2)) :=
    EndSystem.planeCoord.toDiffeomorph.isLocalDiffeomorph _
  have hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c.strip ∘ planeBandCoord) (discPoint b) :=
    isLocalDiffeomorphAt_of_injOn isOpen_ne
      (fun z hz => (he.comp_planeBandCoord hz).1.contMDiffWithinAt) he.injOn_comp_planeBandCoord
      (fun z hz => (he.comp_planeBandCoord hz).2) hb
  have hall := (disc.isLocalDiffeomorph_val b).comp (K := 𝓡 2) (P := M)
    (hζ.comp (K := 𝓡 2) (P := M) hg)
  refine (c.piece.isLocalDiffeomorph_val _).of_comp ?_ hall
  exact IsInducing.subtypeVal.continuousAt_iff.2 hall.contMDiffAt.continuousAt

lemma injOn_attach : InjOn c.attach {b | discPoint b ≠ 0} := fun _ hb _ hb' h =>
  injective_discPoint (c.isAnnularBand_strip.injOn_comp_planeBandCoord hb hb'
    (congrArg Subtype.val h))

/-- The punctured disc is glued to the upper half of the strip. -/
def gluingMap : PartialDiffeomorph (𝓡 2) (𝓡 2) disc c.piece ∞ :=
  have hU : IsOpen {b : disc | discPoint b ≠ 0} := isOpen_ne.preimage continuous_discPoint
  have hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ c.attach {b : disc | discPoint b ≠ 0} := fun b hb =>
    (c.isLocalDiffeomorphAt_attach b hb).contMDiffAt.contMDiffWithinAt
  have hbij : ∀ b ∈ {b : disc | discPoint b ≠ 0},
      Bijective (mfderiv (𝓡 2) (𝓡 2) c.attach b) := fun b hb =>
    ((c.isLocalDiffeomorphAt_attach b hb).mfderivToContinuousLinearEquiv (by simp)).bijective
  { toPartialEquiv := c.injOn_attach.toPartialEquiv c.attach _
    open_source := hU
    open_target := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨b, hb, rfl⟩
      rw [← (map_nhds_and_contMDiffAt_invFunOn hU hf c.injOn_attach hb (hbij b hb)).1]
      exact Filter.image_mem_map (hU.mem_nhds hb))
    contMDiffOn_toFun := hf
    contMDiffOn_invFun := by
      rintro _ ⟨b, hb, rfl⟩
      exact (map_nhds_and_contMDiffAt_invFunOn hU hf c.injOn_attach hb
        (hbij b hb)).2.contMDiffWithinAt }

lemma mem_gluingMap_source {b : disc} : b ∈ c.gluingMap.source ↔ discPoint b ≠ 0 := Iff.rfl

lemma coe_gluingMap : ⇑c.gluingMap = c.attach := rfl

lemma mem_gluingMap_target {a : c.piece} : a ∈ c.gluingMap.target ↔ 0 < c.level a := by
  show a ∈ c.attach '' {b | discPoint b ≠ 0} ↔ _
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [attach, c.level_strip, zero_lt_squeezeLine]
    exact EndSystem.planeBandCoord_pos hb (norm_discPoint_lt b)
  · intro ha
    obtain ⟨q, hq, hqs⟩ := c.exists_strip_eq (abs_lt.2 ⟨by linarith, a.2⟩)
    have hq0 : 0 < q.2 := zero_lt_squeezeLine.1 (hqs ▸ ha)
    refine ⟨toDisc (planeBandPoint q) (EndSystem.norm_planeBandPoint_lt_one hq0), ?_,
      Subtype.ext ?_⟩
    · show discPoint _ ≠ 0
      rw [discPoint_toDisc]
      exact planeBandPoint_ne_zero q
    · show c.strip (planeBandCoord (discPoint (toDisc _ _))) = _
      rw [discPoint_toDisc, c.isAnnularBand_strip.comp_planeBandCoord_planeBandPoint, hq]

/-- The piece with the disc. -/
abbrev Capped : Type := OpenGluing c.gluingMap

/-- The inclusion of the piece. -/
def outer : c.piece → c.Capped := OpenGluing.left c.gluingMap

/-- The centre of the disc. -/
def centre : c.Capped := OpenGluing.right c.gluingMap (toDisc 0 (by simp))

lemma zero_notMem_source {b : disc} (hb : b ∉ c.gluingMap.source) : b = toDisc 0 (by simp) :=
  injective_discPoint (by rw [discPoint_toDisc]; exact not_not.1 hb)

lemma outer_ne_centre (a : c.piece) : c.outer a ≠ c.centre := fun h =>
  (c.mem_gluingMap_source.1 (OpenGluing.left_eq_right_iff.1 h).1) (discPoint_toDisc 0 _)

lemma exists_outer_or_centre (x : c.Capped) : (∃ a, c.outer a = x) ∨ x = c.centre := by
  obtain h | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
  · exact .inl h
  · exact .inr (by rw [centre, ← c.zero_notMem_source hb])

lemma isOpenEmbedding_outer : IsOpenEmbedding c.outer := OpenGluing.isOpenEmbedding_left

lemma range_outer : range c.outer = {c.centre}ᶜ := by
  ext x
  refine ⟨?_, fun hx => (c.exists_outer_or_centre x).resolve_right hx⟩
  rintro ⟨a, rfl⟩
  exact c.outer_ne_centre a

instance : Nonempty c.piece := ⟨⟨c.strip (0, 0), c.strip_mem_piece _⟩⟩

theorem t2Space_capped [T2Space M] : T2Space c.Capped := by
  refine OpenGluing.t2Space fun a ha b hb => ?_
  have ha0 : c.level a ≤ 0 := not_lt.1 fun h => ha (c.mem_gluingMap_target.2 h)
  refine ⟨{a | c.level a < squeezeLine 1 1},
    (isOpen_lt (c.level.continuous.comp continuous_subtype_val) continuous_const).mem_nhds
      (ha0.trans_lt (zero_lt_squeezeLine.2 one_pos)),
    {y | ‖discPoint y‖ < Real.exp (-(2 * Real.pi))},
    (isOpen_lt continuous_discPoint.norm continuous_const).mem_nhds
      (by rw [mem_ofPred_eq, not_not.1 hb, norm_zero]; exact Real.exp_pos _), fun y hy hys h => ?_⟩
  have hs : 1 < (planeBandCoord (discPoint y)).2 := by
    rw [planeBandCoord_snd, lt_div_iff₀ (by positivity), one_mul]
    have := Real.log_lt_log (norm_pos_iff.2 hys) hy
    rw [Real.log_exp] at this
    linarith
  change c.level (c.strip _) < _ at h
  rw [c.level_strip] at h
  exact (h.trans (strictMono_squeezeLine one_pos hs)).false

open Classical in
/-- The map of the surface onto the capped piece which collapses the rest to the centre. -/
def collapse : C(M, c.Capped) where
  toFun x := if h : x ∈ c.piece then c.outer ⟨x, h⟩ else c.centre
  continuous_toFun := by
    classical
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ c.piece
    · refine (c.piece.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_
      refine c.isOpenEmbedding_outer.continuous.continuousAt.congr (.of_forall fun a => ?_)
      simp [a.2]
    · intro O hO
      simp only [dif_neg hx] at hO
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
        ((OpenGluing.isOpenEmbedding_right (Φ := c.gluingMap)).continuous.continuousAt hO)
      -- a height above which the disc point is near the centre
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-(2 * Real.pi * n)) → ∀ hz : ‖z‖ < 1,
          toDisc z hz ∈ ball (toDisc 0 (by simp)) ε := by
        have hc : Tendsto (fun z : ℂ => (EndSystem.planeCoord.symm z : EuclideanSpace ℝ (Fin 2)))
            (𝓝 0) (𝓝 (EndSystem.planeCoord.symm 0)) :=
              EndSystem.planeCoord.symm.continuous.tendsto 0
        obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhds_nhds.1 hc ε hε
        have ht : Tendsto (fun n : ℕ => Real.exp (-(2 * Real.pi * n))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
        obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
        exact ⟨n, fun z hz _ => hδ' (by simpa using hz.trans_lt hn)⟩
      have hx1 : squeezeLine 1 n < c.level x :=
        (abs_lt.1 (abs_squeezeLine_lt one_pos _)).2.trans_le (not_lt.1 hx)
      refine Filter.mem_map.2
        (mem_of_superset ((isOpen_lt continuous_const c.level.continuous).mem_nhds hx1)
        fun y hy => ?_)
      show (dite _ _ _) ∈ O
      by_cases hyp : y ∈ c.piece
      · rw [dif_pos hyp]
        have hpos : -1 < c.level y := by
          linarith [(abs_lt.1 (abs_squeezeLine_lt one_pos (n : ℝ))).1,
            show squeezeLine 1 n < _ from hy]
        obtain ⟨q, hq, hqs⟩ := c.exists_strip_eq (abs_lt.2 ⟨hpos, hyp⟩)
        have hqn : (n : ℝ) < q.2 :=
          (strictMono_squeezeLine one_pos).lt_iff_lt.1 (hqs ▸ hy)
        have hq0 : 0 < q.2 := (Nat.cast_nonneg n).trans_lt hqn
        set z := planeBandPoint q
        have hz : ‖z‖ < 1 := EndSystem.norm_planeBandPoint_lt_one hq0
        have hzn : ‖z‖ ≤ Real.exp (-(2 * Real.pi * n)) := by
          rw [norm_planeBandPoint, Real.exp_le_exp]
          nlinarith [Real.pi_pos]
        have he : c.outer ⟨y, hyp⟩ = OpenGluing.right c.gluingMap (toDisc z hz) := by
          refine OpenGluing.left_eq_right_iff.2 ⟨?_, Subtype.ext ?_⟩
          · rw [c.mem_gluingMap_source, discPoint_toDisc]
            exact planeBandPoint_ne_zero q
          · show c.strip (planeBandCoord (discPoint (toDisc _ _))) = _
            rw [discPoint_toDisc, c.isAnnularBand_strip.comp_planeBandCoord_planeBandPoint, hq]
        rw [he]
        exact hball (hn z hzn hz)
      · rw [dif_neg hyp]
        exact mem_of_mem_nhds hO

lemma collapse_of_mem {x : M} (hx : x ∈ c.piece) : c.collapse x = c.outer ⟨x, hx⟩ := dif_pos hx

lemma collapse_of_notMem {x : M} (hx : x ∉ c.piece) : c.collapse x = c.centre := dif_neg hx

lemma preimage_collapse (S : Set c.Capped) (hS : c.centre ∉ S) :
    c.collapse ⁻¹' S = Subtype.val '' (c.outer ⁻¹' S) := by
  ext x
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hx : x ∈ c.piece
    · refine ⟨⟨x, hx⟩, ?_, rfl⟩
      rwa [mem_preimage, c.collapse_of_mem hx] at h
    · exact absurd (c.collapse_of_notMem hx ▸ h) hS
  · rintro ⟨a, ha, rfl⟩
    rwa [mem_preimage, c.collapse_of_mem a.2]

lemma continuous_stripPoint : Continuous c.strip := c.isAnnularBand_strip.contMDiff.continuous

/-- In a connected surface the piece is path connected. -/
theorem isPathConnected_piece [PreconnectedSpace M] : IsPathConnected (c.piece : Set M) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  refine c.piece.isOpen.isConnected_iff_isPathConnected.1 ⟨⟨_, c.strip_mem_piece (0, 0)⟩, ?_⟩
  set B := range c.strip
  have hB : IsPreconnected B := isPreconnected_range c.continuous_stripPoint
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hsub huv => ?_
  have hBp : B ⊆ c.piece := range_subset_iff.2 c.strip_mem_piece
  -- the part that misses the strip would be clopen in the surface
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → (c.piece : Set M) ⊆ u ∪ v →
      (c.piece : Set M) ∩ (u ∩ v) = ∅ → B ⊆ u → (c.piece : Set M) ⊆ u := by
    intro u v hu hv hsub huv hBu
    set P := (c.piece : Set M) ∩ v
    have hP : ∀ x ∈ P, c.level x ≤ -1 := fun x hx => by
      by_contra h
      obtain ⟨q, hq, -⟩ := c.exists_strip_eq (abs_lt.2 ⟨not_le.1 h, hx.1⟩)
      exact huv.le ⟨hx.1, hBu ⟨q, hq⟩, hx.2⟩
    have hPc : IsClosed P := isClosed_of_closure_subset fun y hy => by
      have hy1 : c.level y ≤ -1 :=
        closure_minimal hP (isClosed_le c.level.continuous continuous_const) hy
      have hyp : y ∈ c.piece := show c.level y < 1 by linarith
      refine ⟨hyp, (hsub hyp).resolve_left fun hyu => ?_⟩
      obtain ⟨z, hzu, hz⟩ := mem_closure_iff.1 hy u hu hyu
      exact huv.le ⟨hz.1, hzu, hz.2⟩
    rcases isClopen_iff.1 ⟨hPc, c.piece.isOpen.inter hv⟩ with h | h
    · exact fun x hx => (hsub hx).resolve_right fun hxv => h.le ⟨hx, hxv⟩
    · have := hP (c.strip (0, 0)) (h.ge (mem_univ _))
      rw [c.level_strip, squeezeLine_zero] at this
      norm_num at this
  rcases isPreconnected_iff_subset_of_disjoint.1 hB u v hu hv (hBp.trans hsub)
      (subset_eq_empty (inter_subset_inter_left _ hBp) huv) with h | h
  · exact .inl (key u v hu hv hsub huv h)
  · exact .inr (key v u hv hu (union_comm u v ▸ hsub) (inter_comm u v ▸ huv) h)

/-- If maps constant on the rest kill all loops of the surface, the capped piece is simply
connected. -/
theorem simplyConnectedSpace_capped [PreconnectedSpace M]
    (hkill : ∀ f : C(M, c.Capped), (∃ y, ∀ x ∉ c.piece, f x = y) → ∀ (x : M) (q : Path x x),
      (q.map f.continuous).Homotopic (Path.refl (f x))) : SimplyConnectedSpace c.Capped := by
  set R := OpenGluing.right c.gluingMap
  have hR : IsOpenEmbedding R := OpenGluing.isOpenEmbedding_right
  have hdisc : ContractibleSpace disc :=
    ((convex_ball (0 : ℂ) 1).linear_preimage
      (EndSystem.planeCoord.toLinearEquiv.toLinearMap)).contractibleSpace
        ⟨_, (toDisc 0 (by simp)).2⟩
  have hcov : range R ∪ range c.outer = univ := eq_univ_of_forall fun x => by
    rcases c.exists_outer_or_centre x with h | h
    exacts [.inr h, .inl (h ▸ mem_range_self _)]
  have hRs : IsSimplyConnected (range R) := by
    rw [← image_univ]
    exact hR.isEmbedding.isSimplyConnected_image.2
      ((Homeomorph.Set.univ disc).toHomotopyEquiv.simplyConnectedSpace)
  have hVc : IsPathConnected (range c.outer) := by
    have := isPathConnected_iff_pathConnectedSpace.1 c.isPathConnected_piece
    exact isPathConnected_range c.isOpenEmbedding_outer.continuous
  have hi : IsPathConnected (range R ∩ range c.outer) := by
    have e : range R ∩ range c.outer =
        (fun q => c.outer ⟨c.strip q, c.strip_mem_piece q⟩) '' (univ ×ˢ Ioi 0) := by
      ext x
      constructor
      · rintro ⟨⟨b, rfl⟩, a, ha⟩
        obtain ⟨hb, rfl⟩ := OpenGluing.left_eq_right_iff.1 ha
        exact ⟨_, ⟨trivial, EndSystem.planeBandCoord_pos hb (norm_discPoint_lt b)⟩, ha⟩
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        obtain ⟨b, hb, hbe⟩ : _ ∈ c.attach '' {b | discPoint b ≠ 0} :=
          (c.mem_gluingMap_target (a := ⟨c.strip q, c.strip_mem_piece q⟩)).2
          (by rw [c.level_strip]; exact zero_lt_squeezeLine.2 hq)
        exact ⟨⟨b, ((OpenGluing.left_eq_right_iff (Φ := c.gluingMap)).2 ⟨hb, hbe⟩).symm⟩, _, rfl⟩
    rw [e]
    have hne : ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)).Nonempty := ⟨(0, 1), mem_univ _, mem_Ioi.2 one_pos⟩
    exact (((convex_univ (𝕜 := ℝ)).prod (convex_Ioi (0 : ℝ))).isPathConnected hne).image
      (c.isOpenEmbedding_outer.continuous.comp (c.continuous_stripPoint.subtype_mk _))
  set a₀ : c.piece := ⟨c.strip (0, 0), c.strip_mem_piece _⟩
  refine simplyConnectedSpace_of_union hR.isOpen_range c.isOpenEmbedding_outer.isOpen_range hcov
    hRs hVc hi (mem_range_self a₀) fun γ hγ => ?_
  -- a loop of the piece is the collapse of a loop of the surface
  let e := c.isOpenEmbedding_outer.isEmbedding.toHomeomorph
  have hlift : ∀ t, c.outer (e.symm ⟨γ t, hγ (mem_range_self t)⟩) = γ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply _)
  let δ : Path (a₀ : M) a₀ :=
    { toFun := fun t => (e.symm ⟨γ t, hγ (mem_range_self t)⟩ : c.piece)
      continuous_toFun := continuous_subtype_val.comp
        (e.symm.continuous.comp (γ.continuous.subtype_mk _))
      source' := congrArg Subtype.val (c.isOpenEmbedding_outer.injective ((hlift 0).trans γ.source))
      target' := congrArg Subtype.val (c.isOpenEmbedding_outer.injective
        ((hlift 1).trans γ.target)) }
  have hc0 : c.collapse a₀ = c.outer a₀ := c.collapse_of_mem a₀.2
  have h := hkill c.collapse ⟨c.centre, fun x hx => c.collapse_of_notMem hx⟩ _ δ
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  have h' := congrArg (fun p : Path.Homotopic.Quotient (c.collapse a₀) (c.collapse a₀) =>
    p.cast hc0.symm hc0.symm) h
  simp only [← Path.Homotopic.Quotient.mk_cast] at h'
  convert h' using 2
  · ext t
    show γ t = c.collapse _
    exact ((c.collapse_of_mem (Subtype.coe_prop (e.symm _))).trans (hlift t)).symm
  · ext t
    exact hc0.symm

end SideBand

end Canon
