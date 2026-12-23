/-
Maps of the half space lifted to the coordinates of nearby pairs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ChartLift
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Local diffeomorphisms of the half space on nearby pairs

A smooth map which near a point of the half space keeps the half space and its boundary and has
injective differential lifts, by Hadamard quotients, to the coordinates of nearby pairs at
vanishing scales.

## Main definitions

* `QuantisationTheory.BVBFV.Union.IsHalfSpaceChange G B`: the hypotheses on the map.

## Main results

* `QuantisationTheory.BVBFV.Union.exists_halfSpaceLift`: the lift.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ}

/-- On `B` the map `G` keeps the half space, its boundary and its interior, and its differential
is injective. -/
def IsHalfSpaceChange (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∀ b ∈ B, 0 ≤ b 0 → 0 ≤ G b 0 ∧ (G b 0 = 0 ↔ b 0 = 0) ∧ Function.Injective (fderiv ℝ G b)

variable {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {B : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- At the boundary the differential keeps the half space. -/
theorem IsHalfSpaceChange.fderiv_apply_zero_nonneg (h : IsHalfSpaceChange G B) (hB : IsOpen B)
    {b v : EuclideanSpace ℝ (Fin (n + 1))} (hG : DifferentiableAt ℝ G b) (hb : b ∈ B)
    (hb0 : b 0 = 0) (hv : 0 ≤ v 0) : 0 ≤ fderiv ℝ G b v 0 := by
  set p := (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds hb)
  set s := Metric.ball b ε ∩ {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} with hs
  have hmin : IsLocalMinOn (fun y => p (G y)) s b := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    show p (G b) ≤ p (G y)
    rw [show p (G b) = 0 from (h b hb hb0.ge).2.1.2 hb0]
    exact (h y (hball hy.1) hy.2).1
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ‖v‖ < ε :=
    ⟨ε / (‖v‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]⟩
  have hseg : segment ℝ b (b + δ • v) ⊆ s := by
    refine ((convex_ball b ε).inter (convex_halfSpace_ge p.toLinearMap.isLinear 0)).segment_subset
      ⟨Metric.mem_ball_self hε, hb0.ge⟩ ⟨?_, ?_⟩
    · simpa [norm_smul, abs_of_pos hδ] using hδv
    · show 0 ≤ (b + δ • v) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, hb0, smul_eq_mul, zero_add]
      positivity
  have := hmin.hasFDerivWithinAt_nonneg
    ((p.hasFDerivAt.comp b hG.hasFDerivAt).hasFDerivWithinAt)
    (mem_posTangentConeAt_of_segment_subset hseg)
  have h' : 0 ≤ δ * fderiv ℝ G b v 0 := by simpa [p] using this
  exact nonneg_of_mul_nonneg_right h' hδ

/-- At the boundary the differential keeps the hyperplane. -/
theorem IsHalfSpaceChange.fderiv_apply_zero_eq_zero (h : IsHalfSpaceChange G B) (hB : IsOpen B)
    {b v : EuclideanSpace ℝ (Fin (n + 1))} (hG : DifferentiableAt ℝ G b) (hb : b ∈ B)
    (hb0 : b 0 = 0) (hv : v 0 = 0) : fderiv ℝ G b v 0 = 0 := by
  have h₂ := h.fderiv_apply_zero_nonneg hB hG hb hb0 (v := -v) (by simp [hv])
  rw [map_neg, PiLp.neg_apply, neg_nonneg] at h₂
  exact le_antisymm h₂ (h.fderiv_apply_zero_nonneg hB hG hb hb0 hv.ge)

/-- At the boundary the inward normal goes to an inward vector. -/
theorem IsHalfSpaceChange.fderiv_single_zero_pos (h : IsHalfSpaceChange G B) (hB : IsOpen B)
    {b : EuclideanSpace ℝ (Fin (n + 1))} (hG : DifferentiableAt ℝ G b) (hb : b ∈ B)
    (hb0 : b 0 = 0) : 0 < fderiv ℝ G b (EuclideanSpace.single 0 1) 0 := by
  refine lt_of_le_of_ne (h.fderiv_apply_zero_nonneg hB hG hb hb0 (by simp)) fun h0 => ?_
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ G b).toLinearMap)).1
    (h b hb hb0.ge).2.2 (EuclideanSpace.single 0 1)
  have hv' : fderiv ℝ G b v = EuclideanSpace.single 0 1 := hv
  rw [← horizontalLift_add_vertical v, map_add, map_smul] at hv'
  have := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w 0) hv'
  simp [h.fderiv_apply_zero_eq_zero hB hG hb hb0 (horizontalLift_apply_zero _), ← h0] at this

/-- **The lift.**  Near coordinates with a vanishing scale `G × G` lifts to a smooth map of the
coordinates of nearby pairs. -/
theorem exists_halfSpaceLift (hG : ContDiff ℝ ∞ G) (hB : IsOpen B) (h : IsHalfSpaceChange G B)
    {c₀ : NearbyPair n} (hc₀ : c₀ ∈ nearbyScales n) (hB₀ : (nearbyPairMap c₀).1 ∈ B)
    (h0 : c₀.2.1 * c₀.2.2.2.1 = 0) :
    ∃ (R : NearbyPair n → NearbyPair n) (U : Set (NearbyPair n)),
      IsOpen U ∧ c₀ ∈ U ∧ ContDiff ℝ ∞ R ∧
      (∀ c ∈ U, ((nearbyPairMap c).1 ∈ B ∧ (nearbyPairMap c).2 ∈ B) ∧
        nearbyPairMap (R c) = Prod.map G G (nearbyPairMap c)) ∧
      ∀ c ∈ U ∩ nearbyScales n, R c ∈ nearbyScales n ∧
        (0 < c.2.1 → 0 < c.2.2.2.1 → 0 < (R c).2.1 ∧ 0 < (R c).2.2.2.1) := by
  obtain ⟨ht₀, hr₀, hw₀, hp₀, hq₀, hor₀⟩ := hc₀
  set a := (nearbyPairMap c₀).1 with haDef
  have hab : (nearbyPairMap c₀).2 = a := by
    rw [haDef, nearbyPairMap_sub, h0, zero_smul, add_zero]
  obtain ⟨Hq, W, hH, hWo, haW, hHq, hH0⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) => G p.2)
    (a := a) (Eventually.of_forall fun p => (hG.comp contDiff_snd).contDiffAt)
  have hN : ContDiff ℝ ∞ (nearbyPairMap (n := n)) := contDiff_nearbyPairMap
  have hl : ContDiff ℝ ∞ fun c : NearbyPair n => horizontalLift n c.1 :=
    (horizontalLift n).contDiff.comp contDiff_fst
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  -- the velocities of the images
  set p' : NearbyPair n → EuclideanSpace ℝ (Fin (n + 1)) := fun c =>
    Hq (horizontalLift n c.1, c.2.1, c.2.2.1) with hp'
  set w' : NearbyPair n → EuclideanSpace ℝ (Fin (n + 1)) := fun c =>
    Hq ((nearbyPairMap c).1, c.2.1 * c.2.2.2.1, c.2.2.2.2) with hw'
  have hp's : ContDiff ℝ ∞ p' :=
    hH.comp (hl.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))
  have hw's : ContDiff ℝ ∞ w' := hH.comp ((contDiff_fst.comp hN).prodMk
    ((contDiff_snd.fst.mul contDiff_snd.snd.snd.fst).prodMk contDiff_snd.snd.snd.snd))
  set V : Set (EuclideanSpace ℝ (Fin (n + 1))) := B ∩ {b | (b, b) ∈ W}
  have hVo : IsOpen V := hB.inter (hWo.preimage (continuous_id.prodMk continuous_id))
  have haV : a ∈ V := ⟨hB₀, haW⟩
  set U₁ : Set (NearbyPair n) := {c | (nearbyPairMap c).1 ∈ V} ∩
    {c | (nearbyPairMap c).2 ∈ V} ∩ {c | ((nearbyPairMap c).1, (nearbyPairMap c).2) ∈ W}
  have hU₁o : IsOpen U₁ := ((hVo.preimage (continuous_fst.comp hN.continuous)).inter
    (hVo.preimage (continuous_snd.comp hN.continuous))).inter (hWo.preimage hN.continuous)
  have hc₀U₁ : c₀ ∈ U₁ := by
    refine ⟨⟨haV, ?_⟩, ?_⟩
    · show (nearbyPairMap c₀).2 ∈ V
      rwa [hab]
    · show ((nearbyPairMap c₀).1, (nearbyPairMap c₀).2) ∈ W
      rwa [hab]
  have hsub : ∀ c : NearbyPair n, (nearbyPairMap c).2 =
      (nearbyPairMap c).1 + (c.2.1 * c.2.2.2.1) • c.2.2.2.2 := fun c => by
    rw [nearbyPairMap_sub, smul_neg, neg_add_cancel_right]
  have hnonneg : ∀ c ∈ nearbyScales n,
      0 ≤ (nearbyPairMap c).1 0 ∧ 0 ≤ (nearbyPairMap c).2 0 := fun c hc => by
    have e := nearbyPairMap_mem_range hc
    rw [range_modelWithCornersEuclideanHalfSpace] at e
    exact e
  have ha0' : 0 ≤ a 0 := (hnonneg c₀ ⟨ht₀, hr₀, hw₀, hp₀, hq₀, hor₀⟩).1
  -- the second point is reached by the velocity
  have hsecond : ∀ c ∈ U₁, (c.2.1 * c.2.2.2.1) • w' c =
      G (nearbyPairMap c).2 - G (nearbyPairMap c).1 := fun c hc => by
    have e := hHq (nearbyPairMap c).1 (c.2.1 * c.2.2.2.1) c.2.2.2.2 hc.1.1.2
      (by rw [← hsub]; exact hc.2)
    rwa [← hsub] at e
  have hw'₀ : w' c₀ ≠ 0 := by
    have e : w' c₀ = fderiv ℝ G a c₀.2.2.2.2 := by
      simp only [hw', h0]
      exact hH0 _ _ haW
    rw [e]
    exact fun h' => hw₀ ((h a haV.1 ha0').2.2 (h'.trans (map_zero _).symm))
  have hUw : IsOpen {c | w' c ≠ 0} := isOpen_ne_fun hw's.continuous continuous_const
  by_cases htz : c₀.2.1 = 0
  · -- the points meet on the boundary
    set R : NearbyPair n → NearbyPair n := fun c =>
      (horizontalProj n (G (horizontalLift n c.1)), c.2.1, p' c, c.2.2.2.1, w' c) with hR
    set U₂ : Set (NearbyPair n) := {c | horizontalLift n c.1 ∈ V} ∩
      {c | (horizontalLift n c.1, (nearbyPairMap c).1) ∈ W}
    have hU₂o : IsOpen U₂ := (hVo.preimage hl.continuous).inter
      (hWo.preimage (hl.continuous.prodMk (continuous_fst.comp hN.continuous)))
    have hbase : horizontalLift n c₀.1 = a := by
      simp [haDef, nearbyPairMap_eq, htz]
    have hfirst : ∀ c ∈ U₂, G (horizontalLift n c.1) 0 = 0 ∧
        G (horizontalLift n c.1) + c.2.1 • p' c = G (nearbyPairMap c).1 := by
      intro c hc
      refine ⟨((h _ hc.1.1 (horizontalLift_apply_zero _).ge).2.1).2 (horizontalLift_apply_zero _),
        ?_⟩
      have e : (nearbyPairMap c).1 = horizontalLift n c.1 + c.2.1 • c.2.2.1 := by
        rw [nearbyPairMap_eq]
      have e' := hHq (horizontalLift n c.1) c.2.1 c.2.2.1 hc.1.2 (by rw [← e]; exact hc.2)
      rw [← e] at e'
      rw [show c.2.1 • p' c = _ from e', add_sub_cancel]
    have hc₀U₂ : c₀ ∈ U₂ := by
      refine ⟨?_, ?_⟩
      · show horizontalLift n c₀.1 ∈ V
        rwa [hbase]
      · show (horizontalLift n c₀.1, (nearbyPairMap c₀).1) ∈ W
        rwa [hbase]
    have hU₃ : IsOpen {c : NearbyPair n | 0 < p' c 0 ∨ 0 < c.2.2.2.1} :=
      (isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.comp hp's.continuous)).union
        (isOpen_lt continuous_const continuous_snd.snd.snd.fst)
    have hc₀U₃ : 0 < p' c₀ 0 ∨ 0 < c₀.2.2.2.1 := by
      rcases hor₀ with hp | hr
      · left
        simp only [hp', htz]
        rw [hH0 _ _ (show (horizontalLift n c₀.1, horizontalLift n c₀.1) ∈ W from hc₀U₂.1.2),
          show (fun w => G w) = G from rfl, ← horizontalLift_add_vertical c₀.2.2.1, map_add,
          map_smul, PiLp.add_apply, PiLp.smul_apply,
          h.fderiv_apply_zero_eq_zero hB (hd _) hc₀U₂.1.1 (horizontalLift_apply_zero _)
            (horizontalLift_apply_zero _), zero_add, smul_eq_mul]
        exact mul_pos hp
          (h.fderiv_single_zero_pos hB (hd _) hc₀U₂.1.1 (horizontalLift_apply_zero _))
      · exact Or.inr hr
    have hmap : ∀ c ∈ U₁ ∩ U₂, nearbyPairMap (R c) =
        (G (nearbyPairMap c).1, G (nearbyPairMap c).2) := fun c hc => by
      obtain ⟨hG0, e1⟩ := hfirst c hc.2
      rw [nearbyPairMap_eq (R c)]
      simp only [hR, horizontalLift_horizontalProj hG0, smul_add, smul_smul, ← add_assoc, e1,
        hsecond c hc.1, add_sub_cancel]
    refine ⟨R, U₁ ∩ U₂ ∩ {c | w' c ≠ 0} ∩ {c | 0 < p' c 0 ∨ 0 < c.2.2.2.1},
      ((hU₁o.inter hU₂o).inter hUw).inter hU₃,
      ⟨⟨⟨hc₀U₁, hc₀U₂⟩, hw'₀⟩, hc₀U₃⟩,
      ((horizontalProj n).contDiff.comp (hG.comp hl)).prodMk (contDiff_snd.fst.prodMk
        (hp's.prodMk (contDiff_snd.snd.snd.fst.prodMk hw's))),
      fun c hc => ⟨⟨hc.1.1.1.1.1.1, hc.1.1.1.1.2.1⟩, hmap c hc.1.1⟩, fun c hc => ?_⟩
    obtain ⟨hG0, e1⟩ := hfirst c hc.1.1.1.2
    obtain ⟨k1', k2'⟩ := hnonneg c hc.2
    obtain ⟨ht, hr, -, hp, hq, -⟩ := hc.2
    -- the heights, also at scale zero
    have hheights : 0 ≤ p' c 0 ∧ 0 ≤ (p' c + c.2.2.2.1 • w' c) 0 := by
      rcases eq_or_lt_of_le ht with e0 | e0
      · have hX : (nearbyPairMap c).1 = horizontalLift n c.1 := by
          simp [nearbyPairMap_eq, ← e0]
        have hWd : (horizontalLift n c.1, horizontalLift n c.1) ∈ W := hc.1.1.1.2.1.2
        have ep : p' c = fderiv ℝ G (horizontalLift n c.1) c.2.2.1 := by
          simp only [hp', ← e0]
          exact hH0 _ _ hWd
        have ew : w' c = fderiv ℝ G (horizontalLift n c.1) c.2.2.2.2 := by
          simp only [hw', ← e0, zero_mul, hX]
          exact hH0 _ _ hWd
        rw [ep, ew, ← map_smul, ← map_add]
        exact ⟨h.fderiv_apply_zero_nonneg hB (hd _) hc.1.1.1.2.1.1 (horizontalLift_apply_zero _) hp,
          h.fderiv_apply_zero_nonneg hB (hd _) hc.1.1.1.2.1.1 (horizontalLift_apply_zero _) hq⟩
      · have k1 : 0 ≤ c.2.1 * p' c 0 := by
          have := (h _ hc.1.1.1.1.1.1.1 k1').1
          rw [← e1] at this
          simpa [hG0] using this
        have k2 : 0 ≤ c.2.1 * (p' c + c.2.2.2.1 • w' c) 0 := by
          have := (h _ hc.1.1.1.1.1.2.1 k2').1
          rw [show G (nearbyPairMap c).2 = G (horizontalLift n c.1) +
            c.2.1 • (p' c + c.2.2.2.1 • w' c) by
              rw [smul_add, smul_smul, hsecond c hc.1.1.1.1, ← add_assoc, e1,
                add_sub_cancel]] at this
          simpa [hG0, mul_add] using this
        exact ⟨nonneg_of_mul_nonneg_right k1 e0, nonneg_of_mul_nonneg_right k2 e0⟩
    exact ⟨⟨ht, hr, hc.1.1.2, hheights.1, hheights.2, hc.1.2⟩, fun e e' => ⟨e, e'⟩⟩
  · -- the points meet in the interior
    have hr0 : c₀.2.2.2.1 = 0 := (mul_eq_zero.1 h0).resolve_left htz
    have hp0 : 0 < c₀.2.2.1 0 := hor₀.resolve_right (by simp [hr0])
    have ha0 : 0 < a 0 := by
      rw [haDef, nearbyPairMap_eq]
      show 0 < (horizontalLift n c₀.1 + c₀.2.1 • c₀.2.2.1) 0
      simpa [horizontalLift_apply_zero] using
        mul_pos (lt_of_le_of_ne ht₀ (Ne.symm htz)) hp0
    set R : NearbyPair n → NearbyPair n := fun c =>
      (horizontalProj n (G (nearbyPairMap c).1), 1,
        G (nearbyPairMap c).1 0 • EuclideanSpace.single 0 1, c.2.1 * c.2.2.2.1, w' c) with hR
    have hG1 : ContDiff ℝ ∞ fun c : NearbyPair n => G (nearbyPairMap c).1 :=
      hG.comp (contDiff_fst.comp hN)
    have hG10 : ContDiff ℝ ∞ fun c : NearbyPair n => G (nearbyPairMap c).1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp hG1
    have hUp : IsOpen {c : NearbyPair n | 0 < G (nearbyPairMap c).1 0} :=
      isOpen_lt continuous_const hG10.continuous
    have hc₀p : 0 < G a 0 := by
      obtain ⟨hle, hiff, -⟩ := h a hB₀ ha0.le
      exact lt_of_le_of_ne hle fun e => ha0.ne' (hiff.1 e.symm)
    have hmap : ∀ c ∈ U₁, nearbyPairMap (R c) =
        (G (nearbyPairMap c).1, G (nearbyPairMap c).2) := fun c hc => by
      rw [nearbyPairMap_eq (R c)]
      simp only [hR, one_smul, horizontalLift_add_vertical, ← add_assoc, hsecond c hc,
        add_sub_cancel]
    refine ⟨R, U₁ ∩ {c | w' c ≠ 0} ∩ {c | 0 < G (nearbyPairMap c).1 0},
      (hU₁o.inter hUw).inter hUp, ⟨⟨hc₀U₁, hw'₀⟩, hc₀p⟩,
      ((horizontalProj n).contDiff.comp hG1).prodMk (contDiff_const.prodMk
        ((hG10.smul contDiff_const).prodMk
          ((contDiff_snd.fst.mul contDiff_snd.snd.snd.fst).prodMk hw's))),
      fun c hc => ⟨⟨hc.1.1.1.1.1, hc.1.1.1.2.1⟩, hmap c hc.1.1⟩, fun c hc => ?_⟩
    obtain ⟨k1', k2'⟩ := hnonneg c hc.2
    have hp1 : (G (nearbyPairMap c).1 0 •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0 =
          G (nearbyPairMap c).1 0 := by simp
    refine ⟨⟨zero_le_one, mul_nonneg hc.2.1 hc.2.2.1, hc.1.1.2, ?_, ?_, Or.inl ?_⟩,
      fun e e' => ⟨one_pos, mul_pos e e'⟩⟩
    · show 0 ≤ (G (nearbyPairMap c).1 0 •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0
      rw [hp1]
      exact (h _ hc.1.1.1.1.1.1 k1').1
    · show 0 ≤ (G (nearbyPairMap c).1 0 • (EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin (n + 1))) + (c.2.1 * c.2.2.2.1) • w' c) 0
      rw [hsecond c hc.1.1.1]
      simpa using (h _ hc.1.1.1.1.2.1 k2').1
    · show 0 < (G (nearbyPairMap c).1 0 •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))) 0
      rw [hp1]
      exact hc.1.2

end QuantisationTheory.BVBFV.Union
