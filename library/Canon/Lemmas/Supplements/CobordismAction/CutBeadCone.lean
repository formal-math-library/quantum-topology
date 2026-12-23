import Canon.Lemmas.Supplements.CobordismAction.CutGraphs
import Canon.Lemmas.Supplements.CobordismAction.FillGraph

/-!
# The cut region near the beads

Near its beads the strand region, cut open along its strands and beads, is the product of the beads
with the cones on their links: the positions satisfy the equations of the link with a free radial
coordinate, and the framing is that of the link.

## Main results

* `Supplements.mem_cutRegion_iff_of_lt`: the equations of the region near the beads.
* `Supplements.mem_cutGraphs_iff_bead`: the region is the product with the cones.
-/

open scoped ContDiff Topology
open Bundle CobordismSingularities HigherBord

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-- The square of the function in the equations of the link of a bead. -/
theorem upperRise_abs_sq (r : ℝ) : upperRise |r| ^ 2 = coneRise r ^ 2 := by
  rw [upperRise_eq_coneRise (by linarith [abs_nonneg r])]
  rcases abs_choice r with h | h
  · rw [h]
  · rw [h, coneRise_neg, neg_sq]

/-- Near the beads the cut region is given by the equations of the link of a bead. -/
theorem mem_cutRegion_iff_of_lt {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)} (h : |p.1 0| < 1) :
    p ∈ cutRegion ↔ beadEquation (fun i => p.1 i.succ) = 0 ∧ gapVector p.2 = 0 := by
  have h₀ : lowerRise |p.1 0| = 0 := lowerRise_eq_zero (by linarith [abs_nonneg (p.1 0)])
  have h₁ : lowerRise |p.1 1| = 0 := lowerRise_eq_zero (by linarith [abs_nonneg (p.1 1)])
  rw [mem_cutRegion_iff, beadEquation_eq_zero_iff]
  constructor
  · rintro ⟨q, hq, hq'⟩
    obtain ⟨hv, hv', -, hF⟩ := cutPosition_of_lt_bead (q := q) (by rw [hq]; exact h)
    rw [hq] at hv hv'
    have e₁ : lowerRise |p.1 1| ^ 2 + (p.1 3 ^ 2 + p.1 4 ^ 2) = 1 := hv.1
    have e₂ : lowerRise |p.1 0| ^ 2 + upperRise |p.1 1| ^ 2 + p.1 6 ^ 2 = 1 := hv.2
    have e₃ : 1 = |p.1 2| := congrFun hv' 2
    have e₄ : 0 = p.1 5 := congrFun hv' 5
    rw [h₁, zero_pow two_ne_zero, zero_add] at e₁
    rw [h₀, zero_pow two_ne_zero, zero_add, upperRise_abs_sq] at e₂
    refine ⟨⟨?_, e₁, e₄.symm, e₂⟩, ?_⟩
    · show p.1 2 ^ 2 = 1
      rw [← sq_abs, ← e₃, one_pow]
    · rw [← hq', hF]
      exact funext fun i => gapOffset_sub_self (q i)
  · rintro ⟨⟨e₁, e₂, e₃, e₄⟩, hc⟩
    have hv : ![|p.1 0|, |p.1 1|, p.1 3, p.1 4, p.1 6] ∈ beadSpace := by
      refine ⟨?_, ?_⟩
      · show lowerRise |p.1 1| ^ 2 + (p.1 3 ^ 2 + p.1 4 ^ 2) = 1
        rw [h₁, zero_pow two_ne_zero, zero_add]
        exact e₂
      · show lowerRise |p.1 0| ^ 2 + upperRise |p.1 1| ^ 2 + p.1 6 ^ 2 = 1
        rw [h₀, zero_pow two_ne_zero, zero_add, upperRise_abs_sq]
        exact e₄
    obtain ⟨h₂, h₃⟩ := cutPosition_add_beadMap hc hv h
    have e₅ : |p.1 2| = 1 :=
      (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 ((sq_abs _).trans e₁)
    have e₆ : p.1 5 = 0 := e₃
    rw [e₅, e₆]
    exact ⟨_, h₂, h₃⟩

/-- The coordinates of a position other than the radial one of the bead. -/
def beadCoordinates : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] Fin 6 → ℝ :=
  (ContinuousLinearMap.pi fun i : Fin 6 => ContinuousLinearMap.proj i.succ).comp
    (ContinuousLinearMap.fst ℝ _ _)

/-- Two centres of gaps at a distance less than four are equal. -/
theorem eq_of_gapVector_eq_zero {c c' : Fin 3 → ℝ} (hc : gapVector c = 0) (hc' : gapVector c' = 0)
    (h : ∀ i, |c i - c' i| < 4) : c = c' := by
  ext i
  have e : c i - 4 * round (c i / 4) = 0 := congrFun hc i
  have e' : c' i - 4 * round (c' i / 4) = 0 := congrFun hc' i
  have h₁ : |(round (c i / 4) : ℝ) - round (c' i / 4)| < 1 := by
    have := h i
    rw [show c i - c' i = 4 * ((round (c i / 4) : ℝ) - round (c' i / 4)) by linarith, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    linarith
  have h₂ : round (c i / 4) = round (c' i / 4) := by
    have : |round (c i / 4) - round (c' i / 4)| < 1 := by exact_mod_cast h₁
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
  rw [h₂] at e
  linarith

/-- The vertical vectors of a relation that is given near a centre of gaps by an equation with
values in a vector space are the solutions of the linearised equation. -/
theorem mem_verticalSpace_of_equation {a : ℕ} {E : Set ((Fin a → ℝ) × (Fin 3 → ℝ))} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {F : (Fin a → ℝ) × (Fin 3 → ℝ) → W} {x : Total a 3 l} (hF : ContDiff ℝ ∞ F)
    (hs : Function.Surjective (fderiv ℝ F (x.1, x.2.1)))
    (hE : ∀ᶠ e in 𝓝 (x.1, x.2.1), e ∈ E ↔ F e = 0) (hx : x ∈ constantRelation l E)
    (hc : gapVector x.2.1 = 0) (u : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    u ∈ verticalSpace (constantRelation l E) x ↔ fderiv ℝ F (x.1, x.2.1) u = 0 := by
  let L : W ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := (Module.finBasis ℝ W).equivFunL
  have hd : HasFDerivAt (fun e => L (F e)) _ (x.1, x.2.1) :=
    L.hasFDerivAt.comp _ ((hF.differentiable (by simp)) _).hasFDerivAt
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hE
  have heq : IsLocalEquation E (x.1, x.2.1) fun e => L (F e) := by
    refine ⟨L.contDiff.comp hF, ?_, U, hUo, hxU, Set.ext fun e => and_congr_left fun he =>
      (hU e he).trans L.map_eq_zero_iff.symm⟩
    rw [hd.fderiv]
    exact L.surjective.comp hs
  have h0 : gapOffset (x.2.1 2) = 0 := congrFun hc 2
  rw [← L.map_eq_zero_iff]
  refine (mem_verticalSpace_constantRelation_iff heq hx (fun h => ?_) x.2.2 u).trans ?_
  · rw [show gapOffset (x.2.1 2) = 0 from h0] at h
    norm_num at h
  · rw [hd.fderiv]
    rfl

/-- The vertical vectors of the cut region near a bead are those of its link with a free radial
component. -/
theorem mem_verticalSpace_cutRegion_iff_of_lt {x : Total 7 3 l}
    (hx : x ∈ constantRelation l cutRegion) (h : |x.1 0| < 1) (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) :
    u ∈ verticalSpace (constantRelation l cutRegion) x ↔
      fderiv ℝ beadEquation (fun i => x.1 i.succ) (fun i => u.1 i.succ) = 0 ∧ u.2 = 0 := by
  obtain ⟨hp, hc⟩ := (mem_cutRegion_iff_of_lt (p := (x.1, x.2.1)) h).1 hx
  have hd : HasFDerivAt (fun e : (Fin 7 → ℝ) × (Fin 3 → ℝ) =>
      (beadEquation (beadCoordinates e), e.2 - x.2.1)) _ (x.1, x.2.1) :=
    (((contDiff_beadEquation.differentiable (by simp)) _).hasFDerivAt.comp (x.1, x.2.1)
      beadCoordinates.hasFDerivAt).prodMk (hasFDerivAt_snd.sub_const _)
  rw [mem_verticalSpace_of_equation (F := fun e =>
    (beadEquation (beadCoordinates e), e.2 - x.2.1)) ((contDiff_beadEquation.comp
      beadCoordinates.contDiff).prodMk (contDiff_snd.sub contDiff_const)) ?_ ?_ hx hc, hd.fderiv]
  · exact Prod.mk_eq_zero
  · rw [hd.fderiv]
    intro w
    obtain ⟨v, hv⟩ := surjective_fderiv_beadEquation _ hp w.1
    exact ⟨(Fin.cons 0 v, w.2), congrArg (fun a => (a, w.2)) hv⟩
  · have h₁ : Continuous fun e : (Fin 7 → ℝ) × (Fin 3 → ℝ) => |e.1 0| := by fun_prop
    filter_upwards [h₁.continuousAt.eventually_lt continuousAt_const h,
      continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds x.2.1 four_pos)] with e he he'
    rw [mem_cutRegion_iff_of_lt he, Prod.mk_eq_zero, sub_eq_zero]
    exact and_congr_right fun _ => ⟨fun h' => eq_of_gapVector_eq_zero h' hc fun i =>
      (dist_le_pi_dist e.2 x.2.1 i).trans_lt (Metric.mem_ball.1 he'), fun h' => h' ▸ hc⟩

/-- The first coordinates of a sequence. -/
theorem extend_val_eq_extendZero {r : ℕ} (v : Fin r → ℝ) :
    Function.extend (Fin.val : Fin r → ℕ) v (0 : ℕ → ℝ) = extendZero r v := by
  funext p
  by_cases hp : p < r
  · exact (Fin.val_injective.extend_apply v _ ⟨p, hp⟩).trans (by simp [extendZero, hp])
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hp (hi ▸ i.2)]
    simp [extendZero, hp]

/-- The coordinates of the link of a bead are those after the radial one. -/
theorem single_add_linkEmb_extendZero (a : ℝ) (w : Fin 6 → ℝ) :
    (Pi.single 0 a + linkEmb 3 2 (extendZero 6 w) + 0 : ℕ → ℝ) =
      extendZero 7 (Fin.cons a w : Fin 7 → ℝ) := by
  have hw : ![a, w 0, w 1, w 2, w 3, w 4, w 5] = (Fin.cons a w : Fin 7 → ℝ) := by
    ext i
    fin_cases i <;> rfl
  rw [add_zero, single_add_linkEmb_bead, hw, extend_val_eq_extendZero]

/-- The centres of gaps in the labelled region are the places of the beads. -/
theorem exists_beadPoint_eq {c : Fin 3 → ℝ} (hc : gapVector c = 0) (h : c ∈ labelledRegion len) :
    ∃ e : GapBead len, beadPoint e = c := by
  have h0 : ∀ i, gapOffset (c i) = 0 := congrFun hc
  have h1 : ∀ i, c i = 4 * (round (c i / 4) : ℝ) := fun i => sub_eq_zero.1 (h0 i)
  obtain ⟨⟨σ, h2, h3⟩, h4, h5⟩ := h (by
    show gapOffset (c 0) ^ 2 + gapOffset (c 1) ^ 2 ≤ 3 / 4
    rw [h0, h0]
    norm_num)
  have key : ∀ (i : Fin 3) (n : ℕ), |c i - 4 * (n : ℝ)| < 1 → 4 * (n : ℝ) = c i := fun i n hn => by
    have h6 : |(round (c i / 4) : ℝ) - n| < 1 := by
      rw [h1 i, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hn
      linarith [abs_nonneg ((round (c i / 4) : ℝ) - n)]
    have h7 : |round (c i / 4) - (n : ℤ)| < 1 := by exact_mod_cast h6
    rw [h1 i, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h7), Int.cast_natCast]
  rw [h1 2] at h4 h5
  have h6 : -1 < round (c 2 / 4) := by
    exact_mod_cast (show (-1 : ℝ) < (round (c 2 / 4) : ℝ) by linarith)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ round (c 2 / 4) by omega)
  have hn' : (n : ℝ) = (round (c 2 / 4) : ℝ) := by rw [hn]; rfl
  have h7 : n < len 2 := by
    exact_mod_cast (show (n : ℝ) < (len 2 : ℝ) by linarith)
  refine ⟨(σ, ⟨n, h7⟩), funext fun i => ?_⟩
  fin_cases i
  · exact key 0 _ h2
  · exact key 1 _ h3
  · exact (congrArg (4 * ·) hn').trans (h1 2).symm

/-- Over a bead the framing of the cut region is that of the link of the bead. -/
theorem cutFrame_eq_beadFrame {y : Fin 7 → ℝ} {q : Fin 3 → ℝ} (hq : gapVector q = 0)
    (hy : 0 ≤ y 1) (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) : cutFrame y q u =
      beadFrame (fun i => y i.succ) (fun i => u.1 i.succ, linkDirection 3 2 (u.1 0) 0) := by
  have h0 : ∀ i, gapOffset (q i) = 0 := congrFun hq
  have hs : strandWeight q = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [h0, h0]; norm_num)
  have hb : beadWeight q = 1 := Real.smoothTransition.one_of_one_le (by rw [h0]; norm_num)
  have hr : upperRise (y 1) = coneRise (y 1) := upperRise_eq_coneRise (by linarith)
  ext d
  fin_cases d
  · show (1 - strandWeight q) * u.2 0 + strandWeight q *
      (u.1 3 + (u.1 1 + upperRise (y 1) * u.1 0) * y 3) =
        u.1 3 + (u.1 1 + coneRise (y 1) * u.1 0) * y 3
    rw [hs, hr]
    ring
  · show (1 - strandWeight q) * u.2 1 + strandWeight q *
      (u.1 4 + (u.1 1 + upperRise (y 1) * u.1 0) * y 4) =
        u.1 4 + (u.1 1 + coneRise (y 1) * u.1 0) * y 4
    rw [hs, hr]
    ring
  · show (1 - strandWeight q * beadWeight q) * u.2 2 +
      strandWeight q * beadWeight q * (u.1 6 + u.1 0 * y 6) = u.1 6 + y 6 * u.1 0
    rw [hs, hb]
    ring

/-- Near the beads the cut region is the product of the beads with the cones on their links. -/
theorem mem_cutGraphs_iff_bead {z : (gapDatum len).toShape.Graph 0 l} (hz : z.1.1.1 0 < 1)
    (hq : z.1.1.2.1 ∈ labelledRegion len) :
    z ∈ cutGraphs len l 0 ↔ z ∈ (gapDatum len).toShape.coneGraph 2 0 (cutGraphs len l 3) := by
  constructor
  · rintro ⟨⟨x, u⟩, ⟨⟨hx, hu⟩, hpos⟩, rfl⟩
    have h0 : |x.1 0| < 1 := by
      rw [abs_of_nonneg (hpos 0 (by decide))]
      exact hz
    obtain ⟨hp, hc⟩ := (mem_cutRegion_iff_of_lt (p := (x.1, x.2.1)) h0).1 hx
    obtain ⟨hu1, hu2⟩ := (mem_verticalSpace_cutRegion_iff_of_lt hx h0 u).1 hu
    obtain ⟨e, he⟩ := exists_beadPoint_eq hc hq
    obtain ⟨τ, hτ₀, hτ₁, hbox⟩ := exists_time_bead
    let y : Fin 6 → ℝ := fun i => x.1 i.succ
    let v : (Fin 6 → ℝ) × (Fin 3 → ℝ) := (fun i => u.1 i.succ, linkDirection 3 2 (u.1 0) 0)
    refine ⟨(((0, (beadPoint e, x.2.2)), 0), ⟨WithTopology.toTopology ⊥ e, 0⟩),
      mem_cutGraphs_three_iff.2 ⟨e, rfl, rfl, rfl⟩,
      ((((extendZero 6 y, (τ, ExtSimplex.vertex 0)), (extendZero 6 v.1, v.2)),
        ⟨WithTopology.toTopology ⊥ PUnit.unit, beadFrame y v⟩) : StratumGraph 3 0 PUnit 0),
      ⟨(y, (τ, ExtSimplex.vertex 0)), ⟨hbox, hp, fun d hd => ?_⟩, fun p hp => ?_, v, hu1,
        fun d hd => ?_, rfl⟩,
      x.1 0, u.1 0, hpos 0 (by decide), ?_, ?_, rfl, ?_⟩
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      exacts [hτ₀, hτ₁]
    · exact hpos p.succ (Nat.succ_lt_succ hp)
    · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> rfl
    · exact Prod.ext ((congrArg (extendZero 7) (Fin.cons_self_tail x.1).symm).trans
        (single_add_linkEmb_extendZero (x.1 0) y).symm) (Prod.ext he.symm rfl)
    · exact Prod.ext ((congrArg (extendZero 7) (Fin.cons_self_tail u.1).symm).trans
        (single_add_linkEmb_extendZero (u.1 0) v.1).symm) hu2
    · exact TotalSpace.ext rfl (heq_of_eq (cutFrame_eq_beadFrame hc (hpos 1 (by decide)) u))
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    obtain ⟨⟨⟨v, c, s⟩, u⟩, φ⟩ := zS
    obtain ⟨e, hx, rfl, rfl⟩ := mem_cutGraphs_three_iff.1 hS
    obtain ⟨rfl, rfl⟩ : 0 = v ∧ beadPoint e = c := Prod.mk.inj hx
    obtain ⟨y, hy, hpos, w, hw, -, rfl⟩ := hE
    have hc := gapVector_beadPoint e
    have hz1 := (congrArg Prod.fst h1).trans (single_add_linkEmb_extendZero a y.1)
    have hz2 := (congrArg Prod.fst h2).trans (single_add_linkEmb_extendZero b w.1)
    have ha1 : |a| < 1 := by
      rw [abs_of_nonneg ha]
      exact (congrFun hz1 0).symm.trans_lt hz
    have hx' : ((Fin.cons a y.1, beadPoint e, s) : Total 7 3 l) ∈ constantRelation l cutRegion :=
      (mem_cutRegion_iff_of_lt (p := (Fin.cons a y.1, beadPoint e)) ha1).2 ⟨hy.2.1, hc⟩
    refine ⟨((Fin.cons a y.1, beadPoint e, s), (Fin.cons b w.1, 0)),
      ⟨⟨hx', (mem_verticalSpace_cutRegion_iff_of_lt hx' ha1 _).2 ⟨hw, rfl⟩⟩, fun p hp => ?_⟩,
      Prod.ext (Prod.ext (Prod.ext hz1.symm ?_) (Prod.ext hz2.symm ?_)) ?_⟩
    · induction p using Fin.cases with
      | zero => exact ha
      | succ p => exact hpos p (Nat.succ_lt_succ_iff.1 hp)
    · exact (congrArg Prod.snd h1).symm
    · exact (congrArg Prod.snd h2).symm
    · refine Eq.trans ?_ h4.symm
      refine TotalSpace.ext rfl (heq_of_eq ((cutFrame_eq_beadFrame hc (hpos 0 (by decide)) _).trans
        (congrArg (fun w' => beadFrame y.1 (w.1, w')) h3.symm)))

end Supplements
