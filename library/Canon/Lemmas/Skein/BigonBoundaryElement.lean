/-
The boundary diagram of the bigon, as a diagram of two parallel arcs.
-/
import Canon.Lemmas.Skein.BigonBadArcs
import Canon.Lemmas.Skein.BigonLevels
import Canon.Skein.ReducedStated.BoundaryElement

/-!
# The boundary diagram of the bigon

The bigon is the strip `[0, 1] × ℝ`, with a boundary puncture at each of its two ends.  The corner
arc at the upper end is the segment across the strip at the level `1`, the one at the lower end
the segment at the level `-1`.  The oriented boundary runs down the left edge and up the right
edge, so in the height order `o⁺` the upper arc is the lower one on the left edge and the higher
one on the right edge.

## Main statements

* `Skein.BigonBoundary.exists_isBoundaryDiagram`: a boundary diagram of the bigon and the two
  parallel arcs to which it is isotopic.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.BigonBoundary

open Bigon StripCorner StripBoundary PuncturedHalfPlane HalfPlaneBoundary

/-- The translation of the strip by `a` along the edges. -/
def shift (a : ℝ) : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ :=
  Prod.map id fun y => y + a

/-- The translation is an embedding of surfaces with boundary. -/
theorem isMarkedEmbedding_shift (a : ℝ) :
    IsMarkedEmbedding orientation orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (shift a) := by
  have hb : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      shift a x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun x hx =>
    (mem_boundary_strip_iff _).2 ((mem_boundary_strip_iff x).1 hx)
  refine ⟨contMDiff_id.prodMap (contDiff_id.add contDiff_const).contMDiff,
    Function.injective_id.prodMap (add_left_injective a),
    thickenedOrientation_preserves_prodMap_id _ (differentiable_id.add_const a) fun t => by simp,
    hb, hb, fun x hx y hy h => ?_⟩
  rw [connectedComponentIn_boundary_strip (hb x hx),
    connectedComponentIn_boundary_strip (hb y hy)] at h
  have e : (x.1 : ℝ) = y.1 := (Set.ext_iff.1 h (shift a x)).1 rfl
  rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy, e]

/-- The charts at the lower end and at the upper end of the strip. -/
def chart : Fin 2 → EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ :=
  ![rotate ∘ shift 1 ∘ upperChart, shift 1 ∘ upperChart]

/-- The charts are charts at boundary punctures. -/
theorem isOrientedCorner_chart (j : Fin 2) : IsOrientedCorner orientation (chart j) := by
  have h : IsOrientedCorner orientation (shift 1 ∘ upperChart) :=
    StripCorner.isOrientedCorner_chart.mapEmbedding (isMarkedEmbedding_shift 1)
      (isMarkedEmbedding_shift (-1)) (fun x => Prod.ext rfl (add_neg_cancel_right x.2 1))
      fun x => Prod.ext rfl (neg_add_cancel_right x.2 1)
  fin_cases j
  exacts [h.mapEmbedding isMarkedEmbedding_rotate isMarkedEmbedding_rotate rotate_rotate
    rotate_rotate, h]

/-- A chart at a point other than the origin. -/
theorem chart_apply {x : EuclideanHalfSpace 2} (hx : x ≠ 0) :
    chart 0 x = (flip (StripCorner.chart x).1, -((StripCorner.chart x).2 + 1)) ∧
      chart 1 x = ((StripCorner.chart x).1, (StripCorner.chart x).2 + 1) := by
  rw [← upperChart_apply hx]
  exact ⟨rfl, rfl⟩

/-- The levels of the two arcs. -/
theorem snd_chart_of_mem_cornerSector {x : EuclideanHalfSpace 2} (hx : x ∈ cornerSector) :
    (chart 0 x).2 ≤ -1 ∧ 1 ≤ (chart 1 x).2 := by
  have h0 : 0 ≤ x.val 0 := x.2
  have h4 : 4 * x.val 0 ≤ 1 - x.val 1 ^ 2 := hx.2
  have hs : scale x ≤ 1 := by
    have hr : Real.sqrt (4 * x.val 0 ^ 2 + x.val 1 ^ 2) ≤ 1 - 2 * x.val 0 :=
      Real.sqrt_le_iff.2 ⟨by nlinarith [sq_nonneg (x.val 1)], by nlinarith⟩
    unfold scale
    linarith
  have hl : Real.log (scale x) ≤ 0 := Real.log_nonpos (scale_nonneg x) hs
  rw [(chart_apply hx.1).1, (chart_apply hx.1).2, chart_snd]
  constructor <;> dsimp only <;> linarith

/-- The two regions around the punctures are disjoint. -/
theorem disjoint_chart :
    Pairwise fun i j => Disjoint (chart i '' cornerSector) (chart j '' cornerSector) := by
  have key : Disjoint (chart 0 '' cornerSector) (chart 1 '' cornerSector) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have h := congrArg Prod.snd e
    linarith [(snd_chart_of_mem_cornerSector hx).1, (snd_chart_of_mem_cornerSector hy).2]
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, key, key.symm, absurd rfl hij]

/-- The edges at the two punctures. -/
theorem edges :
    leavingEdge ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (chart 0) = {z | (z.1 : ℝ) = 1} ∧
      arrivingEdge ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (chart 0) = {z | (z.1 : ℝ) = 0} ∧
      leavingEdge ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (chart 1) = {z | (z.1 : ℝ) = 0} ∧
      arrivingEdge ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (chart 1) = {z | (z.1 : ℝ) = 1} := by
  have key : ∀ (p : Icc (0 : ℝ) 1 × ℝ) (c : ℝ), (p.1 : ℝ) = c → c = 0 ∨ c = 1 →
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) p =
        {z | (z.1 : ℝ) = c} := by
    rintro p c rfl hc
    exact connectedComponentIn_boundary_strip ((mem_boundary_strip_iff p).2 hc)
  have hne : ∀ b : ℝ, b ≠ 0 → bpt b ≠ 0 := fun b hb h => hb (by
    rw [← bpt_val_one b, h]
    rfl)
  have hl : ((StripCorner.chart (bpt (-1))).1 : ℝ) = 0 := by
    rw [chart_bpt_neg (by norm_num)]
    rfl
  have hr : ((StripCorner.chart (bpt 1)).1 : ℝ) = 1 := by
    rw [chart_bpt_pos one_pos]
    rfl
  have h1 := chart_apply (hne 1 one_ne_zero)
  have h2 := chart_apply (hne (-1) (by norm_num))
  refine ⟨key _ _ ?_ (Or.inr rfl), key _ _ ?_ (Or.inl rfl), key _ _ ?_ (Or.inl rfl),
    key _ _ ?_ (Or.inr rfl)⟩
  · refine (congrArg (fun p => (p.1 : ℝ)) h2.1).trans ?_
    change 1 - _ = (1 : ℝ)
    rw [hl, sub_zero]
  · refine (congrArg (fun p => (p.1 : ℝ)) h1.1).trans ?_
    change 1 - _ = (0 : ℝ)
    rw [hr, sub_self]
  · exact (congrArg (fun p => (p.1 : ℝ)) h2.2).trans hl
  · exact (congrArg (fun p => (p.1 : ℝ)) h1.2).trans hr

/-- The corner arcs are the two segments across the strip: the upper one rises from the height `0`
to the height `1`, the lower one falls from `1` to `0`. -/
theorem mem_image_cornerArc (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (q ∈ Prod.map (chart 0) (id : ℝ → ℝ) '' cornerArc ↔
        q.1.2 = -1 ∧ |q.2 - (1 - (q.1.1 : ℝ))| ≤ 1 / 4) ∧
      (q ∈ Prod.map (chart 1) (id : ℝ → ℝ) '' cornerArc ↔
        q.1.2 = 1 ∧ |q.2 - (q.1.1 : ℝ)| ≤ 1 / 4) := by
  have key : ∀ q : (Icc (0 : ℝ) 1 × ℝ) × ℝ, q ∈ Prod.map (chart 1) (id : ℝ → ℝ) '' cornerArc ↔
      q.1.2 = 1 ∧ |q.2 - (q.1.1 : ℝ)| ≤ 1 / 4 := fun q => by
    constructor
    · rintro ⟨p, ⟨hp, hh⟩, rfl⟩
      have hs : scale p.1 = 1 := scale_eq_one_of_mem_cornerCurve hp
      rw [Prod.map_fst, Prod.map_snd, (chart_apply (ne_zero_of_mem_cornerCurve hp)).2]
      refine ⟨by simp [chart_snd, hs], ?_⟩
      dsimp only
      rw [chart_fst, hs, div_one, add_comm]
      exact hh
    · rintro ⟨hy, hq⟩
      let z : Icc (0 : ℝ) 1 × ℝ := (q.1.1, 0)
      refine ⟨(back z, q.2), ⟨?_, ?_⟩, Prod.ext ?_ rfl⟩
      · change 4 * (back z).val 0 = 1 - (back z).val 1 ^ 2
        simp [back, z]
        ring
      · change |q.2 - (1 + (back z).val 1) / 2| ≤ 1 / 4
        simpa [back, z] using hq
      · refine ((chart_apply (back_ne_zero z)).2).trans ?_
        rw [chart_back]
        exact Prod.ext rfl (by simp [z, hy])
  refine ⟨?_, key q⟩
  rw [show Prod.map (chart 0) (id : ℝ → ℝ) = Prod.map rotate (id : ℝ → ℝ) ∘ Prod.map (chart 1) id
    from rfl, image_comp, mem_image_rotate_iff, key, rotate_snd, rotate_fst_coe, neg_eq_iff_eq_neg]

/-- The ends of a corner arc are its points over the boundary. -/
theorem mem_image_ends (j : Fin 2) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (chart j) (id : ℝ → ℝ) '' (cornerStart ∪ cornerEnd) ↔
      q ∈ Prod.map (chart j) (id : ℝ → ℝ) '' cornerArc ∧ ((q.1.1 : ℝ) = 0 ∨ (q.1.1 : ℝ) = 1) := by
  have hb : ∀ p : EuclideanHalfSpace 2 × ℝ, p ∈ cornerArc →
      ((((chart j p.1).1 : ℝ) = 0 ∨ ((chart j p.1).1 : ℝ) = 1) ↔ p.1.1 0 = 0) := fun p hp =>
    (mem_boundary_strip_iff _).symm.trans
      ((isOrientedCorner_chart j).2.2.2.1 p.1 (ne_zero_of_mem_cornerCurve hp.1))
  have he : ∀ p : EuclideanHalfSpace 2 × ℝ, p ∈ cornerStart ∪ cornerEnd ↔
      p ∈ cornerArc ∧ p.1.1 0 = 0 := fun p => by
    constructor
    · rintro (⟨h0, h1, h⟩ | ⟨h0, h1, h⟩) <;> refine ⟨⟨?_, ?_⟩, h0⟩ <;> norm_num [h0, h1, h]
    · rintro ⟨⟨h, hh⟩, h0⟩
      have h1 : (p.1.1 1 + 1) * (p.1.1 1 - 1) = 0 := by
        rw [h0] at h
        linear_combination h
      rcases mul_eq_zero.1 h1 with h2 | h2
      · obtain h2 := eq_neg_of_add_eq_zero_left h2
        exact Or.inl ⟨h0, h2, by simpa [h2] using hh⟩
      · obtain h2 := sub_eq_zero.1 h2
        exact Or.inr ⟨h0, h2, by simpa [h2] using hh⟩
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, ((he p).1 hp).1, rfl⟩, (hb p ((he p).1 hp).1).2 ((he p).1 hp).2⟩
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    exact ⟨p, (he p).2 ⟨hp, (hb p hp).1 h⟩, rfl⟩

/-- **A boundary diagram of the bigon** is isotopic to the two horizontal arcs of the strip with the
state `ε` at every end, the upper one below the other on the left edge and above it on the right
edge. -/
theorem exists_isBoundaryDiagram (ε : ℤˣ) :
    ∃ T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ,
      T.IsBoundaryDiagram orientation
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ε ∧
      T.IsotopicB (arcs.tangle (-1) ![ε, ε] ![ε, ε]) := by
  have hy : Function.Injective (![-1, 1] : Fin 2 → ℝ) := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  have hL : ∀ i j : Fin 2, i ≠ j → (1 : ℝ) ≤ |![1, 0] i - ![1, 0] j| := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num
  have hR : ∀ i j : Fin 2, i ≠ j → (1 : ℝ) ≤ |![0, 1] i - ![0, 1] j| := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num
  obtain ⟨e1, e2, e3, e4⟩ := edges
  refine ⟨levelTangle ![-1, 1] ![1, 0] ![0, 1] hy hL hR (endLabels ![ε, ε] ![ε, ε]),
    ⟨2, two_pos, chart, fun _ => id, fun j => ?_, disjoint_chart, ?_, ?_, ?_,
      fun _ => ⟨contDiff_id, fun x => by simp⟩, fun _ => by norm_num, ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := isOrientedCorner_chart j
    exact ⟨h1, h2, h3, h4⟩
  · have h : leavingEdge ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (chart 0) ≠
        leavingEdge ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (chart 1) := fun h => by
      rw [e1, e3] at h
      exact one_ne_zero ((Set.ext_iff.1 h (rightPt 0)).1 rfl)
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd hij h, absurd hij h.symm, rfl]
  · intro j
    fin_cases j
    exacts [e1.trans e4.symm, e3.trans e2.symm]
  · ext z
    rw [mem_boundary_strip_iff, mem_iUnion, Fin.exists_fin_two, e1, e3]
    exact or_comm
  · ext q
    refine (mem_bandSystemSet_levelBand _ _ _ _ q).trans ?_
    rw [mem_iUnion, Fin.exists_fin_two, Fin.exists_fin_two, (mem_image_cornerArc q).1,
      (mem_image_cornerArc q).2]
    simp [← sub_eq_add_neg]
  · funext l
    ext q
    refine (mem_bandEnds_levelBand _ _ _ _ l q).trans ?_
    show _ ↔ l = ε ∧ ∃ j, q ∈ Prod.map (chart j) (id : ℝ → ℝ) '' (cornerStart ∪ cornerEnd)
    rw [Fin.exists_fin_two, Fin.exists_fin_two, mem_image_ends, mem_image_ends,
      (mem_image_cornerArc q).1, (mem_image_cornerArc q).2]
    have hσ : ∀ (j : Fin 2) (b : Bool), endLabels ![ε, ε] ![ε, ε] j b = ε := by
      intro j b
      fin_cases j <;> cases b <;> rfl
    simp only [hσ, Matrix.cons_val_zero, Matrix.cons_val_one, @eq_comm _ ε l]
    by_cases h0 : (q.1.1 : ℝ) = 0
    · simp [h0]
      tauto
    · by_cases h1 : (q.1.1 : ℝ) = 1
      · simp [h1]
        tauto
      · simp [h0, h1]
  · refine isotopic_levelTangle hy hL hR (fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h))
      (fun _ _ h => one_le_abs_units_mul_sub (-1) h) (fun _ _ h => one_le_abs_sub h) ?_ ?_ ?_
      (endLabels ![ε, ε] ![ε, ε]) <;>
      intro i j <;> fin_cases i <;> fin_cases j <;> norm_num

end Skein.BigonBoundary
