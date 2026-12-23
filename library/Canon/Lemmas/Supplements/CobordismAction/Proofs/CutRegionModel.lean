import Canon.HigherFusion.Ribbon.Proofs.BeadFold
import Canon.Lemmas.Supplements.CobordismAction.FilledStrands
import Canon.Lemmas.Supplements.CobordismAction.Proofs.RegionFraming
import Canon.Lemmas.Supplements.CobordismAction.Proofs.RegionModel

/-!
# The strand region of a standard cell as a manifold with singularities

The strand region of a standard cell, cut open along its strands and beads, is a manifold with the
singularities of the datum of these strands and beads, over the region itself.  So the strands and
beads can be cut out of every framed bordism along its picture to the cell.

## Main definitions

* `Supplements.cutPoints`: the doubles of the strata.
* `Supplements.cutModel len`: the cut region as a model of the strand region.  The map
  `(cutModel len).cut` cuts the strands and beads out of the framed bordisms with pictures.

## Main results

* `Supplements.isPictureRelation_cutPoints`: the doubles have products with pictures.
* `Supplements.isFramedRegion_cutGraphs`: the strata are framed.
* `Supplements.exists_cutFrameMotion`: how the framings of the bordisms follow the pictures.
-/

open scoped Topology
open Bundle CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-- The doubles of the strata of the cut region. -/
def cutPoints (len : Fin 3 → ℕ) (l : ℕ) : Fin 4 → Set (Total 7 3 l)
  | 0 => constantRelation l cutRegion
  | 1 => ∅
  | 2 => ⋃ v : GapStrand len, constantRelation l (cutStrand v)
  | 3 => ⋃ e : GapBead len, constantRelation l (cutBead e)

/-- Outside of the core the framing is that of space. -/
theorem cutFrame_of_notMem {q : Fin 3 → ℝ} (h : q ∉ cutCore) (y : Fin 7 → ℝ)
    (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) : cutFrame y q u = WithLp.toLp 2 u.2 := by
  have hw : strandWeight q = 0 := Real.smoothTransition.zero_of_nonpos (by
    have : 3 / 4 < gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := not_le.1 h
    linarith)
  ext d
  fin_cases d <;> simp [cutFrame, hw]

/-- The framing of the cut region is continuous. -/
theorem continuous_cutFrame : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) ×
    ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => cutFrame p.1.1 p.1.2 p.2 := by
  have hg : ∀ i : Fin 3, Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) ×
      ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => gapOffset (p.1.2 i) ^ 2 := fun i =>
    continuous_gapOffset_sq.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have hs : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) × ((Fin 7 → ℝ) × (Fin 3 → ℝ)) =>
      strandWeight p.1.2 := Real.smoothTransition.continuous.comp
    (continuous_const.sub (continuous_const.mul ((hg 0).add (hg 1))))
  have hb : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) × ((Fin 7 → ℝ) × (Fin 3 → ℝ)) =>
      beadWeight p.1.2 := Real.smoothTransition.continuous.comp
    (continuous_const.sub (continuous_const.mul (hg 2)))
  have hu : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) × ((Fin 7 → ℝ) × (Fin 3 → ℝ)) =>
      upperRise (p.1.1 1) := contDiff_upperRise.continuous.comp
    ((continuous_apply 1).comp (continuous_fst.comp continuous_fst))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  fin_cases d
  · exact ((continuous_const.sub hs).mul (by fun_prop)).add (hs.mul ((by fun_prop :
      Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) × ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => p.2.1 3).add
        (((by fun_prop : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) ×
          ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => p.2.1 1).add (hu.mul (by fun_prop))).mul (by fun_prop))))
  · exact ((continuous_const.sub hs).mul (by fun_prop)).add (hs.mul ((by fun_prop :
      Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) × ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => p.2.1 4).add
        (((by fun_prop : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) ×
          ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => p.2.1 1).add (hu.mul (by fun_prop))).mul (by fun_prop))))
  · exact ((continuous_const.sub (hs.mul hb)).mul (by fun_prop)).add
      ((hs.mul hb).mul (by fun_prop))

/-- The framing of a strand is continuous. -/
theorem continuous_strandRegionFrame : Continuous fun p : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) ×
    ((Fin 7 → ℝ) × (Fin 3 → ℝ)) => strandRegionFrame p.1.1 p.1.2 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun d => ?_)
  obtain rfl := Subsingleton.elim d 0
  have h := (continuous_apply 2).comp ((PiLp.continuous_ofLp 2 _).comp continuous_cutFrame)
  exact h

/-- The framing of the regular part is injective on the vertical vectors in the orthant. -/
theorem eq_zero_of_cutFrame_mem {p : Total 7 3 l} (hp : p ∈ constantRelation l cutRegion)
    (hpos : ∀ i : Fin 7, (i : ℕ) < 3 → 0 ≤ p.1 i) {u : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hu : u ∈ verticalSpace (constantRelation l cutRegion) p) (h : cutFrame p.1 p.2.1 u = 0) :
    u = 0 := by
  obtain ⟨y, q', s⟩ := p
  obtain ⟨q, hq⟩ := (eventually_mem_cutRegion_iff (p := (y, q')) hpos).self_of_nhds.1 hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  obtain ⟨ξ, rfl⟩ := (mem_verticalSpace_cutRegion_iff hpos u).1 hu
  obtain rfl := eq_zero_of_cutFrame h
  simp

/-- How the framings of bordisms follow the pictures to a standard cell, so that the cut region can
be glued in: in the core they follow the first two coordinates, near the beads all of them; over the
intervals of the last direction the direction of the strands enters the frames with the factor
one. -/
theorem exists_cutFrameMotion (len : Fin 3 → ℕ) : ∃ F : FrameMotion (Cell.standard len),
    (∀ y : SpacePoint (Cell.standard len).dim, y.1 ∈ cutCore → F.time y = 0) ∧
      (∀ y : SpacePoint (Cell.standard len).dim, gapOffset (y.1 2) ^ 2 ≤ 9 / 16 →
        F.factor y = 0) ∧
      ∀ y, (Cell.standard len).InSlab 2 y → F.factor y = 1 := by
  obtain ⟨F, hF, -⟩ := FrameMotion.exists_frameMotion
    (C := {y : SpacePoint (Cell.standard len).dim | y.1 ∈ cutCore}) (C' := ∅)
    (isClosed_cutCore.preimage continuous_fst) isClosed_empty
    (fun y hy => ⟨fun h => notMem_cutCore_of_inSlab (Or.inl h) hy,
      fun h => notMem_cutCore_of_inSlab (Or.inr h) hy⟩) fun _ h => h.elim
  have hc : Continuous fun y : SpacePoint (Cell.standard len).dim =>
      Real.smoothTransition (3 * gapOffset (y.1 2) ^ 2 - 2) := by
    have h : Continuous fun y : SpacePoint (Cell.standard len).dim => gapOffset (y.1 2) ^ 2 :=
      continuous_gapOffset_sq.comp ((continuous_apply 2).comp continuous_fst)
    have := Real.smoothTransition.continuous
    fun_prop
  let f : C(SpacePoint (Cell.standard len).dim, unitInterval) :=
    ⟨fun y => ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      hc.subtype_mk _⟩
  have h₁ : ∀ y, (Cell.standard len).InSlab 2 y → f y = 1 := fun y hy =>
    Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith [one_le_gapOffset_sq hy]))
  refine ⟨{ F with factor := f, factor_ne_zero := fun y hy => by simp [h₁ y hy] }, hF,
    fun y hy => ?_, h₁⟩
  exact Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- The empty relation. -/
theorem isPictureRelation_empty {a b : ℕ} (θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)) :
    IsPictureRelation (Cell.standard len) θ cutCore (∅ : Set (Total a 3 l)) b where
  equation _ hp := hp.elim
  bounded := by simp
  closed := isClosed_empty
  isClosed_core := isClosed_cutCore
  core _ _ h := notMem_cutCore_of_inSlab h
  constant _ hp := hp.elim

/-- The strand region of the cell is labelled. -/
theorem mem_labelledRegion {y : SpacePoint (Cell.standard len).dim}
    (h : y ∈ (Cell.standard len).tubeSpace ∨ y.1 ∉ cutCore) : y.1 ∈ labelledRegion len := by
  intro hc
  obtain ⟨⟨σ, hσ⟩, h₂⟩ := mem_tubeSpace_standard.1 (h.resolve_right (not_not.2 hc))
  exact ⟨⟨σ, hσ 0, hσ 1⟩, h₂⟩

/-- The links have no walls. -/
theorem notMem_coneGraph_one {i : Fin 3} (hi : 1 ≤ (i : ℕ))
    {G : Set ((gapDatum len).toShape.Graph i.succ l)}
    {z : (gapDatum len).toShape.Graph 1 l} :
    z ∉ (gapDatum len).toShape.coneGraph i ⟨1, Nat.lt_succ_of_le hi⟩ G := by
  rintro ⟨zS, -, zE, hE, -⟩
  fin_cases i
  · exact absurd hi (by decide)
  · exact hE
  · exact hE

/-- On the regular part the radial coordinate of the walls is one. -/
theorem apply_two_of_mem_cutGraphs {z : (gapDatum len).toShape.Graph 0 l}
    (hz : z ∈ cutGraphs len l 0) : z.1.1.1 2 = 1 := by
  obtain ⟨⟨p, u⟩, ⟨⟨hp, -⟩, hpos⟩, rfl⟩ := hz
  obtain ⟨q, hq⟩ := (eventually_mem_cutRegion_iff (p := (p.1, p.2.1)) hpos).self_of_nhds.1 hp
  have h : p.1 2 = 1 := by
    rw [← show cutPosition q = p.1 from congrArg Prod.fst hq, cutPosition_apply_two]
  exact h

/-- Outside of the core of a relation all vectors of space are vertical. -/
theorem IsPictureRelation.mem_verticalSpace_of_notMem {a b : ℕ} {J : Cell}
    {θ : Fin (l + 1) →o Fin (J.dim + 1)} {C : Set (Fin 3 → ℝ)} {E : Set (Total a 3 l)}
    (hE : IsPictureRelation J θ C E b) {p : Total a 3 l} (hp : p ∈ E) (h : p.2.1 ∉ C)
    (w : Fin 3 → ℝ) : (0, w) ∈ verticalSpace E p := by
  obtain ⟨H, hH⟩ := hE.equation p hp
  exact (hH.mem_verticalSpace_iff hp _).2 (hE.fderiv_eq_zero_of_notMem hp h hH w)

/-- The doubles of the strata are symmetric. -/
theorem isWallSymmetric_cutPoints (j : Fin 4) : IsWallSymmetric (cutPoints len l j) (3 - j) := by
  match j with
  | 0 => exact isWallSymmetric_cutRegion
  | 1 => exact fun _ h => h.elim
  | 2 =>
    intro p hp i hi
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨v, reflectPosition_mem_doubleAlong.2 hv⟩
  | 3 => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)

/-- A bead has no vertical vectors. -/
theorem eq_zero_of_mem_verticalSpace_cutBead {e : GapBead len} {p : Total 7 3 l}
    (hp : p ∈ constantRelation l (cutBead e)) {u : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hu : u ∈ verticalSpace (constantRelation l (cutBead e)) p) : u = 0 := by
  obtain ⟨y, q, s⟩ := p
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (y, q) = (0, beadPoint e) from hp)
  exact (mem_verticalSpace_cutBead_iff u).1 hu

/-- The doubles of the strata have products with pictures. -/
theorem isPictureRelation_cutPoints (j : Fin 4)
    (θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)) :
    IsPictureRelation (Cell.standard len) θ cutCore (cutPoints len l j) (7 + j) :=
  match j with
  | 0 => isPictureRelation_cutRegion θ
  | 1 => isPictureRelation_empty θ
  | 2 => .iUnion (fun v => isPictureRelation_cutStrand v) disjoint_cutStrand
    isClosed_cutCore fun _ _ => notMem_cutCore_of_inSlab
  | 3 => .iUnion (fun e => isPictureRelation_cutBead e) disjoint_cutBead
    isClosed_cutCore fun _ _ => notMem_cutCore_of_inSlab

/-- The strata are framed. -/
theorem isFramedRegion_cutGraphs (j : Fin 4) :
    IsFramedRegion (cutPoints len l j) (3 - j) (cutGraphs len l j) := by
  have θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1) := OrderHom.const _ 0
  match j with
  | 0 =>
    exact (isPictureRelation_cutRegion θ).isFramedRegion_regionGraph (j := 0) PUnit.unit
      (φ := cutFrame) continuous_cutFrame fun x hx hpos u hu h =>
        eq_zero_of_cutFrame_mem hx hpos hu h
  | 1 =>
    exact ⟨fun q => q.2.1.1.elim, continuous_iff_continuousAt.2 fun q => q.2.1.1.elim,
      fun _ hx => hx.elim, (Set.range_eq_empty_iff.2 ⟨fun q => q.2.1.1⟩).symm⟩
  | 2 =>
    exact .iUnion (fun v => (isPictureRelation_cutStrand (θ := θ) v).isFramedRegion_regionGraph
      (j := 2) v (φ := strandRegionFrame) continuous_strandRegionFrame fun x hx hpos u hu h =>
        eq_zero_of_strandRegionFrame hx (hpos 0 (by decide)) hu h)
      (fun v => (isPictureRelation_cutStrand (θ := θ) v).closed) disjoint_cutStrand
  | 3 =>
    exact .iUnion (fun e => (isPictureRelation_cutBead (θ := θ) e).isFramedRegion_regionGraph
      (j := 3) e (φ := fun _ _ => 0) continuous_const fun x hx _ u hu _ =>
        eq_zero_of_mem_verticalSpace_cutBead hx hu)
      (fun e => (isPictureRelation_cutBead (θ := θ) e).closed) disjoint_cutBead

/-- Away from the beads the height is vertical. -/
theorem height_mem_verticalSpace_cutPoints {j : Fin 4} {p : Total 7 3 l}
    (hp : p ∈ cutPoints len l j) (h : 9 / 16 < gapOffset (p.2.1 2) ^ 2) :
    (0, Pi.single 2 1) ∈ verticalSpace (cutPoints len l j) p := by
  have θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1) := OrderHom.const _ 0
  match j with
  | 0 => exact height_mem_verticalSpace_cutRegion hp h _
  | 1 => exact hp.elim
  | 2 =>
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hp
    change _ ∈ verticalSpace (⋃ v : GapStrand len, constantRelation l (cutStrand v)) p
    rw [verticalSpace_eq_of_eventually (eventually_mem_iUnion_iff (fun v =>
      (isPictureRelation_cutStrand (θ := θ) v).closed) disjoint_cutStrand hv)]
    exact height_mem_verticalSpace_cutStrand hv h _
  | 3 =>
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 hp
    have h₀ : p.2.1 2 = 4 * ((e.2 : ℕ) : ℝ) := congrFun (congrArg Prod.snd he) 2
    rw [h₀, gapOffset_four_mul] at h
    norm_num at h

/-- The beads lie in the core. -/
theorem beadPoint_mem_cutCore (e : GapBead len) : beadPoint e ∈ cutCore := by
  have h := congrFun (gapVector_beadPoint e)
  change gapVector (beadPoint e) 0 ^ 2 + gapVector (beadPoint e) 1 ^ 2 ≤ 3 / 4
  rw [h, h]
  norm_num

/-- The extension by zero vanishes where the vector does. -/
theorem extendZero_eq_zero {r : ℕ} {v : Fin r → ℝ} {p : ℕ}
    (h : ∀ i : Fin r, (i : ℕ) = p → v i = 0) : extendZero r v p = 0 := by
  rw [extendZero]
  split_ifs with hp
  exacts [h _ rfl, rfl]

/-- The strata use the coordinates that belong to their codimension. -/
theorem apply_eq_zero_of_mem_cutGraphs {j : Fin 4} {z : (gapDatum len).toShape.Graph j l}
    (hz : z ∈ cutGraphs len l j) {p : ℕ} (hp : p ∉ stratumCoords 3 (j : ℕ)) :
    z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  match j with
  | 0 => exact absurd ((lt_or_ge p 3).imp id fun h => ⟨h, one_dvd _⟩) hp
  | 1 => exact hz.elim
  | 2 =>
    obtain ⟨v, t, c, -, -, hp₁, hp₂, -⟩ := mem_cutGraphs_two_iff.1 hz
    have h : ∀ i : Fin 7, (i : ℕ) = p → ∀ x, (strandPart x).1 i = 0 := by
      rintro i rfl x
      fin_cases i
      exacts [absurd (by simp [stratumCoords]) hp, rfl, rfl, rfl, rfl, rfl,
        absurd (by simp [stratumCoords]) hp]
    rw [← congrArg Prod.fst hp₁, ← congrArg Prod.fst hp₂, (hasDerivAt_strandCurve v t).deriv]
    exact ⟨extendZero_eq_zero fun i hi => h i hi _, extendZero_eq_zero fun i hi =>
      mul_eq_zero_of_right c (h i hi _)⟩
  | 3 =>
    obtain ⟨e, hp₁, hp₂, -⟩ := mem_cutGraphs_three_iff.1 hz
    rw [← congrArg Prod.fst hp₁, ← hp₂]
    exact ⟨rfl, rfl⟩

/-- Over the labelled region the strata are products with the cones on the links, up to the radial
coordinate one. -/
theorem mem_cutGraphs_iff_mem_coneGraph (i : Fin 3) (j : Fin ((i : ℕ) + 1))
    {z : (gapDatum len).toShape.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hq : z.1.1.2.1 ∈ labelledRegion len) (hz : z.1.1.1 (radialCoord 3 i) < 1) :
    z ∈ cutGraphs len l (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
      z ∈ (gapDatum len).toShape.coneGraph i j (cutGraphs len l i.succ) :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => iff_of_false (fun h => (apply_two_of_mem_cutGraphs h ▸ hz).false)
      fun ⟨_, hS, _⟩ => hS
  | ⟨1, _⟩, ⟨0, _⟩ => mem_cutGraphs_iff_strand hz hq
  | ⟨1, _⟩, ⟨1, _⟩ => iff_of_false id (notMem_coneGraph_one le_rfl)
  | ⟨2, _⟩, ⟨0, _⟩ => mem_cutGraphs_iff_bead hz hq
  | ⟨2, _⟩, ⟨1, _⟩ => iff_of_false id (notMem_coneGraph_one one_le_two)
  | ⟨2, _⟩, ⟨2, _⟩ => mem_cutGraphs_two_iff_bead hz hq

/-- **The strand region of a standard cell, cut open along its strands and beads.** -/
def cutModel (len : Fin 3 → ℕ) : RegionModel (Cell.standard len) (gapDatum len) where
  motion := (exists_cutFrameMotion len).choose
  core := cutCore
  dim := 7
  place p := 8 * p + 10
  points := cutPoints len 0
  graph := cutGraphs len 0
  le_dim := by norm_num
  place_injective p q h := by
    have h : 8 * p + 10 = 8 * q + 10 := h
    omega
  dim_le_place p := by omega
  dvd_place p := ⟨p + 1, by omega⟩
  isPictureRelation j := isPictureRelation_cutPoints j _
  isWallSymmetric := isWallSymmetric_cutPoints
  isFramedRegion := isFramedRegion_cutGraphs
  constant j z hz h q hq := by
    match j with
    | 0 =>
      exact (isPictureRelation_cutRegion OrderHom.id).mem_regionGraph_of_notMem
        (fun y p hp q hq => LinearMap.ext fun u =>
          (cutFrame_of_notMem hp y u).trans (cutFrame_of_notMem hq y u).symm) hz h hq
    | 1 => exact hz.elim
    | 2 =>
      obtain ⟨v, t, c, -, -, hp, -⟩ := mem_cutGraphs_two_iff.1 hz
      exact absurd ((Prod.mk.inj hp).2 ▸ strandCurve_mem_cutCore v t) h
    | 3 =>
      obtain ⟨e, hp, -⟩ := mem_cutGraphs_three_iff.1 hz
      exact absurd ((Prod.mk.inj hp).2 ▸ beadPoint_mem_cutCore e) h
  adapted j p hp := by
    obtain ⟨ht, hf, -⟩ := (exists_cutFrameMotion len).choose_spec
    by_cases hc : p.2.1 ∈ cutCore
    · refine Or.inr ⟨ht _ hc, ?_⟩
      rcases le_or_gt (gapOffset (p.2.1 2) ^ 2) (9 / 16) with h | h
      · exact Or.inr (hf _ h)
      · exact Or.inl (height_mem_verticalSpace_cutPoints hp h)
    · exact Or.inl ((isPictureRelation_cutPoints j OrderHom.id).mem_verticalSpace_of_notMem hp hc)
  coords _ _ hz _ hp := apply_eq_zero_of_mem_cutGraphs hz hp
  cones i j := ⟨1, one_pos, fun _ hq hz =>
    mem_cutGraphs_iff_mem_coneGraph i j (mem_labelledRegion hq) hz⟩

end Supplements
