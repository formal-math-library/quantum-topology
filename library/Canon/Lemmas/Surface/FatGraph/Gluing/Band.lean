/-
The thickening of a blown up fat graph, with a point at infinity, as bands over the circles of its
boundary cycles and of its vertices.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Data
import Canon.Lemmas.Surface.FatGraph.Gluing.Profile
import Canon.Lemmas.Surface.FatGraph.Gluing.Sectors
import Canon.Lemmas.Surface.FatGraph.StripEnds
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Bands

The sectors along one boundary cycle, laid side by side over a line with the corners at the even
points, form a band whose level `1` is the top line and whose level `0` is the point at infinity.
The sectors round one vertex form a band whose level `1` is the top line and whose level `0` is
the vertex, or the point at infinity at a marked vertex, the circle then being the level `1 / 2`.
The bands cover the one-point compactification of the thickening of the blown up graph and meet
in the top lines only.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.cycleBand`, `Surface.FatGraph.vertexBand`: the bands.

## Main results

* `Surface.FatGraph.continuousOn_cycleBand`, `Surface.FatGraph.continuousOn_vertexBand`.
* `Surface.FatGraph.eq_of_cycleBand_eq`, `Surface.FatGraph.eq_of_vertexBand_eq`,
  `Surface.FatGraph.cycleBand_ne_vertexBand`, `Surface.FatGraph.eq_of_cycleBand_one_eq`: the bands
  overlap only as they must.
* `Surface.FatGraph.exists_band`: the bands cover.
-/

noncomputable section

open Classical Set Filter OnePoint
open scoped Topology NNReal

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- A vertex sector, continued at a marked vertex through the inner sector to infinity. -/
def vertexSector (G : FatGraph) (e : G.Dart) (v s : ℝ) : OnePoint G.blowUp.Thickening :=
  if h : e ∈ G.marked then
    if s ≤ 0 then ∞
    else if s < 1 / 2 then ↑(G.innerPt h v (1 / (2 * s) - 1)) else ↑(G.vertexPt e v s)
  else ↑(G.vertexPt e v s)

/-- The band of a boundary cycle at the place `θ` and the level `s`. -/
def cycleBand (G : FatGraph) (d : G.Dart) (θ s : ℝ) : OnePoint G.blowUp.Thickening :=
  if s ≤ 0 then ∞
  else ↑(G.cyclePt ((G.nextPerm ^ Contour.blockIndex θ) d) (θ - 2 * Contour.blockIndex θ)
    (1 / s - 1))

/-- The band of a vertex at the place `θ` and the level `s`. -/
def vertexBand (G : FatGraph) (d : G.Dart) (θ s : ℝ) : OnePoint G.blowUp.Thickening :=
  G.vertexSector ((G.σ ^ Contour.blockIndex θ) d) (θ - 2 * Contour.blockIndex θ) s

/-! ### Blocks -/

theorem zpow_zpow_apply (π : Equiv.Perm G.Dart) (k n : ℤ) (d : G.Dart) :
    (π ^ k) ((π ^ n) d) = (π ^ (k + n)) d := by
  rw [zpow_add, Equiv.Perm.mul_apply]

theorem blockIndex_add_two_mul (θ : ℝ) (n : ℤ) :
    Contour.blockIndex (θ + 2 * n) = Contour.blockIndex θ + n := by
  rw [Contour.blockIndex, Contour.blockIndex, show (θ + 2 * n + 1) / 2 = (θ + 1) / 2 + n by ring,
    Int.floor_add_intCast]

theorem cycleBand_zpow (d : G.Dart) (n : ℤ) (θ s : ℝ) :
    G.cycleBand ((G.nextPerm ^ n) d) θ s = G.cycleBand d (θ + 2 * n) s := by
  simp only [cycleBand, blockIndex_add_two_mul, zpow_zpow_apply]
  congr 3
  push_cast
  ring

theorem vertexBand_zpow (d : G.Dart) (n : ℤ) (θ s : ℝ) :
    G.vertexBand ((G.σ ^ n) d) θ s = G.vertexBand d (θ + 2 * n) s := by
  simp only [vertexBand, blockIndex_add_two_mul, zpow_zpow_apply]
  congr 1
  push_cast
  ring

theorem vertexSector_σ (e : G.Dart) (s : ℝ) :
    G.vertexSector (G.σ e) (-1) s = G.vertexSector e 1 s := by
  by_cases h : e ∈ G.marked
  · simp only [vertexSector, dif_pos h, dif_pos ((G.σ_mem_marked e).2 h), innerPt_σ h, vertexPt_σ]
  · simp only [vertexSector, dif_neg h, dif_neg (mt (G.σ_mem_marked e).1 h), vertexPt_σ]

theorem cycleBand_eq {d : G.Dart} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    G.cycleBand d (2 * k + v) s =
      if s ≤ 0 then ∞ else ↑(G.cyclePt ((G.nextPerm ^ k) d) v (1 / s - 1)) := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · have e : (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + -1 := by push_cast; ring
    rw [cycleBand, e, Contour.blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left,
      add_comm k, zpow_one_add, Equiv.Perm.mul_apply]
    split_ifs
    · rfl
    · exact congrArg OnePoint.some (cyclePt_next ((G.nextPerm ^ k) d) _)
  · rw [cycleBand, Contour.blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

theorem vertexBand_eq {d : G.Dart} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    G.vertexBand d (2 * k + v) s = G.vertexSector ((G.σ ^ k) d) v s := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · have e : (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + -1 := by push_cast; ring
    rw [vertexBand, e, Contour.blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left,
      add_comm k, zpow_one_add, Equiv.Perm.mul_apply, vertexSector_σ]
  · rw [vertexBand, Contour.blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

theorem cycleBand_of_mem {v : ℝ} (e : G.Dart) (hv : v ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    G.cycleBand e v s = if s ≤ 0 then ∞ else ↑(G.cyclePt e v (1 / s - 1)) := by
  simpa using cycleBand_eq (d := e) (k := 0) hv s

theorem vertexBand_of_mem {v : ℝ} (e : G.Dart) (hv : v ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    G.vertexBand e v s = G.vertexSector e v s := by
  simpa using vertexBand_eq (d := e) (k := 0) hv s

theorem vertexSector_one (e : G.Dart) (v : ℝ) :
    G.vertexSector e v 1 = ↑(G.vertexPt e v 1) := by
  unfold vertexSector
  split_ifs <;> first | rfl | norm_num at *

/-- The bands meet in the top lines. -/
theorem cycleBand_one {v : ℝ} (e : G.Dart) (hv : v ∈ Icc (-1 : ℝ) 1) :
    G.cycleBand e v 1 = G.vertexBand e v 1 := by
  rw [cycleBand_of_mem e hv, vertexBand_of_mem e hv, if_neg (by norm_num), vertexSector_one]
  norm_num [cyclePt_zero]

theorem cycleBand_eq_infty_iff {d : G.Dart} {θ s : ℝ} (hs : 0 ≤ s) :
    G.cycleBand d θ s = ∞ ↔ s = 0 := by
  unfold cycleBand
  split_ifs with h
  · simp [le_antisymm h hs]
  · simp only [coe_ne_infty, false_iff]
    exact fun e => h e.le

theorem vertexBand_eq_infty_iff {d : G.Dart} {θ s : ℝ} (hs : 0 ≤ s) :
    G.vertexBand d θ s = ∞ ↔ s = 0 ∧ d ∈ G.marked := by
  have hd : (G.σ ^ Contour.blockIndex θ) d ∈ G.marked ↔ d ∈ G.marked :=
    (SameVertex.mem_marked (a := d) ⟨_, rfl⟩).symm
  unfold vertexBand vertexSector
  split_ifs with h h1 h2
  · simp [le_antisymm h1 hs, hd.1 h]
  · simp only [coe_ne_infty, false_iff]
    exact fun e => h1 e.1.le
  · simp only [coe_ne_infty, false_iff]
    exact fun e => h1 e.1.le
  · simp only [coe_ne_infty, false_iff]
    exact fun e => h (hd.2 e.2)

/-- An unmarked vertex is one point. -/
theorem vertexPt_zero_eq {e : G.Dart} (h : e ∉ G.marked) (v : ℝ) :
    G.vertexPt e v 0 = G.vertexPt e 0 0 := by
  simp only [vertexPt, dif_neg h, mul_zero, zero_div]
  by_cases hv : 0 ≤ v
  · simp only [halfPt, if_pos hv, le_refl, if_true]
  · rw [halfPt, if_neg hv, ← halfPt_zero e rfl le_rfl 0 h]

theorem vertexBand_zero_eq {d : G.Dart} (hd : d ∉ G.marked) (θ : ℝ) :
    G.vertexBand d θ 0 = ↑(G.vertexPt d 0 0) := by
  have hm : ∀ k : ℤ, (G.σ ^ k) d ∉ G.marked := fun k h =>
    hd ((SameVertex.mem_marked (a := d) ⟨k, rfl⟩).2 h)
  have hblock : ∀ (k : ℤ) (v : ℝ), v ∈ Icc (-1 : ℝ) 1 →
      G.vertexBand d (2 * k + v) 0 = G.vertexBand d (2 * k) 0 := fun k v hv => by
    rw [vertexBand_eq hv, ← add_zero (2 * (k : ℝ)),
      vertexBand_eq ⟨by norm_num, zero_le_one⟩, vertexSector, dif_neg (hm k), vertexSector,
      dif_neg (hm k), vertexPt_zero_eq (hm k)]
  have hstep : ∀ k : ℤ, G.vertexBand d (2 * (k + 1 : ℤ)) 0 = G.vertexBand d (2 * k) 0 :=
    fun k => by
      rw [← hblock k 1 ⟨by norm_num, le_rfl⟩, ← hblock (k + 1) (-1) ⟨le_rfl, by norm_num⟩]
      congr 1
      push_cast
      ring
  have hcorner : ∀ k : ℤ, G.vertexBand d (2 * k) 0 = ↑(G.vertexPt d 0 0) := fun k => by
    induction k using Int.induction_on with
    | zero =>
      rw [Int.cast_zero, mul_zero, vertexBand_of_mem d ⟨by norm_num, zero_le_one⟩,
        vertexSector, dif_neg hd]
    | succ i ih => rw [hstep, ih]
    | pred i ih => rw [← ih, ← hstep (-(i : ℤ) - 1), sub_add_cancel]
  obtain ⟨h1, h2⟩ := Contour.blockIndex_spec θ
  rw [← hcorner (Contour.blockIndex θ), ← hblock (Contour.blockIndex θ) _ ⟨h1, h2.le⟩,
    add_sub_cancel]

/-! ### Continuity -/

theorem height_stripPt (x : G.Dart) (t y : ℝ) : G.height (G.stripPt x t y) = y.toNNReal := rfl

theorem le_height_cyclePt (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (r : ℝ) :
    r ≤ (G.blowUp.height (G.cyclePt e v r) : ℝ) := by
  have hv1 := abs_le.2 hv
  unfold cyclePt halfPt
  split_ifs <;> rw [height_stripPt, Real.coe_toNNReal'] <;>
    exact le_trans (by linarith) (le_max_left _ _)

theorem le_height_innerPt {e : G.Dart} (h : e ∈ G.marked) (v r : ℝ) :
    r ≤ (G.blowUp.height (G.innerPt h v r) : ℝ) := by
  rw [innerPt, height_stripPt, Real.coe_toNNReal']
  exact le_max_left _ _

/-- A family of sectors which climbs with `r` goes to infinity at the level `0`. -/
theorem continuousOn_end {g : ℝ → ℝ → G.blowUp.Thickening}
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (hh : ∀ v ∈ Icc (-1 : ℝ) 1, ∀ r, r ≤ (G.blowUp.height (g v r) : ℝ)) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun p : ℝ × ℝ => if p.2 ≤ 0 then (∞ : OnePoint G.blowUp.Thickening)
      else ↑(g p.1 (c / p.2 - 1))) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 c) := by
  intro p hp
  rcases hp.2.1.eq_or_lt with h0 | h0
  · rw [ContinuousWithinAt, if_pos h0.ge, hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := (hK.image G.blowUp.height.continuous).bddAbove
    have hlim : Tendsto Prod.snd (𝓝[Icc (-1 : ℝ) 1 ×ˢ Icc 0 c] p) (𝓝 (0 : ℝ)) :=
      (continuous_snd.continuousWithinAt (s := Icc (-1 : ℝ) 1 ×ˢ Icc 0 c) (x := p)).tendsto.trans
        (le_of_eq (congrArg 𝓝 h0.symm))
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds
      (show (0 : ℝ) < c / (R + 1) from div_pos hc (by positivity)))] with q hq hlt
    split_ifs with hq0
    · exact .inr rfl
    refine .inl ⟨_, fun hmem => ?_, rfl⟩
    have h1 := (hh q.1 hq.1 (c / q.2 - 1)).trans (NNReal.coe_le_coe.2 (hR ⟨_, hmem, rfl⟩))
    have h2 : (R : ℝ) + 1 < c / q.2 := by
      rw [lt_div_iff₀ (not_le.1 hq0)]
      rw [lt_div_iff₀ (by positivity)] at hlt
      linarith
    linarith
  · refine ContinuousAt.continuousWithinAt ?_
    have hd : ContinuousAt (fun q : ℝ × ℝ => (q.1, c / q.2 - 1)) p :=
      continuousAt_fst.prodMk ((continuousAt_const.div continuousAt_snd h0.ne').sub
        continuousAt_const)
    exact ((continuous_coe.comp hg).continuousAt.comp hd).congr
      ((continuousAt_snd.eventually (lt_mem_nhds h0)).mono fun q hq =>
        (if_neg (not_le.2 hq)).symm)

theorem continuousOn_vertexSector (e : G.Dart) :
    ContinuousOn (fun p : ℝ × ℝ => G.vertexSector e p.1 p.2) (Icc (-1 : ℝ) 1 ×ˢ Icc 0 1) := by
  have hV : Continuous fun p : ℝ × ℝ => (G.vertexPt e p.1 p.2 : OnePoint G.blowUp.Thickening) :=
    continuous_coe.comp (G.continuous_vertexPt e)
  by_cases he : e ∈ G.marked
  · rw [← Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
      prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · refine (continuousOn_end (continuous_innerPt he) (fun v _ r => le_height_innerPt he v r)
        one_half_pos).congr fun p hp => ?_
      simp only [vertexSector, dif_pos he, div_div]
      rcases hp.2.2.eq_or_lt with hs | hs
      · norm_num [hs, innerPt_zero he hp.1]
      · simp only [if_pos hs]
    · refine hV.continuousOn.congr fun p hp => ?_
      simp only [vertexSector, dif_pos he, if_neg (not_lt.2 hp.2.1)]
      rw [if_neg (by linarith [hp.2.1])]
  · simp only [vertexSector, dif_neg he]
    exact hV.continuousOn

/-- Continuity on a strip from continuity on the blocks. -/
theorem continuousOn_of_blocks {X : Type*} [TopologicalSpace X] {f : ℝ × ℝ → X} {S : Set ℝ}
    (hS : IsClosed S) (h : ∀ k : ℤ, ContinuousOn f (Icc (2 * k - 1 : ℝ) (2 * k + 1) ×ˢ S)) :
    ContinuousOn f (univ ×ˢ S) := by
  have hmem : ∀ (k : ℤ) (p : ℝ × ℝ), p ∈ Icc (2 * k - 1 : ℝ) (2 * k + 1) ×ˢ S ↔
      (p.1 + 1) / 2 ∈ Icc (k : ℝ) (k + 1) ∧ p.2 ∈ S := fun k p => by
    simp only [mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨a, b⟩, c⟩ <;> exact ⟨⟨by linarith, by linarith⟩, c⟩
  have hfin : LocallyFinite fun k : ℤ => Icc (2 * k - 1 : ℝ) (2 * k + 1) ×ˢ S :=
    (locallyFinite_unit_slabs.preimage_continuous
      (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + 1) / 2)).subset fun k p hp =>
        ((hmem k p).1 hp).1
  refine (hfin.continuousOn_iUnion (fun k => isClosed_Icc.prod hS) h).mono fun p hp =>
    mem_iUnion.2 ⟨⌊(p.1 + 1) / 2⌋, (hmem _ p).2 ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
      hp.2⟩⟩

theorem continuousOn_cycleBand (d : G.Dart) :
    ContinuousOn (fun p : ℝ × ℝ => G.cycleBand d p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine continuousOn_of_blocks isClosed_Icc fun k => ?_
  refine ((continuousOn_end (G.continuous_cyclePt ((G.nextPerm ^ k) d))
    (fun v hv r => le_height_cyclePt _ hv r) one_pos).comp
    (f := fun p : ℝ × ℝ => (p.1 - 2 * k, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
  have := cycleBand_eq (d := d) (k := k) (v := p.1 - 2 * k)
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2
  rwa [add_sub_cancel] at this

theorem continuousOn_vertexBand (d : G.Dart) :
    ContinuousOn (fun p : ℝ × ℝ => G.vertexBand d p.1 p.2) (univ ×ˢ Icc 0 1) := by
  refine continuousOn_of_blocks isClosed_Icc fun k => ?_
  refine ((continuousOn_vertexSector ((G.σ ^ k) d)).comp
    (f := fun p : ℝ × ℝ => (p.1 - 2 * k, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => ?_
  have := vertexBand_eq (d := d) (k := k) (v := p.1 - 2 * k)
    ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2
  rwa [add_sub_cancel] at this

/-! ### Overlaps -/

/-- The places of a band which are the place `θ` of `d`. -/
def bandLifts (π : Equiv.Perm G.Dart) (d : G.Dart) (θ : ℝ) : Set (G.Dart × ℝ) :=
  {p | ∃ n : ℤ, (π ^ n) p.1 = d ∧ p.2 = θ + 2 * n}

theorem bandLifts_zpow (π : Equiv.Perm G.Dart) (d : G.Dart) (n : ℤ) (θ : ℝ) :
    bandLifts π ((π ^ n) d) θ = bandLifts π d (θ + 2 * n) := by
  ext ⟨a, x⟩
  refine ⟨fun ⟨m, h1, h2⟩ => ⟨m - n, ?_, ?_⟩, fun ⟨m, h1, h2⟩ => ⟨n + m, ?_, ?_⟩⟩
  · rw [show m - n = -n + m by ring, ← zpow_zpow_apply, h1, zpow_zpow_apply, neg_add_cancel,
      zpow_zero, Equiv.Perm.one_apply]
  · dsimp only at h2 ⊢
    push_cast
    linarith
  · rw [← zpow_zpow_apply, h1]
  · dsimp only at h2 ⊢
    push_cast
    linarith

theorem mem_bandLifts_self (π : Equiv.Perm G.Dart) (d : G.Dart) (θ : ℝ) :
    (d, θ) ∈ bandLifts π d θ :=
  ⟨0, by simp⟩

theorem bandLifts_next (π : Equiv.Perm G.Dart) (e : G.Dart) :
    bandLifts π (π e) (-1) = bandLifts π e 1 := by
  have := bandLifts_zpow π e 1 (-1)
  rw [zpow_one] at this
  rw [this]
  norm_num

/-- A place of the top line, none at its middles of edges. -/
def topSpot (G : FatGraph) (e : G.Dart) (v : ℝ) : Set (G.Dart × ℝ) :=
  if |v| < 1 then {(e, v)} else ∅

/-- The level of a point and all its places at this level. -/
theorem exists_bandFun (G : FatGraph) :
    ∃ φ : OnePoint G.blowUp.Thickening → ℝ × Set (G.Dart × ℝ),
      (∀ d θ s, s ∈ Ioo (0 : ℝ) 1 →
        φ (G.cycleBand d θ s) = (1 / s, bandLifts G.nextPerm d θ)) ∧
      (∀ d θ s, s ∈ Ioo (0 : ℝ) 1 → φ (G.vertexBand d θ s) = (s, bandLifts G.σ d θ)) ∧
      (∀ d θ s, s ∈ Icc (0 : ℝ) 1 → (φ (G.vertexBand d θ s)).1 = s) ∧
      (∀ d v, |v| < 1 → φ (G.cycleBand d v 1) = (1, {(d, v)})) ∧
      ∀ d, d ∉ G.marked → φ (G.vertexBand d 0 0) = (0, {p | G.SameVertex d p.1}) := by
  let C : G.Dart → ℝ → ℝ → ℝ × Set (G.Dart × ℝ) := fun e v r =>
    (1 + r, if r = 0 then G.topSpot e v else bandLifts G.nextPerm e v)
  let V : G.Dart → ℝ → ℝ → ℝ × Set (G.Dart × ℝ) := fun e v s =>
    (s, if s = 1 then G.topSpot e v
      else if s = 0 ∧ e ∉ G.marked then {p | G.SameVertex e p.1} else bandLifts G.σ e v)
  let J : G.Dart → ℝ → ℝ → ℝ × Set (G.Dart × ℝ) := fun e v r =>
    (1 / (2 * (r + 1)), bandLifts G.σ e v)
  have hnext : ∀ e, G.next e = G.nextPerm e := fun _ => rfl
  have hVσ : ∀ e, {p : G.Dart × ℝ | G.SameVertex (G.σ e) p.1} = {p | G.SameVertex e p.1} :=
    fun e => by
      have h : G.SameVertex e (G.σ e) := ⟨1, by simp⟩
      ext p
      exact ⟨fun hp => h.trans hp, fun hp => h.symm.trans hp⟩
  have hC : IsSectorFun C V J := by
    refine ⟨fun e r _ => ?_, fun e s _ => ?_, fun e he r _ => ?_, fun e v _ => ?_,
      fun e he v _ => ?_, fun e he v _ => ?_⟩
    · simp only [C, topSpot, abs_neg, abs_one, lt_irrefl, if_false, hnext, bandLifts_next]
    · simp only [V, topSpot, abs_neg, abs_one, lt_irrefl, if_false, G.σ_mem_marked, hVσ,
        bandLifts_next]
    · simp only [J, bandLifts_next]
    · simp [C, V]
    · norm_num [J, V, he]
    · simp [V, he]
  obtain ⟨φ, hφC, hφV, hφJ⟩ := exists_extend_sectors hC
  let Φ : OnePoint G.blowUp.Thickening → ℝ × Set (G.Dart × ℝ) := fun x => x.elim (0, ∅) φ
  have hv : ∀ θ : ℝ, θ - 2 * Contour.blockIndex θ ∈ Icc (-1 : ℝ) 1 := fun θ =>
    Ico_subset_Icc_self (Contour.blockIndex_spec θ)
  have hmark : ∀ (d : G.Dart) (k : ℤ), (G.σ ^ k) d ∈ G.marked ↔ d ∈ G.marked := fun d k =>
    (SameVertex.mem_marked (a := d) ⟨k, rfl⟩).symm
  have hsec : ∀ e, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (e ∈ G.marked → s ≠ 0) →
      Φ (G.vertexSector e v s) = V e v s := by
    intro e v hv s hs hne
    unfold vertexSector
    split_ifs with he h0 h2
    · exact absurd (le_antisymm h0 hs.1) (hne he)
    · have hs0 : 0 < s := not_le.1 h0
      have hr : 0 ≤ 1 / (2 * s) - 1 := by
        rw [sub_nonneg, one_le_div (by positivity)]
        linarith
      change φ _ = _
      rw [hφJ e he v hv _ hr]
      simp only [J, V, sub_add_cancel, he, not_true_eq_false, and_false, if_false,
        if_neg (by linarith : s ≠ 1)]
      congr 1
      field_simp
    · exact hφV e v hv s hs fun _ => not_lt.1 h2
    · exact hφV e v hv s hs fun h => absurd h he
  refine ⟨Φ, fun d θ s hs => ?_, fun d θ s hs => ?_, fun d θ s hs => ?_, fun d v hv1 => ?_,
    fun d hd => ?_⟩
  · have hr : 0 < 1 / s - 1 := by
      rw [sub_pos, lt_div_iff₀ hs.1, one_mul]
      exact hs.2
    rw [cycleBand, if_neg (not_le.2 hs.1)]
    change φ _ = _
    rw [hφC _ _ (hv θ) _ hr.le]
    simp only [C, add_sub_cancel, if_neg hr.ne', bandLifts_zpow, sub_add_cancel]
  · rw [vertexBand, hsec _ _ (hv θ) _ (Ioo_subset_Icc_self hs) fun _ => hs.1.ne']
    simp only [V, if_neg hs.2.ne, hs.1.ne', false_and, if_false, bandLifts_zpow, sub_add_cancel]
  · by_cases h : s = 0 ∧ d ∈ G.marked
    · rw [(vertexBand_eq_infty_iff hs.1).2 h, h.1]
      rfl
    · rw [vertexBand, hsec _ _ (hv θ) s hs fun he h0 => h ⟨h0, (hmark d _).1 he⟩]
  · have hv2 : v ∈ Icc (-1 : ℝ) 1 := abs_le.1 hv1.le
    rw [cycleBand_of_mem d hv2, if_neg (by norm_num)]
    change φ _ = _
    rw [hφC d v hv2 _ (by norm_num)]
    simp [C, topSpot, hv1]
  · rw [vertexBand_of_mem d ⟨by norm_num, zero_le_one⟩,
      hsec d 0 ⟨by norm_num, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ fun h => absurd h hd]
    simp [V, hd]

/-- A point of a band knows its level. -/
theorem level_eq_of_vertexBand_eq {d d' : G.Dart} {θ θ' s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : G.vertexBand d θ s = G.vertexBand d' θ' s') : s = s' := by
  obtain ⟨φ, -, -, hl, -, -⟩ := G.exists_bandFun
  rw [← hl d θ s hs, h, hl d' θ' s' hs']

theorem cycleBand_ne_vertexBand {d d' : G.Dart} {θ θ' s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) : G.cycleBand d θ s ≠ G.vertexBand d' θ' s' := by
  obtain ⟨φ, hc, -, hl, -, -⟩ := G.exists_bandFun
  intro h
  have h1 : 1 / s = s' := by rw [← hl d' θ' s' hs', ← h, hc d θ s hs]
  have h2 : 1 < 1 / s := by rw [lt_div_iff₀ hs.1, one_mul]; exact hs.2
  linarith [hs'.2]

theorem level_eq_of_cycleBand_eq {d d' : G.Dart} {θ θ' s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : G.cycleBand d θ s = G.cycleBand d' θ' s') : s = s' := by
  have top : ∀ d θ, ∃ e v, G.cycleBand d θ 1 = G.vertexBand e v 1 := fun d θ => by
    obtain ⟨h1, h2⟩ := Contour.blockIndex_spec θ
    refine ⟨(G.nextPerm ^ Contour.blockIndex θ) d, θ - 2 * Contour.blockIndex θ, ?_⟩
    rw [← cycleBand_one _ ⟨h1, h2.le⟩, cycleBand_zpow, sub_add_cancel]
  rcases hs.1.eq_or_lt with rfl | h0
  · exact ((cycleBand_eq_infty_iff hs'.1).1 (h ▸ (cycleBand_eq_infty_iff le_rfl).2 rfl)).symm
  have h0' : 0 < s' := hs'.1.lt_of_ne fun e =>
    h0.ne' ((cycleBand_eq_infty_iff h0.le).1 (h.trans ((cycleBand_eq_infty_iff hs'.1).2 e.symm)))
  rcases hs.2.eq_or_lt with rfl | h1 <;> rcases hs'.2.eq_or_lt with rfl | h1'
  · rfl
  · obtain ⟨e, v, he⟩ := top d θ
    exact absurd (h.symm.trans he)
      (cycleBand_ne_vertexBand ⟨h0', h1'⟩ ⟨zero_le_one, le_rfl⟩)
  · obtain ⟨e, v, he⟩ := top d' θ'
    exact absurd (h.trans he) (cycleBand_ne_vertexBand ⟨h0, h1⟩ ⟨zero_le_one, le_rfl⟩)
  · obtain ⟨φ, hc, -, -, -, -⟩ := G.exists_bandFun
    simpa using congrArg Prod.fst
      ((hc d θ s ⟨h0, h1⟩).symm.trans ((congrArg φ h).trans (hc d' θ' s' ⟨h0', h1'⟩)))

theorem eq_of_cycleBand_eq {d d' : G.Dart} {θ θ' s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : G.cycleBand d θ s = G.cycleBand d' θ' s') :
    s = s' ∧ ∃ n : ℤ, (G.nextPerm ^ n) d = d' ∧ θ = θ' + 2 * n := by
  obtain ⟨φ, hc, -, -, -, -⟩ := G.exists_bandFun
  have := (hc d θ s hs).symm.trans ((congrArg φ h).trans (hc d' θ' s' hs'))
  rw [Prod.mk.injEq] at this
  exact ⟨by simpa using this.1, (this.2 ▸ mem_bandLifts_self G.nextPerm d θ :)⟩

theorem eq_of_vertexBand_eq {d d' : G.Dart} {θ θ' s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : G.vertexBand d θ s = G.vertexBand d' θ' s') :
    s = s' ∧ ∃ n : ℤ, (G.σ ^ n) d = d' ∧ θ = θ' + 2 * n := by
  obtain ⟨φ, -, hv, -, -, -⟩ := G.exists_bandFun
  have := (hv d θ s hs).symm.trans ((congrArg φ h).trans (hv d' θ' s' hs'))
  rw [Prod.mk.injEq] at this
  exact ⟨this.1, (this.2 ▸ mem_bandLifts_self G.σ d θ :)⟩

/-- The open halves of the top lines at the corners are disjoint. -/
theorem eq_of_cycleBand_one_eq {e e' : G.Dart} {v v' : ℝ} (hv : |v| < 1) (hv' : |v'| < 1)
    (h : G.cycleBand e v 1 = G.cycleBand e' v' 1) : e = e' ∧ v = v' := by
  obtain ⟨φ, -, -, -, ht, -⟩ := G.exists_bandFun
  have := (ht e v hv).symm.trans ((congrArg φ h).trans (ht e' v' hv'))
  simpa using this

/-- The bands cover. -/
theorem exists_band (x : OnePoint G.blowUp.Thickening) :
    x = ∞ ∨ ∃ e, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      G.cycleBand e v s = x ∨ G.vertexBand e v s = x := by
  induction x using OnePoint.rec with
  | infty => exact .inl rfl
  | coe z =>
    right
    rcases G.exists_sector z with ⟨e, v, hv, r, hr, rfl⟩ | ⟨e, v, hv, s, hs, hse, rfl⟩ |
      ⟨e, he, v, hv, r, hr, rfl⟩
    · refine ⟨e, v, hv, 1 / (1 + r), ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩,
        .inl ?_⟩
      rw [cycleBand_of_mem e hv, if_neg (not_le.2 (by positivity))]
      simp
    · refine ⟨e, v, hv, s, hs, .inr ?_⟩
      rw [vertexBand_of_mem e hv, vertexSector]
      split_ifs with he h0 h2
      · linarith [hse he]
      · linarith [hse he]
      · rfl
      · rfl
    · have hpos : 0 < 1 / (2 * (1 + r)) := by positivity
      refine ⟨e, v, hv, 1 / (2 * (1 + r)), ⟨hpos.le,
        (div_le_one (by linarith)).2 (by linarith)⟩, .inr ?_⟩
      rw [vertexBand_of_mem e hv, vertexSector, dif_pos he, if_neg (not_le.2 hpos)]
      rcases hr.eq_or_lt with rfl | hr0
      · norm_num [innerPt_zero he hv]
      · rw [if_pos ((div_lt_div_iff₀ (by linarith) two_pos).2 (by linarith))]
        congr 2
        field_simp
        ring

end FatGraph

end Surface

end
