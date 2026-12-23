/-
The star with twisted leaves is a special Y-graph.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Links5.Proofs.TwistedStar.CoreDisc
import Canon.Lemmas.Published5.SpecialYGraph.Ribbon
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.Star
import Canon.Published5.SpecialYGraph

/-!
# The star with twisted leaves as a special Y-graph

The star `Canon.PoincareStar.twistedStar` is given by box charts, in which each leaf carries one
twist.  Over star charts it is an official graph clasper, and its three leaves are special, of
framing `-1`.

## Main definitions and results

* `Links5.TwistedStar.specialStar`: the official graph clasper.
* `Links5.TwistedStar.isSpecialYGraph_specialStar`: it is a special Y-graph.
* `Links5.TwistedStar.exists_isCarriedLink`: its framed link is that of the star.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Links5.TwistedStar

open Canon.UnknotTube (V)
open Canon.Clasper (Constituent)
open Canon.ClasperModels (starChart starChart_succ starLinear det_comp_pos det_nodeTurn_pos)
open Canon.PoincareStar
open Clasper Clasper.ModelBridge Published5.SpecialLeaf

/-! ### The clasper -/

/-- The star with twisted leaves, for the orientation of Euclidean space. -/
def spaceStar : Canon.GraphClasper (Manifold.Orientation.euclidean 3).toOther where
  numConstituents := twistedStar.numConstituents
  numEdges := twistedStar.numEdges
  kind := twistedStar.kind
  endEquiv := twistedStar.endEquiv
  constituentChart := twistedStar.constituentChart
  edgeChart := twistedStar.edgeChart
  constituentChart_isPositiveEmbeddingOn v := by
    rw [Manifold.Orientation.toOther_euclidean]
    exact twistedStar.constituentChart_isPositiveEmbeddingOn v
  edgeChart_isPositiveEmbeddingOn e := by
    rw [Manifold.Orientation.toOther_euclidean]
    exact twistedStar.edgeChart_isPositiveEmbeddingOn e
  constituents_disjoint := twistedStar.constituents_disjoint
  edges_disjoint := twistedStar.edges_disjoint
  joined := twistedStar.joined
  inter_subset := twistedStar.inter_subset

/-- The constituents of the star: the three leaves and the node. -/
def starIndex : Fin 3 ⊕ Fin 0 ⊕ Fin 1 ≃ Fin spaceStar.numConstituents where
  toFun := Sum.elim (fun l => l.succ) (Sum.elim Fin.elim0 fun _ => (0 : Fin 4))
  invFun v := Fin.cases (motive := fun _ : Fin 4 => Fin 3 ⊕ Fin 0 ⊕ Fin 1) (.inr (.inr 0)) .inl v
  left_inv := by
    rintro (l | d | v)
    · rfl
    · exact d.elim0
    · rw [Subsingleton.elim v 0]; rfl
  right_inv v := by
    induction (v : Fin 4) using Fin.cases <;> rfl

theorem kind_starIndex (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) : spaceStar.kind (starIndex c) = kindOf c := by
  rcases c with l | d | v
  · rfl
  · exact d.elim0
  · rfl

/-- The star with twisted leaves over star charts. -/
def specialStar : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set V) :=
  backModel.clasper spaceStar starIndex kind_starIndex

/-! ### The coordinates about a core -/

theorem contDiff_coreFrame : ContDiff ℝ ∞ coreFrame :=
  (contDiff_endBack.comp contDiff_spread).comp (planeChart.symm.contDiff.comp
    (contDiff_rayMap (contDiff_rayFactor fun _ he => contDiffAt_coreDist he)))

theorem injective_coreFrame : Injective coreFrame :=
  (injective_endBack.comp injective_spread).comp (planeChart.symm.injective.comp
    (injective_rayMap (rayFactor_pos fun _ he => coreDist_ge he)
      fun _ hζ => monotoneOn_rayFactor (fun _ he => coreDist_ge he) hζ))

theorem hasFDerivAt_starChart (v : Fin 4) (p : V) :
    HasFDerivAt (starChart v) (starLinear v : V →L[ℝ] V) p :=
  (starLinear v).hasFDerivAt.const_add _

theorem posDerivAt_starChart (l : Fin 3) (p : V) : PosDerivAt (starChart l.succ) p := by
  refine ⟨_, hasFDerivAt_starChart _ p, ?_⟩
  have h : 0 < Matrix.det (Matrix.of fun i k =>
      starLinear l.succ (EuclideanSpace.single k (1 : ℝ)) i) := by
    simp only [starLinear, Fin.cons_succ]
    exact det_comp_pos (det_nodeTurn_pos l)
      (by simp [Matrix.det_fin_three, Canon.ClasperCharts.flipLinear_apply])
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  convert h
  ext i k
  simp [LinearMap.toMatrix_apply]

/-- The coordinates of space about the core of the leaf `l`. -/
def leafSpace (l : Fin 3) (p : ℝ × ℂ) : V := starChart l.succ (coreFrame p)

theorem contDiff_leafSpace (l : Fin 3) : ContDiff ℝ ∞ (leafSpace l) :=
  (contDiff_const.add (starLinear l.succ).contDiff).comp contDiff_coreFrame

theorem injective_leafSpace (l : Fin 3) : Injective (leafSpace l) := fun _ _ h =>
  injective_coreFrame ((starLinear l.succ).injective (add_left_cancel h))

theorem preserves_leafSpace (l : Fin 3) :
    stdOr.Preserves (Manifold.Orientation.euclidean 3) (leafSpace l) := fun p => by
  have h1 : ContDiff ℝ ∞ (rayMap (rayFactor coreDist)) :=
    contDiff_rayMap (contDiff_rayFactor fun _ he => contDiffAt_coreDist he)
  have h2 : stdOr.PreservesAt (Manifold.Orientation.euclidean 3)
      ((starChart l.succ ∘ leafFrame) ∘ planeChart.symm) (rayMap (rayFactor coreDist) p) :=
    preservesAt_comp_planeChart_symm (g := starChart l.succ ∘ leafFrame)
      (PosDerivAt.comp (posDerivAt_starChart l _)
        (PosDerivAt.comp (g := endBack) (f := spread) (posDerivAt_endBack _) (posDerivAt_spread _)))
  have h3 : ContDiff ℝ ∞ ((starChart l.succ ∘ leafFrame) ∘ planeChart.symm) :=
    ((contDiff_const.add (starLinear l.succ).contDiff).comp
      (contDiff_endBack.comp contDiff_spread)).comp planeChart.symm.contDiff
  exact h2.comp (preserves_rayMap (contDiff_rayFactor fun _ he => contDiffAt_coreDist he)
    (rayFactor_pos fun _ he => coreDist_ge he)
      (fun _ hζ => monotoneOn_rayFactor (fun _ he => coreDist_ge he) hζ) p)
    (h3.contMDiff.mdifferentiable (by simp) _) (h1.contMDiff.mdifferentiable (by simp) _)

/-! ### The pieces -/

/-- The star charts of the official clasper. -/
def officialChart : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → ℝ × ℂ → V :=
  backModel.starChart spaceStar starIndex

/-- On the plane of a leaf the star chart is the chart of the twisted leaf. -/
theorem officialChart_leaf (l : Fin 3) {ζ : ℂ} (h : ζ.re < 103 / 50)
    (h' : ((0 : ℝ), ζ) ∈ leafDomain) : officialChart (.inl l) (0, ζ) =
      starChart l.succ (twist (1 : ℤ) (leafBack (planeChart.symm (0, ζ)))) := by
  have hb : ((0 : ℝ), ζ) ∈ backModel.body (spaceStar.kind l.succ) := by
    refine ⟨h', fun j hj => ?_⟩
    obtain rfl : j = 0 := hj.resolve_left (by rintro ⟨⟩)
    rwa [slotRotInv_zero']
  refine (backModel.chart_of_mem (P := spaceStar) hb).trans ?_
  exact twistedChart_succ l _

theorem stdAnnulus_subset_leafDomain : stdAnnulus ⊆ leafDomain := by
  rintro ⟨h, ζ⟩ ⟨⟨h0, h1, -⟩, h2⟩
  obtain rfl : h = 0 := h0
  exact ⟨Or.inl ⟨by norm_num, by linarith⟩, by linarith⟩

/-- The plane of the official annulus near the core, in the coordinates about the core. -/
theorem officialChart_planePlace (l : Fin 3) {ζ : ℂ} (hζ : 4 / 5 ≤ ‖ζ‖)
    (h : slotPlace ζ.re < 103 / 50) (h' : ((0 : ℝ), planePlace ζ) ∈ leafDomain) :
    officialChart (.inl l) (0, planePlace ζ) =
      starChart l.succ (twist (1 : ℤ) (leafFrame (planeChart.symm (0, ζ)))) := by
  rw [officialChart_leaf l h h', leafFrame_eq_leafBack (le_slotPlace_sq_add hζ)]

/-- The ribbon about the core lies in the leaf. -/
theorem leafSpace_coreRibbon_mem (l : Fin 3) {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    leafSpace l (roundTube (t, coreRibbon (Complex.exp (t * Complex.I)) * s)) ∈
      specialStar.leaf l := by
  obtain ⟨h1, h2⟩ := planePlace_coreRay_mem (Complex.norm_exp_ofReal_mul_I t) hs
  refine ⟨_, h2, ?_⟩
  refine (officialChart_planePlace l h1 ?_ (stdAnnulus_subset_leafDomain h2)).trans ?_
  · have := h2.1.2.2 0
    simp [slotDir, planePlace] at this
    linarith
  · rw [leafSpace, coreFrame_coreRibbon hs]

/-- The core touches the end of the edge. -/
theorem leafSpace_two (l : Fin 3) : leafSpace l (0, 2) = officialChart (.inl l) (0, 2) := by
  have h := coreFrame_coreRibbon (t := 0) (s := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨h1, h2⟩ := planePlace_two
  have h3 : ((0 : ℝ), planePlace 2) ∈ leafDomain := by
    rw [h2]
    exact ⟨Or.inl (by norm_num), by norm_num⟩
  have h4 := officialChart_planePlace l (ζ := 2) (by norm_num)
    (by rw [slotPlace_of_nonneg (by norm_num)]; norm_num) h3
  rw [h2] at h4
  rw [h4, leafSpace]
  simpa [roundTube, h1] using congrArg (starChart l.succ) h

/-! ### The disc -/

/-- The disc bounded by the core lies far out along the axis of the leaf, and reaches the edge only
near its end. -/
theorem leafSpace_disc (l : Fin 3) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    14 < leafSpace l (0, ζ) l ∧ (leafSpace l (0, ζ) l ≤ 16 →
      17 / 10 ≤ slotPlace (rayFactor coreDist ζ * ζ.re)) := by
  have hu := (re_planePlace_le hζ).1
  set u := slotPlace (rayFactor coreDist ζ * ζ.re) with hudef
  have h0 : coreFrame (0, ζ) 0 = axisRun u u := by
    simp [coreFrame, rayMap, leafFrame, endBack, endSettle, endSolve, spread,
      planeChart_symm_apply, hudef]
  have h1 : leafSpace l (0, ζ) l = 20 - axisRun u u := by
    rw [leafSpace, starChart_succ, ← h0]
    simp [Canon.Clasper.nodeTurn]
  rw [h1]
  refine ⟨by linarith [(axisRun_bounds (u := u) (s := u)).2.2.2 (by linarith)], fun h => ?_⟩
  by_contra hlt
  have h2 := strictMono_of_exists_hasDerivAt exists_hasDerivAt_endRun (not_le.1 hlt)
  have h3 : axisRun (17 / 10) (17 / 10) = 4 := by
    rw [axisRun, slotStep_eq_one le_rfl, armRun_eq_line (by norm_num)]
    norm_num
  simp only [h3] at h2
  linarith

/-- A piece of the surface at a leaf lies in the region of the twisted leaf. -/
theorem officialChart_leaf_mem (l : Fin 3) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) :
    officialChart (.inl l) p ∈ twistedChart l.succ '' Constituent.leaf.region := by
  have hb : p ∈ backModel.body (spaceStar.kind l.succ) := by
    refine ⟨stdAnnulus_subset_leafDomain hp, fun j hj => ?_⟩
    obtain rfl : j = 0 := hj.resolve_left (by rintro ⟨⟩)
    rw [slotRotInv_zero']
    have := hp.1.2.2 0
    simp [slotDir] at this
    linarith
  exact ⟨_, backModel.mapsTo_bodyMap _ hb, (backModel.chart_of_mem (P := spaceStar) hb).symm⟩

/-- The node lies in its region. -/
theorem officialChart_node_mem {p : ℝ × ℂ} (hp : p ∈ stdDisc) :
    officialChart (.inr (.inr 0)) p ∈ Constituent.node.region := by
  have hb : p ∈ backModel.body (spaceStar.kind (0 : Fin 4)) := by
    refine ⟨Or.inl ⟨by rw [hp.1]; norm_num, by linarith [hp.2.1]⟩, fun j _ => ?_⟩
    exact (hp.2.2 j).trans_lt (by norm_num)
  have h : officialChart (.inr (.inr 0)) p = twistedChart 0 (backModel.bodyMap .node p) :=
    backModel.chart_of_mem (P := spaceStar) hb
  rw [h, twistedChart, Fin.cons_zero, Canon.ClasperModels.starChart_zero]
  exact backModel.mapsTo_bodyMap _ hb

/-- An edge lies in its region. -/
theorem edge_subset (e : Fin 3) :
    specialStar.edge e ⊆ Canon.ClasperModels.starEdge e '' Canon.Clasper.edgeRegion := by
  set x := (StarModel.starEnds spaceStar starIndex kind_starIndex).symm (e, false) with hx
  have he : (spaceStar.endEquiv (StarModel.endAt spaceStar starIndex kind_starIndex x)).1 = e :=
    congrArg Prod.fst
      ((StarModel.starEnds spaceStar starIndex kind_starIndex).apply_symm_apply (e, false))
  refine (backModel.image_band_eq spaceStar starIndex kind_starIndex x).trans_subset ?_
  rintro _ ⟨q, hq, rfl⟩
  rw [StarModel.boxPoint, he]
  exact ⟨_, backModel.mapsTo_endMap _ _ (StarModel.stdBand_subset_stdOverlap hq), rfl⟩

/-- The edge of a leaf, in the star chart of the leaf. -/
theorem edge_eq (l : Fin 3) : specialStar.edge l = officialChart (.inl l) '' stdBand := by
  have h := (backModel.isAtlas_starChart spaceStar starIndex kind_starIndex).2.2.2.2.2.1 (.inl l)
  have hl : (StarModel.starEnds spaceStar starIndex kind_starIndex (.inl l)).1 = l := by
    fin_cases l <;> rfl
  rw [hl] at h
  refine Eq.trans h ?_
  rw [show endSlot (.inl l : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3) = 0 from rfl, image_congr fun q _ =>
    slotRot_zero q, image_id']
  rfl

/-- The star chart of a leaf is injective. -/
theorem officialChart_injOn (l : Fin 3) : InjOn (officialChart (.inl l)) leafDomain := by
  intro p hp q hq h
  have hA := (backModel.isAtlas_starChart spaceStar starIndex kind_starIndex).2.2.2.2.2.2.1
    (.inl l) (.inl l) p q hp hq
  obtain ⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩ := hA.1 h
  · exact h
  · exfalso
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [endConstituent] at hx hy
    exact hxy (by rw [hx, hy])

/-- **The disc bounded by the core meets the clasper in the leaf only.** -/
theorem leafSpace_disc_mem (l : Fin 3) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2)
    (h : leafSpace l (0, ζ) ∈ specialStar.carrier) : leafSpace l (0, ζ) ∈ specialStar.leaf l := by
  obtain ⟨h14, h16⟩ := leafSpace_disc l hζ
  rcases h with ((h | h) | h) | h
  · obtain ⟨k, p, hp, hk⟩ := mem_iUnion.1 h
    have hc := coord_of_mem_twisted (officialChart_leaf_mem k hp)
    rw [show officialChart (.inl k) p = _ from hk] at hc
    by_cases hkl : k = l
    · exact hkl ▸ ⟨p, hp, hkl ▸ hk⟩
    · linarith [(abs_lt.1 (hc.2 l (Ne.symm hkl))).2]
  · obtain ⟨d, -⟩ := mem_iUnion.1 h
    exact d.elim0
  · obtain ⟨v, p, hp, hv⟩ := mem_iUnion.1 h
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hn := officialChart_node_mem hp
    rw [show officialChart (.inr (.inr 0)) p = _ from hv] at hn
    linarith [(Canon.ClasperModels.abs_le_two_of_mem_node_region hn l).1.2]
  · obtain ⟨e, he⟩ := mem_iUnion.1 h
    have hc := Canon.ClasperModels.coord_of_mem_edge (edge_subset e he)
    by_cases hel : e = l
    · have hu := h16 (hel ▸ hc.2.1)
      obtain ⟨hle, heq⟩ := re_planePlace_le hζ
      obtain ⟨b, hb, he⟩ := (edge_eq l).subset (hel ▸ he)
      -- the point in the star chart of the leaf
      set z : ℂ := (rayFactor coreDist ζ : ℂ) * ζ with hz
      have hzre : z.re = rayFactor coreDist ζ * ζ.re := Complex.re_ofReal_mul _ _
      rw [← hzre] at hu hle heq
      have hz0 : 0 ≤ z.re := by
        by_contra hlt
        rw [slotPlace_of_nonpos (not_le.1 hlt).le] at hu
        linarith [(abs_lt.1 (abs_squeeze_lt z.re)).2]
      have hzn : 4 / 5 ≤ ‖z‖ := by
        rw [slotPlace_of_nonneg hz0] at hu
        linarith [Complex.re_le_norm z]
      have hd : ((0 : ℝ), planePlace z) ∈ leafDomain := by
        have h1 : |(planePlace z).re| ≤ 2 := abs_le.2 ⟨by show -2 ≤ slotPlace z.re; linarith, hle⟩
        have h2 : |(planePlace z).im| ≤ 13 / 10 := by
          show |breadth * squeeze z.im| ≤ 13 / 10
          rw [abs_mul, abs_of_pos (by norm_num [breadth])]
          have := abs_squeeze_lt z.im
          norm_num [breadth]
          linarith
        have h3 := Complex.sq_norm (planePlace z)
        rw [Complex.normSq_apply, ← abs_mul_abs_self, ← abs_mul_abs_self (planePlace z).im] at h3
        have h4 := (le_abs_self _).trans (Complex.abs_re_le_norm (planePlace z))
        refine ⟨Or.inl ⟨by norm_num, ?_⟩, ?_⟩
        · show ‖planePlace z‖ < 3
          nlinarith [norm_nonneg (planePlace z), abs_nonneg (planePlace z).re,
            abs_nonneg (planePlace z).im]
        · exact lt_of_lt_of_le (by show 2 / 5 < slotPlace z.re; linarith) h4
      have hq : officialChart (.inl l) (0, planePlace z) = leafSpace l (0, ζ) := by
        rw [officialChart_planePlace l hzn (by linarith) hd, twist_eq_self]
        · rfl
        · exact Or.inl (leafFrame_zero_nonneg hz0)
      have hbz := officialChart_injOn l (stdAnnulus_union_stdBand_subset_leafDomain (Or.inr hb)) hd
        (he.trans hq.symm)
      obtain rfl : ζ = 2 :=
        heq (le_antisymm hle (show 2 ≤ (planePlace z).re from (hbz ▸ hb.2.1 :)))
      have h2 := (planePlace_coreRay_mem (e := 1) (by simp) (s := 0) ⟨le_rfl, zero_le_one⟩).2
      rw [planePlace_two.1, planePlace_two.2] at h2
      exact ⟨_, h2, (leafSpace_two l).symm⟩
    · linarith [(abs_le.1 (hc.2.2 l (Ne.symm hel))).2]

/-! ### The special Y-graph -/

/-- The star with twisted leaves is connected and allowable. -/
theorem spaceStar_isConnected : spaceStar.IsConnected ∧ spaceStar.IsAllowable :=
  ⟨twistedStar_degreeOne.1, twistedStar_degreeOne.2.1⟩

/-- The leaves of the star with twisted leaves are special, of framing `-1`. -/
theorem isSpecialLeaf_specialStar (l : Fin 3) : Published5.IsSpecialLeaf specialStar l (-1) := by
  obtain ⟨K, T, hT, hK, hTo, hfr, hKD, hD⟩ := exists_ribbonKnot (F := leafSpace l)
    (V := coreRibbon) (κ := -1) (o := Manifold.Orientation.euclidean 3)
    (contDiff_leafSpace l).contMDiff (injective_leafSpace l) (preserves_leafSpace l)
    (fun e he => contDiffAt_coreRibbon he) (fun e _ => coreRibbon_ne_zero e)
    (fun e _ => (norm_coreRibbon e).trans_le (by norm_num)) fun e he => coreRibbon_mul_mem he
  refine ⟨K, T, _, fun t s hs => ?_, ⟨0, l, ?_⟩, hTo, hfr, hKD, hD, ?_⟩
  · rw [hT t s hs]
    exact leafSpace_coreRibbon_mem l hs
  · have h : K 0 0 = officialChart (.inl l) (0, 2) := by
      rw [hK, ← leafSpace_two]
      simp
    rw [h]
    exact (edge_eq l).symm.subset ⟨_, ⟨rfl, le_rfl, by norm_num, by norm_num⟩, rfl⟩
  · rintro _ ⟨⟨⟨h, ζ⟩, ⟨h0, hζ⟩, rfl⟩, hmem⟩
    obtain rfl : h = 0 := h0
    exact leafSpace_disc_mem l hζ hmem

/-- **The star with twisted leaves is a Y-graph with three special leaves of framing `-1`.** -/
theorem isSpecialYGraph_specialStar : Published5.IsSpecialYGraph specialStar fun _ => -1 :=
  ⟨⟨rfl, rfl, rfl, backModel.isConnected_carrier_clasper spaceStar starIndex kind_starIndex
    spaceStar_isConnected.1⟩, isSpecialLeaf_specialStar⟩

/-- **The framed link of the official clasper is that of the star.**  The official surgery link lies
in the region of the star, and an orientation preserving diffeomorphism of space, the identity off
this region, carries it onto the framed link of the star. -/
theorem exists_isCarriedLink :
    ∃ (U : Set V) (τ : Fin specialStar.numEdges × Bool → Circle × ℂ → V) (D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V),
      U ⊆ twistedStar.region ∧ specialStar.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
      (∀ i, range (τ i) ⊆ U) ∧ (∀ x ∉ twistedStar.region, D x = x) ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) D ∧
      twistedStar.IsCarriedLink D (Equiv.refl _) τ := by
  obtain ⟨ψ, hψ⟩ := exists_backModel_isCarrying
  obtain ⟨-, -, -, τ, D, h1, h2, h3, h4, h5⟩ := backModel.exists_carriedLink_clasper hψ
    spaceStar_isConnected.1 spaceStar_isConnected.2 starIndex kind_starIndex
  have hlink : ∀ σ : Fin 3 × Bool → Circle × ℂ → V,
      Canon.IsFramedLinkTubes (Manifold.Orientation.euclidean 3).toOther σ →
        Canon.IsFramedLinkTubes (Canon.standardOrientation 3) σ := fun σ h => by
    rwa [Manifold.Orientation.toOther_euclidean] at h
  rw [Manifold.Orientation.toOther_euclidean] at h4
  exact ⟨_, τ, D, iUnion_subset (backModel.image_starChart_subset spaceStar starIndex
    kind_starIndex), h1, h2, h3, h4, hlink τ h5.link, h5.core, h5.plane⟩

end Links5.TwistedStar
