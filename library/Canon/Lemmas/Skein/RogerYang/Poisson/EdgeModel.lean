/-
Edges of a triangulation as smooth arcs which end as radii of charts at the punctures.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.FanLift
import Canon.Lemmas.Skein.RogerYang.Poisson.HeightArcs

/-!
# Edge models

In an edge model every puncture has a positive smooth chart in which the edges arrive along
equally spaced radii, and the edges are smooth between their ends.  So each edge, with its two
punctures added, is a smooth arc over `[0, 1]`, read from either end.

## Main definitions and statements

* `Skein.RogerYang.Poisson.otherEnd T p`, `edgeCurve T χ p`: the edge of a corner.
* `Skein.RogerYang.Poisson.IsEdgeModel o T χ ξ`.
* `Skein.RogerYang.Poisson.IsEdgeModel.isArcSystem_edgeCurve`: the edges are arcs.
* `Skein.RogerYang.Poisson.IsEdgeModel.hasDisjointInteriors`: two edges are disjoint.
* `Skein.RogerYang.Poisson.IsEdgeModel.exists_radius`: middles of edges avoid small discs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FareySet FareySet.IdealTriangulation Surface Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

section Curve

variable {Sbar : Type*} [TopologicalSpace Sbar] {U : TopologicalSpace.Opens Sbar} {F E : Type*}

/-- The corner at the other end of the first side of the corner `p`, the one whose first side is
that side run backwards. -/
def otherEnd (T : Surface.IdealTriangulation U F E) (p : F × Fin 3) : F × Fin 3 :=
  Teichmuller.cornerSucc T (p.1, p.2 + 1)

/-- The first side of the corner `p` over `[0, 1]`, the centres of the charts at its two ends
added. -/
def edgeCurve (T : Surface.IdealTriangulation U F E)
    (χ : F × Fin 3 → OpenPartialHomeomorph Sbar ℂ) (p : F × Fin 3) (t : ℝ) : Sbar :=
  if h : t ∈ Ioo (0 : ℝ) 1 then T.faceMap p.1 (sideArc p.2 ⟨t, h⟩)
  else if t ≤ 0 then (χ p).symm 0 else (χ (otherEnd T p)).symm 0

variable {T : Surface.IdealTriangulation U F E} {χ : F × Fin 3 → OpenPartialHomeomorph Sbar ℂ}

theorem edgeCurve_of_mem (p : F × Fin 3) {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    edgeCurve T χ p t = T.faceMap p.1 (sideArc p.2 ⟨t, h⟩) :=
  dif_pos h

theorem edgeCurve_zero (p : F × Fin 3) : edgeCurve T χ p 0 = (χ p).symm 0 := by
  simp [edgeCurve]

theorem edgeCurve_one (p : F × Fin 3) : edgeCurve T χ p 1 = (χ (otherEnd T p)).symm 0 := by
  simp [edgeCurve]

/-- Over the open interval the curve runs through its edge. -/
theorem image_edgeCurve (p : F × Fin 3) :
    Subtype.val ⁻¹' (edgeCurve T χ p '' Ioo 0 1) = T.edgeSet (T.side p.1 p.2) := by
  rw [← range_edgeArc T p.1 p.2]
  ext z
  constructor
  · rintro ⟨t, ht, e⟩
    exact ⟨⟨t, ht⟩, Subtype.ext ((edgeCurve_of_mem p ht).symm.trans e)⟩
  · rintro ⟨⟨t, ht⟩, rfl⟩
    exact ⟨t, ht, edgeCurve_of_mem p ht⟩

end Curve

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {U : TopologicalSpace.Opens Sbar} {F E : Type*}

/-- At every puncture there is a positive smooth chart in which the edges arrive along equally
spaced radii, every side is glued to another, and the edges are smooth inside. -/
structure IsEdgeModel (o : Manifold.Orientation (𝓡 2) Sbar)
    (T : Surface.IdealTriangulation U F E) (χ : F × Fin 3 → OpenPartialHomeomorph Sbar ℂ)
    (ξ : F × Fin 3 → ℝ × ℝ → Surface.idealTriangle) : Prop where
  discs : IsCuspDiscs o T (fun p => (χ p).symm) ξ
  target_eq : ∀ p, (χ p).target = ball 0 1
  isEndChart : ∀ p, IsEndChart (range (Subtype.val : U → Sbar))ᶜ (χ p) ((χ p).symm 0)
  positive : ∀ p, IsPositiveChart o (χ p)
  glued : ∀ p, Surface.CornerGlued T.side (Teichmuller.cornerSucc T p) p
  contMDiffOn_edge : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (edgeCurve T χ p) (Ioo 0 1)
  injective_deriv_edge : ∀ p, ∀ t ∈ Ioo (0 : ℝ) 1,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (edgeCurve T χ p) t)

namespace IsEdgeModel

variable {o : Manifold.Orientation (𝓡 2) Sbar} {T : Surface.IdealTriangulation U F E}
  {χ : F × Fin 3 → OpenPartialHomeomorph Sbar ℂ}
  {ξ : F × Fin 3 → ℝ × ℝ → Surface.idealTriangle}

/-- The other end lies on the same edge, on the other side. -/
theorem side_otherEnd (h : IsEdgeModel o T χ ξ) (p : F × Fin 3) :
    otherEnd T p ≠ p ∧ T.side (otherEnd T p).1 (otherEnd T p).2 = T.side p.1 p.2 := by
  obtain ⟨h1, h2⟩ := h.glued (p.1, p.2 + 1)
  have e : p.2 + 1 + 2 = p.2 := by omega
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- The corners on the edge of `p` are `p` and its other end. -/
theorem eq_or_eq_otherEnd (h : IsEdgeModel o T χ ξ) {p q : F × Fin 3}
    (e : T.side q.1 q.2 = T.side p.1 p.2) : q = p ∨ q = otherEnd T p := by
  obtain ⟨h1, h2⟩ := h.side_otherEnd p
  rcases T.side_le_two q p (otherEnd T p) e h2.symm with e' | e' | e'
  · exact Or.inl e'
  · exact absurd e'.symm h1
  · exact Or.inr e'

/-- The other end of the other end. -/
theorem otherEnd_otherEnd (h : IsEdgeModel o T χ ξ) (p : F × Fin 3) :
    otherEnd T (otherEnd T p) = p := by
  obtain ⟨h1, h2⟩ := h.side_otherEnd p
  obtain ⟨h3, h4⟩ := h.side_otherEnd (otherEnd T p)
  exact (h.eq_or_eq_otherEnd (h4.trans h2)).resolve_right h3

/-- **The edge read from the other end.** -/
theorem edgeCurve_otherEnd (h : IsEdgeModel o T χ ξ) (p : F × Fin 3) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : edgeCurve T χ (otherEnd T p) t = edgeCurve T χ p (1 - t) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [sub_zero, edgeCurve_zero, edgeCurve_one]
  rcases ht.2.eq_or_lt with rfl | h1
  · rw [sub_self, edgeCurve_zero, edgeCurve_one, h.otherEnd_otherEnd]
  obtain ⟨hne, hs⟩ := h.side_otherEnd p
  rw [edgeCurve_of_mem _ ⟨h0, h1⟩,
    edgeCurve_of_mem _ (show 1 - t ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith)]
  exact congrArg Subtype.val
    ((T.isSidePoint_faceMap_sideAt _ _ h0 h1).opposite hne hs |>.eq
      (T.isSidePoint_faceMap_sideAt _ _ (by linarith) (by linarith)))

/-- **At its start an edge is a radius.** -/
theorem edgeCurve_start (h : IsEdgeModel o T χ ξ) (p : F × Fin 3) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (1 / 4)) : edgeCurve T χ p t = (χ p).symm ((4 * t : ℝ) : ℂ) := by
  rcases ht.1.eq_or_lt with rfl | h0
  · simp [edgeCurve_zero]
  have hr : 4 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have hθ := h.discs.apply_sector p (4 * t) hr 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨h1, h2⟩ := h.discs.sector_start p (4 * t) hr
  rw [eq_sideArc (t := ⟨t, h0, by linarith [ht.2]⟩) h2 (by rw [h1]; ring)] at hθ
  rw [edgeCurve_of_mem _ (show t ∈ Ioo (0 : ℝ) 1 from ⟨h0, by linarith [ht.2]⟩)]
  simpa using hθ.symm

/-- At its end an edge is a radius of the chart at the other end. -/
theorem edgeCurve_end (h : IsEdgeModel o T χ ξ) (p : F × Fin 3) {t : ℝ}
    (ht : t ∈ Ioc (3 / 4 : ℝ) 1) :
    edgeCurve T χ p t = (χ (otherEnd T p)).symm ((4 * (1 - t) : ℝ) : ℂ) := by
  rw [← h.edgeCurve_start _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    h.edgeCurve_otherEnd _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]

/-- The centres are the only points of the discs outside the surface. -/
theorem symm_mem_iff (h : IsEdgeModel o T χ ξ) (p : F × Fin 3) {z : ℂ} (hz : ‖z‖ < 1) :
    (χ p).symm z ∈ (range (Subtype.val : U → Sbar))ᶜ ↔ z = 0 := by
  rw [mem_compl_iff, Subtype.range_coe]
  refine ⟨fun hn => by_contra fun h0 => hn (h.discs.mem p z (mem_ball_zero_iff.2 hz) h0), ?_⟩
  rintro rfl
  exact h.discs.centre_notMem p

/-- **The edges are arcs.** -/
theorem isArcSystem_edgeCurve (h : IsEdgeModel o T χ ξ) {m : ℕ} (p : Fin m → F × Fin 3) :
    IsArcSystem (range (Subtype.val : U → Sbar))ᶜ fun j => edgeCurve T χ (p j) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- a point of an end
  have hend : ∀ (q : F × Fin 3) (p' : F × Fin 3) (a b : ℝ), a ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((a * t + b : ℝ) : ℂ)‖ < 1 → (∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] t,
        edgeCurve T χ p' x = (χ q).symm ((a * x + b : ℝ) : ℂ)) →
      edgeCurve T χ p' t = (χ q).symm ((a * t + b : ℝ) : ℂ) →
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (edgeCurve T χ p') (Icc 0 1) t ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (edgeCurve T χ p') (Icc 0 1) t) := by
    intro q p' a b ha t ht hn hev e
    have hz : ((a * t + b : ℝ) : ℂ) ∈ (χ q).target := by
      rwa [h.target_eq, mem_ball_zero_iff]
    have hf : ContDiff ℝ ∞ fun x : ℝ => ((a * x + b : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have hd : HasDerivAt (fun x : ℝ => ((a * x + b : ℝ) : ℂ)) (a : ℂ) t := by
      simpa using (((hasDerivAt_id t).const_mul a).add_const b).ofReal_comp
    refine ⟨(((h.isEndChart q).contMDiffOn_symm.contMDiffAt
      ((χ q).open_target.mem_nhds hz)).comp t hf.contMDiff.contMDiffAt).contMDiffWithinAt
        |>.congr_of_eventuallyEq hev e, ?_⟩
    rw [EventuallyEq.mfderivWithin_eq (f₁ := edgeCurve T χ p')
      (f := (χ q).symm ∘ fun x : ℝ => ((a * x + b : ℝ) : ℂ)) hev e]
    exact injective_mfderivWithin_symm_comp (h.isEndChart q) (hu t ht) hd.hasDerivWithinAt
      (Complex.ofReal_ne_zero.2 ha) hz
  have key : ∀ q : F × Fin 3, ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (edgeCurve T χ q) (Icc 0 1) t ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (edgeCurve T χ q) (Icc 0 1) t) := by
    intro q t ht
    by_cases hi : t ∈ Ioo (0 : ℝ) 1
    · refine ⟨((h.contMDiffOn_edge q).contMDiffAt (isOpen_Ioo.mem_nhds hi)).contMDiffWithinAt, ?_⟩
      rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)]
      exact h.injective_deriv_edge q t hi
    rcases ht.1.eq_or_lt with rfl | h0
    · refine hend q q 4 0 (by norm_num) 0 ht (by simp) ?_ (by simp [edgeCurve_zero])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with x hx hx'
      rw [add_zero]
      exact h.edgeCurve_start q ⟨hx.1, hx'⟩
    · obtain rfl : t = 1 := le_antisymm ht.2 (not_lt.1 fun h1 => hi ⟨h0, h1⟩)
      refine hend (otherEnd T q) q (-4) 4 (by norm_num) 1 ht (by simp) ?_ (by simp [edgeCurve_one])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))] with x hx hx'
      rw [h.edgeCurve_end q ⟨hx', hx.2⟩]
      ring_nf
  refine ⟨fun j t ht => (key (p j) t ht).1, fun j t ht => (key (p j) t ht).2, fun j t ht => ?_⟩
  constructor
  · intro hV
    by_contra hne
    obtain ⟨h0, h1⟩ := not_or.1 hne
    rw [edgeCurve_of_mem _ ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩] at hV
    exact hV ⟨_, rfl⟩
  · rintro (rfl | rfl)
    · rw [edgeCurve_zero, h.symm_mem_iff _ (by simp)]
    · rw [edgeCurve_one, h.symm_mem_iff _ (by simp)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- **Two edges are disjoint and have no double points.** -/
theorem hasDisjointInteriors {p : Fin 2 → F × Fin 3}
    (hp : T.side (p 0).1 (p 0).2 ≠ T.side (p 1).1 (p 1).2) :
    HasDisjointInteriors fun j => edgeCurve T χ (p j) := by
  intro j j' t ht t' ht' e
  simp only at e
  rw [edgeCurve_of_mem _ ht, edgeCurve_of_mem _ ht'] at e
  have e' := Subtype.ext e
  obtain rfl : j = j' := by
    by_contra hne
    have hs : T.side (p j).1 (p j).2 ≠ T.side (p j').1 (p j').2 := by
      have : j = 0 ∧ j' = 1 ∨ j = 1 ∧ j' = 0 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp
      · exact hp.symm
    refine disjoint_left.1 (T.edgeSet_disjoint hs)
      (T.faceMap_mem_edgeSet (f := (p j).1) (x := sideArc (p j).2 ⟨t, ht⟩)
        (sideAt_add_two (p j).2 t)) ?_
    rw [e']
    exact T.faceMap_mem_edgeSet (x := sideArc (p j').2 ⟨t', ht'⟩) (sideAt_add_two (p j').2 t')
  exact ⟨rfl, congrArg Subtype.val ((isClosedEmbedding_edgeArc T _ _).injective
    (a₁ := ⟨t, ht⟩) (a₂ := ⟨t', ht'⟩) e')⟩

/-- **The middles of the edges avoid small discs.** -/
theorem exists_radius [T2Space Sbar] [Finite F] (h : IsEdgeModel o T χ ξ) {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ q p : F × Fin 3, ∀ t ∈ Icc a (1 - a), ∀ z : ℂ, ‖z‖ < r →
      edgeCurve T χ p t ≠ (χ q).symm z := by
  set K := ⋃ p, edgeCurve T χ p '' Icc a (1 - a)
  have hI : Icc a (1 - a) ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨ha.trans_le ht.1, by linarith [ht.2]⟩
  have hK : IsCompact K := isCompact_iUnion fun p =>
    isCompact_Icc.image_of_continuousOn ((h.contMDiffOn_edge p).continuousOn.mono hI)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ q, (χ q).symm z ∉ K := by
    refine eventually_all.2 fun q => ((h.discs.continuousOn q).continuousAt
      (ball_mem_nhds 0 one_pos)).eventually (hK.isClosed.isOpen_compl.mem_nhds fun hmem => ?_)
    obtain ⟨p, t, ht, e⟩ := mem_iUnion.1 hmem
    rw [edgeCurve_of_mem _ (hI ht)] at e
    exact h.discs.centre_notMem q (e ▸ Subtype.coe_prop _)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun q p t ht z hz e => ?_⟩
  exact hball (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _)) q
    (mem_iUnion.2 ⟨p, t, ht, e⟩)

end IsEdgeModel

end Skein.RogerYang.Poisson
