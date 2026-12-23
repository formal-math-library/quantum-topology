import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Collapse
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.HoledDisc

/-!
# The chart of a region off a pants decomposition

As the capped region without any centre is a plane, the region is the interior of a round disc
with round holes, whose circles go onto the curves at the ends, the outer one at any given end.

## Main definitions

* `Canon.CappedRegion.IsRegionChart C k others q R e`: such a chart.

## Main results

* `Canon.CappedRegion.exists_regionChart`: the chart exists.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {x : F}

namespace CappedRegion

variable (C : CappedRegion P (connectedComponentIn P.supportᶜ x))

/-- A map of the holed disc which takes its interior onto the region, one to one, and its circles
onto the curves at the ends, each with its end next to it. -/
structure IsRegionChart {m : ℕ} (k : Fin C.numEnds) (others : Fin m → Fin C.numEnds)
    (q : Fin m → EuclideanSpace ℝ (Fin 2)) (R : ℝ) (e : EuclideanSpace ℝ (Fin 2) → F) : Prop where
  isLocalDiffeomorphAt : ∀ z ∈ holedDisc q R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e z
  injOn : InjOn e (openHoledDisc q R)
  image : e '' openHoledDisc q R = connectedComponentIn P.supportᶜ x
  image_outer : e '' sphere 0 3 = (P.component (C.curve k)).range
  injOn_outer : InjOn e (sphere 0 3)
  end_outer : ∀ V, IsOpen V → sphere 0 3 ⊆ V →
    ContainsEnd (C.band k) (e '' (V ∩ openHoledDisc q R))
  image_inner : ∀ i, e '' sphere (q i) R = (P.component (C.curve (others i))).range
  injOn_inner : ∀ i, InjOn e (sphere (q i) R)
  end_inner : ∀ i V, IsOpen V → sphere (q i) R ⊆ V →
    ContainsEnd (C.band (others i)) (e '' (V ∩ openHoledDisc q R))

variable [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A region which every curve in it separates has a chart with the outer circle at a given end
and the inner ones about given separated centres. -/
theorem exists_regionChart_of_separates (hsep : ∀ δ : SimpleClosedCurve (𝓡 2) F,
      δ.range ⊆ connectedComponentIn P.supportᶜ x →
        ¬ IsPreconnected (connectedComponentIn P.supportᶜ x \ δ.range))
    (k : Fin C.numEnds) {m : ℕ} {others : Fin m → Fin C.numEnds} (hoi : Injective others)
    (hor : Set.range others = {k}ᶜ) (q : Fin m → EuclideanSpace ℝ (Fin 2)) {R r : ℝ} (hR : 0 < R)
    (hRr : R < r) (hq : ∀ i, ball (q i) r ⊆ ball 0 3)
    (hqd : Pairwise (Disjoint on fun i => ball (q i) r)) :
    ∃ e, C.IsRegionChart k others q R e := by
  classical
  have := C.connectedSpace
  obtain ⟨φ, hφ, hφi, hφr⟩ := C.exists_plane_of_separates hsep k
  have hok : ∀ i, others i ≠ k := fun i => hor.le (mem_range_self i)
  obtain ⟨g, δ, hg, hgi, hgb, hgs, hgδ⟩ := exists_roundChart hφ hφi hφr
    (C.isLocalDiffeomorph_chart k) (C.injective_chart k) rfl one_pos q hR hRr hq hqd
    (fun i => C.isLocalDiffeomorph_chart (others i) 0)
    (fun i j hij => hoi (by_contra fun hne =>
      disjoint_left.1 (C.disjoint_chart hne) ⟨0, rfl⟩ ⟨0, hij.symm⟩))
    (fun i ⟨v, _, hv⟩ => disjoint_left.1 (C.disjoint_chart (hok i)) ⟨0, rfl⟩ ⟨v, hv⟩) one_pos
  set D : Fin C.numEnds → ℝ := extend others δ fun _ => 1 with hD
  have hDk : D k = 1 := extend_apply' _ _ _ fun ⟨i, hi⟩ => hok i hi
  have hDi : ∀ i, D (others i) = δ i := fun i => hoi.extend_apply _ _ i
  have hcases : ∀ l, l = k ∨ ∃ i, others i = l := fun l => or_iff_not_imp_left.2 fun h => hor.ge h
  have hDpos : ∀ l, 0 < D l := fun l => by
    rcases hcases l with rfl | ⟨i, rfl⟩
    · exact hDk.symm ▸ one_pos
    · exact (hDi i).symm ▸ (hgδ i).1.1
  obtain ⟨H, hH, hHi, hHO, hHS, hHend⟩ := C.exists_collapse hDpos
  have hgO : g '' openHoledDisc q R = C.outsideDiscs D := by
    have hball : g '' ball 0 3 = (C.chart k '' closedBall 0 1)ᶜ := by
      rw [show ball (0 : EuclideanSpace ℝ (Fin 2)) 3 = closedBall 0 3 \ sphere 0 3 from
        closedBall_sdiff_sphere.symm, image_sdiff hgi, hgb, hgs, sdiff_eq_compl_inter, inter_comm,
        ← compl_union, ← image_union, ball_union_sphere]
    rw [openHoledDisc, image_sdiff hgi, hball, image_iUnion]
    simp only [(hgδ _).2.1]
    ext w
    simp only [outsideDiscs, Set.mem_sdiff, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun h l => ?_, fun h => ⟨hDk ▸ h k, fun i => hDi i ▸ h (others i)⟩⟩
    rcases hcases l with rfl | ⟨i, rfl⟩
    · exact hDk.symm ▸ h.1
    · exact (hDi i).symm ▸ h.2 i
  -- no point of the holed disc goes to a centre
  have hcentre : ∀ z ∈ holedDisc q R, ∀ l, g z ≠ C.chart l 0 := by
    intro z hz l hl
    rcases hcases l with rfl | ⟨i, rfl⟩
    · exact hgb.le ⟨z, hz.1, rfl⟩ ⟨0, mem_ball_self one_pos, hl.symm⟩
    · obtain ⟨hδi, hgc, hgS⟩ := hgδ i
      obtain ⟨z', hz', hzz'⟩ := hgc.ge ⟨0, mem_closedBall_self hδi.1.le, hl.symm⟩
      rw [hgi hzz'] at hz'
      rw [← ball_union_sphere] at hz'
      rcases hz' with hz' | hz'
      · exact hz.2 (mem_iUnion.2 ⟨i, hz'⟩)
      · obtain ⟨v, hv, hvz⟩ := hgS.le (mem_image_of_mem g hz')
        rw [C.injective_chart _ (hvz.trans hl), mem_sphere_zero_iff_norm, norm_zero] at hv
        exact hδi.1.ne hv
  refine ⟨H ∘ g, fun z hz => (hg z).comp (g := H) (hg := hH _ (hcentre z hz)), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact hHi.comp hgi.injOn (mapsTo_iff_image_subset.2 hgO.le)
  · rw [image_comp, hgO, hHO]
  · rw [image_comp, hgs, ← hDk]
    exact (hHS k).1
  · exact (hHS k).2.comp hgi.injOn (mapsTo_iff_image_subset.2 (by rw [hgs, hDk]))
  · intro V hV hVs
    rw [image_comp, image_inter hgi, hgO]
    exact hHend k _ (hg.isOpenMap _ hV) (by rw [hDk, ← hgs]; exact image_mono hVs)
  · intro i
    rw [image_comp, (hgδ i).2.2, ← hDi]
    exact (hHS _).1
  · intro i
    exact (hHS _).2.comp hgi.injOn (mapsTo_iff_image_subset.2 (by rw [(hgδ i).2.2, hDi]))
  · intro i V hV hVs
    rw [image_comp, image_inter hgi, hgO]
    exact hHend _ _ (hg.isOpenMap _ hV) (by rw [hDi, ← (hgδ i).2.2]; exact image_mono hVs)

/-- A region off a pants decomposition has a chart with the outer circle at a given end and the
inner ones about given separated centres. -/
theorem exists_regionChart (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (k : Fin C.numEnds) {m : ℕ} {others : Fin m → Fin C.numEnds} (hoi : Injective others)
    (hor : Set.range others = {k}ᶜ) (q : Fin m → EuclideanSpace ℝ (Fin 2)) {R r : ℝ} (hR : 0 < R)
    (hRr : R < r) (hq : ∀ i, ball (q i) r ⊆ ball 0 3)
    (hqd : Pairwise (Disjoint on fun i => ball (q i) r)) :
    ∃ e, C.IsRegionChart k others q R e :=
  C.exists_regionChart_of_separates (C.not_isPreconnected_diff hP o) k hoi hor q hR hRr hq hqd

namespace IsRegionChart

variable {C} {m : ℕ} {k : Fin C.numEnds} {others : Fin m → Fin C.numEnds}
  {q : Fin m → EuclideanSpace ℝ (Fin 2)} {R : ℝ} {e : EuclideanSpace ℝ (Fin 2) → F}
  (h : C.IsRegionChart k others q R e)
include h

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- When the curves at the ends are distinct, the chart is one to one on the whole holed disc. -/
theorem injOn_holedDisc (hk : ∀ i, C.curve (others i) ≠ C.curve k)
    (ho : Injective (C.curve ∘ others)) : InjOn e (holedDisc q R) := by
  have hcore : ∀ z ∈ holedDisc q R, z ∈ openHoledDisc q R ∨
      (e z ∈ (P.component (C.curve k)).range ∧ z ∈ sphere 0 3) ∨
      ∃ i, e z ∈ (P.component (C.curve (others i))).range ∧ z ∈ sphere (q i) R := by
    intro z hz
    by_cases hout : z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 3
    · exact .inr (.inl ⟨h.image_outer.le (mem_image_of_mem e hout), hout⟩)
    by_cases hin : z ∈ ⋃ i, closedBall (q i) R
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hin
      have hs : z ∈ sphere (q i) R := by
        rw [← ball_union_sphere] at hi
        exact hi.resolve_left fun hb => hz.2 (mem_iUnion.2 ⟨i, hb⟩)
      exact .inr (.inr ⟨i, (h.image_inner i).le (mem_image_of_mem e hs), hs⟩)
    · refine .inl ⟨?_, hin⟩
      have := hz.1
      rw [← ball_union_sphere] at this
      exact this.resolve_right hout
  have hne : ∀ z ∈ openHoledDisc q R, ∀ j, e z ∉ (P.component j).range := fun z hz j hj =>
    connectedComponentIn_subset _ _ (h.image.le (mem_image_of_mem e hz)) (mem_iUnion.2 ⟨j, hj⟩)
  have heq : ∀ {y : F} {j j' : Fin P.numComponents}, y ∈ (P.component j).range →
      y ∈ (P.component j').range → j = j' := fun hy hy' => by_contra fun hne' =>
    disjoint_left.1 (P.disjoint hne') hy hy'
  intro a ha b hb hab
  rcases hcore a ha with ha' | ⟨ha', hza⟩ | ⟨i, ha', hza⟩ <;>
    rcases hcore b hb with hb' | ⟨hb', hzb⟩ | ⟨j, hb', hzb⟩
  · exact h.injOn ha' hb' hab
  · exact (hne a ha' _ (hab ▸ hb')).elim
  · exact (hne a ha' _ (hab ▸ hb')).elim
  · exact (hne b hb' _ (hab ▸ ha')).elim
  · exact h.injOn_outer hza hzb hab
  · exact (hk j (heq (hab ▸ hb') ha')).elim
  · exact (hne b hb' _ (hab ▸ ha')).elim
  · exact (hk i (heq (hab ▸ ha') hb')).elim
  · obtain rfl := ho (heq (hab ▸ ha') hb')
    exact h.injOn_inner i hza hzb hab

end IsRegionChart

end CappedRegion

end Canon

end
