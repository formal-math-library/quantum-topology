/-
A domain upstairs of a nice picture is determined by its sum over the fibres.
-/
import Canon.Lemmas.Sutured.Decomposition.DiscSplit
import Canon.Lemmas.Sutured.Decomposition.FreeEdges
import Canon.Lemmas.Sutured.Decomposition.LiftedPair

/-!
# Domains upstairs as splittings

Over the inside of the region a non-negative domain upstairs with compact support gives a function
on the inside corners for each sheet: constant on regions, zero at marked corners, without jump
along the circles of the other colour, which are missing on the sheet, and zero at the free edges,
where the sheet leaves every compact set.  So the two make a splitting of the sum over the fibres,
and two lifts of one nice domain agree.

## Main results

* `Sutured.BalancedDiagram.NicePicture.LiftedPair.isSplit_part`
* `Sutured.BalancedDiagram.NicePicture.LiftedPair.eq_of_fibreSum_eq`
-/

noncomputable section

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.NicePicture

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {N : NicePicture D C} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

namespace LiftedPair

variable (L : N.LiftedPair T) (hedge : ∀ b, C.freeEdge b ⊆ frontier C.region)
include hedge

omit [RiemannSurface T] hedge in
/-- A point off the fine curves in a region without marked points, inside the closed region, is
over the inside of the region. -/
theorem exists_interior {q : N.Closed} (hq : q ∈ N.fine.off)
    (hW : Disjoint (N.fine.regionOf q) N.marked) (hin : q ∈ closure (N.inclusion '' C.region)) :
    ∃ p ∈ interior C.region, N.inclusion p = q := by
  obtain ⟨p, rfl⟩ := N.closure_subset_range hq hW (subset_closure (mem_connectedComponentIn hq))
  refine ⟨p, N.mem_interior_bounded_iff.1 (by_contra fun h => ?_), rfl⟩
  obtain ⟨c, hc, -⟩ := N.isBounded.frontier_added _ ⟨subset_closure hin, h⟩
  exact N.fine.mem_off_iff.1 hq c hc

/-- The inside is in the target of each sheet. -/
theorem mem_target_of_interior {p : D.Surface} (hp : p ∈ interior C.region) (b : Bool) :
    N.inclusion p ∈ (L.sheet b).target :=
  L.mem_target b p fun h => (hedge b h).2 hp

/-- A region without marked points inside is in the target of each sheet. -/
theorem regionOf_subset_target {q : N.Closed} (hq : q ∈ N.fine.off)
    (hW : Disjoint (N.fine.regionOf q) N.marked) (hin : q ∈ closure (N.inclusion '' C.region))
    (b : Bool) : N.fine.regionOf q ⊆ (L.sheet b).target := fun r hr => by
  have hr' : r ∈ N.fine.off := connectedComponentIn_subset _ _ hr
  obtain ⟨p, hp, rfl⟩ := exists_interior hr'
    (by rwa [CurvePair.regionOf, ← connectedComponentIn_eq hr])
    ((N.isBounded.mem_iff_of_mem_regionOf hq hr).2 hin)
  exact L.mem_target_of_interior hedge hp b

variable {f : T → ℤ} (hf : L.pair.IsRegionConstant f)
include hf

omit hedge in
/-- Along a region in the target of a sheet the lifted values agree. -/
theorem apply_symm_eq {b : Bool} {q r : N.Closed} (hq : q ∈ N.fine.off)
    (hsub : N.fine.regionOf q ⊆ (L.sheet b).target) (hr : r ∈ N.fine.regionOf q) :
    f ((L.sheet b).symm r) = f ((L.sheet b).symm q) := by
  have hoff : (L.sheet b).symm '' N.fine.regionOf q ⊆ L.pair.off := by
    rintro _ ⟨s, hs, rfl⟩
    refine Sheet.mem_off_of_mem_off L.curve_eq ?_
    rw [L.proj_symm (hsub hs)]
    exact N.off_subset (connectedComponentIn_subset _ _ hs)
  have hq' : q ∈ N.fine.regionOf q := mem_connectedComponentIn hq
  exact hf _ (hoff ⟨q, hq', rfl⟩) _ ((isPreconnected_connectedComponentIn.image _
    ((L.sheet b).continuousOn_symm.mono hsub)).subset_connectedComponentIn ⟨q, hq', rfl⟩ hoff
      ⟨r, hr, rfl⟩)

open Classical in
omit hedge hf in
/-- The values of `f` on the sheet of colour `b` at the unmarked corners inside. -/
def part (f : T → ℤ) (b : Bool) (k : N.fine.Dart) : ℤ :=
  if N.fine.cornerPoint k ∈ closure (N.inclusion '' C.region) ∧ ¬ N.fine.IsMarked N.marked k then
    f ((L.sheet b).symm (N.fine.cornerPoint k))
  else 0

variable {K : Set T} (hK : IsCompact K) (hsupp : ∀ z ∈ L.pair.off, z ∉ K → f z = 0)
  (hfW : ∀ z, L.proj z ∈ N.marked → f z = 0) (hpos : ∀ z ∈ L.pair.off, 0 ≤ f z)
include hK hsupp hfW hpos

omit hedge hf hK hsupp in
/-- Over a point of a marked region the summands vanish. -/
theorem eq_zero_of_marked_region {z : T} (hg : N.coarse.IsRegionConstant (Sheet.fibreSum L.proj f))
    (hz : L.proj z ∈ N.fine.off) (hm : ¬ Disjoint (N.fine.regionOf (L.proj z)) N.marked) :
    f z = 0 := by
  obtain ⟨w, hw, hwW⟩ := not_disjoint_iff.1 hm
  have h0 : Sheet.fibreSum L.proj f (L.proj z) = 0 := by
    rw [← (N.refinement.isRegionConstant hg) _ hz w hw]
    exact Sheet.fibreSum_eq_zero fun v hv => hfW v (hv.symm ▸ hwW)
  rw [Sheet.fibreSum_eq_sum (L.finite_fibre _)] at h0
  refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv => hpos v ?_).1 h0 z
    ((L.finite_fibre _).mem_toFinset.2 rfl)
  refine Sheet.mem_off_of_mem_off L.curve_eq (N.off_subset ?_)
  rwa [show L.proj v = L.proj z from (L.finite_fibre _).mem_toFinset.1 hv]

variable (hsep : ∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C.region,
  L.proj z ≠ N.inclusion p)
include hsep

omit hf hK hsupp hfW hpos in
/-- No lift on one sheet over the inside lies on the other. -/
theorem notMem_source {p : D.Surface} (hp : p ∈ interior C.region) (b : Bool) :
    (L.sheet b).symm (N.inclusion p) ∉ (L.sheet (!b)).source := fun h => by
  have ht := L.mem_target_of_interior hedge hp b
  refine hsep _ ?_ p hp (L.proj_symm ht)
  cases b
  exacts [⟨(L.sheet false).map_target ht, h⟩, ⟨h, (L.sheet true).map_target ht⟩]

omit hf hK hsupp hfW hpos in
/-- Over the inside the sum has two summands. -/
theorem fibreSum_interior {p : D.Surface} (hp : p ∈ interior C.region) :
    Sheet.fibreSum L.proj f (N.inclusion p) =
      f ((L.sheet false).symm (N.inclusion p)) + f ((L.sheet true).symm (N.inclusion p)) := by
  have ht := L.mem_target_of_interior hedge hp
  have hset : L.proj ⁻¹' {N.inclusion p} =
      {(L.sheet false).symm (N.inclusion p), (L.sheet true).symm (N.inclusion p)} := by
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨b, hb⟩ := L.exists_sheet z p hp hz
      have h := L.symm_proj hb
      rw [show L.proj z = N.inclusion p from hz] at h
      cases b
      exacts [Or.inl h.symm, Or.inr h.symm]
    · rcases hz with rfl | rfl
      exacts [L.proj_symm (ht false), L.proj_symm (ht true)]
  rw [Sheet.fibreSum, hset, finsum_mem_pair]
  exact fun h => L.notMem_source hedge hsep hp false (h ▸ (L.sheet true).map_target (ht true))

omit hf hK hsupp hpos in
/-- The two parts add up to the sum inside. -/
theorem part_add (hg : N.coarse.IsRegionConstant (Sheet.fibreSum L.proj f)) (k : N.fine.Dart) :
    L.part f false k + L.part f true k =
      N.isBounded.layout.restrict (N.fine.dartValue (Sheet.fibreSum L.proj f)) k := by
  classical
  unfold part SurfaceLayout.restrict
  by_cases hin : N.fine.cornerPoint k ∈ closure (N.inclusion '' C.region)
  · rw [if_pos (show N.isBounded.layout.inside k from hin)]
    by_cases hm : N.fine.IsMarked N.marked k
    · rw [if_neg (fun h => h.2 hm), if_neg (fun h => h.2 hm), add_zero]
      refine (N.refinement.dartValue_eq_zero hg (fun q hq => ?_) hm).symm
      exact Sheet.fibreSum_eq_zero fun v hv => hfW v (hv.symm ▸ hq)
    · rw [if_pos ⟨hin, hm⟩, if_pos ⟨hin, hm⟩]
      obtain ⟨p, hp, hpk⟩ :=
        exists_interior (N.fine.cornerPoint_mem_off k) (not_not.1 hm) hin
      rw [CurvePair.dartValue, ← hpk, L.fibreSum_interior hedge hsep hp]
  · rw [if_neg (fun h => hin h.1), if_neg (fun h => hin h.1),
      if_neg (show ¬ N.isBounded.layout.inside k from hin), add_zero]

/-- **The part of a sheet** is a part of its colour. -/
theorem isPart_part (hg : N.coarse.IsRegionConstant (Sheet.fibreSum L.proj f)) (b : Bool) :
    N.isBounded.layout.IsPart b (L.part f b) := by
  classical
  refine ⟨fun k => ?_, fun k hk => if_neg fun h => hk h.1, fun k hk => if_neg fun h => h.2 hk,
    fun k h1 h2 hc => ?_, fun k h1 h2 hc => ?_⟩
  · have hreg := N.fine.cornerRegion_next k
    have hmark : N.fine.IsMarked N.marked (N.fine.dartMap.next k) ↔
        N.fine.IsMarked N.marked k := by
      simp only [CurvePair.IsMarked, hreg]
    have hiff := N.isBounded.layout.inside_next k
    simp only [part, hmark]
    by_cases h : N.fine.cornerPoint k ∈ closure (N.inclusion '' C.region) ∧
        ¬ N.fine.IsMarked N.marked k
    · rw [if_pos ⟨hiff.2 h.1, h.2⟩, if_pos h]
      exact L.apply_symm_eq hf (N.fine.cornerPoint_mem_off k)
        (L.regionOf_subset_target hedge (N.fine.cornerPoint_mem_off k) (not_not.1 h.2) h.1 b)
        (N.fine.cornerPoint_mem_regionOf_iff.2 hreg)
    · rw [if_neg h, if_neg fun h' => h ⟨hiff.1 h'.1, h'.2⟩]
  all_goals
    have hl := (N.fine.len_spec k).1
    set θ := N.fine.angleOf k + sgn (N.fine.forward k) * (N.fine.len k / 2)
    set i := N.fine.curveIndex k
    set m := N.fine.path (N.fine.family k) i θ
    have hcov : N.fine.Covers k (N.fine.family k) i θ (N.fine.forward k) :=
      ⟨rfl, rfl, rfl, _, ⟨half_pos hl, half_lt_self hl⟩, rfl⟩
    have hnc : m ∉ N.fine.crossings := (N.fine.len_spec k).2.2 _ ⟨half_pos hl, half_lt_self hl⟩
  · -- no jump: near the middle of the edge the sheet has one value
    change N.fine.cornerPoint (N.fine.flipDart k) ∈ closure (N.inclusion '' C.region) at h2
    change N.fine.family k = !b at hc
    change N.fine.cornerPoint k ∈ closure (N.inclusion '' C.region) at h1
    change L.part f b (N.fine.flipDart k) = L.part f b k
    by_cases hboth : N.fine.IsMarked N.marked k ∧ N.fine.IsMarked N.marked (N.fine.flipDart k)
    · unfold part
      rw [if_neg (fun h => h.2 hboth.2), if_neg (fun h => h.2 hboth.1)]
    have hmint : m ∈ interior (closure (N.inclusion '' C.region)) := by
      obtain ⟨U, hU, hUo, hmU⟩ := mem_nhds_iff.1 (hcov.eventually_regionOf_eq hnc)
      refine mem_interior.2 ⟨U, fun u hu => isClosed_closure.closure_subset
        (mem_closure_iff_frequently.2 (((mem_closure_iff_frequently.1 (N.fine.dense_off u)
          ).and_eventually (hUo.mem_nhds hu)).mono fun q hq => ?_)), hUo, hmU⟩
      rcases hU hq.2 hq.1 with h | h
      exacts [(N.isBounded.mem_iff_of_mem_regionOf (N.fine.cornerPoint_mem_off k)
          (h ▸ mem_connectedComponentIn hq.1 : q ∈ N.fine.cornerRegion k)).2 h1,
        (N.isBounded.mem_iff_of_mem_regionOf (N.fine.cornerPoint_mem_off _)
          (h ▸ mem_connectedComponentIn hq.1 :
            q ∈ N.fine.cornerRegion (N.fine.flipDart k))).2 h2]
    obtain ⟨p, hpm⟩ : m ∈ range N.inclusion := by
      have hcl : ∀ a, (∃ c v, N.fine.Covers a c i θ v ∧ c = N.fine.family k) →
          m ∈ closure (N.fine.cornerRegion a) := by
        rintro a ⟨c, v, ha, rfl⟩
        exact mem_closure_iff_frequently.2 ha.frequently_mem_cornerRegion
      rcases not_and_or.1 hboth with h | h
      exacts [N.closure_subset_range (N.fine.cornerPoint_mem_off _) (not_not.1 h)
          (hcl k ⟨_, _, hcov, rfl⟩),
        N.closure_subset_range (N.fine.cornerPoint_mem_off _) (not_not.1 h)
          (hcl _ ⟨_, _, hcov.flip, rfl⟩)]
    have hpi : p ∈ interior C.region := N.mem_interior_bounded_iff.1 (hpm ▸ hmint)
    have ht := L.mem_target_of_interior hedge hpi b
    rw [hpm] at ht
    have hzoff : (L.sheet b).symm m ∈ L.pair.off := L.pair.mem_off_iff.2 fun c hmem => by
      have hdown := Sheet.mem_union_of_mem L.curve_eq hmem
      rw [L.proj_symm ht] at hdown
      by_cases hcb : c = b
      · refine hnc (N.fine.path_mem_crossings_iff.2 ?_)
        have hmem' := N.refinement.union_subset c hdown
        rw [hcb] at hmem'
        change N.fine.path _ i θ ∈ _
        rw [show (!N.fine.family k) = b by rw [hc, Bool.not_not]]
        exact hmem'
      obtain rfl : c = !b := Bool.eq_not.2 hcb
      obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hmem
      have hm : N.coarse.curve (!b) j t = m := by
        rw [← L.curve_eq, Function.comp_apply, hjt, L.proj_symm ht]
      have ht' := L.mem_target_of_interior hedge hpi (!b)
      rw [hpm] at ht'
      have h := L.sheet_curve (!b) j t (hm.symm ▸ ht')
      rw [hm, hjt] at h
      exact L.notMem_source hedge hsep hpi b
        (hpm.symm ▸ h ▸ (L.sheet (!b)).map_target ht')
    have hnear : ∀ᶠ q in 𝓝 m, q ∈ (L.sheet b).target ∧
        f ((L.sheet b).symm q) = f ((L.sheet b).symm m) :=
      Filter.Eventually.and ((L.sheet b).open_target.mem_nhds ht)
        (((L.sheet b).continuousAt_symm ht).eventually (eventually_of_mem
          ((L.pair.isOpen_regionOf _).mem_nhds (mem_connectedComponentIn hzoff))
          fun w hw => hf _ hzoff w hw))
    have hval : ∀ a v, N.fine.Covers a (N.fine.family k) i θ v →
        N.fine.cornerPoint a ∈ closure (N.inclusion '' C.region) →
        L.part f b a = f ((L.sheet b).symm m) := by
      intro a v ha hain
      obtain ⟨q, hq, hqt, hqv⟩ := (ha.frequently_mem_cornerRegion.and_eventually hnear).exists
      rw [← hqv]
      unfold part
      by_cases hm : N.fine.IsMarked N.marked a
      · rw [if_neg (fun h => h.2 hm), eq_comm]
        refine L.eq_zero_of_marked_region hfW hpos hg (z := (L.sheet b).symm q) ?_ ?_
        · rw [L.proj_symm hqt]
          exact connectedComponentIn_subset _ _ hq
        · rw [L.proj_symm hqt, show N.fine.regionOf q = N.fine.cornerRegion a from
            (connectedComponentIn_eq hq).symm]
          exact hm
      · rw [if_pos ⟨hain, hm⟩]
        exact (L.apply_symm_eq hf (N.fine.cornerPoint_mem_off a)
          (L.regionOf_subset_target hedge (N.fine.cornerPoint_mem_off a) (not_not.1 hm) hain b)
          hq).symm
    rw [hval _ _ hcov.flip h2, hval _ _ hcov h1]
  · -- zero at a free edge: the sheet leaves every compact set there
    change ¬ N.fine.cornerPoint (N.fine.flipDart k) ∈ closure (N.inclusion '' C.region) at h2
    change N.fine.family k = b at hc
    change N.fine.cornerPoint k ∈ closure (N.inclusion '' C.region) at h1
    by_cases hm : N.fine.IsMarked N.marked k
    · exact if_neg fun h => h.2 hm
    set R := N.fine.cornerRegion k
    have hcl : m ∈ closure R := mem_closure_iff_frequently.2 hcov.frequently_mem_cornerRegion
    obtain ⟨p, hpm⟩ := N.closure_subset_range (N.fine.cornerPoint_mem_off k) (not_not.1 hm) hcl
    have hreg : p ∈ C.region := by
      rw [← N.mem_bounded_iff, hpm]
      exact by_contra fun h => N.isBounded.not_mem_of_covers hcov h h1
    have hfr : p ∈ frontier C.region := ⟨subset_closure hreg, fun h =>
      h2 (N.isBounded.mem_of_covers hcov.flip (by
        change m ∈ _; rw [← hpm]; exact N.mem_interior_bounded_iff.2 h))⟩
    have hpb : p ∈ C.freeEdge b := by
      rcases C.frontier_subset hfr with h | h <;> cases hb : b
      · exact absurd (N.fine.path_mem_crossings_iff.2 (by
          change m ∈ _; rw [← hpm, hc, hb]; exact N.edgeA_subset ⟨p, h, rfl⟩)) hnc
      · exact h
      · exact h
      · exact absurd (N.fine.path_mem_crossings_iff.2 (by
          change m ∈ _; rw [← hpm, hc, hb]; exact N.edgeB_subset ⟨p, h, rfl⟩)) hnc
    have ht : m ∈ (L.sheet (!b)).target := hpm ▸ L.mem_target _ p (C.notMem_freeEdge_not hpb)
    have hRt : R ⊆ (L.sheet b).target :=
      L.regionOf_subset_target hedge (N.fine.cornerPoint_mem_off k) (not_not.1 hm) h1 b
    show L.part f b k = 0
    unfold part
    rw [if_pos ⟨h1, hm⟩]
    by_contra hne
    have hKR : ∀ q ∈ R, (L.sheet b).symm q ∈ K := fun q hq => by_contra fun hout => by
      refine hne ?_
      rw [← L.apply_symm_eq hf (N.fine.cornerPoint_mem_off k) hRt hq]
      refine hsupp _ (Sheet.mem_off_of_mem_off L.curve_eq ?_) hout
      rw [L.proj_symm (hRt hq)]
      exact N.off_subset (connectedComponentIn_subset _ _ hq)
    have : (𝓝[R] m).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨z, -, hz⟩ := hK (f := map (L.sheet b).symm (𝓝[R] m))
      (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin hKR)))
    have hpz : L.proj z = m := by
      refine eq_of_nhds_neBot ((hz.map L.isLocalDiffeomorph.isLocalHomeomorph.continuous.continuousAt
        (tendsto_map (f := L.proj))).neBot.mono (inf_le_inf_left _ ?_))
      rw [map_map]
      exact (map_congr (eventually_nhdsWithin_of_forall fun q hq =>
        L.proj_symm (hRt hq))).trans_le ((map_id (f := 𝓝[R] m)).trans_le nhdsWithin_le_nhds)
    obtain ⟨u, hu⟩ := L.exists_singleton p hfr.2
    rw [hpm] at hu
    have hzsrc : z ∈ (L.sheet (!b)).source := by
      rw [(Set.ext_iff.1 hu z).1 hpz, ← (Set.ext_iff.1 hu _).1 (L.proj_symm ht)]
      exact (L.sheet (!b)).map_target ht
    obtain ⟨q, hq, hqR⟩ := ((frequently_map.1 (hz.frequently
      ((L.sheet (!b)).open_source.mem_nhds hzsrc))).and_eventually self_mem_nhdsWithin).exists
    obtain ⟨p', hp', rfl⟩ := exists_interior (connectedComponentIn_subset _ _ hqR)
      (by rw [CurvePair.regionOf, ← connectedComponentIn_eq hqR]; exact not_not.1 hm)
      ((N.isBounded.mem_iff_of_mem_regionOf (N.fine.cornerPoint_mem_off k) hqR).2 h1)
    exact L.notMem_source hedge hsep hp' b hq

/-- **The two sheets split the sum.** -/
theorem isSplit_part (hg : N.coarse.IsRegionConstant (Sheet.fibreSum L.proj f)) :
    N.isBounded.layout.IsSplit (N.fine.dartValue (Sheet.fibreSum L.proj f)) (L.part f false) := by
  refine ⟨L.isPart_part hedge hf hK hsupp hfW hpos hsep hg false, ?_⟩
  have h : N.isBounded.layout.restrict (N.fine.dartValue (Sheet.fibreSum L.proj f)) -
      L.part f false = L.part f true := funext fun k => by
    rw [Pi.sub_apply, ← L.part_add hedge hfW hsep hg k]
    ring
  rw [h]
  exact L.isPart_part hedge hf hK hsupp hfW hpos hsep hg true

open Classical in
/-- **One lift.**  Two non-negative functions upstairs, constant on regions, with compact support
and zero over the marked points, whose sums are one domain in the picture, agree off the
curves. -/
theorem eq_of_fibreSum_eq {f' : T → ℤ} (hf' : L.pair.IsRegionConstant f') {K' : Set T}
    (hK' : IsCompact K') (hsupp' : ∀ z ∈ L.pair.off, z ∉ K' → f' z = 0)
    (hfW' : ∀ z, L.proj z ∈ N.marked → f' z = 0) (hpos' : ∀ z ∈ L.pair.off, 0 ≤ f' z)
    {x y : SymmetricProductSpace N.Closed D.size}
    (hx : x ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    (hy : y ∈ torus (N.coarse.circles false) ∩ torus (N.coarse.circles true))
    (hdom : N.IsPictureDomain x y (Sheet.fibreSum L.proj f))
    (heq : ∀ q ∈ N.coarse.off, Sheet.fibreSum L.proj f' q = Sheet.fibreSum L.proj f q) :
    ∀ z ∈ L.pair.off, f' z = f z := by
  obtain ⟨x', hx', hpx⟩ := N.refinement.exists_extension x hx
  obtain ⟨y', hy', hpy⟩ := N.refinement.exists_extension y hy
  have hN := N.fine.isNiceDomain_of_defect N.isNice N.marked_subset_off N.exists_marked hx' hy'
    (N.refinement.isRegionConstant hdom.const)
    (N.refinement.defect_eq hdom.const hx hy hdom.defect hpx hpy)
    (fun q hq => hdom.nonneg q (N.off_subset hq)) hdom.marked
  have hg' : N.coarse.IsRegionConstant (Sheet.fibreSum L.proj f') :=
    Sheet.isRegionConstant_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre hf' hK' hsupp'
  have hD : N.fine.dartValue (Sheet.fibreSum L.proj f') =
      N.fine.dartValue (Sheet.fibreSum L.proj f) :=
    funext fun k => heq _ (N.off_subset (N.fine.cornerPoint_mem_off k))
  have hsplit' := L.isSplit_part hedge hf' hK' hsupp' hfW' hpos' hsep hg'
  rw [hD] at hsplit'
  have hpart : ∀ b k, L.part f' b k = L.part f b k := by
    have h0 := hsplit'.eq _ hN (L.isSplit_part hedge hf hK hsupp hfW hpos hsep hdom.const)
    intro b k
    cases b
    · exact congrFun h0 k
    · have h1 := L.part_add hedge hfW' hsep hg' k
      have h2 := L.part_add hedge hfW hsep hdom.const k
      rw [hD, congrFun h0 k] at h1
      omega
  intro z hz
  obtain ⟨_, hq, w, hw, rfl⟩ : ∃ q ∈ N.fine.off, q ∈ L.proj '' L.pair.regionOf z := by
    obtain ⟨q, h1, h2⟩ := mem_closure_iff.1 (N.fine.dense_off (L.proj z)) _
      (L.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (L.pair.isOpen_regionOf z))
      ⟨z, mem_connectedComponentIn hz, rfl⟩
    exact ⟨q, h2, h1⟩
  rw [← hf' z hz w hw, ← hf z hz w hw]
  obtain ⟨p, hp⟩ := L.mem_range w
  by_cases hpi : p ∈ interior C.region
  · by_cases hm : Disjoint (N.fine.regionOf (L.proj w)) N.marked
    · obtain ⟨b, hb⟩ := L.exists_sheet w p hpi hp.symm
      obtain ⟨k, hk⟩ := N.isNice.exists_corner hq hm
      have hin : N.fine.cornerPoint k ∈ closure (N.inclusion '' C.region) :=
        (N.isBounded.mem_iff_of_mem_regionOf hq (hk ▸ mem_connectedComponentIn
          (N.fine.cornerPoint_mem_off k))).2 (hp ▸ N.mem_bounded_iff.2 (interior_subset hpi))
      have hnm : ¬ N.fine.IsMarked N.marked k := not_not.2 (hk ▸ hm)
      have h := hpart b k
      unfold part at h
      rw [if_pos ⟨hin, hnm⟩, if_pos ⟨hin, hnm⟩] at h
      have hsub := L.regionOf_subset_target hedge (N.fine.cornerPoint_mem_off k)
        (show Disjoint (N.fine.cornerRegion k) N.marked from hk ▸ hm) hin b
      have hmem : L.proj w ∈ N.fine.cornerRegion k := hk ▸ mem_connectedComponentIn hq
      rw [← L.symm_proj hb, L.apply_symm_eq hf' (N.fine.cornerPoint_mem_off k) hsub hmem,
        L.apply_symm_eq hf (N.fine.cornerPoint_mem_off k) hsub hmem, h]
    · rw [L.eq_zero_of_marked_region hfW' hpos' hg' hq hm,
        L.eq_zero_of_marked_region hfW hpos hdom.const hq hm]
  · obtain ⟨u, hu⟩ := L.exists_singleton p hpi
    rw [hp] at hu
    have h1 := heq _ (N.off_subset hq)
    rw [Sheet.fibreSum_of_unique hu, Sheet.fibreSum_of_unique hu] at h1
    rwa [(Set.ext_iff.1 hu w).1 rfl]

end LiftedPair

end Sutured.BalancedDiagram.NicePicture
