/-
The arcs of an arc system quasi fill the outside of its disc.
-/
import Canon.Lemmas.Links2.SphereSystem.Collars
import Canon.Lemmas.Links3.Surface.DiscCut
import Canon.Lemmas.Links3.Surface.MarkedCentre
import Canon.Lemmas.Links3.Surface.RadialStrip
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcSystem
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Published3.Surface.QuasiFilling

/-!
# Arc systems and quasi filling families

A `Manifold3.SeifertIsotopy.ArcSystem` outside a disc of a surface consists of strips about arcs and
of charts of the discs into which the arcs cut the outside.  Its arcs are a quasi filling family of
the outside in the sense of `Published3.QuasiFills`.  Conversely, a quasi filling family comes from
an arc system exactly when its arcs have no common ends, each arc is the middle of a strip that
leaves the disc along rays, and each piece is a round disc in a chart.  So the general families
differ from the arc systems in three points: their arcs may have common ends and may reach the rim
in any direction, and a piece may be on both sides of an arc.

## Main results

* `Published3.Links.QuasiFilling.quasiFills_arcs`: the arcs of an arc system quasi fill the outside
  of the disc.
* `Published3.Links.QuasiFilling.exists_arcs_eq_iff`: the quasi filling families that come from an
  arc system.
-/

open Set Metric Topology Manifold3.SeifertIsotopy

namespace Published3.Links.QuasiFilling

variable {B : Type*} [TopologicalSpace B] {J : ℂ → B} {C : Set B}

/-- The arcs of an arc system, as paths outside the disc. -/
def arcs (A : ArcSystem J C) (i : Fin A.arcs) : C(unitInterval, ↥(J '' ball 0 1)ᶜ) where
  toFun t := ⟨A.strip i (t, 0), fun h => (A.strip_mem_ball_iff i _).1 h t.2⟩
  continuous_toFun :=
    ((A.isOpenEmbedding_strip i).continuous.comp (by fun_prop)).subtype_mk _

/-- The arcs of an arc system have no points in common, not even their ends. -/
theorem eq_of_arcs_eq (A : ArcSystem J C) {i j : Fin A.arcs} {s t : unitInterval}
    (h : arcs A i s = arcs A j t) : i = j ∧ s = t := by
  have h' : A.strip i (s, 0) = A.strip j (t, 0) := congrArg Subtype.val h
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (A.disjoint_strip hij) ⟨_, ⟨s.2, mem_univ _⟩, rfl⟩
      ⟨_, ⟨t.2, mem_univ _⟩, h'.symm⟩
  exact ⟨rfl, Subtype.ext (congrArg Prod.fst ((A.isOpenEmbedding_strip i).injective h'))⟩

/-- The open discs of an arc system are outside its disc. -/
theorem disc_subset_outside (A : ArcSystem J C) (j : Fin A.pieces) :
    A.disc j '' ball 0 1 ⊆ (J '' ball 0 1)ᶜ :=
  subset_compl_iff_disjoint_right.2
    ((A.disjoint_ball j).mono_left (image_mono ball_subset_closedBall))

variable {n : ℕ} {a : Fin n → C(unitInterval, ↥(J '' ball 0 1)ᶜ)}

/-- The components of what the arcs leave of the outside of the disc, in the surface. -/
def pieces (a : Fin n → C(unitInterval, ↥(J '' ball 0 1)ᶜ)) : Set (Set B) :=
  {V | ∃ x ∈ arcComplement a, Subtype.val '' connectedComponentIn (arcComplement a) x = V}

/-- The pieces are off the arcs and the rim. -/
theorem subset_of_mem_pieces {V : Set B} (hV : V ∈ pieces a) :
    V ⊆ Subtype.val '' arcComplement a := by
  obtain ⟨x, -, rfl⟩ := hV
  exact image_mono (connectedComponentIn_subset _ _)

/-- Every point off the arcs and the rim is in a piece. -/
theorem exists_mem_pieces {y : B} (hy : y ∈ Subtype.val '' arcComplement a) :
    ∃ V ∈ pieces a, y ∈ V := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨_, ⟨x, hx, rfl⟩, mem_image_of_mem _ (mem_connectedComponentIn hx)⟩

/-- A connected set off the arcs that meets a piece lies in it. -/
theorem subset_piece {V H : Set B} (hV : V ∈ pieces a) (hH : IsPreconnected H)
    (hHU : H ⊆ Subtype.val '' arcComplement a) (hne : (V ∩ H).Nonempty) : H ⊆ V := by
  obtain ⟨x, -, rfl⟩ := hV
  obtain ⟨_, ⟨y, hy, rfl⟩, hyH⟩ := hne
  have hS : H ⊆ (J '' ball 0 1)ᶜ := hHU.trans (image_subset_iff.2 fun z _ => z.2)
  have h := (isPreconnected_preimage hS hH).subset_connectedComponentIn
    (show y ∈ Subtype.val ⁻¹' H from hyH) fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hHU hz
      exact Subtype.ext hwz ▸ hw
  rw [← connectedComponentIn_eq hy] at h
  intro z hz
  exact ⟨⟨z, hS hz⟩, h hz, rfl⟩

/-- Pieces are connected. -/
theorem isPreconnected_piece {V : Set B} (hV : V ∈ pieces a) : IsPreconnected V := by
  obtain ⟨x, -, rfl⟩ := hV
  exact isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn

/-- Different pieces are disjoint. -/
theorem eq_of_inter_nonempty {V V' : Set B} (hV : V ∈ pieces a) (hV' : V' ∈ pieces a)
    (h : (V ∩ V').Nonempty) : V = V' :=
  (subset_piece hV' (isPreconnected_piece hV) (subset_of_mem_pieces hV)
    (by rwa [inter_comm])).antisymm
    (subset_piece hV (isPreconnected_piece hV') (subset_of_mem_pieces hV') h)

/-- If near each point outside the disc at most two connected sets are left by the arcs, there are
finitely many pieces. -/
theorem finite_pieces [CompactSpace B] (hJ : IsOpenEmbedding J)
    (h : ∀ y ∉ J '' ball 0 1, ∃ N ∈ 𝓝 y, ∃ H H' : Set B, IsPreconnected H ∧ IsPreconnected H' ∧
      H ∪ H' ⊆ Subtype.val '' arcComplement a ∧
        N ∩ Subtype.val '' arcComplement a ⊆ H ∪ H') : (pieces a).Finite := by
  have hK : IsCompact (J '' ball 0 1)ᶜ := (hJ.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  choose! N hN H H' hH hH' hU hNU using h
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover N hN
  have hsub : ∀ K : Set B, IsPreconnected K → K ⊆ Subtype.val '' arcComplement a →
      {V ∈ pieces a | (V ∩ K).Nonempty}.Subsingleton := fun K hK hKU V hV V' hV' => by
    obtain ⟨z, hz, hzK⟩ := hV.2
    exact eq_of_inter_nonempty hV.1 hV'.1 ⟨z, hz, subset_piece hV'.1 hK hKU hV'.2 hzK⟩
  refine (t.finite_toSet.biUnion fun y hy => ((hsub (H y) (hH y (ht y hy))
    (subset_union_left.trans (hU y (ht y hy)))).finite.union
      (hsub (H' y) (hH' y (ht y hy)) (subset_union_right.trans (hU y (ht y hy)))).finite)).subset
      fun V hV => ?_
  obtain ⟨x, hx, rfl⟩ := hV
  have hxV := mem_image_of_mem Subtype.val (mem_connectedComponentIn hx)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov x.2)
  refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
  exact (hNU y (ht y hy) ⟨hxy, x, hx, rfl⟩).imp (fun h => ⟨⟨x, hx, rfl⟩, _, hxV, h⟩)
    fun h => ⟨⟨x, hx, rfl⟩, _, hxV, h⟩

variable [T2Space B] [ChartedSpace ℂ B]

/-- The boundary of the outside of the disc is the circle. -/
theorem boundary_outside (hJ : IsOpenEmbedding J) :
    TopManifold.boundary 2 ↥(J '' ball 0 1)ᶜ = Subtype.val ⁻¹' (J '' sphere 0 1) := by
  let c := Complex.orthonormalBasisOneI.repr
  have hcl : closure (J '' ball 0 1) = J '' closedBall 0 1 := by
    refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 1).image hJ.continuous).isClosed) ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact image_closure_subset_closure_image hJ.continuous
  have hf : frontier (J '' ball 0 1)ᶜ = J '' sphere 0 1 := by
    rw [frontier_compl, (hJ.isOpenMap _ isOpen_ball).frontier_eq, hcl, ← image_sdiff hJ.injective,
      closedBall_sdiff_ball]
  rw [TopManifold.boundary_of_flatSide (n := 1)
    (fun x => ⟨(chartAt ℂ x).transHomeomorph c.toHomeomorph, mem_chart_source ℂ x⟩), hf]
  rw [hf]
  rintro _ ⟨v, hv, rfl⟩
  have hp : (J ∘ c.symm) ⁻¹' (J '' ball 0 1)ᶜ = (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    ext w
    simp [hJ.injective.mem_set_image]
  have h := TopManifold.isFlatSideAt_compl_ball 1 (c v) (by
    rw [frontier_compl, frontier_ball _ one_ne_zero]
    simpa using hv)
  rw [← hp] at h
  simpa using h.of_isOpenEmbedding (hJ.comp c.symm.toHomeomorph.isOpenEmbedding)

/-- The complement of the arcs consists of the open discs of the system. -/
theorem arcComplement_arcs (hJ : IsOpenEmbedding J) (A : ArcSystem J C) :
    arcComplement (arcs A) =
      ⋃ j, (Subtype.val ⁻¹' (A.disc j '' ball 0 1) : Set ↥(J '' ball 0 1)ᶜ) := by
  ext x
  rw [arcComplement, boundary_outside hJ, mem_compl_iff, mem_union, mem_iUnion, mem_iUnion, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, v, hv, hx⟩ := mem_iUnion.1 (A.cover x.2)
    refine ⟨j, v, ?_, hx⟩
    by_contra hv'
    rcases A.sphere_subset j ⟨v, by rw [← closedBall_sdiff_ball]; exact ⟨hv, hv'⟩, hx⟩ with h | h
    · rw [← ball_union_sphere, image_union] at h
      exact h.elim x.2 h1
    · obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 h
      exact h2 ⟨i, ⟨t, ht⟩, Subtype.ext hit⟩
  · rintro ⟨j, hj⟩
    refine ⟨fun h => A.ball_subset j hj (Or.inl (image_mono sphere_subset_closedBall h)), ?_⟩
    rintro ⟨i, t, rfl⟩
    exact A.ball_subset j hj (Or.inr (mem_iUnion.2 ⟨i, t, t.2, rfl⟩))

/-- A component of what the arcs of an arc system leave is an open disc of the system. -/
theorem connectedComponentIn_arcComplement (hJ : IsOpenEmbedding J) (A : ArcSystem J C)
    {x : ↥(J '' ball 0 1)ᶜ} {j : Fin A.pieces} (hj : (x : B) ∈ A.disc j '' ball 0 1) :
    connectedComponentIn (arcComplement (arcs A)) x = Subtype.val ⁻¹' (A.disc j '' ball 0 1) :=
  connectedComponentIn_eq_of_partition
    (V := fun k => (Subtype.val ⁻¹' (A.disc k '' ball 0 1) : Set ↥(J '' ball 0 1)ᶜ))
    (fun k => ((A.isOpenEmbedding_disc k).isOpenMap _ isOpen_ball).preimage
      continuous_subtype_val)
    (fun k => isPreconnected_preimage (disc_subset_outside A k)
      ((convex_ball 0 1).isPreconnected.image _
        (A.isOpenEmbedding_disc k).continuous.continuousOn))
    (fun k _ hkl => disjoint_left.2 fun _ hk hl => A.ball_subset k hk (Or.inr
      (A.inter_subset hkl ⟨image_mono ball_subset_closedBall hk,
        image_mono ball_subset_closedBall hl⟩))) (arcComplement_arcs hJ A) hj

/-- **The arcs of an arc system quasi fill the outside of the disc.** -/
theorem quasiFills_arcs (hJ : IsOpenEmbedding J) (A : ArcSystem J C) :
    Published3.QuasiFills (Subtype.val ⁻¹' C) (arcs A) := by
  refine ⟨⟨fun i t => ?_, fun i t => A.strip_notMem i _, fun i j s t hst _ =>
    eq_of_arcs_eq A hst⟩, fun x hx => ?_⟩
  · rw [boundary_outside hJ]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 (A.arcSet_inter_subset hJ
        ⟨mem_iUnion.2 ⟨i, t, t.2, rfl⟩, image_mono sphere_subset_closedBall h⟩)
      exact hj.imp (fun h => (eq_of_arcs_eq A (i := i) (j := j) (t := 0) (Subtype.ext h)).2)
        fun h => (eq_of_arcs_eq A (i := i) (j := j) (t := 1) (Subtype.ext h)).2
    · obtain ⟨ε, hε, a, b, -, -, hab⟩ := A.radial i
      rintro (rfl | rfl)
      · exact ⟨_, by simp [Circle.norm_coe], ((hab 0 0).1 ⟨le_rfl, hε.le⟩).symm⟩
      · exact ⟨_, by norm_num [Circle.norm_coe], ((hab 1 0).2 ⟨by linarith, le_rfl⟩).symm⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (arcComplement_arcs hJ A ▸ hx)
    rw [connectedComponentIn_arcComplement hJ A hj]
    refine ⟨?_, fun y hy z hz => Subtype.ext ?_⟩
    · have h : Subtype.val '' (Subtype.val ⁻¹' (A.disc j '' ball 0 1) : Set ↥(J '' ball 0 1)ᶜ) =
          A.disc j '' ball 0 1 := by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (disc_subset_outside A j)]
      exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)).trans
        (((A.isOpenEmbedding_disc j).isEmbedding.homeomorphImage _).symm.trans
          Homeomorph.unitBall.symm)⟩
    · have h : ∀ y ∈ (Subtype.val ⁻¹' (A.disc j '' ball 0 1) ∩ Subtype.val ⁻¹' C :
          Set ↥(J '' ball 0 1)ᶜ), (y : B) = A.disc j 0 := by
        rintro y ⟨⟨v, -, hv⟩, hy⟩
        by_contra hne
        exact A.disc_notMem j v (fun h => hne (by rw [← hv, h])) (hv ▸ hy)
      exact (h y hy).trans (h z hz).symm

/-- The points off the disc, its rim and the arcs. -/
theorem mem_image_arcComplement (hJ : IsOpenEmbedding J) {y : B} :
    y ∈ Subtype.val '' arcComplement a ↔
      y ∉ J '' closedBall 0 1 ∧ ∀ i t, (a i t : B) ≠ y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [arcComplement, boundary_outside hJ, mem_compl_iff, mem_union, not_or] at hx
    refine ⟨fun h => ?_, fun i t h => hx.2 (mem_iUnion.2 ⟨i, t, Subtype.ext h⟩)⟩
    rw [← ball_union_sphere, image_union] at h
    exact h.elim x.2 hx.1
  · rintro ⟨h1, h2⟩
    refine ⟨⟨y, fun h => h1 (image_mono ball_subset_closedBall h)⟩, ?_, rfl⟩
    rw [arcComplement, boundary_outside hJ, mem_compl_iff, mem_union, not_or]
    refine ⟨fun h => h1 (image_mono sphere_subset_closedBall h), fun h => ?_⟩
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 h
    exact h2 i t (congrArg Subtype.val hit)

/-- **The sides at a point.**  If the arcs have radial strips, a point outside the disc is beside
one piece, or beside at most two if it is on an arc. -/
theorem exists_sides (hJ : IsOpenEmbedding J) (hV : ∀ V ∈ pieces a, IsOpen V)
    {S : Fin n → ℝ × ℝ → B} (hS : ∀ i, IsRadialStrip J (fun t => (a i t : B)) (S i))
    (hSJ : ∀ i q, S i q ∈ J '' ball 0 1 ↔ q.1 ∉ Icc (0 : ℝ) 1)
    (hSd : Pairwise fun i j => Disjoint (range (S i)) (range (S j))) {y : B}
    (hy : y ∉ J '' ball 0 1) :
    ∃ N ∈ 𝓝 y, ∃ H H' : Set B, IsPreconnected H ∧ IsPreconnected H' ∧
      H ∪ H' ⊆ Subtype.val '' arcComplement a ∧ N ∩ Subtype.val '' arcComplement a ⊆ H ∪ H' ∧
        y ∈ closure H ∧ ((∀ i t, (a i t : B) ≠ y) → H' = ∅) := by
  by_cases hyU : y ∈ Subtype.val '' arcComplement a
  · obtain ⟨V, hVp, hyV⟩ := exists_mem_pieces hyU
    refine ⟨V, (hV V hVp).mem_nhds hyV, V, ∅, isPreconnected_piece hVp, isPreconnected_empty, ?_,
      ?_, subset_closure hyV, fun _ => rfl⟩
    · rw [union_empty]
      exact subset_of_mem_pieces hVp
    · rw [union_empty]
      exact inter_subset_left
  by_cases hya : ∃ i t, (a i t : B) = y
  · obtain ⟨i, t, rfl⟩ := hya
    have hSo := (hS i).isOpenEmbedding
    have hsub : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 ≠ 0 →
        S i q ∈ Subtype.val '' arcComplement a := by
      intro q hq hq2
      refine (mem_image_arcComplement hJ).2 ⟨fun h => ?_, fun j s hjs => ?_⟩
      · obtain ⟨z, hz, hzq⟩ := h
        rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
        obtain ⟨_, ⟨p, hp, rfl⟩, hpJ⟩ := mem_closure_iff.1
          (image_closure_subset_closure_image hJ.continuous (mem_image_of_mem J hz)) _
          (hSo.isOpenMap _ (isOpen_Ioo.prod isOpen_univ))
          (hzq ▸ mem_image_of_mem (S i) (mk_mem_prod hq (mem_univ q.2)))
        exact (hSJ i p).1 hpJ (Ioo_subset_Icc_self hp.1)
      · rw [← (hS j).apply_zero s] at hjs
        by_cases hij : i = j
        · subst hij
          exact hq2 (congrArg Prod.snd (hSo.injective hjs)).symm
        · exact disjoint_left.1 (hSd hij) (mem_range_self q) (hjs ▸ mem_range_self _)
    refine ⟨range (S i), hSo.isOpen_range.mem_nhds ⟨_, (hS i).apply_zero t⟩,
      S i '' (Ioo 0 1 ×ˢ Ioi 0), S i '' (Ioo 0 1 ×ˢ Iio 0),
      (isPreconnected_Ioo.prod isPreconnected_Ioi).image _ hSo.continuous.continuousOn,
      (isPreconnected_Ioo.prod isPreconnected_Iio).image _ hSo.continuous.continuousOn,
      union_subset ?_ ?_, ?_, ?_, fun h => (h i t rfl).elim⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hsub q hq.1 (ne_of_gt hq.2)
    · rintro _ ⟨q, hq, rfl⟩
      exact hsub q hq.1 (ne_of_lt hq.2)
    · rintro _ ⟨⟨q, rfl⟩, hq⟩
      obtain ⟨h1, h2⟩ := (mem_image_arcComplement hJ).1 hq
      have hq1 : q.1 ∈ Icc (0 : ℝ) 1 :=
        not_not.1 fun h => h1 (image_mono ball_subset_closedBall ((hSJ i q).2 h))
      obtain ⟨ε, hε, b, c, -, -, hr⟩ := (hS i).radial
      have hq0 : q.1 ≠ 0 := fun h => h1 ⟨((1 + q.1 : ℝ) : ℂ) * b q.2, by simp [h, Circle.norm_coe],
        ((hr q.1 q.2).1 ⟨h.ge, h.le.trans hε.le⟩).symm⟩
      have hq1' : q.1 ≠ 1 := fun h => h1 ⟨((2 - q.1 : ℝ) : ℂ) * c q.2, by
        norm_num [h, Circle.norm_coe],
        ((hr q.1 q.2).2 ⟨by linarith, h.le⟩).symm⟩
      have hI : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hq1.1 hq0.symm, lt_of_le_of_ne hq1.2 hq1'⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact Or.inr ⟨q, ⟨hI, h⟩, rfl⟩
      · exact absurd (((hS i).apply_zero ⟨q.1, hq1⟩).symm.trans
          (congrArg (S i) (Prod.ext rfl h.symm : ((q.1, 0) : ℝ × ℝ) = q))) (h2 i _)
      · exact Or.inl ⟨q, ⟨hI, h⟩, rfl⟩
    · rw [← (hS i).apply_zero t]
      refine image_closure_subset_closure_image hSo.continuous (mem_image_of_mem (S i) ?_)
      rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioi]
      exact ⟨t.2, mem_Ici.2 le_rfl⟩
  · have hyJ : y ∈ J '' closedBall 0 1 := by
      by_contra h
      exact hyU ((mem_image_arcComplement hJ).2 ⟨h, fun i t h => hya ⟨i, t, h⟩⟩)
    rw [← ball_union_sphere, image_union] at hyJ
    obtain ⟨u, hu, rfl⟩ := hyJ.resolve_left hy
    have hO : IsOpen (⋃ i, range fun t => (a i t : B))ᶜ :=
      (isCompact_iUnion fun i => isCompact_range (by fun_prop)).isClosed.isOpen_compl
    obtain ⟨N, hN, H, hH, hHO, hNH, hcl⟩ := exists_rim_side hJ ⟨u, hu⟩ hO fun h => by
      obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact hya ⟨i, t, h⟩
    refine ⟨N, hN, H, ∅, hH, isPreconnected_empty, ?_, ?_, hcl, fun _ => rfl⟩
    · rw [union_empty]
      exact fun z hz => (mem_image_arcComplement hJ).2 ⟨(hHO hz).2, fun i t h =>
        (hHO hz).1 (mem_iUnion.2 ⟨i, t, h⟩)⟩
    · rw [union_empty]
      exact fun z hz => hNH ⟨hz.1, ((mem_image_arcComplement hJ).1 hz.2).1⟩

/-- **Which quasi filling families come from an arc system.**  On a closed surface with finitely
many punctures, all off the closed disc, they are those whose arcs have no common ends and radial
strips, and whose pieces are discs of charts. -/
theorem exists_arcs_eq_iff [CompactSpace B] (hJ : IsOpenEmbedding J) (hC : C.Finite)
    (hd : Disjoint (J '' closedBall 0 1) C) (a : Fin n → C(unitInterval, ↥(J '' ball 0 1)ᶜ)) :
    (∃ (A : ArcSystem J C) (h : n = A.arcs), ∀ i, a i = arcs A (Fin.cast h i)) ↔
      Published3.QuasiFills (Subtype.val ⁻¹' C) a ∧
      (∀ i j s t, a i s = a j t → i = j ∧ s = t) ∧
      (∀ i, ∃ S, IsRadialStrip J (fun t => (a i t : B)) S) ∧
      ∀ x ∈ arcComplement a, ∃ D : ℂ → B, IsOpenEmbedding D ∧
        D '' ball 0 1 = Subtype.val '' connectedComponentIn (arcComplement a) x := by
  constructor
  · rintro ⟨A, rfl, h⟩
    obtain rfl : a = arcs A := funext h
    refine ⟨quasiFills_arcs hJ A, fun i j s t h => eq_of_arcs_eq A h, fun i => ⟨A.strip i,
      A.isOpenEmbedding_strip i, fun t => rfl, A.radial i⟩, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (arcComplement_arcs hJ A ▸ hx)
    refine ⟨A.disc j, A.isOpenEmbedding_disc j, ?_⟩
    rw [connectedComponentIn_arcComplement hJ A hj, Subtype.image_preimage_coe,
      inter_eq_right.2 (disc_subset_outside A j)]
  rintro ⟨hq, hinj, hS, hD⟩
  have hCc : IsClosed C := hC.isClosed
  have hac : ∀ i, Continuous fun t => (a i t : B) := fun i => by fun_prop
  -- thin strips
  obtain ⟨W, hW, hKW, hWd⟩ := Published2.SphereSystem.exists_disjoint_nhds
    (K := fun i => range fun t => (a i t : B)) (fun i => isCompact_range (hac i))
    fun i j hij => disjoint_left.2 fun y ⟨t, ht⟩ ⟨s, hs⟩ =>
      hij (hinj i j t s (Subtype.ext (ht.trans hs.symm))).1
  choose S₀ hS₀ using hS
  choose S hS hSW hSJ using fun i => (hS₀ i).exists_thin hJ (fun t ht => (hq.1.1 i t).1 (by
    rw [boundary_outside hJ]
    rw [← ball_union_sphere, image_union] at ht
    exact ht.resolve_left (a i t).2)) ((hW i).inter hCc.isOpen_compl)
    fun t => ⟨hKW i (mem_range_self t), hq.1.2.1 i t⟩
  have hSd : Pairwise fun i j => Disjoint (range (S i)) (range (S j)) := fun i j hij =>
    (hWd hij).mono ((hSW i).trans inter_subset_left) ((hSW j).trans inter_subset_left)
  -- the pieces
  have hVo : ∀ V ∈ pieces a, IsOpen V := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨D, hD, hDx⟩ := hD x hx
    exact hDx ▸ hD.isOpenMap _ isOpen_ball
  have hsides := fun y => exists_sides hJ hVo hS hSJ hSd (y := y)
  have hfin := finite_pieces hJ fun y hy => by
    obtain ⟨N, hN, H, H', h1, h2, h3, h4, -⟩ := hsides y hy
    exact ⟨N, hN, H, H', h1, h2, h3, h4⟩
  have hcl : ∀ V ∈ pieces a, ∀ y ∈ closure V, y ∈ Subtype.val '' arcComplement a → y ∈ V := by
    intro V hV y hy hyU
    obtain ⟨V', hV', hyV'⟩ := exists_mem_pieces hyU
    rwa [eq_of_inter_nonempty hV hV'
      (inter_comm V V' ▸ mem_closure_iff.1 hy V' (hVo V' hV') hyV')]
  have hout : ∀ V ∈ pieces a, closure V ⊆ (J '' ball 0 1)ᶜ := fun V hV =>
    closure_minimal ((subset_of_mem_pieces hV).trans (image_subset_iff.2 fun z _ => z.2))
      (hJ.isOpenMap _ isOpen_ball).isClosed_compl
  have hg : ∀ V : pieces a, ∃ g : ℂ → B, IsOpenEmbedding g ∧ g '' ball 0 1 = V ∧
      ∀ v, v ≠ 0 → g v ∉ C := by
    rintro ⟨_, x, hx, rfl⟩
    have hV : Subtype.val '' connectedComponentIn (arcComplement a) x ∈ pieces a := ⟨x, hx, rfl⟩
    obtain ⟨D, hDo, hDx⟩ := hD x hx
    rw [← hDx] at hV
    obtain ⟨g, hg, hgD, hgC⟩ := exists_chart_notMem hDo hC (fun y hy z hz => by
      rw [hDx] at hy hz
      obtain ⟨⟨y, hy, rfl⟩, hyC⟩ := hy
      obtain ⟨⟨z, hz, rfl⟩, hzC⟩ := hz
      exact congrArg Subtype.val ((hq.2 x hx).2 ⟨hy, hyC⟩ ⟨hz, hzC⟩))
        (disjoint_left.2 fun y hy hyC => by
      obtain ⟨v, hv, rfl⟩ := hy
      have hvc : D v ∈ closure (D '' ball 0 1) := image_closure_subset_closure_image hDo.continuous
        (mem_image_of_mem D (by
          rw [closure_ball _ one_ne_zero]
          exact sphere_subset_closedBall hv))
      have h1 := hcl _ hV _ hvc ((mem_image_arcComplement hJ).2
        ⟨fun h => disjoint_left.1 hd h hyC, fun i t h => hq.1.2.1 i t (by
          rw [mem_preimage, h]
          exact hyC)⟩)
      rw [hDo.injective.mem_set_image, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at h1
      exact lt_irrefl _ h1)
    exact ⟨g, hg, hgD.trans hDx, hgC⟩
  choose g hgo hgV hgC using hg
  have hgc : ∀ V : pieces a, g V '' closedBall 0 1 = closure V := fun V => by
    refine Subset.antisymm ?_ ?_
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact (image_closure_subset_closure_image (hgo V).continuous).trans_eq (by rw [hgV])
    · rw [← hgV]
      exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall 0 1).image (hgo V).continuous).isClosed
  have : Finite (pieces a) := hfin
  let e := (Finite.equivFin (pieces a)).symm
  have harc : ∀ y, y ∈ ⋃ i, (fun t => S i (t, 0)) '' Icc (0 : ℝ) 1 ↔ ∃ i t, (a i t : B) = y := by
    intro y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, t, ht, rfl⟩
      exact ⟨i, ⟨t, ht⟩, ((hS i).apply_zero ⟨t, ht⟩).symm⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨i, t, t.2, (hS i).apply_zero t⟩
  refine ⟨{
    arcs := n
    strip := S
    isOpenEmbedding_strip := fun i => (hS i).isOpenEmbedding
    strip_notMem := fun i q => (hSW i (mem_range_self q)).2
    strip_mem_ball_iff := hSJ
    disjoint_strip := fun i j hij =>
      (hSd hij).mono (image_subset_range _ _) (image_subset_range _ _)
    radial := fun i => (hS i).radial
    pieces := Nat.card (pieces a)
    disc := fun j => g (e j)
    isOpenEmbedding_disc := fun j => hgo _
    disc_notMem := fun j => hgC _
    disjoint_ball := fun j => by
      rw [hgc]
      exact subset_compl_iff_disjoint_right.1 (hout _ (e j).2)
    cover := fun y hy => by
      obtain ⟨N, hN, H, H', hH, -, hHU, -, hyH, -⟩ := hsides y hy
      obtain ⟨h, hh⟩ := closure_nonempty_iff.1 ⟨y, hyH⟩
      obtain ⟨V, hV, hhV⟩ := exists_mem_pieces (hHU (Or.inl hh))
      refine mem_iUnion.2 ⟨e.symm ⟨V, hV⟩, ?_⟩
      rw [hgc, e.apply_symm_apply]
      exact closure_mono (subset_piece hV hH (subset_union_left.trans hHU) ⟨h, hhV, hh⟩) hyH
    ball_subset := fun j y hy => by
      rw [hgV] at hy
      obtain ⟨h1, h2⟩ := (mem_image_arcComplement hJ).1 (subset_of_mem_pieces (e j).2 hy)
      rintro (h | h)
      · exact h1 h
      · obtain ⟨i, t, h⟩ := (harc y).1 h
        exact h2 i t h
    sphere_subset := fun j y hy => by
      by_contra h
      rw [mem_union, not_or, harc] at h
      have h1 : y ∈ closure (e j : Set B) := hgc (e j) ▸ image_mono sphere_subset_closedBall hy
      have h2 := hcl _ (e j).2 y h1 ((mem_image_arcComplement hJ).2
        ⟨h.1, fun i t hit => h.2 ⟨i, t, hit⟩⟩)
      rw [← hgV] at h2
      obtain ⟨v, hv, rfl⟩ := hy
      rw [(hgo _).injective.mem_set_image, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at h2
      exact lt_irrefl _ h2
    inter_subset := fun j k hjk y hy => by
      by_contra h
      rw [harc] at h
      rw [hgc, hgc] at hy
      obtain ⟨N, hN, H, H', hH, -, hHU, hNU, -, hH'⟩ := hsides y (hout _ (e j).2 hy.1)
      rw [hH' fun i t hit => h ⟨i, t, hit⟩, union_empty] at hHU hNU
      have hm : ∀ j, y ∈ closure (e j : Set B) → H ⊆ e j ∧ H.Nonempty := fun j hj => by
        obtain ⟨z, hzN, hz⟩ := mem_closure_iff_nhds.1 hj N hN
        have hzH := hNU ⟨hzN, subset_of_mem_pieces (e j).2 hz⟩
        exact ⟨subset_piece (e j).2 hH hHU ⟨z, hz, hzH⟩, z, hzH⟩
      obtain ⟨h1, z, hz⟩ := hm j hy.1
      exact hjk (e.injective (Subtype.ext (eq_of_inter_nonempty (e j).2 (e k).2
        ⟨z, h1 hz, (hm k hy.2).1 hz⟩))) }, rfl, fun i => ContinuousMap.ext fun t =>
          Subtype.ext ((hS i).apply_zero t).symm⟩

end Published3.Links.QuasiFilling
