import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.ConedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EdgeStar
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfTetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.PolyhedralModel
import Canon.Other.Proofs.Lemmas.Topology.BandSlide

/-!
# Every compact three-manifold has a triangulation with truncated corners

A compact smooth three-manifold is the space of a finite complex. With the cone on the boundary
triangles added and cut off at the apex, what is left differs from the complex by a band over the
boundary, and sliding the band along a collar takes the cut onto the boundary.

## Main results

* `Canon.exists_homeomorph_truncatedSimplices_conedBoundary`
* `Canon.nonempty_gluedTriangulation`
-/

noncomputable section

open Set Topology Geometry
open scoped Manifold ContDiff

namespace Canon

open TriangleSurface

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point at height `τ` on the segment from a point of a complex to an apex, in the coordinates
at the vertices and the apex. -/
def conePoint (K : SimplicialComplex ℝ E) (τ : ℝ) (x : E) : Option E → ℝ :=
  fun o ↦ o.elim τ fun v ↦ (1 - τ) * bary K v x

variable {K : SimplicialComplex ℝ E}

/-- Below the apex a point of the cone determines its foot. -/
theorem eq_of_conePoint_eq {τ : ℝ} (hτ : τ < 1) {x x' : E} (hx : x ∈ K.space) (hx' : x' ∈ K.space)
    (h : conePoint K τ x = conePoint K τ x') : x = x' := by
  have hb : ∀ v, bary K v x = bary K v x' := fun v ↦
    mul_left_cancel₀ (sub_pos.2 hτ).ne' (congrFun h (some v))
  have hid : ∀ y ∈ K.space, vertexMap K id y = y := fun y hy ↦ by
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    simpa [vertexMap_eq_sum hs hys] using (bary_spec hs hys).2.2.2
  rw [← hid x hx, ← hid x' hx']
  simp [vertexMap, hb]

variable [FiniteDimensional ℝ E] [DecidableEq E]

variable (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
include hX

/-- The truncated simplices of the coned boundary contain the complex and the truncated cone over
its boundary. -/
theorem conePoint_mem_truncatedSimplices {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (2 / 3)) {x : E}
    (hx : x ∈ K.space) (hor : τ = 0 ∨ x ∈ plBoundary 3 K.space) :
    conePoint K τ x ∈ truncatedSimplices (conedBoundary (topFaces hK 3)) (· = none) := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
  have hnn : ∀ w, 0 ≤ conePoint K τ x w := Option.forall.2 ⟨hτ.1, fun v ↦
    mul_nonneg (by linarith [hτ.2]) ((bary_spec hs (openFace_subset_convexHull s hxs)).1 v)⟩
  refine ⟨?_, fun w hw ↦ hw ▸ hτ.2⟩
  rcases hor with rfl | hb
  · obtain ⟨q, hq, hsq⟩ := exists_topFace_superset hK hX hs
    obtain ⟨-, h0, h1, -⟩ := bary_spec ((mem_topFaces hK).1 hq).1
      (convexHull_mono (Finset.coe_subset.2 hsq) (openFace_subset_convexHull s hxs))
    refine ⟨_, mem_conedBoundary.2 (.inl ⟨q, hq, rfl⟩), ?_, hnn, ?_⟩
    · refine Option.forall.2 ⟨fun _ ↦ rfl, fun v hv ↦ ?_⟩
      simp [conePoint, h0 v (by simpa using hv)]
    · simp [conePoint, h1]
  · obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hK hX hs hxs hb
    obtain ⟨-, h0, h1, -⟩ := bary_spec ((mem_boundaryTriangles_topFaces hK).1 hu).1
      (convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hxs))
    refine ⟨_, mem_conedBoundary.2 (.inr ⟨u, hu, rfl⟩), ?_, hnn, ?_⟩
    · refine Option.forall.2 ⟨fun h ↦ absurd (by simp) h, fun v hv ↦ ?_⟩
      simp [conePoint, h0 v (by simpa using hv)]
    · rw [Finset.sum_insertNone]
      simp [conePoint, ← Finset.mul_sum, h1]

/-- A point of the truncated simplices of the coned boundary lies over a point of the complex, and
off the complex over one of the boundary. -/
theorem exists_conePoint_eq
    (y : truncatedSimplices (conedBoundary (topFaces hK 3)) (· = none)) :
    ∃ x : K.space, conePoint K (y.1 none) x = y.1 ∧
      (y.1 none ≠ 0 → x.1 ∈ plBoundary 3 K.space) := by
  obtain ⟨y, ⟨q, hq, hq0, hy0, hy1⟩, hyI⟩ := y
  obtain ⟨d, hd, hd0, hd1, hdb⟩ : ∃ d ∈ K.faces, (∀ v ∉ d, y (some v) = 0) ∧
      ∑ v ∈ d, y (some v) = 1 - y none ∧
      (y none ≠ 0 → convexHull ℝ (d : Set E) ⊆ plBoundary 3 K.space) := by
    obtain ⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩ := mem_conedBoundary.1 hq
    · have hn : y none = 0 := hq0 none (by simp)
      exact ⟨p, ((mem_topFaces hK).1 hp).1, fun v hv ↦ hq0 _ (by simpa using hv),
        by simpa [hn] using hy1, fun h ↦ absurd hn h⟩
    · rw [Finset.sum_insertNone] at hy1
      exact ⟨u, ((mem_boundaryTriangles_topFaces hK).1 hu).1,
        fun v hv ↦ hq0 _ (by simpa using hv), by linarith,
        fun _ ↦ convexHull_subset_plBoundary hK hX hu⟩
  have hlt : 0 < 1 - y none := by linarith [hyI none rfl]
  have hw0 : ∀ v ∈ d, 0 ≤ y (some v) / (1 - y none) := fun v _ ↦ div_nonneg (hy0 _) hlt.le
  have hw1 : ∑ v ∈ d, y (some v) / (1 - y none) = 1 := by
    rw [← Finset.sum_div, hd1, div_self hlt.ne']
  have hx : ∑ v ∈ d, (y (some v) / (1 - y none)) • v ∈ convexHull ℝ (d : Set E) :=
    Finset.mem_convexHull'.2 ⟨_, hw0, hw1, rfl⟩
  refine ⟨⟨_, K.convexHull_subset_space hd hx⟩, funext (Option.forall.2 ⟨rfl, fun v ↦ ?_⟩),
    fun h ↦ hdb h hx⟩
  simp only [conePoint, Option.elim_some, bary_eq hd hw0 hw1]
  by_cases hv : v ∈ d
  · rw [if_pos hv, mul_div_cancel₀ _ hlt.ne']
  · rw [if_neg hv, mul_zero, hd0 v hv]

/-- For a complex which is a three-manifold, the coned boundary cut off at the apex is homeomorphic
to the space, the cut going onto the boundary. -/
theorem exists_homeomorph_truncatedSimplices_conedBoundary
    (hM : IsTopologicalManifoldWithBoundary 3 K.space) :
    ∃ e : truncatedSimplices (conedBoundary (topFaces hK 3)) (· = none) ≃ₜ K.space,
      e '' {y | y.1 none = 2 / 3} = manifoldBoundary 3 K.space := by
  classical
  let Y := truncatedSimplices (conedBoundary (topFaces hK 3)) (· = none)
  have hsurj := exists_conePoint_eq hK hX
  -- the band: the cone over the boundary followed by a collar
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    ((⟨subset_rfl, fun _ hs _ ↦ K.convexHull_subset_space hs⟩ : IsCellUnion K K.space).isCompact hK)
  obtain ⟨U, c, -, hU, hc, hc0, -, -⟩ := hM.exists_collar (isCompact_univ (X := K.space))
  let Z := plBoundary 3 K.space
  have : CompactSpace Z :=
    isCompact_iff_compactSpace.1 ((isCellUnion_plBoundary hK hX).isCompact hK)
  let base : Z → U := fun z ↦
    ⟨⟨⟨z.1, z.2.1⟩, (mem_plBoundary_iff_mem_manifoldBoundary hX _).1 z.2⟩, hU _ (mem_univ _)⟩
  have hbase : Continuous base := by fun_prop
  let τ : Icc (0 : ℝ) 1 → ℝ := fun s ↦ max (2 / 3 * (1 - 2 * s.1)) 0
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) (2 / 3) := fun s ↦
    ⟨le_max_right _ _, max_le (by linarith [s.2.1]) (by norm_num)⟩
  let r : Icc (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun s ↦
    ⟨max (s.1 - 1 / 2) 0, le_max_right _ _, max_lt (by linarith [s.2.2]) one_pos⟩
  have hrc : Continuous r := by fun_prop
  let pt : Z × Icc (0 : ℝ) 1 → K.space := fun p ↦ c (base p.1, r p.2)
  have hpt : ∀ p, τ p.2 = 0 ∨ (pt p).1 = p.1.1 := fun p ↦ by
    rcases le_total (p.2 : ℝ) (1 / 2) with h | h
    · right
      show (c (base p.1, r p.2)).1 = _
      rw [show r p.2 = ⟨0, by simp⟩ from
        Subtype.ext (show max ((p.2 : ℝ) - 1 / 2) 0 = 0 from max_eq_right (by linarith)), hc0]
    · exact Or.inl (show max (2 / 3 * (1 - 2 * (p.2 : ℝ))) 0 = 0 from max_eq_right (by linarith))
  have hptc : Continuous pt := hc.continuous.comp
    ((hbase.comp continuous_fst).prodMk (hrc.comp continuous_snd))
  let e : Z × Icc (0 : ℝ) 1 → Y := fun p ↦ ⟨conePoint K (τ p.2) (pt p),
    conePoint_mem_truncatedSimplices hK hX (hτ _) (pt p).2
      ((hpt p).imp_right fun h ↦ by rw [h]; exact p.1.2)⟩
  have hec : Continuous e := by
    refine (continuous_pi (Option.forall.2 ⟨?_, fun v ↦ ?_⟩)).subtype_mk _
    · show Continuous fun p : Z × Icc (0 : ℝ) 1 ↦ τ p.2
      fun_prop
    · exact Continuous.mul (by fun_prop) ((continuous_bary hK v).comp hptc)
  have hei : Function.Injective e := fun p p' h ↦ by
    have h' : conePoint K (τ p.2) (pt p) = conePoint K (τ p'.2) (pt p') := congrArg Subtype.val h
    have ht : τ p.2 = τ p'.2 := congrFun h' none
    rw [← ht] at h'
    have hp := hc.injective (Subtype.ext
      (eq_of_conePoint_eq (by linarith [(hτ p.2).2]) (pt p).2 (pt p').2 h'))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
    refine Prod.ext (Subtype.ext (congrArg (fun u : U ↦ u.1.1.1) h1)) (Subtype.ext ?_)
    have h2' : max ((p.2 : ℝ) - 1 / 2) 0 = max ((p'.2 : ℝ) - 1 / 2) 0 := congrArg Subtype.val h2
    have ht' : max (2 / 3 * (1 - 2 * (p.2 : ℝ))) 0 = max (2 / 3 * (1 - 2 * (p'.2 : ℝ))) 0 := ht
    grind
  let j : K.space → Y := fun x ↦
    ⟨conePoint K 0 x,
      conePoint_mem_truncatedSimplices hK hX ⟨le_rfl, by norm_num⟩ x.2 (Or.inl rfl)⟩
  have hjc : Continuous j := (continuous_pi (Option.forall.2 ⟨continuous_const, fun v ↦
    continuous_const.mul (continuous_bary hK v)⟩)).subtype_mk _
  have hji : Function.Injective j := fun x x' h ↦
    Subtype.ext (eq_of_conePoint_eq one_pos x.2 x'.2 (congrArg Subtype.val h))
  -- a point off the complex is on the cone part of the band
  have hcone : ∀ y : Y, y.1 none ≠ 0 →
      ∃ p, e p = y ∧ (p.2 : ℝ) = (1 - 3 / 2 * y.1 none) / 2 := fun y hy ↦ by
    obtain ⟨x, hx, hxb⟩ := hsurj y
    have hpos : 0 < y.1 none := lt_of_le_of_ne (y.2.1.choose_spec.2.2.1 none) (Ne.symm hy)
    have hle : y.1 none ≤ 2 / 3 := y.2.2 none rfl
    let p : Z × Icc (0 : ℝ) 1 :=
      (⟨x, hxb hy⟩, ⟨(1 - 3 / 2 * y.1 none) / 2, by linarith, by linarith⟩)
    refine ⟨p, Subtype.ext ?_, rfl⟩
    have hp : τ p.2 = y.1 none := by
      show max (2 / 3 * (1 - 2 * ((1 - 3 / 2 * y.1 none) / 2))) 0 = _
      rw [max_eq_left (by linarith)]
      ring
    show conePoint K (τ p.2) (pt p) = y.1
    rw [hp, (hpt p).resolve_left (by rwa [hp])]
    exact hx
  have hYc : CompactSpace Y := by
    have hu : range j ∪ range e = (univ : Set Y) := eq_univ_of_forall fun y ↦ by
      by_cases hy : y.1 none = 0
      · obtain ⟨x, hx, -⟩ := hsurj y
        exact Or.inl ⟨x, Subtype.ext (by rw [hy] at hx; exact hx)⟩
      · exact Or.inr ((hcone y hy).imp fun p hp ↦ hp.1)
    exact ⟨hu ▸ (isCompact_range hjc).union (isCompact_range hec)⟩
  -- what is beyond the top of the band is a closed part of the complex
  let O := c '' {q | (q.2 : ℝ) < 1 / 2}
  have htop : e '' {p | (p.2 : ℝ) < 1} = (j '' Oᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨p, hp : (p.2 : ℝ) < 1, rfl⟩ ⟨a, ha, hae⟩
      have h0 : τ p.2 = 0 := (congrFun (congrArg Subtype.val hae) none).symm
      have h' : conePoint K (τ p.2) (pt p) = conePoint K 0 a := (congrArg Subtype.val hae).symm
      rw [h0] at h'
      exact ha ⟨(base p.1, r p.2), show max ((p.2 : ℝ) - 1 / 2) 0 < 1 / 2 from
        max_lt (by linarith) (by norm_num),
        Subtype.ext (eq_of_conePoint_eq one_pos (pt p).2 a.2 h')⟩
    · intro hy
      by_cases hn : y.1 none = 0
      · obtain ⟨x, hx, -⟩ := hsurj y
        rw [hn] at hx
        obtain ⟨⟨u, t⟩, ht : (t : ℝ) < 1 / 2, hux⟩ : x ∈ O :=
          not_not.1 fun h ↦ hy ⟨x, h, Subtype.ext hx⟩
        let p : Z × Icc (0 : ℝ) 1 :=
          (⟨u.1.1.1, (mem_plBoundary_iff_mem_manifoldBoundary hX _).2 u.1.2⟩,
            ⟨t + 1 / 2, by linarith [t.2.1], by linarith⟩)
        refine ⟨p, show (t : ℝ) + 1 / 2 < 1 by linarith, Subtype.ext ?_⟩
        show conePoint K (τ p.2) (c (base p.1, r p.2)).1 = y.1
        have hp0 : τ p.2 = 0 := max_eq_right (show 2 / 3 * (1 - 2 * ((t : ℝ) + 1 / 2)) ≤ 0 by
          linarith [t.2.1])
        have hpr : r p.2 = t := Subtype.ext (show max ((t : ℝ) + 1 / 2 - 1 / 2) 0 = t by
          rw [add_sub_cancel_right, max_eq_left t.2.1])
        rw [hp0, hpr, show base p.1 = u from rfl, hux]
        exact hx
      · obtain ⟨p, rfl, hp⟩ := hcone y hn
        have := (hτ p.2).1
        exact ⟨p, show (p.2 : ℝ) < 1 by rw [hp]; show (1 - 3 / 2 * τ p.2) / 2 < 1; linarith, rfl⟩
  have ho : IsOpen (e '' {p | (p.2 : ℝ) < 1}) := by
    rw [htop]
    exact ((((hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl).isCompact
      ).image hjc).isClosed.isOpen_compl
  obtain ⟨F, hF⟩ := exists_bandSlide zero_le_one hec hei ho (g := fun _ ↦ 1 / 2) continuous_const
    (fun _ ↦ by norm_num) fun _ ↦ by norm_num
  -- what is left above the foot of the collar is the complex
  have hrange : range j = (e '' {p | (p.2 : ℝ) < 1 / 2})ᶜ := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩ ⟨p, hp : (p.2 : ℝ) < 1 / 2, hpe⟩
      have h0 : τ p.2 = 0 := congrFun (congrArg Subtype.val hpe) none
      have : (0 : ℝ) < τ p.2 := lt_max_of_lt_left (by linarith)
      linarith
    · intro hy
      obtain ⟨x, hx, -⟩ := hsurj y
      by_cases hn : y.1 none = 0
      · exact ⟨x, Subtype.ext (by rw [hn] at hx; exact hx)⟩
      · obtain ⟨p, rfl, hp⟩ := hcone y hn
        have : 0 < τ p.2 := lt_of_le_of_ne (hτ p.2).1 (Ne.symm hn)
        exact absurd ⟨p, show (p.2 : ℝ) < 1 / 2 by
          rw [hp]; show (1 - 3 / 2 * τ p.2) / 2 < 1 / 2; linarith, rfl⟩ hy
  let G : K.space ≃ₜ range j := (hjc.isClosedEmbedding hji).isEmbedding.toHomeomorph
  let Φ : Y ≃ₜ K.space := F.trans ((Homeomorph.setCongr hrange.symm).trans G.symm)
  refine ⟨Φ, ?_⟩
  have hfoot : ∀ z, (Φ (e (z, ⟨0, by simp⟩))).1 = z.1 := fun z ↦ by
    have h1 : j (Φ (e (z, ⟨0, by simp⟩))) = (F (e (z, ⟨0, by simp⟩)) : Y) :=
      congrArg Subtype.val (G.apply_symm_apply _)
    rw [hF z ⟨by norm_num, by norm_num⟩] at h1
    have h2 : e (z, ⟨1 / 2, by norm_num, by norm_num⟩) = j ⟨z.1, z.2.1⟩ := by
      refine Subtype.ext ?_
      show conePoint K (τ _) (c (base z, r _)).1 = conePoint K 0 z.1
      rw [show r ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨0, by simp⟩ from
        Subtype.ext (show max ((1 : ℝ) / 2 - 1 / 2) 0 = 0 by simp), hc0]
      exact congrArg (conePoint K · z.1) (show max (2 / 3 * (1 - 2 * ((1 : ℝ) / 2))) 0 = 0 by
        norm_num)
    exact congrArg Subtype.val (hji (h1.trans h2))
  ext x
  constructor
  · rintro ⟨y, hw : y.1 none = 2 / 3, rfl⟩
    obtain ⟨p, rfl, hp⟩ := hcone y (by rw [hw]; norm_num)
    obtain ⟨z, s⟩ := p
    obtain rfl : s = ⟨0, by simp⟩ := Subtype.ext (hp.trans (by rw [hw]; norm_num))
    refine (mem_plBoundary_iff_mem_manifoldBoundary hX _).1 ?_
    rw [hfoot]
    exact z.2
  · intro hx
    refine ⟨e (⟨x.1, (mem_plBoundary_iff_mem_manifoldBoundary hX _).2 hx⟩, ⟨0, by simp⟩),
      ?_, Subtype.ext (hfoot _)⟩
    show max (2 / 3 * (1 - 2 * (0 : ℝ))) 0 = 2 / 3
    norm_num

end

/-- A compact smooth three-manifold has a triangulation with truncated corners. -/
theorem nonempty_gluedTriangulation (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    Nonempty (GluedTriangulation M) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  rcases isEmpty_or_nonempty M with hE | hne
  · let T : TetrahedralGluing := TetrahedralGluing.ofTetrahedra (Q := (∅ : Finset (Finset (Fin 1))))
      (h4 := by simp) (by simp) fun _ ↦ False
    have : IsEmpty T.TruncatedPieces :=
      ⟨fun p ↦ absurd p.1.1.2 (Finset.notMem_empty _)⟩
    have : IsEmpty T.GluedSpace := ⟨fun x ↦ Quot.inductionOn x isEmptyElim⟩
    exact ⟨⟨T, ⟨Homeomorph.empty, hM, by simp [Set.eq_empty_of_isEmpty]⟩⟩⟩
  obtain ⟨m, K, hK, hX, ⟨f⟩⟩ := exists_isPLManifoldSet_homeomorph M
  have hQ := isThreeManifoldComplex_topFaces hK hX
  have hlink := hasVertexLinks_topFaces hK hX
  obtain ⟨e, he⟩ := TetrahedralGluing.exists_homeomorph_truncatedSimplices
    (h4 := fun q hq ↦ card_of_mem_conedBoundary hQ hq)
    (fun q hq w hw ↦ degree_conedBoundary_erase hQ hlink hq hw) (I := (· = none))
    (fun w w' h h' ↦ h.trans h'.symm) fun c hc q hq hcq q' hq' hcq' ↦ by
      obtain ⟨_ | v, hv, hne⟩ := hc
      · exact absurd rfl hne
      · exact reflTransGen_tetAdj_conedBoundary hQ hlink ⟨v, by simpa using hv⟩ hq hcq hq' hcq'
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_truncatedSimplices_conedBoundary hK hX
    (hM.of_homeomorph f.symm)
  refine ⟨⟨_, ⟨e.trans (Φ.trans f), hM, ?_⟩⟩⟩
  rw [show ⇑(e.trans (Φ.trans f)) = f ∘ Φ ∘ e from rfl, image_comp, image_comp, he]
  simp only [exists_eq_left, hΦ, image_manifoldBoundary f]

end Canon

end
