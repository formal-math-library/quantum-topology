/-
Tangles of a marked surface carried into the punctured surface.
-/
import Canon.Export.Skein.PlusStated
import Canon.Lemmas.Manifold.BoundaryLocallyConnected
import Canon.Lemmas.Skein.MullerInclusion
import Canon.Lemmas.Skein.MullerShift
import Canon.Lemmas.MixedLemmas.Skein.EndOrder

/-!
# Carrying the ends of a tangle to the edges after the marked points

A map of a marked surface that moves each marked point onto the boundary edge after it carries the
tangles of the marked surface to tangles of the punctured surface, and a smooth family of such maps
carries them to isotopic ones.

## Main definitions

* `Published5.EndShift.IsPunctured P U`: the open set `U` is the surface without the marked points
  `P` and, perhaps, without some boundary components that carry none.
* `Published5.EndShift.edgeAfter U κ i`: the boundary edge after a marked point.
* `Published5.EndShift.IsEndMove o U κ χ`: the map `χ` moves each marked point onto the edge after
  it.

## Main results

* `Published5.EndShift.isOpen_compl_union_disjoint`: the surface without the marked points and
  without the boundary components that carry none is open.
* `Published5.EndShift.eq_of_mem_edgeAfter`: the edges after different marked points are different.
* `Published5.EndShift.exists_isPlusStated`: the image of a tangle, with all states `+`.
* `Published5.EndShift.isotopicB_of_family`: families of maps carry tangles to isotopic ones.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.RelFibred MixedLemmas.Skein

noncomputable section

namespace Published5.EndShift

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {P : Set S} {U : TopologicalSpace.Opens S} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)}

/-- The surface without the marked points and without the boundary components that carry none is
open. -/
theorem isOpen_compl_union_disjoint [T2Space S] [IsManifold (𝓡∂ 2) 1 S] (hP : P.Finite)
    (hb : P ⊆ (𝓡∂ 2).boundary S) : IsOpen (P ∪ {x ∈ (𝓡∂ 2).boundary S |
      Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) P})ᶜ := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  by_cases hxb : x ∈ (𝓡∂ 2).boundary S
  · obtain ⟨O, hO, hxO, hOb⟩ := mem_nhdsWithin.1
      (Manifold.connectedComponentIn_boundary_mem_nhdsWithin (mem_connectedComponentIn hxb))
    filter_upwards [hO.mem_nhds hxO, hP.isClosed.isOpen_compl.mem_nhds fun h => hx (Or.inl h)]
      with y hyO hyP
    rintro (h | ⟨hyb, hd⟩)
    · exact hyP h
    · rw [← connectedComponentIn_eq (hOb ⟨hyO, hyb⟩)] at hd
      exact hx (Or.inr ⟨hxb, hd⟩)
  · filter_upwards [((𝓡∂ 2).isClosed_boundary one_ne_zero).isOpen_compl.mem_nhds hxb] with y hy
    rintro (h | ⟨hyb, -⟩)
    exacts [hy (hb h), hy hyb]

/-- The open subset `U` of the surface `S` is the **punctured surface** of the marked surface
`(S, P)`: the finitely many marked points, which lie on the boundary, are missing in it, and nothing
else is, except perhaps boundary components that carry no marked point. -/
structure IsPunctured (P : Set S) (U : TopologicalSpace.Opens S) : Prop where
  /-- There are finitely many marked points. -/
  finite : P.Finite
  /-- The marked points are missing. -/
  notMem : ∀ x ∈ P, x ∉ U
  /-- Only boundary points are missing. -/
  mem_boundary : ∀ x ∉ U, x ∈ (𝓡∂ 2).boundary S
  /-- No other point is missing on a boundary component with marked points. -/
  disjoint : ∀ x ∉ U, x ∉ P → Disjoint P (connectedComponentIn ((𝓡∂ 2).boundary S) x)

/-- The interior points of the surface lie in the punctured surface. -/
theorem IsPunctured.mem_of_isInteriorPoint (hU : IsPunctured P U) (x : S)
    (hx : (𝓡∂ 2).IsInteriorPoint x) : x ∈ U := by
  by_contra hn
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (hU.mem_boundary x hn)

/-- The boundary edge of the punctured surface `U` after the `i`-th marked point. -/
def edgeAfter (U : TopologicalSpace.Opens S)
    (κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (i : Fin r) : Set S :=
  connectedComponentIn ((U : Set S) ∩ (𝓡∂ 2).boundary S) ((κ i).symm (halfPoint 0 1))

/-- The points of the edges are boundary points of the punctured surface. -/
theorem edgeAfter_subset (U : TopologicalSpace.Opens S)
    (κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (i : Fin r) :
    edgeAfter U κ i ⊆ (U : Set S) ∩ (𝓡∂ 2).boundary S :=
  connectedComponentIn_subset _ _

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The origins of the end charts are marked points. -/
theorem symm_halfPoint_zero_mem (hκ : IsEndCharts o P κ) (i : Fin r) :
    (κ i).symm (halfPoint 0 0) ∈ P := by
  rw [← hκ.range_eq]
  exact mem_range_self i

/-- The edges of the end charts lie, up to their origins, in the punctured surface. -/
theorem symm_halfPoint_mem (hU : IsPunctured P U) (hκ : IsEndCharts o P κ) (i : Fin r) {s : ℝ}
    (hs : s ≠ 0) : (κ i).symm (halfPoint 0 s) ∈ (U : Set S) ∩ (𝓡∂ 2).boundary S := by
  refine ⟨by_contra fun hn => ?_, hκ.isBoundaryPoint i s⟩
  refine disjoint_left.1 (hU.disjoint _ hn fun h => hs ?_) (symm_halfPoint_zero_mem hκ i) ?_
  · rw [← hκ.range_eq] at h
    obtain ⟨j, hj⟩ := h
    exact (hκ.eq_of_symm_eq hj).2.symm
  · refine (isPreconnected_univ.image _
      (hκ.contMDiff_symm_halfPoint i).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_univ s)) ?_ (mem_image_of_mem _ (mem_univ 0))
    rintro _ ⟨s, -, rfl⟩
    exact hκ.isBoundaryPoint i s

/-- The points after a marked point lie on the edge after it. -/
theorem symm_halfPoint_mem_edgeAfter (hU : IsPunctured P U) (hκ : IsEndCharts o P κ) (i : Fin r)
    {s : ℝ} (hs : 0 < s) : (κ i).symm (halfPoint 0 s) ∈ edgeAfter U κ i := by
  refine (isPreconnected_Ioi.image (fun s => (κ i).symm (halfPoint 0 s))
    (hκ.contMDiff_symm_halfPoint i).continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ one_pos) ?_ (mem_image_of_mem _ hs)
  rintro _ ⟨s, hs, rfl⟩
  exact symm_halfPoint_mem hU hκ i (ne_of_gt hs)

/-- The edges after different marked points are different. -/
theorem eq_of_mem_edgeAfter [T2Space S] (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    {i j : Fin r} {x : S} (hi : x ∈ edgeAfter U κ i) (hj : x ∈ edgeAfter U κ j) : i = j := by
  have he : edgeAfter U κ i = edgeAfter U κ j :=
    (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm
  have hn : ∀ i, ∀ w ∈ Ioc (0 : ℝ) 1, (κ i).symm (halfPoint 0 w) ∉ P := fun i w hw h =>
    hU.notMem _ h (symm_halfPoint_mem hU hκ i hw.1.ne').1
  exact (hκ.eq_of_symm_eq (hκ.symm_eq_symm_of_isPreconnected hU.finite.isClosed (y := 0) (y' := 0)
    one_pos one_pos (symm_halfPoint_zero_mem hκ i) (symm_halfPoint_zero_mem hκ j) (hn j) (hn i)
    isPreconnected_connectedComponentIn ((edgeAfter_subset U κ i).trans inter_subset_right)
    (disjoint_right.2 fun x hx h => hU.notMem x hx (edgeAfter_subset U κ i h).1)
    (symm_halfPoint_mem_edgeAfter hU hκ i one_pos)
    (he.symm.subset (symm_halfPoint_mem_edgeAfter hU hκ j one_pos)))).1

/-- The map `χ` of the surface is an embedding which preserves the orientation and moves each marked
point onto the boundary edge after it. -/
structure IsEndMove (o : Manifold.Orientation (𝓡∂ 2) S) (U : TopologicalSpace.Opens S)
    (κ : Fin r → OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (χ : S → S) : Prop where
  /-- The map is injective. -/
  injective : Function.Injective χ
  /-- The map preserves the orientation. -/
  preserves : o.Preserves o χ
  /-- Each marked point goes to the edge after it. -/
  mem : ∀ i, χ ((κ i).symm (halfPoint 0 0)) ∈ edgeAfter U κ i

/-- The image of a tangle over the marked points is a tangle over the boundary edges. -/
theorem isTangleParam_of_isEndMove [T2Space S] (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    {χ : S → S} (hχ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ) (h : IsEndMove o U κ χ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hc : IsTangleParam (𝓡∂ 2) P c a) :
    IsTangleParam (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) (fun i => Prod.map χ id ∘ c i)
      (fun j => Prod.map χ id ∘ a j) := by
  have hm : ∀ x ∈ P, ∃ i, (κ i).symm (halfPoint 0 0) = x := fun x hx => by
    rwa [← hκ.range_eq] at hx
  refine hc.comp_prodMap hχ h.injective h.preserves (fun x hx => ?_) (fun x hx _ => ?_)
    fun x hx y hy hxy => ?_
  · obtain ⟨i, rfl⟩ := hm x hx
    exact edgeAfter_subset U κ i (h.mem i)
  · obtain ⟨i, rfl⟩ := hm x hx
    exact (edgeAfter_subset U κ i (h.mem i)).2
  · obtain ⟨i, rfl⟩ := hm x hx
    obtain ⟨j, rfl⟩ := hm y hy
    suffices hij : i = j by rw [hij]
    refine eq_of_mem_edgeAfter hU hκ (h.mem i) ?_
    rw [edgeAfter, connectedComponentIn_eq (h.mem j), ← hxy]
    exact mem_connectedComponentIn (edgeAfter_subset U κ i (h.mem i))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two boundary points of the punctured surface on one boundary component of it lie on one
edge. -/
theorem connectedComponentIn_inter_boundary_eq {x y : U}
    (hx : (x : S) ∈ (U : Set S) ∩ (𝓡∂ 2).boundary S)
    (hy : (y : S) ∈ (U : Set S) ∩ (𝓡∂ 2).boundary S)
    (h : connectedComponentIn ((𝓡∂ 2).boundary U) x = connectedComponentIn ((𝓡∂ 2).boundary U) y) :
    connectedComponentIn ((U : Set S) ∩ (𝓡∂ 2).boundary S) (x : S) =
      connectedComponentIn ((U : Set S) ∩ (𝓡∂ 2).boundary S) (y : S) := by
  have hb : ∀ z : U, (z : S) ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary U := fun z => Iff.rfl
  refine connectedComponentIn_eq ((isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn ((hb x).1 hx.2))) ?_
    (mem_image_of_mem _ (h ▸ mem_connectedComponentIn ((hb y).1 hy.2))))
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.2, (hb z).2 (connectedComponentIn_subset _ _ hz)⟩

/-- A tangle with all states `+` is the plus lift of the tangle with the same points. -/
theorem isPlusLift_of_isPlusStated {W : Set S} {V : StatedTangle (𝓡∂ 2) W Unit}
    {T : StatedSurfaceTangle (𝓡∂ 2) U} (hT : Export.IsPlusStated T)
    (h : V.1.1 = (fun p : U × ℝ => ((p.1 : S), p.2)) '' T.1.1) : V.IsPlusLift U T := by
  refine ⟨h, ?_, hT⟩
  have h1 : T.1.2 1 = T.1.1 ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (U × ℝ) := by
    rw [← T.iUnion_ends_eq_inter_boundary]
    ext p
    refine ⟨fun hp => ⟨1, hp⟩, ?_⟩
    rintro ⟨l, hl⟩
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact hl
    · rw [show T.1.2 (-1) = ∅ from hT] at hl
      exact hl.elim
  have h2 : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (U × ℝ) =
      (fun p : U × ℝ => ((p.1 : S), p.2)) ⁻¹' ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    ext p
    rw [mem_preimage, TangleStack.mem_boundary_prod_real_iff,
      TangleStack.mem_boundary_prod_real_iff]
    exact Iff.rfl
  rw [V.ends_eq_inter_boundary, h1, h, h2]
  exact (image_inter_preimage _ _ _).symm

/-- A tangle over the marked points is carried to a tangle of the punctured surface, with all states
`+`. -/
theorem exists_isPlusStated [T2Space S] (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    {χ : S → S} (hχ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ) (h : IsEndMove o U κ χ)
    (T : MarkedTangle (𝓡∂ 2) P) :
    ∃ T' : StatedSurfaceTangle (𝓡∂ 2) U, Export.IsPlusStated T' ∧
      (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
        (fun p : S × ℝ => (χ p.1, p.2)) '' T.1.1 := by
  obtain ⟨n, m, c, a, σ, hc, hB, he⟩ := T.2
  let V : StatedTangle (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) Unit :=
    ⟨(_, _), n, m, _, _, σ, isTangleParam_of_isEndMove hU hκ hχ h hc, rfl, rfl⟩
  obtain ⟨T', hT'⟩ := V.exists_isPlusLift hU.mem_of_isInteriorPoint inter_subset_left
    inter_subset_right fun x y => connectedComponentIn_inter_boundary_eq
  refine ⟨T', hT'.2.2, hT'.1.symm.trans ?_⟩
  rw [hB]
  exact TangleStack.bandSystemSet_comp _ c a

/-- A smooth family of maps which move each marked point onto the edge after it carries isotopic
tangles to isotopic tangles of the punctured surface. -/
theorem isotopicB_of_family [T2Space S] (hU : IsPunctured P U) (hκ : IsEndCharts o P κ)
    {χ : ℝ → S → S}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S => χ p.1 p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsEndMove o U κ (χ u)) {T₀ T₁ : MarkedTangle (𝓡∂ 2) P}
    (hT : T₀.IsotopicB T₁) {T₀' T₁' : StatedSurfaceTangle (𝓡∂ 2) U}
    (h₀ : Export.IsPlusStated T₀') (h₁ : Export.IsPlusStated T₁')
    (e₀ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₀'.1.1 =
      (fun p : S × ℝ => (χ 0 p.1, p.2)) '' T₀.1.1)
    (e₁ : (fun p : U × ℝ => ((p.1 : S), p.2)) '' T₁'.1.1 =
      (fun p : S × ℝ => (χ 1 p.1, p.2)) '' T₁.1.1) : T₀'.IsotopicB T₁' := by
  obtain ⟨n, m, c, a, σ, hd, hp, hT₀, hT₁⟩ := hT
  have hp' := fun u hu => isTangleParam_of_isEndMove hU hκ
    (hχ.comp (contMDiff_const.prodMk contMDiff_id)) (h u hu) (hp u hu)
  let V : ∀ u ∈ Icc (0 : ℝ) 1, StatedTangle (𝓡∂ 2) ((U : Set S) ∩ (𝓡∂ 2).boundary S) Unit :=
    fun u hu => ⟨(_, _), n, m, _, _, σ, hp' u hu, rfl, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hV : (V 0 h0).IsotopicB (V 1 h1) := by
    refine ⟨n, m, fun u i => Prod.map (χ u) id ∘ c u i, fun u j => Prod.map (χ u) id ∘ a u j, σ,
      ⟨fun i => ?_, fun j => ?_⟩, hp', rfl, rfl⟩
    · exact (hχ.comp (contDiff_fst.contMDiff.prodMk (contMDiff_fst.comp (hd.1 i)))).prodMk
        (contMDiff_snd.comp (hd.1 i))
    · exact (hχ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        (contMDiff_fst.comp_contMDiffOn (hd.2 j)))).prodMk
          (contMDiff_snd.comp_contMDiffOn (hd.2 j))
  have key : ∀ u (hu : u ∈ Icc (0 : ℝ) 1) {T : MarkedTangle (𝓡∂ 2) P}
      {T' : StatedSurfaceTangle (𝓡∂ 2) U}, T.1 = (bandSystemSet (c u) (a u), bandEnds (a u) σ) →
      Export.IsPlusStated T' → (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 =
        (fun p : S × ℝ => (χ u p.1, p.2)) '' T.1.1 → (V u hu).IsPlusLift U T' :=
    fun u hu T T' hT hT' e => isPlusLift_of_isPlusStated hT' (by
      rw [e, hT]
      exact TangleStack.bandSystemSet_comp _ (c u) (a u))
  exact (key 0 h0 hT₀ h₀ e₀).isotopic hU.mem_of_isInteriorPoint inter_subset_left
    inter_subset_right (fun x y => connectedComponentIn_inter_boundary_eq) hV (key 1 h1 hT₁ h₁ e₁)

end Published5.EndShift
