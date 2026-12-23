/-
Piecewise-linear coloured graphs as topological coloured graphs.
-/
import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.BordismPresentation.StringNet.Graph
import Canon.Lemmas.Links5.Proofs.StringNet.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StarMap

/-!
# A piecewise-linear coloured graph is a topological one

A coloured graph with piecewise-linear edges on an oriented piecewise-linear surface is a coloured
graph with continuous edges, with the same vertices, edges and colours. The disc around a vertex in
which the graph is a star with straight legs becomes, after moving the vertex down the middle of the
disc, one in which the graph is the picture of that vertex.

## Main definitions

* `Links5.StringNet.topGraph G`: the piecewise-linear coloured graph `G` as a topological one.

## Main results

* `Links5.StringNet.presents_of_isStar`: a star with straight legs is the picture of one vertex.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (lineObj)
open Canon (endsObject)

universe s v u

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The two products of a line of signed colours agree. -/
theorem lineObj_eq : ∀ L : List (C × Bool), lineObj L = endsObject id L
  | [] => rfl
  | (X, true) :: L => congrArg (X ⊗ ·) (lineObj_eq L)
  | (X, false) :: L => congrArg (Xᘁ ⊗ ·) (lineObj_eq L)

/-- The identification of the two products of a line of signed colours. -/
def toEnds (L : List (C × Bool)) : lineObj L ⟶ endsObject id L :=
  eqToHom (lineObj_eq L)

end Lines

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The data of a piecewise-linear coloured graph, which has no boundary points. -/
def topData [TopologicalSpace S] (G : BordismPresentation.StringNet.GraphData C S) :
    Canon.StringNet.GraphData (∅ : Canon.StringNet.BoundaryValue S C) where
  numVertices := G.numVertices
  numEdges := G.numEdges
  vertex := G.vertex
  edge := G.edge
  source := G.source
  target e := .inl (G.target e)
  colour := G.colour
  halfEdges := G.halfEdges
  vertexColour v := G.vertexColour v ≫ toEnds _

end Data

section Star

/-- The map of the square that keeps the sides and the verticals and moves the height `1/4` to
`1/2`. -/
def raise (z : ℂ) : ℂ :=
  ⟨z.re, min (2 * z.im) ((2 * z.im + 1) / 3)⟩

theorem strictMono_raise : StrictMono fun y : ℝ => min (2 * y) ((2 * y + 1) / 3) :=
  fun a b h => lt_min ((min_le_left _ _).trans_lt (by linarith))
    ((min_le_right _ _).trans_lt (by linarith))

theorem continuous_raise : Continuous raise := by
  have h : raise = fun z : ℂ => (z.re : ℂ) +
      ((min (2 * z.im) ((2 * z.im + 1) / 3) : ℝ) : ℂ) * Complex.I := by
    funext z
    apply Complex.ext <;> simp [raise]
  rw [h]
  fun_prop

theorem injective_raise : Function.Injective raise := fun z w h => by
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
  exact Complex.ext h1 (strictMono_raise.injective h2)

theorem isPlaneOrientationPreservingAt_raise (p : ℂ) :
    Canon.IsPlaneOrientationPreservingAt raise p := by
  refine Canon.isPlaneOrientationPreservingAt_of_isotopy (fun t z => (z.re : ℂ) +
    (((1 - t) * z.im + t * min (2 * z.im) ((2 * z.im + 1) / 3) : ℝ) : ℂ) * Complex.I)
    (by fun_prop) ?_ ?_ ?_ p
  · intro t ht z w h
    have hm : StrictMono fun y : ℝ => (1 - t) * y + t * min (2 * y) ((2 * y + 1) / 3) :=
      fun a b hab => by
      have h1 := strictMono_raise hab
      simp only at h1 ⊢
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hab
      · nlinarith [mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 ht.2),
          mul_lt_mul_of_pos_left h1 ht0]
    have h' := Complex.ext_iff.1 h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add] at h'
    exact Complex.ext h'.1 (hm.injective h'.2)
  · funext z
    apply Complex.ext <;> simp
  · funext z
    apply Complex.ext <;> simp [raise]

theorem image_raise : raise '' Canon.StringNet.unitSquare = Canon.StringNet.unitSquare := by
  refine Subset.antisymm ?_ fun z hz => ⟨⟨z.re, max (z.im / 2) ((3 * z.im - 1) / 2)⟩, ?_, ?_⟩
  · rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨h1, le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  · exact ⟨hz.1, (by linarith [hz.2.1] : (0 : ℝ) ≤ z.im / 2).trans (le_max_left _ _),
      max_le (by linarith [hz.2.2]) (by linarith [hz.2.2])⟩
  · refine Complex.ext rfl ?_
    simp only [raise]
    rcases le_total z.im (1 / 2) with h | h
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring

/-- The vertex of the picture of one vertex goes to the centre. -/
theorem raise_eventPoint (n : ℕ) :
    raise (Canon.StringNet.SlicedNet.eventPoint 0 0 0 n) = ⟨1 / 2, 1 / 2⟩ := by
  rw [Canon.StringNet.eventPoint_single]
  exact Complex.ext rfl (by norm_num [raise])

/-- The segments of the picture of a vertex go to the straight legs of a star. -/
theorem raise_path {n i : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    raise ((1 - t : ℝ) * Canon.StringNet.SlicedNet.eventPoint 0 0 0 n +
        (t : ℝ) * Canon.StringNet.SlicedNet.bottomPoint n i) =
      (1 - t : ℝ) * (⟨1 / 2, 1 / 2⟩ : ℂ) + (t : ℝ) * (⟨(i + 1 : ℝ) / (n + 1), 0⟩ : ℂ) := by
  rw [Canon.StringNet.eventPoint_single]
  apply Complex.ext
  · simp [raise, Canon.StringNet.SlicedNet.bottomPoint, Canon.StringNet.SlicedNet.abscissa]
  · have h1 := ht.1
    simp only [raise, Canon.StringNet.SlicedNet.bottomPoint, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_zero]
    rw [min_eq_left (by linarith)]
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Canon.StringNet (SlicedNet) in
/-- The segments that leave the vertex of the picture of one vertex. -/
theorem outgoing_nil (L : List (C × Bool)) (i : Fin L.length) :
    SlicedNet.outgoing [] [] L i = SlicedNet.endSegment (SlicedNet.eventPoint 0 0 0 L.length)
      (SlicedNet.bottomPoint L.length i) (L.get i) := by
  simp [SlicedNet.outgoing]

open Canon.StringNet (SlicedNet) in
/-- The segments of the picture of one vertex. -/
theorem segments_singleVertex (L : List (C × Bool)) (φ : 𝟙_ C ⟶ endsObject id L) :
    (SlicedNet.vertex [] [] .empty L φ).segments = List.ofFn (SlicedNet.outgoing [] [] L) := by
  simp [SlicedNet.segments, SlicedNet.passing]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The segment of an end, parametrised from above. -/
theorem endSegment_path (p q : ℂ) (a : C × Bool) (t : ℝ) :
    (Canon.StringNet.SlicedNet.endSegment p q a).path t =
      (1 - cond a.2 t (1 - t) : ℝ) * p + (cond a.2 t (1 - t) : ℝ) * q := by
  obtain ⟨X, _ | _⟩ := a <;> simp [Canon.StringNet.SlicedNet.endSegment,
    Canon.StringNet.SlicedNet.Segment.path]
  ring

/-- A half-edge that runs along a straight leg of a star runs along the segment of the picture. -/
theorem exists_runsAlong (G : BordismPresentation.StringNet.GraphData C S) {h : ℂ → S} {F : ℂ → ℂ}
    {p q m z : ℂ} (hF : ∀ t ∈ Icc (0 : ℝ) 1,
      F ((1 - t : ℝ) * p + (t : ℝ) * q) = (1 - t : ℝ) * m + (t : ℝ) * z)
    (a : Fin G.numEdges × Bool) {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (hm : StrictMonoOn ψ (Icc 0 1))
    (hc : ContinuousOn ψ (Icc 0 1)) (hI : MapsTo ψ (Icc 0 1) (Icc 0 1))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, G.germ a (ψ t) = h ((1 - t : ℝ) * m + (t : ℝ) * z)) :
    ∃ φ : ℝ → ℝ, (topData G).RunsAlong (h ∘ F)
      (Canon.StringNet.SlicedNet.endSegment p q (G.colour a.1, a.2)) a.1 φ ∧
      cond a.2 (φ 0 = 0) (φ 1 = 1) := by
  obtain ⟨e, b⟩ := a
  cases b with
  | true =>
    refine ⟨ψ, ⟨rfl, hm, hc, hI, fun t ht => ?_⟩, h0⟩
    rw [endSegment_path, Function.comp_apply]
    exact (hg t ht).trans (congrArg h (hF t ht).symm)
  | false =>
    have hsub : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨fun t => 1 - ψ (1 - t), ⟨rfl, fun x hx y hy hxy => ?_, ?_, fun t ht => ?_,
      fun t ht => ?_⟩, by simp [h0]⟩
    · have := hm (hsub y hy) (hsub x hx) (by linarith)
      linarith
    · exact continuousOn_const.sub (hc.comp (by fun_prop) hsub)
    · exact hsub _ (hI (hsub t ht))
    · rw [endSegment_path, Function.comp_apply]
      exact (hg (1 - t) (hsub t ht)).trans (congrArg h (hF _ (hsub t ht)).symm)

/-- Where a piecewise-linear graph is a star in a piece of a disc, the topological graph is the
picture of one vertex, seen through a map of the square onto the piece that carries the segments of
the picture to the legs. -/
theorem presents_comp_of_isStar (G : BordismPresentation.StringNet.GraphData C S) {h : ℂ → S}
    {Q : Set ℂ} {F : ℂ → ℂ} {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} {n : ℕ}
    (hs : G.IsStar h Q v m q) (hn : q.length = n) (hQ : F '' Canon.StringNet.unitSquare = Q)
    (hm : F (Canon.StringNet.SlicedNet.eventPoint 0 0 0 n) = m)
    (hF : ∀ (i : ℕ) z, q[i]? = some z → ∀ t ∈ Icc (0 : ℝ) 1,
      F ((1 - t : ℝ) * Canon.StringNet.SlicedNet.eventPoint 0 0 0 n +
        (t : ℝ) * Canon.StringNet.SlicedNet.bottomPoint n i) = (1 - t : ℝ) * m + (t : ℝ) * z) :
    (topData G).Presents (h ∘ F)
      (.vertex [] [] .empty ((topData G).ends v) ((topData G).vertexColour v)) := by
  obtain ⟨-, -, hq, hv, hleg, hw, he⟩ := hs
  obtain rfl : ((topData G).ends v).length = n := (List.length_map _).trans (hq.symm.trans hn)
  have himg : (h ∘ F) '' Canon.StringNet.unitSquare = h '' Q := by rw [image_comp, hQ]
  have key : ∀ i : Fin ((topData G).ends v).length, ∃ (a : Fin G.numEdges × Bool) (φ : ℝ → ℝ),
      (G.halfEdges v)[i.1]? = some a ∧ (topData G).RunsAlong (h ∘ F)
        (Canon.StringNet.SlicedNet.outgoing [] [] ((topData G).ends v) i) a.1 φ ∧
          cond a.2 (φ 0 = 0) (φ 1 = 1) := by
    intro i
    have hi : i.1 < q.length := i.2.trans_eq hn.symm
    obtain ⟨ψ, h0, hm', hc, hI, hg⟩ := hleg i.1 _ _
      (List.getElem?_eq_getElem (hq ▸ hi)) (List.getElem?_eq_getElem hi)
    obtain ⟨φ, h1, h2⟩ := exists_runsAlong G (hF i.1 _ (List.getElem?_eq_getElem hi)) _ h0 hm' hc
      hI hg
    refine ⟨_, φ, List.getElem?_eq_getElem (hq ▸ hi), ?_, h2⟩
    have hget : ((topData G).ends v).get i =
        (G.colour ((G.halfEdges v)[i.1]'(hq ▸ hi)).1, ((G.halfEdges v)[i.1]'(hq ▸ hi)).2) :=
      List.getElem_map _
    rw [outgoing_nil, hget]
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [segments_singleVertex]
    intro s hs
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hs
    obtain ⟨a, φ, -, h1, -⟩ := key i
    exact ⟨a.1, φ, h1⟩
  · intro e t ht het
    rw [segments_singleVertex]
    obtain ⟨z, hz, w, hw, hwe⟩ := he e t ht (himg ▸ het)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [segment_eq_image] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    let a := ((topData G).ends v).get ⟨i, hn ▸ hi⟩
    refine ⟨_, (List.mem_ofFn' _ _).2 ⟨⟨i, hn ▸ hi⟩, rfl⟩, cond a.2 r (1 - r), ?_, ?_⟩
    · cases a.2
      · exact ⟨by simpa using hr.2, by simpa using hr.1⟩
      · exact hr
    · have h1 : cond a.2 (cond a.2 r (1 - r)) (1 - cond a.2 r (1 - r)) = r := by
        cases a.2 <;> simp
      rw [outgoing_nil, endSegment_path, h1, Function.comp_apply,
        hF i _ (List.getElem?_eq_getElem hi) r hr]
      refine hwe.symm.trans (congrArg h ?_)
      simp [Complex.real_smul]
  · intro w hw
    obtain rfl := List.mem_singleton.1 (show w ∈ [_] from hw)
    refine ⟨v, hv.trans (congrArg h hm.symm), rfl, Category.comp_id _, fun i => ?_⟩
    obtain ⟨a, φ, h1, h2, h3⟩ := key i
    exact ⟨a, φ, h1, h2, h3⟩
  · intro w hw'
    obtain rfl := hw w (himg ▸ hw')
    exact ⟨_, List.mem_singleton_self _, hv.trans (congrArg h hm.symm)⟩

/-- Where a piecewise-linear graph is a star in a disc, the topological graph is the picture of one
vertex there. -/
theorem presents_of_isStar (G : BordismPresentation.StringNet.GraphData C S) {h : ℂ → S}
    {v : Fin G.numVertices}
    (hs : G.IsStar h BordismPresentation.StringNet.unitSquare v ⟨1 / 2, 1 / 2⟩
      ((List.range (G.halfEdges v).length).map fun i : ℕ =>
        ⟨((i : ℝ) + 1) / ((G.halfEdges v).length + 1), 0⟩)) :
    (topData G).Presents (h ∘ raise)
      (.vertex [] [] .empty ((topData G).ends v) ((topData G).vertexColour v)) := by
  refine presents_comp_of_isStar G hs ((List.length_map _).trans List.length_range) image_raise
    (raise_eventPoint _) fun i z hz t ht => ?_
  obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  rw [List.getElem_map, List.getElem_range]
  exact raise_path ht

end Star

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : BordismPresentation.StringNet.SurfaceOrientation S} {U : Set S}

/-- Around a vertex with a star in a piecewise-linear disc the topological graph is the picture of
the vertex. -/
theorem exists_presents_star {D : BordismPresentation.StringNet.GraphData C S} {h : ℂ → S}
    (hh : BordismPresentation.StringNet.IsEmbeddedDisc σ U h) {v : Fin D.numVertices}
    (hs : D.IsStar h BordismPresentation.StringNet.unitSquare v ⟨1 / 2, 1 / 2⟩
      ((List.range (D.halfEdges v).length).map fun i =>
        ⟨(i + 1 : ℝ) / ((D.halfEdges v).length + 1), 0⟩)) :
    ∃ g, Canon.StringNet.IsEmbeddedSquare (topOrientation σ)
        (U \ range (∅ : Canon.StringNet.BoundaryValue S C).point) g ∧
      D.vertex v ∈ g '' Canon.StringNet.unitSquare ∧ (topData D).Presents g
        (.vertex [] [] .empty ((topData D).ends v) ((topData D).vertexColour v)) := by
  have hh' := isEmbeddedSquare hh
  have hm : MapsTo raise Canon.StringNet.unitSquare Canon.StringNet.unitSquare :=
    image_subset_iff.1 image_raise.subset
  refine ⟨h ∘ raise, ⟨hh'.isEmbedding_comp continuous_raise.continuousOn injective_raise.injOn hm,
    fun z hz => ⟨hh'.mapsTo (hm hz), fun ⟨b, _⟩ => b.elim0⟩, fun z hz => ?_⟩, ?_,
    presents_of_isStar _ (by
      simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
        Function.comp_def] using hs)⟩
  · have hz' : raise z ∈ Canon.StringNet.openUnitSquare :=
      ⟨hz.1, lt_min (by linarith [hz.2.1]) (by linarith [hz.2.1]),
        (min_le_right _ _).trans_lt (by linarith [hz.2.2])⟩
    exact Canon.SurfaceOrientation.IsPositiveAt.comp (hh'.positive _ hz')
      (isPlaneOrientationPreservingAt_raise z) continuous_raise.continuousAt
      (BordismPresentation.StringNets.isOpen_openUnitSquare.mem_nhds hz')
      (hh'.continuousOn.mono BordismPresentation.StringNets.openUnitSquare_subset)
      (hh'.injOn.mono BordismPresentation.StringNets.openUnitSquare_subset)
  · rw [image_comp, image_raise]
    exact ⟨⟨1 / 2, 1 / 2⟩, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
      hs.2.2.2.1.symm⟩

/-- **A piecewise-linear coloured graph is a topological one**, without boundary points. -/
def topGraph (G : BordismPresentation.StringNet.ColouredGraph C σ U) :
    Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C) where
  toGraphData := topData G.toGraphData
  vertex_injective := G.vertex_injective
  continuousOn_edge e := continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1
  edge_zero := G.edge_zero
  edge_one := G.edge_one
  edge_injOn := G.edge_injOn
  edge_mem e t ht := ⟨⟨(G.edge_mem e t ht).1, mem_manifoldInterior _⟩, fun h =>
    h.elim (G.edge_mem e t ht).2 fun ⟨b, _⟩ => b.elim0⟩
  edge_disjoint := G.edge_disjoint
  existsUnique_leg b := b.elim0
  leg_colour _ b := b.elim0
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges v a := by
    refine (G.mem_halfEdges v a).trans ?_
    obtain ⟨e, _ | _⟩ := a
    · exact Sum.inl_injective.eq_iff.symm
    · exact Iff.rfl
  star v :=
    let ⟨_, hh, hs⟩ := G.star v
    exists_presents_star hh hs

end Graph

end Links5.StringNet

end
