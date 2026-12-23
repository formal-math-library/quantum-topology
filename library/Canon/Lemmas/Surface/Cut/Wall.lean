/-
The interior edges of a smooth ideal triangulation are wall curves.
-/
import Canon.Lemmas.Surface.Cut.SelfGluing
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# The interior edges of a smooth ideal triangulation are wall curves

Let `lam` be a smooth ideal triangulation of a surface `S` over the half-plane.  An interior
edge of `lam`, an edge that is a side of faces twice, is a closed subset of the interior of `S`,
and near each of its points it is the zero set of a smooth function with nonzero differential:
it is a wall curve (`Skein.IsWallCurve`), and so is every union of interior edges.  The two
faces along the edge are only smooth up to the edge, each from its side, so the defining
function is found on the surface cut open along the edge
(`Surface.IdealTriangulation.cutSide`): there the edge is a piece of the boundary, and the
projection onto `S` is a local diffeomorphism up to the boundary.

## Main statements

* `Surface.IdealTriangulation.Ungluing.isClosedMap_proj`: the projection of a cut surface is a
  closed map.
* `Surface.IdealTriangulation.IsSmooth.isWallCurve_edgeSet`: an interior edge of a smooth ideal
  triangulation is a wall curve.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v w

namespace Surface

namespace IdealTriangulation

attribute [local instance] Ungluing.chartedSpace

/-- The projection of the surface of an ungluing of an ideal triangulation is a closed map. -/
theorem Ungluing.isClosedMap_proj {S : Type*} [TopologicalSpace S] {F E : Type*}
    {lam : IdealTriangulation S F E} {F₁ E₁ : Type*} (U : Ungluing lam F₁ E₁) :
    IsClosedMap U.proj := by
  intro C hC
  have hfin : Finite F₁ := by
    have := lam.finite_faces
    exact Finite.of_equiv F U.face.symm
  have hC' : U.proj '' C = ⋃ f : F₁, lam.faceMap (U.face f) ''
      {x : idealTriangle | IdealRealization.mk U.side f x ∈ C} := by
    ext s
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨f, x, rfl⟩ := IdealRealization.exists_rep z
      exact mem_iUnion.2 ⟨f, x, hz, (U.proj_mk f x).symm⟩
    · intro hs
      obtain ⟨f, x, hx, rfl⟩ := mem_iUnion.1 hs
      exact ⟨_, hx, U.proj_mk f x⟩
  rw [hC']
  exact isClosed_iUnion_of_finite fun f =>
    lam.isClosedMap_faceMap _ _ (hC.preimage (IdealRealization.continuous_mk U.side f))

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E}

/-- **An interior edge of a smooth ideal triangulation is a wall curve**: it is closed, it lies
in the interior of the surface, and near each of its points it is the zero set of a smooth
function with nonzero differential. -/
theorem IsSmooth.isWallCurve_edgeSet (h : lam.IsSmooth (𝓡∂ 2) o) {e : E}
    (he : ¬ lam.IsBoundaryEdge e) : Skein.IsWallCurve (𝓡∂ 2) (lam.edgeSet e) := by
  have hdisj : Disjoint (lam.edgeSet e) ((𝓡∂ 2).boundary S) := by
    rw [lam.boundary_eq_iUnion_edgeSet, disjoint_iUnion₂_right]
    intro e' he'
    exact lam.edgeSet_disjoint fun hee => he (hee ▸ he')
  refine ⟨lam.isClosed_edgeSet e, hdisj, ?_⟩
  rintro x ⟨f, k, y, hk, hy, rfl⟩
  -- the edge is a side of a second face, so the surface can be cut open along it
  obtain ⟨p', hp', hne⟩ : ∃ p' : F × Fin 3, lam.side p'.1 p'.2 = e ∧ p' ≠ (f, k) := by
    by_contra hcon
    push Not at hcon
    exact he ⟨(f, k), hk, fun q hq => hcon q hq⟩
  have hside : lam.side (f, k).1 (f, k).2 = lam.side p'.1 p'.2 := hk.trans hp'.symm
  have := lam.finite_faces
  have : Small.{u} F := Countable.toSmall F
  have hman := (lam.cutSide (f, k)).isManifold h
  set U := lam.cutSide (f, k) with hU
  set lam₁ := U.triangulation (cutSide_side_surjective (Ne.symm hne) hside) with hlam₁
  have hproj : ∀ x : idealTriangle, U.proj (lam₁.faceMap f x) = lam.faceMap f x :=
    fun x => U.proj_triangulation_faceMap _ f x
  have hnone : lam₁.side f k = none := lam.cutSide_side_self (f, k)
  have hbe : lam₁.IsBoundaryEdge none := (cutSelfGluing (Ne.symm hne) hside).isBoundaryEdge₁
  -- the new boundary edge `a` over the edge
  set a : Set (IdealRealization U.side) := lam₁.edgeSet none with ha
  have ha' : a = lam₁.faceMap f '' {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
    rw [ha, ← hnone, lam₁.edgeSet_side]
  have hab : a ⊆ (𝓡∂ 2).boundary (IdealRealization U.side) := by
    rw [lam₁.boundary_eq_iUnion_edgeSet]
    exact subset_biUnion_of_mem (u := fun e => lam₁.edgeSet e) hbe
  have himage : U.proj '' a = lam.edgeSet e := by
    rw [ha', ← hk, lam.edgeSet_side, image_image]
    exact image_congr fun x _ => hproj x
  have hinj : InjOn U.proj a := by
    rw [ha']
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx'
    rw [hproj, hproj] at hxx'
    rcases lam.faceMap_eq_faceMap_iff.1 hxx' with ⟨-, rfl⟩ | ⟨k₁, l₁, hne₁, -, h1, h2, -, -⟩
    · rfl
    · rw [side_unique x.2 h1 hx, side_unique x'.2 h2 hx'] at hne₁
      exact absurd rfl hne₁
  set z : IdealRealization U.side := lam₁.faceMap f y with hz
  have hza : z ∈ a := by
    rw [ha']
    exact ⟨y, hy, rfl⟩
  have hzb : (𝓡∂ 2).IsBoundaryPoint z := hab hza
  have hzi : (𝓡∂ 2).IsInteriorPoint (U.proj z) := by
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
    rw [hproj] at hb
    exact disjoint_left.1 hdisj ⟨f, k, y, hk, hy, rfl⟩ hb
  -- the boundary points near `z` lie on `a`
  have hloc : {w : IdealRealization U.side | (𝓡∂ 2).IsBoundaryPoint w → w ∈ a} ∈ 𝓝 z := by
    have hfinE := lam₁.finite_edges
    have hcl : IsClosed (⋃ e' ∈ {e' : Option E | e' ≠ none}, lam₁.edgeSet e') :=
      (Set.toFinite _).isClosed_biUnion fun e' _ => lam₁.isClosed_edgeSet e'
    have hzn : z ∈ (⋃ e' ∈ {e' : Option E | e' ≠ none}, lam₁.edgeSet e')ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      intro e' he' hze'
      exact disjoint_left.1 (lam₁.edgeSet_disjoint he') hze' hza
    filter_upwards [hcl.isOpen_compl.mem_nhds hzn] with w hw hwb
    have hwb' : w ∈ (𝓡∂ 2).boundary (IdealRealization U.side) := hwb
    rw [lam₁.boundary_eq_iUnion_edgeSet] at hwb'
    obtain ⟨e', -, hwe'⟩ := mem_iUnion₂.1 hwb'
    by_cases hee : e' = none
    · rw [ha, ← hee]
      exact hwe'
    · exact absurd (mem_biUnion (show e' ∈ {e' : Option E | e' ≠ none} from hee) hwe') hw
  obtain ⟨V, hVo, hpV, g, hgsm, hgd, hev, hzero⟩ :=
    Manifold.HalfSpace.exists_levelSet_of_isBoundaryPoint (U.contMDiff_proj h) hzb
      (U.bijective_mfderiv_proj h z) hzi hloc
  -- the rest of the edge stays away from the image of `z`
  set N : Set (IdealRealization U.side) :=
    {w | (𝓡∂ 2).IsBoundaryPoint w → g (U.proj w) = 0} with hN
  have hNz : N ∈ 𝓝 z := hev
  have hcl : IsClosed (U.proj '' (a \ interior N)) :=
    U.isClosedMap_proj _ ((lam₁.isClosed_edgeSet none).sdiff isOpen_interior)
  rw [← hproj y, ← himage]
  refine ⟨V ∩ (U.proj '' (a \ interior N))ᶜ, (hVo.inter hcl.isOpen_compl).mem_nhds ⟨hpV, ?_⟩, g,
    hgsm.mono inter_subset_left, ?_, fun s hs => hgd s hs.2.1⟩
  · rintro ⟨w, ⟨hwa, hwN⟩, hw⟩
    exact hwN (hinj hwa hza hw ▸ mem_interior_iff_mem_nhds.2 hNz)
  · ext s
    constructor
    · rintro ⟨⟨w, hwa, rfl⟩, hs⟩
      refine ⟨hs, ?_⟩
      have hwN : w ∈ interior N := by
        by_contra hn
        exact hs.2 ⟨w, ⟨hwa, hn⟩, rfl⟩
      exact interior_subset hwN (hab hwa)
    · rintro ⟨hs, hgs⟩
      obtain ⟨w, hwa, hwb, rfl⟩ := hzero s hs.1 hgs
      exact ⟨⟨w, hwa hwb, rfl⟩, hs⟩

end IdealTriangulation

end Surface
