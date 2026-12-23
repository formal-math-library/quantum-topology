/-
A gluing all of whose vertices are spherical is a closed manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DualSpineCharts
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ManifoldComplex
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RealisationSpace
import Canon.Lemmas.NormalSurfaces.Manifold.SphericalRoots
import Canon.Lemmas.NormalSurfaces.Manifold.TwoCopies
import Canon.Lemmas.TopManifold.Closed

/-!
# Gluings with spherical vertices

In a gluing without reversed edges whose vertices are all spherical, subdividing twice makes
every vertex spherical, as the moves keep the deficit.  So every link in the polyhedron of the
second subdivision is a sphere and the space is a closed manifold.

## Main results

* `NormalSurfaces.isClosedManifold_of_isSphericalVertex`.
-/

open Equiv Finset Geometry Topology Canon Canon.Ends Canon.GluingSpines TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {σ : Type}

/-- Twice subdividing a gluing with spherical vertices keeps all vertices spherical. -/
theorem isSphericalVertex_secondSubdivision_of_forall [Finite σ] [Nontrivial σ]
    {g : TetrahedralGluing σ} (hrev : g.HasNoReversedEdge)
    (hsph : ∀ v, g.tail v = v → g.IsSphericalVertex v) {w : (secondSubdivision g).EndPair}
    (hw : (secondSubdivision g).tail w = w) : (secondSubdivision g).IsSphericalVertex w := by
  have hroot : g.IsRooted (markRoots g fun _ => True) := by
    refine ⟨‹_›, ‹_›, hrev, ?_, fun v hv hv' => absurd ?_ hv',
      fun c => ⟨_, ⟨c, trivial, rfl⟩, Relation.EqvGen.refl _⟩⟩
    · rw [markRoots_true]
      exact fun _ h => h
    · rw [markRoots_true]
      exact hv
  have he := (markedEquivalent_secondSubdivision hrev).1.rootedEquivalent_of_respectsGluing.2
    fun _ _ _ _ => Iff.rfl
  simp only [MarkedGluing.rooted] at he
  have hS := (rootsSpherical_iff he hroot).1 fun r hr => by
    rw [markRoots_true] at hr
    exact hsph r hr
  exact (em (w ∈ markRoots (secondSubdivision g) originalMarks)).elim (hS w)
    fun h => g.isSphericalVertex_secondSubdivision hrev hw h

variable (g : TetrahedralGluing σ) [Fintype (secondSubdivision g).Vertices]
  [DecidableEq (secondSubdivision g).Vertices]

/-- The polyhedron of the second subdivision. -/
abbrev subdividedPolyhedron : Set ((secondSubdivision g).Vertices → ℝ) :=
  (SpineModels.realise (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex).space

/-- With all vertices of the second subdivision spherical its polyhedron has charts everywhere
and no boundary. -/
theorem exists_chart_subdividedPolyhedron [Finite σ]
    (hsph : ∀ w, (secondSubdivision g).tail w = w → (secondSubdivision g).IsSphericalVertex w)
    {x : (secondSubdivision g).Vertices → ℝ} (hx : x ∈ subdividedPolyhedron g) :
    (∃ U f, IsPLChartOn 3 (subdividedPolyhedron g) U f ∧ x ∈ U) ∧
      x ∉ plBoundary 3 (subdividedPolyhedron g) := by
  classical
  let : LinearOrder ((secondSubdivision g).Vertices → ℝ) := linearOrderOfSTO WellOrderingRel
  let _ : DecidableEq ((secondSubdivision g).Vertices → ℝ) := LinearOrder.toDecidableEq
  let := Fintype.ofFinite σ
  set X := SpineModels.realise
    (secondSubdivision g).simplicialComplex.toPreAbstractSimplicialComplex
  have hXfin : X.faces.Finite := SpineModels.finite_faces_realise _
  have hpm := (subdivision g).isTetrahedralPseudomanifold_realise fun _ => rfl
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace X hx
  obtain ⟨a, ha, has⟩ := SpineModels.mem_faces_realise_iff.1 hs
  obtain ⟨w, hw⟩ : a.Nonempty := by
    rcases a.eq_empty_or_nonempty with rfl | h
    · exact absurd (X.nonempty_of_mem_faces hs) (by rw [← has]; simp)
    · exact h
  set p := SpineModels.corner w with hp
  have hps : p ∈ s := by
    rw [← has]
    convert mem_image_of_mem SpineModels.corner hw
  have hpX : {p} ∈ X.faces :=
    X.down_closed hs (singleton_subset_iff.2 hps) (singleton_nonempty p)
  obtain ⟨hS, hC, hB⟩ := hpm.isSurface_link hpX
  have hdeg : ∀ e ∈ TriangleSurface.edges (linkTriangles hXfin p),
      TriangleSurface.degree (linkTriangles hXfin p) e = 2 := fun e he => by
    have h1 := hS.degree_le e he
    have h2 : TriangleSurface.degree (linkTriangles hXfin p) e ≠ 1 := fun h =>
      (Finset.ext_iff.1 hB e).1 (mem_filter.2 ⟨he, h⟩) |> notMem_empty e
    have h3 := TriangleSurface.one_le_degree he
    omega
  have hχ := g.eulerChar_linkTriangles_secondSubdivision w (hsph w.1 w.2) hdeg
  have hfaces : ∀ q ∈ linkTriangles hXfin p, q ∈ X.faces := fun q hq => by
    obtain ⟨-, h2, h3⟩ := (mem_linkTriangles hXfin).1 hq
    exact X.down_closed h2 (subset_insert p q) (card_pos.1 (by omega))
  obtain ⟨q, hq⟩ := hC.1
  obtain ⟨y, hy⟩ := X.nonempty_of_mem_faces (hfaces q hq)
  obtain ⟨φ, hφ⟩ := exists_bijOn_gaugeSphere hS hC hB hχ hfaces
  obtain ⟨U, f, hf, hU⟩ := exists_isPLChartOn_star hXfin (fun t ht => hpm.exists_topFace ht)
    (v := p) (φ := φ) (P := fun _ => True) (Pi.single 0 2) trivial (fun _ _ _ => Iff.rfl)
    (fun y hy => iff_of_true trivial (by
      have h1 := norm_nonneg ![y 1, y 2]
      have h2 := neg_abs_le (y 0)
      rw [squareGauge] at hy
      simp
      linarith))
    (by simpa using hφ) ⟨y, Set.mem_biUnion hq (subset_convexHull ℝ _ hy)⟩
  have hxU : x ∈ U := hU _ hs hps hxs
  refine ⟨⟨U, f, hf, hxU⟩, fun hbd => ?_⟩
  obtain ⟨u, huc, -, hdu⟩ := (mem_plBoundary_iff_isBoundaryFace hXfin hf hs hxs hxU).1 hbd
  rw [TriangleSurface.degree] at hdu
  obtain ⟨Q, hQ⟩ := card_pos.1 (by omega : 0 < ((topFaces hXfin 3).filter (u ⊆ ·)).card)
  obtain ⟨hQ, huQ⟩ := mem_filter.1 hQ
  have := hpm.card_topFaces (X.down_closed ((mem_topFaces hXfin).1 hQ).1 huQ
    (card_pos.1 (by omega))) huc
  exact absurd (hdu.symm.trans (by convert this)) (by decide : ¬(1 : ℕ) = 2)

omit [Fintype (secondSubdivision g).Vertices] [DecidableEq (secondSubdivision g).Vertices] in
/-- The case of several tetrahedra. -/
theorem isClosedManifold_of_isSphericalVertex_nontrivial [Finite σ] [Nontrivial σ]
    (hrev : g.HasNoReversedEdge) (hsph : ∀ v, g.tail v = v → g.IsSphericalVertex v) :
    TopManifold.IsClosedManifold 3 g.space := by
  classical
  let := Fintype.ofFinite (secondSubdivision g).Vertices
  have hS := fun w => isSphericalVertex_secondSubdivision_of_forall hrev hsph (w := w)
  have hpl : IsPLManifoldSet 3 (subdividedPolyhedron g) := fun x hx =>
    (exists_chart_subdividedPolyhedron g hS hx).1
  have hb : plBoundary 3 (subdividedPolyhedron g) = ∅ := Set.eq_empty_of_forall_notMem
    fun x hx => (exists_chart_subdividedPolyhedron g hS hx.1).2 hx
  obtain ⟨Φ, -⟩ := g.exists_homeomorph_secondSubdivision
  have : CompactSpace g.space := g.compactSpace_space
  have : CompactSpace (subdividedPolyhedron g) := Φ.symm.compactSpace
  exact (TopManifold.IsClosedManifold.ofOther
    ⟨inferInstance, inferInstance, inferInstance,
      manifoldInterior_space_eq_univ hpl hb⟩).of_homeomorph Φ

omit [Fintype (secondSubdivision g).Vertices] [DecidableEq (secondSubdivision g).Vertices] in
/-- **A gluing without reversed edges whose vertices are all spherical is a closed manifold.** -/
theorem isClosedManifold_of_isSphericalVertex [Finite σ]
    (hrev : g.HasNoReversedEdge) (hsph : ∀ v, g.tail v = v → g.IsSphericalVertex v) :
    TopManifold.IsClosedManifold 3 g.space := by
  rcases isEmpty_or_nonempty σ with _ | _
  · have : IsEmpty g.space := ⟨fun x => Quot.inductionOn x fun p => isEmptyElim p.1⟩
    exact TopManifold.isClosedManifold_of_compactSpace isEmptyElim
  · have hM := isClosedManifold_of_isSphericalVertex_nontrivial (twoCopies g)
      (hasNoReversedEdge_twoCopies g hrev) fun w hw => isSphericalVertex_twoCopies g hsph hw
    have hP := hM.of_homeomorph (twoCopiesSpace g)
    have : CompactSpace g.space := g.compactSpace_space
    have := hP.t2Space
    have he : IsOpenEmbedding fun x : g.space => (x, true) :=
      ⟨isEmbedding_prodMkLeft true, by
        have h : (Set.range fun x : g.space => (x, true)) = Set.univ ×ˢ {true} := by
          ext ⟨x, b⟩
          simp [eq_comm]
        rw [h]
        exact isOpen_univ.prod (isOpen_discrete _)⟩
    have : T2Space g.space := he.isEmbedding.t2Space
    refine TopManifold.isClosedManifold_of_compactSpace fun x => ?_
    obtain ⟨Ψ, hΨ⟩ := hP.exists_chart (x, true)
    have : Nonempty g.space := ⟨x⟩
    exact ⟨he.toOpenPartialHomeomorph.trans Ψ, by simpa using hΨ⟩

end NormalSurfaces
