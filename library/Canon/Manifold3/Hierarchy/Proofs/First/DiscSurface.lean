/-
The disc of a pattern of a listed manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.Hierarchy.Proofs.First.RimDefs
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Manifold3.TopologicalHaken
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.ListDisc
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.NormalDisc
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected

/-!
# The disc of a pattern without a rim potential

The surface of a connected acyclic reduced pattern with a point on the boundary of a listed
manifold is a normal disc.  When the pattern has no rim potential its rim is essential in the
boundary, so the disc witnesses that the manifold is Haken.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_disc_of_pattern`
* `NormalSurfaces.Haken.Hierarchy.exists_boundary_homeomorph`
-/

open Set Topology Metric Canon Canon.TetraComplex Canon.Triangulation
open NormalSurface TetrahedralGluing Manifold3

namespace NormalSurfaces.Haken.Hierarchy

variable {d : ℕ × List (List ℕ)} {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M}

/-- The homeomorphism of a triangulation restricts to the boundaries. -/
theorem exists_boundary_homeomorph (T : Canon.Triangulation M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) :
    ∃ e : Canon.manifoldBoundary 3 M ≃ₜ plBoundary 3 T.geometricComplex.space,
      ∀ p, (e p).1 = (T.spaceHomeo.symm p.1).1 :=
  ⟨{ toFun := fun p => ⟨(T.spaceHomeo.symm p.1).1, by
        rw [T.mem_plBoundary_iff hM, Homeomorph.apply_symm_apply]
        exact p.2⟩
     invFun := fun x => ⟨T.spaceHomeo ⟨x.1, x.2.1⟩, (T.mem_plBoundary_iff hM ⟨x.1, x.2.1⟩).1 x.2⟩
     left_inv := fun p => Subtype.ext (by simp)
     right_inv := fun x => Subtype.ext (by simp)
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop }, fun _ => rfl⟩

/-- An injective circle of the boundary through the rim of a pattern without a rim potential is not
null in the boundary. -/
private theorem not_nullhomotopic_of_rim {P : T.tetraComplex.Pattern} (hR : P.IsReduced)
    {G : Type} [Group G] {u : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → G}
    (hno : ¬ HasRimPotential P u)
    (hu : ∀ (P : T.tetraComplex.Pattern)
      (pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ)
      (S : Set (plBoundary 3 T.geometricComplex.space)),
      (∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 → pos x ∈ closedSimplex x.1) →
      (∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
        JoinedIn (closedSimplex F ∩ Subtype.val '' S) (pos x) (pos (P.partner F x))) →
      (∀ (x : S) (γ : Path x x), (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) →
      HasRimPotential P u)
    {j : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, plBoundary 3 T.geometricComplex.space)}
    (hj : Function.Injective j)
    (hrim : (⋃ f ∈ TriangleSurface.boundary P.disc,
      convexHull ℝ (place '' (f : Set (Finset (Fin T.numVertices) × ℤ)))) ⊆
        Subtype.val '' range j) : ¬ j.Nullhomotopic := by
  intro hn
  let j' : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ range j :=
    (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
  have hincl : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(range j, plBoundary 3 T.geometricComplex.space)).Nullhomotopic := by
    convert hn.comp_left ⟨j'.symm, j'.symm.continuous⟩ using 1
    exact ContinuousMap.ext fun p => congrArg Subtype.val (j'.apply_symm_apply p).symm
  have hpos : ∀ y ∈ P.pts, place y ∈ closedSimplex y.1 := fun y hy =>
    mem_closedSimplex_iff_isWeight.2 (isWeight_place (P.card_fst hy))
  refine hno (hu P place (range j) (fun x hx _ => hpos x hx) (fun F x hF hi => ?_) fun x γ => ?_)
  · refine (((convex_segment (place x) (place (P.partner F x))).isPathConnected
      ⟨_, left_mem_segment ℝ _ _⟩).joinedIn _ (left_mem_segment ℝ _ _) _
      (right_mem_segment ℝ _ _)).mono (subset_inter ?_ fun y hy => hrim ?_)
    · exact (convex_closedSimplex F).segment_subset
        (closedSimplex_mono hi.2.2 (hpos x hi.2.1))
        (closedSimplex_mono hi.partner.2.2 (hpos _ hi.partner.2.1))
    · refine mem_iUnion₂_of_mem (hR.mem_boundary_disc.2 ⟨F, x, hi, hF, rfl⟩) ?_
      rwa [Finset.coe_pair, image_pair, convexHull_pair]
  · have := hincl.path_map_homotopic γ (Path.refl x)
    rwa [show (Path.refl x).map _ = Path.refl x.1 from Path.ext rfl] at this

/-- The surface of such a pattern of any triangulated manifold is a normal disc and a witness. -/
private theorem exists_disc_of_triangulation
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hK : T.tetraComplex.IsPseudoManifold)
    {P : T.tetraComplex.Pattern} (hR : P.IsReduced) (hP : P.IsAcyclic) (hc : P.IsConnected)
    (hb : ∃ F x, P.IsIncidence F x ∧ T.tetraComplex.IsBoundaryTriangle F)
    {G : Type} [Group G] {u : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → G}
    (hno : ¬ HasRimPotential P u)
    (hu : ∀ (P : T.tetraComplex.Pattern)
      (pos : Finset (Fin T.numVertices) × ℤ → Fin T.numVertices → ℝ)
      (S : Set (plBoundary 3 T.geometricComplex.space)),
      (∀ x ∈ P.pts, T.tetraComplex.IsBoundaryEdge x.1 → pos x ∈ closedSimplex x.1) →
      (∀ F x, T.tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
        JoinedIn (closedSimplex F ∩ Subtype.val '' S) (pos x) (pos (P.partner F x))) →
      (∀ (x : S) (γ : Path x x), (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) →
      HasRimPotential P u) :
    ∃ (D : Set M) (v : T.NormalDiscType → ℕ),
      T.IsNormalSurfaceWithCoordinates D v ∧
      Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsConnected D ∧
      IsTopologicalHaken.IsWitness D := by
  have hPL := T.isPLManifoldSet_geometricComplex hM
  have : T2Space M := hM.t2Space
  obtain ⟨e, he⟩ := (isDisc_disc hK hR hP hc hb).exists_homeomorph_closedDisc
    hR.isEmbedded_disc_place
  have hsub : P.discSpace ⊆ T.geometricComplex.space := discSpace_subset_space hR
  set D : Set M := T.spaceHomeo '' (Subtype.val ⁻¹' P.discSpace) with hD
  -- the parametrisation of the disc
  let g : ClosedDisc → M := fun w => T.spaceHomeo ⟨(e w).1, hsub (e w).2⟩
  have hgc : Continuous g := T.spaceHomeo.continuous.comp
    ((continuous_subtype_val.comp e.continuous).subtype_mk _)
  have hgi : Function.Injective g := fun w w' h => e.injective
    (Subtype.ext (congrArg (fun q : T.geometricComplex.space => q.1) (T.spaceHomeo.injective h)))
  have hgD : range g = D := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, (e w).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.symm ⟨y.1, hy⟩, by simp [g]⟩
  let h : ClosedDisc ≃ₜ D :=
    (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hgD)
  have hsurf : IsTopologicalManifoldWithBoundary 2 D :=
    isTopologicalManifoldWithBoundary_closedDisc.of_homeomorph h
  have hbi : IsLocallyBicollared D :=
    (isLocallyBicollared_discSpace hPL hR).image T.spaceHomeo.isOpenEmbedding
  have hcomp : IsCompact D := hgD ▸ isCompact_range hgc
  have hprop : IsProperlyEmbeddedSurface D :=
    ⟨hcomp.isClosed, hsurf, hbi.image_manifoldBoundary_eq hsurf, hbi⟩
  have hcirc : ∀ w : ClosedDisc, g w ∈ Canon.manifoldBoundary 3 M ↔
      ‖(w : ℂ)‖ = 1 := fun w => by
    show (h w : M) ∈ _ ↔ _
    rw [hbi.mem_manifoldBoundary_iff hsurf, ← mem_manifoldBoundary_closedDisc_iff]
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff h.toOpenPartialHomeomorph
      (mem_univ w)).symm
  -- the disc on the round disc of the plane
  let e₂ := Complex.closedBallHomeomorphEuclidean
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M := g ∘ e₂.symm
  have hφ : IsEmbedding φ :=
    (hgc.isClosedEmbedding hgi).isEmbedding.comp e₂.symm.isEmbedding
  have hφD : range φ = D := by rw [e₂.symm.surjective.range_comp, hgD]
  let w₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ClosedDisc := fun z =>
    e₂.symm ⟨z, sphere_subset_closedBall z.2⟩
  have hw₂ : ∀ z, ‖(w₂ z : ℂ)‖ = 1 := fun z => by
    rw [← Complex.norm_closedBallHomeomorphEuclidean, e₂.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 z.2
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Canon.manifoldBoundary 3 M) :=
    ⟨fun z => ⟨g (w₂ z), (hcirc _).2 (hw₂ z)⟩, (hgc.comp (by fun_prop)).subtype_mk _⟩
  have hnull : ¬ R.Nullhomotopic := by
    intro hn
    obtain ⟨ψ, hψ⟩ := exists_boundary_homeomorph T hM
    set j := (⟨ψ, ψ.continuous⟩ : C(_, _)).comp R with hj
    have hj_null : j.Nullhomotopic := hn.comp_right _
    have hval : ∀ z, (j z : Fin T.numVertices → ℝ) = (e (w₂ z)).1 := fun z => by
      rw [hj]
      exact (hψ _).trans (congrArg Subtype.val (T.spaceHomeo.symm_apply_apply _))
    refine not_nullhomotopic_of_rim hR hno hu (j := j) (fun z z' hzz => ?_) (fun y hy => ?_) hj_null
    · have := e₂.symm.injective (e.injective (Subtype.ext ((hval z).symm.trans
        ((congrArg Subtype.val hzz).trans (hval z')))))
      exact Subtype.ext (congrArg (fun q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => q.1) this)
    · obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := he.symm.subset hy
      let z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₂ w, mem_sphere_zero_iff_norm.2
        ((Complex.norm_closedBallHomeomorphEuclidean w).trans hw)⟩
      refine ⟨j z, mem_range_self z, ?_⟩
      rw [hval z, show w₂ z = w from e₂.symm_apply_apply w]
  have : ContractibleSpace ClosedDisc := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := h.symm.contractibleSpace
  have h2 : Canon.IsTwoSided (range φ) :=
    hφD.symm ▸ isTwoSided_of_simplyConnected hM hcomp hprop
  obtain ⟨-, -, hp, hside, hinc, -⟩ := hφD ▸ Manifold3.isWitness_range_of_disc
    (TopManifold.IsTopologicalManifold.ofOther hM) hφ h2 R (fun _ => rfl) hnull
  refine ⟨D, onDiscTypes P.coord, ⟨⟨hM, hprop⟩, fun s hs => ?_⟩, ⟨h.symm⟩,
    hgD ▸ isConnected_range hgc, hp, hside, hinc⟩
  obtain ⟨E, h1, h3, h4⟩ := exists_discs_discSpace hR (fun _ _ _ _ => rfl) hs
  exact ⟨E, h1, h3, h4.trans (by rw [hD, val_image_preimage_spaceHomeo hsub])⟩

/-- **A connected acyclic reduced pattern without a rim potential gives an essential normal
disc.** -/
theorem exists_disc_of_pattern (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    {P : (listTriangulation d).tetraComplex.Pattern} (hR : P.IsReduced) (hP : P.IsAcyclic)
    (hc : P.IsConnected)
    (hb : ∃ F x, P.IsIncidence F x ∧ (listTriangulation d).tetraComplex.IsBoundaryTriangle F)
    {G : Type} [Group G] {u : Finset (Fin (listTriangulation d).numVertices) →
      Finset (Fin (listTriangulation d).numVertices) → G}
    (hno : ¬ HasRimPotential P u)
    (hu : ∀ (P : (listTriangulation d).tetraComplex.Pattern)
      (pos : Finset (Fin (listTriangulation d).numVertices) × ℤ →
        Fin (listTriangulation d).numVertices → ℝ)
      (S : Set (plBoundary 3 (listTriangulation d).geometricComplex.space)),
      (∀ x ∈ P.pts, (listTriangulation d).tetraComplex.IsBoundaryEdge x.1 →
        pos x ∈ closedSimplex x.1) →
      (∀ F x, (listTriangulation d).tetraComplex.IsBoundaryTriangle F → P.IsIncidence F x →
        JoinedIn (closedSimplex F ∩ Subtype.val '' S) (pos x) (pos (P.partner F x))) →
      (∀ (x : S) (γ : Path x x), (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) →
      HasRimPotential P u) :
    ∃ (D : Set (tetrahedraSpace d)) (v : (listTriangulation d).NormalDiscType → ℕ),
      (listTriangulation d).IsNormalSurfaceWithCoordinates D v ∧
      Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ IsConnected D ∧
      IsTopologicalHaken.IsWitness D :=
  exists_disc_of_triangulation hX.1 (isPseudoManifold_listTriangulation hX) hR hP hc hb hno hu

end NormalSurfaces.Haken.Hierarchy
