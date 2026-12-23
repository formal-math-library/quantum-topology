/-
The first surface of a hierarchy when the boundary is compressible.
-/
import Canon.Manifold3.Hierarchy.Proofs.First.DiscSurface
import Canon.Manifold3.Hierarchy.Proofs.First.FlatOfNormal
import Canon.Manifold3.Hierarchy.Proofs.First.RimPotential
import Canon.Manifold3.Hierarchy.Proofs.First.RimTransition
import Canon.Manifold3.Hierarchy.Proofs.SummandWitness
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CoverExists

/-!
# A compressible boundary gives a first disc

A loop of the boundary that is null in the manifold and not in the boundary gives by the loop
theorem a disc with essential rim.  The pattern that it leaves has no rim potential, so neither has
a reduced connected pattern made from it, and the disc of that one is, after an isotopy, a flat
surface of the listed tetrahedra that witnesses that the manifold is Haken.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_first_disc`
-/

open Set Topology Metric Canon Canon.TetraComplex
open NormalSurface NormalSurfaces.Retriangulate TetrahedralGluing Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- A circle embedded onto the rim of a disc essential in the boundary is essential there. -/
private theorem exists_essential_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {j : (Fin 2 → ℝ) → E} (hc : ContinuousOn j (plBall 2)) (hi : InjOn j (plBall 2))
    (hess : IsEssential B (ContinuousMap.id B) (j '' plSphere 1)) :
    ∃ γ : C(Circle, B), (∀ z, (γ z : E) ∈ j '' plSphere 1) ∧ ¬ γ.Nullhomotopic := by
  obtain ⟨hS, hn⟩ := hess
  obtain ⟨e, -, he⟩ := exists_homeomorph_disc_plBall
  let p : Circle → (Fin 2 → ℝ) := fun z => e (Complex.orthonormalBasisOneI.repr (z : ℂ))
  have hp : ∀ z, p z ∈ plSphere 1 := fun z => he ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2
    ((LinearIsometryEquiv.norm_map _ _).trans (Circle.norm_coe z)))
  let f : Circle → (j '' plSphere 1 : Set E) := fun z => ⟨j (p z), mem_image_of_mem j (hp z)⟩
  have hf : Continuous f := (hc.comp_continuous (by fun_prop)
    fun z => plSphere_subset_plBall 1 (hp z)).subtype_mk _
  have hfb : Function.Bijective f := by
    refine ⟨fun z z' h => ?_, fun y => ?_⟩
    · have := e.injective (hi (plSphere_subset_plBall 1 (hp z)) (plSphere_subset_plBall 1 (hp z'))
        (congrArg Subtype.val h))
      exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective this)
    · obtain ⟨_, hq, hy⟩ := y.2
      obtain ⟨q, hq', rfl⟩ := he.symm.subset hq
      refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm q, mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ q).trans (mem_sphere_zero_iff_norm.1 hq'))⟩,
        Subtype.ext ?_⟩
      show j (e (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm q))) = _
      rw [LinearIsometryEquiv.apply_symm_apply, hy]
  let φ : Circle ≃ₜ (j '' plSphere 1 : Set E) :=
    hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  refine ⟨⟨fun z => ⟨f z, hS (f z).2⟩, (continuous_subtype_val.comp hf).subtype_mk _⟩,
    fun z => (f z).2, fun h => hn ?_⟩
  convert h.comp_left ⟨φ.symm, φ.symm.continuous⟩ using 1
  exact ContinuousMap.ext fun y => Subtype.ext
    (congrArg Subtype.val (φ.apply_symm_apply y)).symm

/-- A compressible boundary leaves an acyclic pattern without a rim potential. -/
private theorem exists_pattern_not_rimPotential {M : Type*} [TopologicalSpace M]
    {T : Canon.Triangulation M} (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hcomp : ¬ Canon.IsPi1Injective (Canon.manifoldBoundary 3 M)) {G : Type} [Group G]
    {u : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → G}
    (hu : ∀ (K' : Geometry.SimplicialComplex ℝ (Fin T.numVertices → ℝ))
      (h : (Fin T.numVertices → ℝ) → ℝ) (D : Set (Fin T.numVertices → ℝ))
      (C : T.IsDiscCut K' h D), HasRimPotential C.pattern u →
      ∀ γ : C(Circle, plBoundary 3 T.geometricComplex.space),
        (∀ z, (γ z : Fin T.numVertices → ℝ) ∈ D) → γ.Nullhomotopic) :
    ∃ P : T.tetraComplex.Pattern, P.IsAcyclic ∧ ¬ HasRimPotential P u := by
  have hX := T.isPLManifoldSet_geometricComplex hM
  obtain ⟨x, hx⟩ := not_forall.1 hcomp
  obtain ⟨γ₀, -, hγ₀, hnull⟩ := exists_circleMap_of_not_injective _ hx
  obtain ⟨ψ, hψ⟩ := exists_boundary_homeomorph T hM
  obtain ⟨j, hj, -, hess⟩ := exists_essentialDisc T.finite_faces_geometricComplex hX isOpen_univ
    (γ := (⟨ψ, ψ.continuous⟩ : C(_, _)).comp γ₀) (fun _ => trivial) (fun h => hγ₀ (by
      convert h.comp_right ⟨ψ.symm, ψ.symm.continuous⟩ using 1
      exact ContinuousMap.ext fun z => (ψ.symm_apply_apply (γ₀ z)).symm))
    (by
      convert hnull.comp_right ⟨T.spaceHomeo.symm, T.spaceHomeo.symm.continuous⟩ using 1
      exact ContinuousMap.ext fun z => Subtype.ext (hψ (γ₀ z)))
  obtain ⟨K', h, j', hK', hsub, hne, hj', hess', U, hU, hD⟩ := exists_disc_eq_zero_set
    T.finite_faces_geometricComplex hX ⟨univ, isOpen_univ, (inter_univ _).symm⟩ _ hj hess
  set D := j' '' plBall 2 with hDdef
  have C : T.IsDiscCut K' h D := ⟨hX, hsub, hK', hne,
    (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1, U, hU,
    by rw [hsub.space_eq]; exact hD⟩
  have : CompactSpace (plBall 2) := isCompact_iff_compactSpace.1 (isCompact_plBall 2)
  have : ContractibleSpace (plBall 2) :=
    (convex_plBall 2).contractibleSpace ⟨0, by simp [plBall]⟩
  have : LocallyPathConnectedSpace (plBall 2) := (convex_plBall 2).locallyPathConnectedSpace
  let e : plBall 2 ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn j' (plBall 2) hj'.injOn)
    ((continuousOn_iff_continuous_domRestrict.1 hj'.isPiecewiseAffineOn.1).subtype_mk _)
  have : ContractibleSpace D := e.symm.contractibleSpace
  have : LocallyPathConnectedSpace D := e.symm.isOpenEmbedding.locallyPathConnectedSpace
  obtain ⟨γ, hγ, hγn⟩ := exists_essential_circle hj'.isPiecewiseAffineOn.1 hj'.injOn hess'
  exact ⟨C.pattern, C.isAcyclic_pattern, fun hpot => hγn (hu K' h D C hpot γ fun z =>
    image_mono (plSphere_subset_plBall 1) (hγ z))⟩

variable {d : ℕ × List (List ℕ)}

/-- **A compressible boundary gives a flat disc that witnesses that the manifold is Haken.** -/
theorem exists_first_disc (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    (hcomp : ¬ Manifold3.IsPi1Injective (TopManifold.boundary 3 (tetrahedraSpace d))) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ) (S : Set (tetrahedraSpace d)),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧
      Subtype.val '' S = (⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) ''
        flatBand y t {0}) ∧
      IsTopologicalHaken.IsWitness S ∧ IsConnected S := by
  have hTM := TopManifold.IsTopologicalManifold.ofOther hX.1
  have hPL := (listTriangulation d).isPLManifoldSet_geometricComplex hX.1
  obtain ⟨G, _, u, hinv, hnull, hrim⟩ := exists_rimTransition (listTriangulation d) hPL
  obtain ⟨P, hP, hno⟩ := exists_pattern_not_rimPotential hX.1
    (T := listTriangulation d) (u := u) (by rw [← hTM.boundary_eq_other]; exact hcomp) hrim
  obtain ⟨ε, hε⟩ := (listTriangulation d).exists_isOrientation_of_injective hX continuous_id
    Function.injective_id
  obtain ⟨Q, hR, hQ, hc, hb, hnoQ⟩ := exists_reduced_not_rimPotential
    (isPseudoManifold_listTriangulation hX) hε
    (fun e he he' => (listTriangulation d).card_boundary_trianglesAt hPL he he') hinv hP hno
  obtain ⟨D, v, hD, -, hDc, hDw⟩ := exists_disc_of_pattern hX hR hQ hc hb hnoQ hnull
  obtain ⟨V, y, φ, hV, hy, hflat⟩ := exists_flat_of_normal hd hX hD
  exact ⟨V, y, φ '' D, hV, hy, hflat, isWitness_image_of_isOpenEmbedding hDw φ.isOpenEmbedding
    (by rw [φ.surjective.range_eq]; exact isClosed_univ) hTM,
    hDc.image φ φ.continuous.continuousOn⟩

end NormalSurfaces.Haken.Hierarchy
