import Canon.Manifold3.HomologySphere
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.Checks.Manifold3.HomologySphere
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for integral homology 3-spheres

The Hurewicz theorem turns the homological condition of the definition into a condition on the
fundamental group: a closed connected 3-manifold is an integral homology sphere exactly when the
abelianisation of its fundamental group, at one or at every base point, is trivial.

The 3-sphere and the Poincaré homology sphere are integral homology spheres; the second is not
simply connected. More generally, the orbit space of the unit quaternions under a finite subgroup
is an integral homology sphere exactly when the subgroup is perfect. The following spaces are
not integral homology spheres, each for a different clause of the definition: the spheres of
dimension two and four (dimension), Euclidean 3-space (compactness), the thickened sphere
`S² × [0, 1]` (boundary), the 3-sphere with a doubled point (Hausdorff), the empty manifold and the disjoint union of two 3-spheres
(connectedness), `S¹ × S²` (first homology infinite cyclic) and real projective 3-space (first
homology of order two, although its first rational homology vanishes).

General properties: the fundamental group of an integral homology sphere is perfect and has no
nontrivial homomorphism to a commutative group; the notion is invariant under homeomorphism;
simply connected closed 3-manifolds are integral homology spheres; a closed connected 3-manifold is
an integral homology sphere exactly when it has the integral homology of the 3-sphere in every
degree.
-/

namespace Manifold3

open scoped Manifold Quaternion
open Metric

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The Hurewicz form of the definition -/

/-- The abelianised fundamental group of an integral homology sphere is trivial at every base
point (Hurewicz). -/
theorem IsIntegralHomologySphere.subsingleton_abelianization (h : IsIntegralHomologySphere I M)
    (x : M) : Subsingleton (Abelianization (FundamentalGroup M x)) :=
  haveI := h.2.2.2.2.1
  haveI := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).mp h.2.2.2.2.2

/-- A closed connected 3-manifold whose fundamental group has trivial abelianisation at one base
point is an integral homology sphere (Hurewicz). -/
theorem isIntegralHomologySphere_of_abelianization (h3 : Module.finrank ℝ E = 3) [T2Space M]
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] (x : M)
    (hx : Subsingleton (Abelianization (FundamentalGroup M x))) :
    IsIntegralHomologySphere I M :=
  haveI := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  ⟨h3, inferInstance, inferInstance, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).mpr hx⟩

/-- A simply connected closed 3-manifold is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_simplyConnectedSpace (h3 : Module.finrank ℝ E = 3)
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [SimplyConnectedSpace M] :
    IsIntegralHomologySphere I M :=
  ⟨h3, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

/-! ### Examples and non-examples -/

/-- The 3-sphere is an integral homology sphere. -/
theorem isIntegralHomologySphere_sphere :
    IsIntegralHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  haveI : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  isIntegralHomologySphere_of_simplyConnectedSpace (by simp)

/-- The Poincaré homology sphere, the orbit space of the unit quaternions under the binary
icosahedral group, is an integral homology sphere. Its fundamental group has order 120, so it is
not simply connected. -/
theorem isIntegralHomologySphere_poincareSphere :
    IsIntegralHomologySphere (𝓡 3) PoincareSphere :=
  haveI := PoincareSphere.boundarylessManifold
  isIntegralHomologySphere_of_abelianization (by simp) (PoincareSphere.mk 1) inferInstance

/-- The Poincaré homology sphere is an integral homology sphere whose fundamental group has
`120` elements at every base point: an integral homology sphere need not be simply connected,
nor homeomorphic to the 3-sphere. -/
theorem isIntegralHomologySphere_poincareSphere_and_card :
    IsIntegralHomologySphere (𝓡 3) PoincareSphere ∧
      (∀ x : PoincareSphere, Nat.card (FundamentalGroup PoincareSphere x) = 120) ∧
      ¬ SimplyConnectedSpace PoincareSphere ∧
      ¬ Nonempty (PoincareSphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨isIntegralHomologySphere_poincareSphere, PoincareSphere.card_fundamentalGroup,
    PoincareSphere.not_simplyConnectedSpace, PoincareSphere.not_nonempty_homeomorph_sphere⟩

/-- The orbit space of the unit quaternions under a finite subgroup `G`, whose fundamental group
is `G`, is an integral homology sphere exactly when `G` is perfect. -/
theorem isIntegralHomologySphere_sphereQuotient_iff (G : Subgroup (sphere (0 : ℍ[ℝ]) 1))
    [Finite G] : IsIntegralHomologySphere (𝓡 3) (SphereQuotient G) ↔ commutator G = ⊤ := by
  obtain ⟨e⟩ := SphereQuotient.nonempty_fundamentalGroup_mulEquiv G (SphereQuotient.mk G 1)
  rw [← Abelianization.subsingleton_iff_commutator_eq_top, ← Abelianization.subsingleton_congr e]
  constructor
  · intro h
    exact h.subsingleton_abelianization _
  · intro h
    have := SphereQuotient.boundarylessManifold G
    exact isIntegralHomologySphere_of_abelianization (by simp) _ h

/-- Real projective 3-space, the orbit space of the unit quaternions under `{1, -1}`, is not an
integral homology sphere: its first homology group has order two. The integral coefficients
matter here, since its first rational homology vanishes
(`SphereQuotient.subsingleton_homology_one_rat`). -/
theorem not_isIntegralHomologySphere_projectiveSpace :
    ¬ IsIntegralHomologySphere (𝓡 3) (SphereQuotient Quaternion.signSubgroup) := fun h =>
  SphereQuotient.not_subsingleton_abelianization_signSubgroup
    (SphereQuotient.mk Quaternion.signSubgroup 1) (h.subsingleton_abelianization _)

/-- The same with the facts that identify the space: two unit quaternions have the same image in
the orbit space exactly when they are equal or opposite, and the fundamental group has two
elements at every base point. -/
theorem not_isIntegralHomologySphere_projectiveSpace_and_card :
    ¬ IsIntegralHomologySphere (𝓡 3) (SphereQuotient Quaternion.signSubgroup) ∧
      (∀ x y : sphere (0 : ℍ[ℝ]) 1, SphereQuotient.mk Quaternion.signSubgroup x =
        SphereQuotient.mk Quaternion.signSubgroup y ↔ y = x ∨ y = -x) ∧
      ∀ P : SphereQuotient Quaternion.signSubgroup,
        Nat.card (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) = 2 :=
  ⟨not_isIntegralHomologySphere_projectiveSpace,
    fun _ _ => SphereQuotient.mk_signSubgroup_eq_mk_iff,
    SphereQuotient.card_fundamentalGroup_signSubgroup⟩

/-- The 2-sphere is not an integral homology 3-sphere: its dimension is two. -/
theorem not_isIntegralHomologySphere_sphere_two :
    ¬ IsIntegralHomologySphere (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  have h3 := h.1
  simp at h3

/-- The 4-sphere is not an integral homology 3-sphere: its dimension is four. -/
theorem not_isIntegralHomologySphere_sphere_four :
    ¬ IsIntegralHomologySphere (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  intro h
  have h3 := h.1
  simp at h3

/-- Euclidean 3-space is not an integral homology sphere: it is not compact. -/
theorem not_isIntegralHomologySphere_euclideanSpace :
    ¬ IsIntegralHomologySphere (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun h =>
  (RealNormedSpace.noncompactSpace (EuclideanSpace ℝ (Fin 3))).noncompact_univ
    (h.2.2.1.isCompact_univ)

/-- The thickened 2-sphere `S² × [0, 1]` is not an integral homology sphere: it has a boundary,
although it is a compact, connected and simply connected 3-manifold. -/
theorem not_isIntegralHomologySphere_sphere_prod_Icc :
    ¬ IsIntegralHomologySphere ((𝓡 2).prod (𝓡∂ 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1) := by
  intro h
  obtain ⟨p⟩ := h.2.2.2.2.1.toNonempty
  have hb := h.2.2.2.1
  have hempty := ModelWithCorners.Boundaryless.boundary_eq_empty
    (I := (𝓡 2).prod (𝓡∂ 1)) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1)
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hempty
  have hp : (p.1, (⊥ : Set.Icc (0 : ℝ) 1)) ∈
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).prod {⊥, ⊤} :=
    ⟨Set.mem_univ _, by simp⟩
  rw [hempty] at hp
  exact hp

/-- The 3-sphere with one point doubled is not an integral homology sphere for any atlas on
`ℝ³`: it is compact and locally Euclidean, but the two copies of the point cannot be
separated. -/
theorem not_isIntegralHomologySphere_doubledPoint
    (N : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    [ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (DoubledPoint (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N)] :
    ¬ IsIntegralHomologySphere (𝓡 3)
      (DoubledPoint (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N) := by
  intro h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine DoubledPoint.not_t2Space (fun hN => ?_) h.2.1
  have hu := IsClopen.eq_univ ⟨isClosed_singleton, hN⟩ (Set.singleton_nonempty N)
  have hne := ne_neg_of_mem_unit_sphere ℝ N
  exact hne.symm (by simpa using Set.eq_univ_iff_forall.1 hu (-N))

/-- The empty manifold is not an integral homology sphere. -/
theorem not_isIntegralHomologySphere_empty :
    ¬ @IsIntegralHomologySphere _ _ _ _ _ (𝓡 3) Empty _ (ChartedSpace.empty _ _) := fun h =>
  h.2.2.2.2.1.toNonempty.elim (fun x => x.elim)

/-- The disjoint union of two 3-spheres is not an integral homology sphere: it is not
connected. -/
theorem not_isIntegralHomologySphere_sphere_sum_sphere :
    ¬ IsIntegralHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  intro h
  have hc := h.2.2.2.2.1
  obtain ⟨p⟩ := hc.toNonempty
  obtain ⟨a⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    p.elim (fun a => ⟨a⟩) fun a => ⟨a⟩
  have h1 := isClopen_range_inl (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  rcases isClopen_iff.mp h1 with h2 | h2
  · exact Set.notMem_empty (Sum.inl a) (h2 ▸ Set.mem_range_self a)
  · obtain ⟨y, hy⟩ := h2.symm ▸ Set.mem_univ (Sum.inr a)
    exact Sum.inl_ne_inr hy

/-- The product `S¹ × S²` is not an integral homology sphere: it is a closed connected
3-manifold, but its first homology group is infinite cyclic. -/
theorem not_isIntegralHomologySphere_circle_prod_sphere :
    ¬ IsIntegralHomologySphere ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  obtain ⟨p⟩ := h.2.2.2.2.1.toNonempty
  exact FundamentalGroup.not_subsingleton_abelianization_circle_prod p.1 p.2
    (h.subsingleton_abelianization p)

/-! ### Properties -/

/-- The fundamental group of an integral homology sphere is perfect: it equals its commutator
subgroup. -/
theorem IsIntegralHomologySphere.commutator_eq_top (h : IsIntegralHomologySphere I M) (x : M) :
    commutator (FundamentalGroup M x) = ⊤ :=
  Abelianization.subsingleton_iff_commutator_eq_top.mp (h.subsingleton_abelianization x)

/-- Every homomorphism from the fundamental group of an integral homology sphere to a
commutative group is trivial. -/
theorem IsIntegralHomologySphere.monoidHom_eq_one (h : IsIntegralHomologySphere I M) (x : M)
    {A : Type*} [CommGroup A] (f : FundamentalGroup M x →* A) : f = 1 :=
  haveI := h.subsingleton_abelianization x
  Abelianization.eq_one_of_subsingleton f

/-- An integral homology sphere is path-connected. -/
theorem IsIntegralHomologySphere.pathConnectedSpace (h : IsIntegralHomologySphere I M) :
    PathConnectedSpace M :=
  haveI := h.2.2.2.2.1
  ChartedSpace.pathConnectedSpace_of_modelWithCorners I M

/-- An integral homology sphere is second countable, as manifolds are usually required to
be. -/
theorem IsIntegralHomologySphere.secondCountableTopology (h : IsIntegralHomologySphere I M) :
    SecondCountableTopology M :=
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [h.1]; norm_num)
  haveI := h.2.2.1
  ChartedSpace.secondCountableTopology_of_compactSpace I M

/-- Being an integral homology sphere is a topological property: a boundaryless 3-dimensional
atlas on a space homeomorphic to an integral homology sphere makes it one. -/
theorem IsIntegralHomologySphere.of_homeomorph {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] (h : IsIntegralHomologySphere I M) (e : M ≃ₜ N)
    (h3 : Module.finrank ℝ E' = 3) [BoundarylessManifold J N] :
    IsIntegralHomologySphere J N := by
  have h1 : T2Space N := haveI := h.2.1; e.t2Space
  have h2 : CompactSpace N := haveI := h.2.2.1; e.compactSpace
  have h4 : ConnectedSpace N := haveI := h.2.2.2.2.1; e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ := h.2.2.2.2.1.toNonempty
  exact isIntegralHomologySphere_of_abelianization h3 (e x)
    ((FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph e x).mp
      (h.subsingleton_abelianization x))

/-- In the standard model `ℝ³`, the integral homology spheres are exactly the compact connected
Hausdorff spaces charted on `ℝ³` whose fundamental groups are perfect. -/
theorem isIntegralHomologySphere_euclidean_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsIntegralHomologySphere (𝓡 3) M ↔ T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      ∀ x : M, commutator (FundamentalGroup M x) = ⊤ := by
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.commutator_eq_top⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x⟩ := h3.toNonempty
    exact isIntegralHomologySphere_of_abelianization (by simp) x
      (Abelianization.subsingleton_iff_commutator_eq_top.mpr (h4 x))

/-- A closed 3-manifold that has the integral homology of the 3-sphere in every degree is an
integral homology sphere. -/
theorem isIntegralHomologySphere_of_hasHomologyOfSphere (h3 : Module.finrank ℝ E = 3)
    [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (h : AlgebraicTopology.HasHomologyOfSphere ℤ 3 M) : IsIntegralHomologySphere I M := by
  have hS : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_zerothHomotopy_equiv_of_singularHomologyZero
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (h 0).some
  have hu := pathConnectedSpace_iff_zerothHomotopy.1
    (inferInstance : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hp : PathConnectedSpace M :=
    pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩
  have h0 : Subsingleton (AlgebraicTopology.singularHomology ℤ 1
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  exact ⟨h3, inferInstance, inferInstance, inferInstance, inferInstance,
    (h 1).some.toEquiv.subsingleton⟩

/-- **The two definitions agree**: a closed connected 3-manifold has trivial first homology exactly
when it has the integral homology of the 3-sphere in every degree. So its second homology vanishes
and its third is infinite cyclic. -/
theorem isIntegralHomologySphere_iff_hasHomologyOfSphere {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsIntegralHomologySphere (𝓡 3) M ↔ AlgebraicTopology.HasHomologyOfSphere ℤ 3 M :=
  Checks.HomologySphere.isIntegralHomologySphere_iff

end Manifold3
