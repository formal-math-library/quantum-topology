import Canon.Manifold3.RealProjectiveSpace
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Tests for real projective three-space

Tests for `Manifold3.IsRealProjectiveSpace`. The model is the orbit space
`Manifold3.SphereQuotient Quaternion.signSubgroup` of the unit quaternions under `{1, -1}`, with
the manifold structure that makes the orbit projection a local diffeomorphism.

* The model is real projective three-space, and so is the space of lines through the origin of
  `ℝ⁴` with the smooth structure of its affine charts.
* A manifold that is real projective three-space is compact, connected and Hausdorff, and is
  homeomorphic and diffeomorphic to the model; so any two such manifolds are diffeomorphic.
* The property passes along diffeomorphisms, so a manifold has it exactly when it is
  diffeomorphic to the model.
* Its model space has dimension three, and its fundamental group has two elements.
* It is homeomorphic to the lens space `L(2, 1)`, and homeomorphic and diffeomorphic to the space
  of lines through the origin of `ℝ⁴`.
* The sphere `S³` and the space `ℝ³` do not have the property.
-/

namespace Manifold3.IsRealProjectiveSpace.Sanity

open Metric Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-! ### The model -/

/-- Example. The orbit space of the unit quaternions under `{1, -1}` is real projective
three-space: the projection of the sphere is a local diffeomorphism onto it, and two points have
the same image exactly when they are equal or opposite. -/
theorem sphereQuotient :
    IsRealProjectiveSpace (𝓡 3) (SphereQuotient Quaternion.signSubgroup) :=
  ⟨projectiveCover, Skein.RP3.isLocalDiffeomorph_projectiveCover, projectiveCover_surjective,
    fun x y => projectiveCover_eq_iff.trans
      (or_congr eq_comm (by rw [eq_comm, neg_eq_iff_eq_neg]))⟩

/-- Example. The space of lines through the origin of `ℝ⁴`, with the smooth structure of its
affine charts, is real projective three-space: the map of the sphere sends a point to the line
through it. -/
theorem finRealProjectiveSpace : IsRealProjectiveSpace (𝓡 3) (FinRealProjectiveSpace 3) :=
  ⟨FinRealProjectiveSpace.proj 3, FinRealProjectiveSpace.isLocalDiffeomorph_proj,
    FinRealProjectiveSpace.surjective_proj 3, fun _ _ => FinRealProjectiveSpace.proj_eq_proj_iff⟩

/-! ### Topology -/

/-- A manifold that is real projective three-space is homeomorphic to the model: both are
quotients of the sphere with the same fibres. -/
theorem nonempty_homeomorph (h : IsRealProjectiveSpace I M) :
    Nonempty (SphereQuotient Quaternion.signSubgroup ≃ₜ M) := by
  obtain ⟨π, hπ, hsurj, hfib⟩ := h
  have hq : IsQuotientMap π := hπ.isOpenMap.isQuotientMap hπ.contMDiff.continuous hsurj
  have key : ∀ x y, projectiveCover x = projectiveCover y ↔ π x = π y := fun x y =>
    projectiveCover_eq_iff.trans
      ((or_congr eq_comm (by rw [eq_comm, neg_eq_iff_eq_neg])).trans (hfib x y).symm)
  exact ⟨isQuotientMap_projectiveCover.homeomorphOfKerEq hq key⟩

/-- A manifold that is real projective three-space is compact. -/
theorem compactSpace (h : IsRealProjectiveSpace I M) : CompactSpace M := by
  obtain ⟨e⟩ := nonempty_homeomorph h
  exact e.compactSpace

/-- A manifold that is real projective three-space is connected. -/
theorem connectedSpace (h : IsRealProjectiveSpace I M) : ConnectedSpace M := by
  obtain ⟨e⟩ := nonempty_homeomorph h
  exact e.surjective.connectedSpace e.continuous

/-- A manifold that is real projective three-space is Hausdorff. -/
theorem t2Space (h : IsRealProjectiveSpace I M) : T2Space M := by
  obtain ⟨e⟩ := nonempty_homeomorph h
  exact e.t2Space

/-- The fundamental group of a manifold that is real projective three-space has two elements,
at every base point. -/
theorem card_fundamentalGroup (h : IsRealProjectiveSpace I M) (p : M) :
    Nat.card (FundamentalGroup M p) = 2 := by
  obtain ⟨e⟩ := nonempty_homeomorph h
  have hb := FundamentalGroup.map_homeomorph_bijective e.symm p
  rw [Nat.card_congr (Equiv.ofBijective _ hb)]
  exact SphereQuotient.card_fundamentalGroup_signSubgroup _

/-- A manifold that is real projective three-space is not simply connected. -/
theorem not_simplyConnectedSpace (h : IsRealProjectiveSpace I M) : ¬ SimplyConnectedSpace M := by
  intro hM
  obtain ⟨e⟩ := nonempty_homeomorph h
  have h1 : SimplyConnectedSpace (SphereQuotient Quaternion.signSubgroup) :=
    e.toHomotopyEquiv.simplyConnectedSpace
  have h2 := (SphereQuotient.simplyConnectedSpace_iff Quaternion.signSubgroup).1 h1
  have h3 := Quaternion.card_signSubgroup
  rw [h2] at h3
  simp at h3

/-- A manifold that is real projective three-space is homeomorphic to the lens space `L(2, 1)`,
the quotient of the unit sphere of `ℂ²` by `(z, w) ↦ (-z, -w)`. -/
theorem nonempty_homeomorph_lensSpace (h : IsRealProjectiveSpace I M) :
    Nonempty (M ≃ₜ LensSpace 2 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph h
  have hq : IsQuotientMap (LensSpace.mk 2 1) := isQuotientMap_quotient_mk'
  have key : ∀ x y, (projectiveCover ∘ complexSphereHomeomorph) x =
      (projectiveCover ∘ complexSphereHomeomorph) y ↔ LensSpace.mk 2 1 x = LensSpace.mk 2 1 y :=
    fun x y => (projectiveCover_comp_eq_iff x y).trans (Quotient.eq (r := lensSetoid 2 1)).symm
  exact ⟨e.symm.trans (isQuotientMap_projectiveCover_comp.homeomorphOfKerEq hq key)⟩

/-- A manifold that is real projective three-space is homeomorphic to the space of lines through
the origin of `ℝ⁴`, with the quotient topology of the nonzero vectors. -/
theorem nonempty_homeomorph_finRealProjectiveSpace (h : IsRealProjectiveSpace I M) :
    Nonempty (M ≃ₜ FinRealProjectiveSpace 3) := by
  obtain ⟨e⟩ := nonempty_homeomorph h
  obtain ⟨e'⟩ := nonempty_homeomorph finRealProjectiveSpace
  exact ⟨e.symm.trans e'⟩

/-! ### The smooth structure -/

/-- A manifold that is real projective three-space is diffeomorphic to the model. -/
theorem nonempty_diffeomorph (h : IsRealProjectiveSpace I M) :
    Nonempty (SphereQuotient Quaternion.signSubgroup ≃ₘ^∞⟮𝓡 3, I⟯ M) := by
  have := t2Space h
  have := connectedSpace h
  obtain ⟨π, hπ, -, hfib⟩ := h
  obtain ⟨Ψ, -⟩ := Skein.RP3.exists_diffeomorph_of_cover π hπ hfib
  exact ⟨Ψ⟩

/-- A manifold diffeomorphic to one that is real projective three-space is real projective
three-space. -/
theorem of_diffeomorph (h : IsRealProjectiveSpace I M) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') :
    IsRealProjectiveSpace I' M' := by
  obtain ⟨π, hπ, hsurj, hfib⟩ := h
  exact ⟨Φ ∘ π, fun x => (hπ x).comp I' M' (Φ.isLocalDiffeomorph (π x)),
    Φ.surjective.comp hsurj, fun x y =>
      ⟨fun hxy => (hfib x y).1 (Φ.injective hxy), fun hxy => congrArg Φ ((hfib x y).2 hxy)⟩⟩

/-- A manifold is real projective three-space exactly when it is diffeomorphic to the orbit space
of the unit quaternions under `{1, -1}`. -/
theorem iff_nonempty_diffeomorph :
    IsRealProjectiveSpace I M ↔
      Nonempty (SphereQuotient Quaternion.signSubgroup ≃ₘ^∞⟮𝓡 3, I⟯ M) :=
  ⟨nonempty_diffeomorph, fun ⟨Φ⟩ => of_diffeomorph sphereQuotient Φ⟩

/-- A manifold that is real projective three-space is diffeomorphic to the space of lines through
the origin of `ℝ⁴`, with the smooth structure of its affine charts. -/
theorem nonempty_diffeomorph_finRealProjectiveSpace (h : IsRealProjectiveSpace I M) :
    Nonempty (M ≃ₘ^∞⟮I, 𝓡 3⟯ FinRealProjectiveSpace 3) := by
  obtain ⟨Φ⟩ := nonempty_diffeomorph h
  obtain ⟨Ψ⟩ := nonempty_diffeomorph finRealProjectiveSpace
  exact ⟨Φ.symm.trans Ψ⟩

/-- Any two manifolds that are real projective three-space are diffeomorphic. -/
theorem nonempty_diffeomorph_of_isRealProjectiveSpace (h : IsRealProjectiveSpace I M)
    (h' : IsRealProjectiveSpace I' M') :
    Nonempty (M ≃ₘ^∞⟮I, I'⟯ M') := by
  obtain ⟨Φ⟩ := nonempty_diffeomorph h
  obtain ⟨Ψ⟩ := nonempty_diffeomorph h'
  exact ⟨Φ.symm.trans Ψ⟩

/-- The model space of a manifold that is real projective three-space has dimension three. -/
theorem finrank_eq (h : IsRealProjectiveSpace I M) : Module.finrank ℝ E = 3 := by
  obtain ⟨π, hπ, -, -⟩ := h
  have x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E := hπ.mfderivToContinuousLinearEquiv (by simp) x
  rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

/-! ### Manifolds that are not real projective three-space -/

/-- Non-example. The sphere `S³` is not real projective three-space: it is simply connected. -/
theorem not_sphere :
    ¬ IsRealProjectiveSpace (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun h =>
  not_simplyConnectedSpace h (EuclideanSpace.simplyConnectedSpace_sphere (by norm_num))

/-- Non-example. The space `ℝ³` is not real projective three-space: it is not compact. -/
theorem not_euclideanSpace :
    ¬ IsRealProjectiveSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  fun h => by
    have := compactSpace h
    exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) isCompact_univ

end Manifold3.IsRealProjectiveSpace.Sanity
