/-
Tests for smoothly embedded spheres and smooth irreducibility.
-/
import Canon.Manifold3.SmoothIrreducible
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.WeakReducibility.Sanity
import Canon.Lemmas.Export.Waldhausen.SmoothSphere
import Canon.Lemmas.Export.Waldhausen.SurfaceInOpen
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.SmoothSphereModels
import Canon.Lemmas.Port.Manifold.Chartwise.LevelSphere
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for smooth spheres and smooth irreducibility

The unit sphere is a smoothly embedded sphere; a plane, the empty set, the standard torus and a
sphere with a crease are none. A smoothly embedded sphere of a smoothly irreducible manifold
bounds a ball in the topological sense, so the punctured space is not smoothly irreducible;
Euclidean space is, by Alexander's theorem. Both notions are invariant under diffeomorphisms.
-/

namespace Manifold3

open Set Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

open WeakReducibilityTest

open SmoothIrreducibleTest

section Spheres

/-- The unit sphere is a smoothly embedded sphere. -/
theorem isSmoothlyEmbeddedSphere_unit : IsSmoothlyEmbeddedSphere (sphere (0 : E3) 1) :=
  ⟨Surface.standard_zero ▸ isSmoothSurface_standard 0, ⟨Homeomorph.refl _⟩⟩

/-- The empty set is no smoothly embedded sphere. -/
theorem not_isSmoothlyEmbeddedSphere_empty : ¬ IsSmoothlyEmbeddedSphere (∅ : Set E3) := by
  rintro ⟨-, ⟨e⟩⟩
  exact (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2

/-- The standard torus is no smoothly embedded sphere. -/
theorem not_isSmoothlyEmbeddedSphere_torus :
    ¬ IsSmoothlyEmbeddedSphere (Surface.standard 1) := by
  rintro ⟨-, ⟨e⟩⟩
  exact one_ne_zero
    (Surface.eq_of_homeomorph_standard (e.trans (Homeomorph.setCongr Surface.standard_zero.symm)))

/-- A plane is no smoothly embedded sphere. -/
theorem not_isSmoothlyEmbeddedSphere_plane :
    ¬ IsSmoothlyEmbeddedSphere {q : E3 | q 2 = 0} := by
  rintro ⟨-, ⟨e⟩⟩
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hc : IsCompact {q : E3 | q 2 = 0} := isCompact_iff_compactSpace.2 e.symm.compactSpace
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall 0
  have hmem := hr (show EuclideanSpace.single (0 : Fin 3) (|r| + 1) ∈ {q : E3 | q 2 = 0} by simp)
  rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by positivity)] at hmem
  linarith [le_abs_self r]

/-- A sphere with a crease is homeomorphic to the round one and is no smoothly embedded sphere. -/
theorem not_isSmoothlyEmbeddedSphere_creased : ¬ IsSmoothlyEmbeddedSphere creasedSphere := by
  rintro ⟨h, -⟩
  refine not_isSmoothSurface_folded (isSmoothSurface_of_local h fun x hx => ?_)
  obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, 0 < c ∧ c • x ∈ ball (0 : E3) 1 := by
    refine ⟨(‖x‖ + 2)⁻¹, by positivity, ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_one₀ (by positivity)]
    linarith
  have hscale : ∀ z : E3, c • z ∈ folded ↔ z ∈ folded := fun z => by
    simp [folded, abs_mul, abs_of_pos hc, hc.ne']
  refine ⟨shrink c hc, hcx, fun z (hz : c • z ∈ ball (0 : E3) 1) => ?_⟩
  exact (hscale z).symm.trans (mem_creasedSphere_iff hz).symm

/-- A smoothly embedded sphere is compact and non-empty. -/
theorem IsSmoothlyEmbeddedSphere.isCompact_nonempty {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] {S : Set M} (h : IsSmoothlyEmbeddedSphere S) :
    IsCompact S ∧ S.Nonempty := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have : CompactSpace (sphere (0 : E3) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  exact ⟨isCompact_iff_compactSpace.2 e.symm.compactSpace,
    ⟨_, (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2⟩⟩

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace N]
  [ChartedSpace E3 N]

/-- A diffeomorphism carries smoothly embedded spheres to smoothly embedded spheres. -/
theorem IsSmoothlyEmbeddedSphere.image {S : Set M} (h : IsSmoothlyEmbeddedSphere S)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsSmoothlyEmbeddedSphere (e '' S) := by
  obtain ⟨hS, ⟨f⟩⟩ := h
  refine ⟨isSmoothSurface_of_local hS fun y hy => ?_,
    ⟨((e.toHomeomorph.image S).symm.trans f)⟩⟩
  refine ⟨e.symm.toPartialDiffeomorph, mem_univ _, fun z _ => ?_⟩
  show z ∈ e '' S ↔ e.symm z ∈ S
  exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ (e.symm_apply_apply w).symm ▸ hw,
    fun hz => ⟨_, hz, e.apply_symm_apply z⟩⟩

end Spheres

section Irreducible

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A smoothly embedded sphere in a chart onto the whole of `ℝ³` bounds a smooth ball. -/
theorem exists_smoothBall_of_subset_chart {φ : OpenPartialHomeomorph M E3}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source)
    (hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target) (ht : φ.target = univ) {S : Set M}
    (hS : IsSmoothlyEmbeddedSphere S) (hsub : S ⊆ φ.source) :
    ∃ B : Set M, IsSmoothHandlebody 0 B ∧ frontier B = S := by
  obtain ⟨hS, ⟨e⟩⟩ := hS
  obtain ⟨U, f, hU, hf, hreg, rfl⟩ := Export.exists_regularFunction_of_isSmoothSurface hS e
  obtain ⟨Φ, h1, h2, h3, -, h4⟩ := Port.IsLevelSphere.exists_chart
    (Z := {x | x ∈ U ∧ f x = 0}) ⟨⟨e⟩, U, f, hU, hf, hreg, rfl⟩ hφ hφ' ht hsub
  obtain ⟨hball, hfr⟩ := Export.isSmoothHandlebody_closedBall_of_chart Φ h1 h2 h3
  exact ⟨_, hball, hfr.trans h4.symm⟩

/-- **Alexander's theorem**: Euclidean space is smoothly irreducible, as well as irreducible in
the topological sense (`Manifold3.isIrreducible_euclideanSpace`). -/
theorem isSmoothlyIrreducible_euclideanSpace : IsSmoothlyIrreducible E3 := fun _ hS =>
  exists_smoothBall_of_subset_chart (φ := OpenPartialHomeomorph.refl E3)
    contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn rfl hS (subset_univ _)

/-- A manifold without points is smoothly irreducible. -/
theorem isSmoothlyIrreducible_of_isEmpty [IsEmpty M] : IsSmoothlyIrreducible M :=
  fun _ hS => isEmptyElim hS.isCompact_nonempty.2.some

/-- A smooth ball bounds in the topological sense. -/
theorem boundsBall_frontier {B : Set M} (h : IsSmoothHandlebody 0 B) :
    BoundsBall (frontier B) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  have hfr := IsSmoothHandlebody.frontier_eq hf hinj
  rw [smoothHandlebody_zero] at hf hinj hfr ⊢
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine (boundsBall_iff_of_chartedSpace (𝓡 3)).2 ⟨fun x => f x,
    ((hf.contMDiffOn.continuousOn.domRestrict).isClosedEmbedding
      fun a b hab => Subtype.ext (hinj a.2 b.2 hab)).isEmbedding, ?_⟩
  rw [hfr, show Surface.StandardModel.carrier 0 = Surface.standard 0 from rfl, Surface.standard_zero]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_sphere_zero_iff_norm.2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, sphere_subset_closedBall hx⟩, mem_sphere_zero_iff_norm.1 hx, rfl⟩

/-- In a smoothly irreducible manifold every smoothly embedded sphere bounds a ball in the
topological sense. -/
theorem IsSmoothlyIrreducible.boundsBall (h : IsSmoothlyIrreducible M) {S : Set M}
    (hS : IsSmoothlyEmbeddedSphere S) : BoundsBall S := by
  obtain ⟨B, hB, rfl⟩ := h S hS
  exact boundsBall_frontier hB

/-- Smooth irreducibility is invariant under diffeomorphisms. -/
theorem IsSmoothlyIrreducible.of_diffeomorph (h : IsSmoothlyIrreducible M)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : IsSmoothlyIrreducible N := by
  intro S hS
  obtain ⟨B, ⟨f, hf, hinj, rfl⟩, hBS⟩ := h _ (hS.image e.symm)
  refine ⟨e '' (f '' smoothHandlebody 0), ⟨e ∘ f, fun x =>
    (hf x).comp _ _ (e.isLocalDiffeomorph (f x)), e.injective.comp_injOn hinj,
    image_comp e f _⟩, ?_⟩
  exact (e.toHomeomorph.image_frontier _).symm.trans
    ((congrArg (e '' ·) hBS).trans (by simp [← image_comp]))

/-- The punctured space is not smoothly irreducible: its unit sphere is a smoothly embedded
sphere that bounds no ball. -/
theorem not_isSmoothlyIrreducible_punctured :
    ¬ IsSmoothlyIrreducible ↥(⟨{(0 : E3)}ᶜ, isOpen_compl_singleton⟩ : Opens E3) := by
  intro h
  have hb := h.boundsBall (S := Subtype.val ⁻¹' sphere (0 : E3) 1)
    ⟨Export.isSmoothSurface_preimage_val _ isSmoothlyEmbeddedSphere_unit.1, ?_⟩
  · rw [show (Subtype.val ⁻¹' sphere (0 : E3) 1 :
        Set ↥(⟨{(0 : E3)}ᶜ, isOpen_compl_singleton⟩ : Opens E3)) =
          {y | ‖Subtype.val y‖ = 1} from
      Set.ext fun y => mem_sphere_zero_iff_norm] at hb
    exact not_boundsBall_sphere_punctured hb
  · refine ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_)⟩
    rw [image_preimage_eq_iff]
    intro x hx
    exact ⟨⟨x, fun h0 => by simp [show x = 0 from h0] at hx⟩, rfl⟩

end Irreducible

end Manifold3
