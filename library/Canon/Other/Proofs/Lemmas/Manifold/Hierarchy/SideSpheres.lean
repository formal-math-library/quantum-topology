import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Spheres in a compact side read as a manifold with boundary

When spheres bound smooth balls in the open side of a compact side, sphere components of smooth
two-sided surfaces in the side, read as a manifold with boundary, bound balls there.

## Main results

* `Canon.Chartwise.SpheresBoundBalls.boundsBall`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A sphere component of a smooth two-sided surface of a side, given as a manifold with boundary
by a smooth inclusion with smooth retractions, bounds a ball. -/
theorem SpheresBoundBalls.boundsBall (hb : SpheresBoundBalls {x | 0 < h x})
    (ho : IsOpen {x | 0 < h x}) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) {x : {x // 0 ≤ h x}}
    (hsph : Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    BoundsBall (connectedComponentIn S x) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  set C := connectedComponentIn S x
  have hC := hS.component x
  obtain ⟨e⟩ := hsph
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the sphere misses the edge
  have hCpos : ∀ y ∈ C, 0 < h y.1 := fun y hy => by
    refine lt_of_le_of_ne y.2 fun h0 => ?_
    have : (⟨y, hy⟩ : C) ∈ manifoldBoundary 2 C := (hC.mem_boundary_iff _).2 (hbd ▸ h0.symm)
    have he : manifoldBoundary 2 C = ∅ := by
      rw [← image_manifoldBoundary e.symm, image_eq_empty]
      exact manifoldBoundary_eq_empty_iff.2 (manifoldInterior_eq_univ_of_chartedSpace (n := 2))
    simp [he] at this
  obtain ⟨-, U, f, hU, hf, hCf, hreg⟩ := id hC
  let r : N → {x // 0 ≤ h x} := fun z => if hz : 0 ≤ h z then ⟨z, hz⟩ else x
  have hrr : ∀ y : {x // 0 ≤ h x}, r y = y := fun y => dif_pos y.2
  have hr := (hinv r hrr).mono fun z (hz : 0 < h z) => hz.le
  set U' : Set N := {z | 0 < h z} ∩ r ⁻¹' U
  have hU' : IsOpen U' := hr.continuousOn.isOpen_inter_preimage ho hU
  have hset : {z | z ∈ U' ∧ f (r z) = 0} = Subtype.val '' C := by
    ext z
    constructor
    · rintro ⟨⟨hz, hzU⟩, hz0⟩
      refine ⟨r z, hCf.ge ⟨hzU, hz0⟩, ?_⟩
      rw [show r z = ⟨z, le_of_lt hz⟩ from dif_pos (le_of_lt hz)]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyU, hy0⟩ := hCf.le hy
      exact ⟨⟨hCpos y hy, show r y ∈ U by rw [hrr]; exact hyU⟩, by rw [hrr]; exact hy0⟩
  have hfr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => f (r z)) U' :=
    hf.comp (hr.mono inter_subset_left) fun z hz => hz.2
  have hreg' : ∀ z ∈ U', f (r z) = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => f (r z)) z ≠ 0 := by
    intro z hz hz0 hd
    obtain ⟨y, hy, rfl⟩ := hset.le ⟨hz, hz0⟩
    obtain ⟨v, -, hv⟩ := hreg y hy
    have h1 := ((hfr.contMDiffAt (hU'.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((hval y).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : f =ᶠ[𝓝 y] (fun z => f (r z)) ∘ Subtype.val :=
      Filter.Eventually.of_forall fun w => by simp [hrr]
    refine hv ?_
    rw [(h1.congr_of_eventuallyEq h2).mfderiv, hd]
    rfl
  have hsphere : Nonempty ({z | z ∈ U' ∧ f (r z) = 0} ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(Homeomorph.setCongr hset).trans ((IsEmbedding.subtypeVal.homeomorphImage C).symm.trans e)⟩
  obtain ⟨Φ, -, -, hΦt, hΦS, hΦB⟩ := hb U' (fun z => f (r z)) hU' hfr hreg'
    (fun z hz => hz.1.1) hsphere
  have hin : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, 0 ≤ h (Φ.symm p) := fun p hp =>
    le_of_lt (hΦB (mem_image_of_mem _ hp))
  let F : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → {x // 0 ≤ h x} := fun p =>
    ⟨Φ.symm p, hin p p.2⟩
  have hFc : Continuous F := (Φ.continuousOn_symm.comp_continuous continuous_subtype_val
    fun p => hΦt.symm ▸ mem_univ _).subtype_mk _
  have hFi : Injective F := fun p q hpq => Subtype.ext (Φ.symm.injOn
    (show (p : EuclideanSpace ℝ (Fin 3)) ∈ Φ.symm.source by rw [Φ.symm_source, hΦt]; trivial)
    (show (q : EuclideanSpace ℝ (Fin 3)) ∈ Φ.symm.source by rw [Φ.symm_source, hΦt]; trivial)
    (congrArg Subtype.val hpq))
  refine ⟨F, (hFc.isClosedEmbedding hFi).isEmbedding, ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, hw, hwy⟩ := (hset.symm.trans hΦS).ge
      (mem_image_of_mem Φ.symm (show (p : EuclideanSpace ℝ (Fin 3)) ∈ sphere 0 1 by simpa using hp))
    rwa [show F p = w from Subtype.ext hwy.symm]
  · intro hy
    obtain ⟨p, hp, hpy⟩ := (hset.symm.trans hΦS).le (mem_image_of_mem Subtype.val hy)
    exact ⟨⟨p, sphere_subset_closedBall hp⟩, by simpa using hp, Subtype.ext hpy⟩

end Canon.Chartwise

end
