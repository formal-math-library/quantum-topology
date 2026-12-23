import Canon.Lemmas.Port.Manifold.Surface.Transport
import Canon.Lemmas.Port.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves that bound discs

By the Jordan–Schoenflies theorem every embedded circle in the plane or in the 2-sphere bounds an
embedded disc, and so does every embedded circle in the torus that is null-homotopic there.
-/

noncomputable section

open Complex Set Filter Metric Topology Bornology Function
open WithLp
open scoped Real

namespace Port

/-- The circle as the boundary of the closed disc. -/
def circleToDisc (u : Circle) : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨Complex.orthonormalBasisOneI.repr u, by
    simp [Circle.norm_coe]⟩

/-- A continuous injection of the closed complex disc into a set gives a disc bounded in that
set. -/
lemma boundsDiscIn_image_sphere_of_mapsTo {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℂ → X}
    {A : Set X} (hG : ContinuousOn G (closedBall 0 1)) (hi : InjOn G (closedBall 0 1))
    (hA : MapsTo G (closedBall 0 1) A) : BoundsDiscIn A (G '' sphere 0 1) := by
  set e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) with he
  have hmem : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      e.symm (p : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : ℂ) 1 := fun p ↦ by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 p.2
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨fun p ↦ G (e.symm (p : EuclideanSpace ℝ (Fin 2))),
    ((hG.comp_continuous (by fun_prop) hmem).isClosedEmbedding
      fun p q h ↦ Subtype.ext (e.symm.injective (hi (hmem p) (hmem q) h))).isEmbedding,
    range_subset_iff.2 fun p ↦ hA (hmem p), subset_antisymm ?_ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans hp), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨⟨e z, ?_⟩, ?_, ?_⟩ <;> simp [mem_sphere_zero_iff_norm.1 hz]

/-- A continuous injection of the closed complex disc gives a bounded disc. -/
lemma boundsDiscIn_image_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {G : ℂ → X}
    (hG : ContinuousOn G (closedBall 0 1)) (hi : InjOn G (closedBall 0 1)) :
    BoundsDiscIn univ (G '' sphere 0 1) :=
  boundsDiscIn_image_sphere_of_mapsTo hG hi (mapsTo_univ _ _)

/-- Every embedded circle in the complex plane bounds an embedded disc. -/
theorem boundsDiscIn_univ_complex {γ : Circle → ℂ} (hγ : Continuous γ) (hi : Injective γ) :
    BoundsDiscIn univ (range γ) := by
  obtain ⟨F, hFc, hFi, hFS, -⟩ := exists_jordan_disc hγ hi
  exact hFS ▸ boundsDiscIn_image_sphere hFc hFi

/-- Every embedded circle in the Euclidean plane bounds an embedded disc. -/
theorem boundsDiscIn_univ_plane {γ : Circle → EuclideanSpace ℝ (Fin 2)} (hγ : Continuous γ)
    (hi : Injective γ) : BoundsDiscIn univ (range γ) := by
  set e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  have := (boundsDiscIn_univ_complex (γ := e.symm ∘ γ) (e.symm.continuous.comp hγ)
    (e.symm.injective.comp hi)).image e.toHomeomorph
  rwa [image_univ, e.toHomeomorph.surjective.range_eq, ← range_comp,
    show e.toHomeomorph ∘ e.symm ∘ γ = γ from funext fun u ↦ e.apply_symm_apply _] at this

/-- Every embedded circle in the 2-sphere bounds an embedded disc. -/
theorem boundsDiscIn_univ_sphere {γ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hγ : Continuous γ) (hi : Injective γ) : BoundsDiscIn univ (range γ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ range γ := by
    by_contra! hs
    let h := hγ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ ⟨hi, hs⟩)
    let j : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun u ↦
      ⟨toLp 2 ![(u : ℂ).re, (u : ℂ).im, 0], by
        have := u.normSq_coe
        rw [Complex.normSq_apply] at this
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, ← sq] at this ⊢
        linarith⟩
    have hji : Injective j := fun a b hab ↦ by
      have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 0) hab
      have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 1) hab
      simp [j] at h0 h1
      exact Circle.ext (Complex.ext h0 h1)
    have hj : Continuous j := by unfold j; fun_prop
    obtain ⟨u, hu⟩ := surjective_of_injective_circle (h.symm.continuous.comp hj)
      (h.symm.injective.comp hji) (h.symm ⟨EuclideanSpace.single 2 1, by simp⟩)
    simpa [j] using congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ p.1 2)
      (h.symm.injective hu)
  let σ := stereographic' 2 v
  have hmem : ∀ u, γ u ∈ σ.source := fun u ↦ by
    simp only [σ, stereographic'_source]
    exact fun h ↦ hv ⟨u, h⟩
  obtain ⟨f, hf, -, hfS⟩ := boundsDiscIn_univ_plane (γ := σ ∘ γ)
    (σ.continuousOn.comp_continuous hγ hmem) fun a b hab ↦ hi (σ.injOn (hmem a) (hmem b) hab)
  have hsymm : Continuous σ.symm := continuousOn_univ.1 (by
    simpa [σ] using σ.continuousOn_symm)
  refine ⟨σ.symm ∘ f, ((hsymm.comp hf.continuous).isClosedEmbedding fun a b hab ↦ hf.injective ?_)
    |>.isEmbedding, subset_univ _, ?_⟩
  · simpa [σ] using congrArg σ hab
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun u ↦ σ.left_inv (hmem u))

/-- The covering of the torus by the plane. -/
def torusCover (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

end Port

end
