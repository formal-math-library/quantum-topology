/-
No disc component of a surface meeting boundary tori in longitudes is isotopic into the boundary.
-/
import Canon.Lemmas.Manifold3.SurfaceComponents
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.SkeinStructure.StateSurface.BoundaryPaths
import Canon.Lemmas.Surface.Circle
import Canon.Manifold3.Incompressible

/-!
# Disc components cannot be pushed into the boundary

If the boundary of a 3-manifold consists of finitely many tori and a properly embedded surface
meets each of them in the graph of a map of the circle over a longitude, then no component of the
surface is a disc that is isotopic into the boundary: the longitude would be null-homotopic.

## Main results

* `SkeinStructure.not_isIsotopicIntoBoundary_of_disc`
-/

open Set Topology Metric
open scoped unitInterval Real

namespace SkeinStructure

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- **No disc component is isotopic into the boundary.** The boundary of `M` is a union of
disjoint tori, each of which the surface `S` meets in the graph of a map of the circle. -/
theorem not_isIsotopicIntoBoundary_of_disc (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {ι : Type*} [Finite ι]
    (T : ι → C(Circle × Circle, M))
    (hT : Function.Injective fun q : ι × Circle × Circle => T q.1 q.2)
    (hB : TopManifold.boundary 3 M = ⋃ i, range (T i)) (u : ι → C(Circle, Circle))
    (hgraph : ∀ i, T i ⁻¹' S = {p | p.2 = u i p.1}) {x : M} (hx : x ∈ S) :
    ¬ (Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) ∧
      Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x)) := by
  set C := connectedComponentIn S x
  rintro ⟨⟨e⟩, h, hc, -, h0, h1, hb⟩
  have := hM.t2Space
  obtain ⟨-, -, ⟨_⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    (hS.isTopologicalManifold hM)
  have hCb : ∀ y : C, y ∈ TopManifold.boundary 2 C ↔ (y : M) ∈ TopManifold.boundary 3 M :=
    fun y => (Manifold3.mem_boundary_connectedComponentIn_iff ⟨x, hx⟩ y).trans
      (hS.mem_boundary_subtype_iff _)
  let p : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hp : (e.symm p : M) ∈ TopManifold.boundary 3 M := by
    rw [← hCb, ← TopManifold.preimage_boundary e, mem_preimage, e.apply_symm_apply,
      TopManifold.boundary_complexClosedBall]
    simp [p]
  obtain ⟨i, ⟨z₀, w₀⟩, hi⟩ := mem_iUnion.1 (hB.subset hp)
  have hw₀ : w₀ = u i z₀ := by
    have : (z₀, w₀) ∈ T i ⁻¹' S := by
      rw [mem_preimage, hi]; exact connectedComponentIn_subset S x (e.symm p).2
    rwa [hgraph] at this
  -- the whole curve lies on the component
  let γ : C(Circle, M) := ⟨fun z => T i (z, u i z), by fun_prop⟩
  have hγS : ∀ z, γ z ∈ S := fun z => by
    show (z, u i z) ∈ T i ⁻¹' S
    simp [hgraph]
  have hγC : ∀ z, γ z ∈ C := fun z => by
    have hz₀ : γ z₀ ∈ C := by
      show T i (z₀, u i z₀) ∈ C
      rw [← hw₀, hi]
      exact (e.symm p).2
    have hC : connectedComponentIn S (γ z₀) = C := (connectedComponentIn_eq hz₀).symm
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact hC ▸ (isPreconnected_range γ.continuous).subset_connectedComponentIn (mem_range_self z₀)
      (range_subset_iff.2 hγS) (mem_range_self z)
  let ℓ : C(Circle, C) := ⟨fun z => ⟨γ z, hγC z⟩, by fun_prop⟩
  have hℓb : ∀ z, ℓ z ∈ TopManifold.boundary 2 C := fun z =>
    (hCb _).2 (hB.superset (mem_iUnion.2 ⟨i, mem_range_self _⟩))
  -- the track of the curve and the image of the disc lie on one torus
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hP : ∀ q : Circle × I, h (ℓ q.1, q.2) ∈ ⋃ i, range (T i) := fun q =>
    hB.subset (hb _ (hℓb q.1) q.2)
  obtain ⟨H, hH⟩ := exists_torus_lift T hT ⟨fun q => h (ℓ q.1, q.2), by fun_prop⟩ hP
    ⟨(1, 0), (1, u i 1), (h0 (ℓ 1)).symm⟩
  obtain ⟨K, hK⟩ := exists_torus_lift T hT ⟨fun c => h (c, 1), by fun_prop⟩
    (fun c => hB.subset (h1 c)) ⟨ℓ 1, H (1, 1), hH (1, 1)⟩
  have hKH : ∀ z, K (ℓ z) = H (z, 1) := fun z => congrArg Prod.snd
    (hT (a₁ := (i, K (ℓ z))) (a₂ := (i, H (z, 1))) ((hK _).trans (hH (z, 1)).symm))
  have hH0 : ∀ z, H (z, 0) = (z, u i z) := fun z => congrArg Prod.snd
    (hT (a₁ := (i, H (z, 0))) (a₂ := (i, (z, u i z))) ((hH (z, 0)).trans (h0 (ℓ z))))
  -- on the disc the longitude has an angle, so it has one at the start
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).locallyPathConnectedSpace
  let f : C(closedBall (0 : ℂ) 1, Circle) := ⟨fun d => (K (e.symm d)).1, by fun_prop⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f p _
    (Circle.exp_surjective _).choose_spec
  let G : C(I × Circle, Circle) := ⟨fun q => (H (q.2, σ q.1)).1, by fun_prop⟩
  let ω₀ : C(Circle, ℝ) := ⟨fun z => F (e (ℓ z)), by fun_prop⟩
  have hG0 : ∀ z, G (0, z) = Circle.exp (ω₀ z) := fun z => by
    show (H (z, σ 0)).1 = Circle.exp (F (e (ℓ z)))
    rw [unitInterval.symm_zero, ← hKH, ← Function.comp_apply (f := Circle.exp) (g := F), hF]
    simp [f]
  let ω := Circle.isCoveringMap_exp.liftHomotopy G ω₀ hG0
  refine Circle.not_exists_continuous_section_exp ⟨fun z => ω (1, z), by fun_prop, fun z => ?_⟩
  rw [show Circle.exp (ω (1, z)) = G (1, z) from
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G ω₀ hG0) (1, z)]
  show (H (z, σ 1)).1 = z
  rw [unitInterval.symm_one, hH0]

end SkeinStructure
