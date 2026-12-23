/-
Witnesses for the tests of Haken manifolds among topological 3-manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold3.MappingTorusFibre
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.Models.TorusTorusSum
import Canon.TopManifold.Orientation.Sanity

/-!
# Witnesses for `Manifold3.IsTopologicalHaken` and `Manifold3.IsPi1Haken`

* For a boundaryless 3-manifold over the half-space, orientability by tangent spaces is
  orientability by local homology.
* Orientations by local homology are carried by homeomorphisms.
* The torus slices of `T³`, of `S¹ × S¹ × ℝ` and of `T³ ⊔ T³`, and the fibre of a mapping torus,
  are injective on fundamental groups.
-/

open Set Metric Topology
open scoped Manifold

namespace Manifold3

/-- For a 3-manifold without boundary, charted over the half-space, the two senses of
orientability agree. -/
theorem isOrientableB_iff_nonempty_topOrientation {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    [BoundarylessManifold (𝓡∂ 3) M] :
    Manifold.IsOrientableB (𝓡∂ 3) M ↔ Nonempty (TopManifold.Orientation 3 M) := by
  have h := Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡∂ 3) (M := M)
  rwa [finrank_euclideanSpace_fin] at h

/-- Homeomorphic 3-manifolds are orientable together. -/
theorem nonempty_topOrientation_of_homeomorph {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [T3Space M] [T2Space N] (e : M ≃ₜ N) (o : Nonempty (TopManifold.Orientation 3 M))
    (hN : ∀ y : ↥(TopManifold.manifoldInterior 3 N),
      ∃ c : OpenPartialHomeomorph ↥(TopManifold.manifoldInterior 3 N) (EuclideanSpace ℝ (Fin 3)),
        y ∈ c.source) :
    Nonempty (TopManifold.Orientation 3 N) := by
  obtain ⟨o⟩ := o
  obtain ⟨ρ, -⟩ := TopManifold.exists_rOrientation_of_orientation o
  have hmem : ∀ y : N, y ∈ TopManifold.manifoldInterior 3 N ↔
      e.symm y ∈ TopManifold.manifoldInterior 3 M := fun y => by
    rw [TopManifold.manifoldInterior_eq_compl_boundary,
      TopManifold.manifoldInterior_eq_compl_boundary, mem_compl_iff, mem_compl_iff,
      ← TopManifold.preimage_boundary e.symm, mem_preimage]
  let g : ↥(TopManifold.manifoldInterior 3 N) ≃ₜ ↥(TopManifold.manifoldInterior 3 M) :=
    e.symm.subtype hmem
  obtain ⟨ρ', -⟩ := TopManifold.ROrientation.exists_map_eq g g.isOpenEmbedding ρ
  obtain ⟨o', -⟩ := TopManifold.exists_orientation_of_rOrientation hN ρ'
  exact ⟨o'⟩

/-- The torus slice of the 3-torus is injective on fundamental groups. -/
theorem ThreeTorus.isPi1Injective_slice : IsPi1Injective ThreeTorus.slice := by
  rw [← ThreeTorus.toProd_symm_image_slice]
  exact (isPi1Injective_univ_prod_singleton _ 1).image _

/-- The torus slice of `S¹ × S¹ × ℝ` is injective on fundamental groups. -/
theorem TorusLine.isPi1Injective_slice : IsPi1Injective TorusLine.slice := by
  rw [← TorusLine.toProd_symm_image_slice]
  exact (isPi1Injective_of_retraction (fun p : (Circle × Circle) × ℝ => (p.1, 0)) (by fun_prop)
    (fun _ => rfl) fun p hp => Prod.ext rfl (Eq.symm hp)).image _

/-- The torus slice of `T³ ⊔ T³` is injective on fundamental groups. -/
theorem TorusTorusSum.isPi1Injective_slice : IsPi1Injective TorusTorusSum.slice := by
  let r : ThreeTorus → ThreeTorus := fun p =>
    ThreeTorus.toProd.symm ((ThreeTorus.toProd p).1, 1)
  have hr : ∀ p, r p ∈ ThreeTorus.slice := fun p => by simp [r, ThreeTorus.slice]
  refine isPi1Injective_of_retraction
    (Sum.elim (fun p => Sum.inl (r p)) fun _ => Sum.inl (r (ThreeTorus.mk 1 1 1)))
    (Continuous.sumElim (by fun_prop) continuous_const) ?_ ?_
  · rintro (p | p) <;> exact mem_image_of_mem _ (hr _)
  · rintro _ ⟨p, hp, rfl⟩
    simp only [Sum.elim_inl, r]
    congr 1
    rw [ThreeTorus.toProd.symm_apply_eq]
    exact Prod.ext rfl hp.symm

namespace MappingTorusFibre

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- The fibre of a mapping torus is injective on fundamental groups: a singular disc with
boundary on the fibre lifts to `X × ℝ`, which retracts onto each of its levels. -/
theorem isPi1Injective (h : MappingTorusB.IsPresentation φ q) :
    IsPi1Injective (range fun x : X => q (x, 0)) := by
  refine isPi1Injective_of_forall_exists_extension fun d hd hS => ?_
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    Metric.simplyConnectedSpace_closedBall 0 zero_le_one
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let a₀ : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨e₀, he₀⟩ := h.surjective (d a₀)
  obtain ⟨d', ⟨-, hd'⟩, -⟩ :=
    h.isCoveringMap.existsUnique_continuousMap_lifts ⟨d, hd⟩ a₀ e₀ he₀
  -- on the boundary circle the second coordinate of the lift is an integer
  have hint : ∀ z ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}, ∃ n : ℤ, (d' z).2 = n := by
    intro z hz
    obtain ⟨x, hx⟩ := hS z hz
    have hx' : q (x, 0) = q (d' z) := hx.trans (congrFun hd' z).symm
    obtain ⟨n, hn⟩ := h.apply_eq_iff.1 hx'
    exact ⟨n, by rw [hn, MappingTorusB.shift_apply_snd, zero_add]⟩
  have hconn : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [← Circle.range_toClosedBall]
    exact isPreconnected_range Circle.toClosedBall.continuous
  let z₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hz₁ : z₁ ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp [z₁]
  obtain ⟨n₀, hn₀⟩ := hint z₁ hz₁
  refine ⟨fun z => q ((d' z).1, (n₀ : ℝ)),
    h.continuous.comp ((continuous_fst.comp d'.continuous).prodMk continuous_const), ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨(φ ^ (-n₀)) (d' z).1, ?_⟩
    have h1 := h.apply_shift (-n₀) ((d' z).1, (n₀ : ℝ))
    rw [MappingTorusB.shift_apply] at h1
    simpa using h1
  · intro z hz
    have hconst : (d' z).2 = n₀ := by
      rw [← hn₀]
      exact eq_of_forall_mem_range_intCast hconn
        (continuous_snd.comp d'.continuous).continuousOn hint hz hz₁
    have h1 : ((d' z).1, (n₀ : ℝ)) = d' z := Prod.ext rfl hconst.symm
    show q ((d' z).1, (n₀ : ℝ)) = d z
    rw [h1]
    exact congrFun hd' z

end MappingTorusFibre

/-- The fibre of the torus bundle of the reflection is injective on fundamental groups. -/
theorem ReflectionTorusBundle.isPi1Injective_fibre : IsPi1Injective ReflectionTorusBundle.fibre :=
  MappingTorusFibre.isPi1Injective ReflectionTorusBundle.isPresentation_proj

end Manifold3
