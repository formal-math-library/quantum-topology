import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Convex.Contractible

/-!
# Meridian discs

A disc onto which the manifold retracts, taking the boundary of the manifold to the boundary circle
of the disc, cannot be pushed into the boundary.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A disc is not boundary parallel when the manifold retracts onto it with the boundary going to
the boundary circle: pushed into the boundary, the circle would be null-homotopic in itself. -/
theorem not_isBoundaryParallel_of_disc_retraction
    (e : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (r : C(M, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hr : ∀ x : S, r x = e x)
    (hb : ∀ p ∈ manifoldBoundary 3 M, ‖(r p : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    ¬ IsBoundaryParallel S := by
  rintro ⟨h, hh, h₀, h₁, hb'⟩
  let D := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let C := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hbd : ∀ v : D, ‖(v : EuclideanSpace ℝ (Fin 2))‖ = 1 → e.symm v ∈ manifoldBoundary 2 S :=
    fun v hv => image_manifoldBoundary (n := 2) e.symm ▸
      mem_image_of_mem _ (mem_manifoldBoundary_closedBall_iff.2 hv)
  let i : C(C, D) :=
    ⟨fun u => ⟨u, sphere_subset_closedBall u.2⟩, continuous_subtype_val.subtype_mk _⟩
  let k : C(D × I, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun q => r (h (e.symm q.1, q.2)), continuous_subtype_val.comp (r.continuous.comp
      (hh.continuous.comp (e.symm.continuous.prodMap continuous_id)))⟩
  let g : C(D, C) :=
    ⟨fun v => ⟨k (v, 1), mem_sphere_zero_iff_norm.2 (hb _ (h₁ _))⟩,
      (k.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let G : C(I × C, C) :=
    ⟨fun q => ⟨k (i q.2, q.1), mem_sphere_zero_iff_norm.2
        (hb _ (hb' _ (hbd (i q.2) (mem_sphere_zero_iff_norm.1 q.2.2)) q.1))⟩,
      (k.continuous.comp ((i.continuous.comp continuous_snd).prodMk continuous_fst)).subtype_mk _⟩
  have H : (ContinuousMap.id C).Homotopic (g.comp i) := by
    refine ⟨⟨G, fun u => Subtype.ext ?_, fun u => rfl⟩⟩
    change ((r (h (e.symm (i u), 0)) : D) : EuclideanSpace ℝ (Fin 2)) = u
    rw [h₀, hr, e.apply_symm_apply]
    rfl
  have : ContractibleSpace D :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨c, hc⟩ := ((id_nullhomotopic D).comp_left i).comp_right g
  exact not_nullhomotopic_id_sphere ⟨c, H.trans hc⟩

end Canon
