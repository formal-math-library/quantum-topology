/-
The planes around the ends read in the model of a core.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.DiscIsotopy
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.EndPlane
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# End planes in a blueprint

The plane around each end of a band is read in the core of a blueprint.  Planes of two ends are
disjoint and each lies in the labelled component of its end.  A connected open set stays connected
without the closed discs of finitely many disjoint planes.

## Main definitions and results

* `LowDimensionalTopology.DiscSystem.corePlane`, `LowDimensionalTopology.DiscSystem.eq_of_corePlane_eq`.
* `LowDimensionalTopology.Blueprint.IsProper.range_corePlane_subset`.
* `LowDimensionalTopology.isPreconnected_diff_discs`.
-/

open Set Metric Topology Function
open Canon (manifoldBoundary IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- A connected open set stays connected without finitely many disjoint closed discs. -/
theorem isPreconnected_diff_discs {S κ : Type*} [TopologicalSpace S] [T2Space S] {U : Set S}
    (hc : IsPreconnected U) (s : Finset κ) {f : κ → ℂ → S} (hf : ∀ k, IsOpenEmbedding (f k))
    (hdisj : ∀ k l, (range (f k) ∩ range (f l)).Nonempty → k = l)
    (hU : ∀ k ∈ s, range (f k) ⊆ U ∨ Disjoint (range (f k)) U) :
    IsPreconnected (U \ ⋃ k ∈ s, f k '' closedBall 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert k s hk ih =>
    have ih' := ih fun l hl => hU l (Finset.mem_insert_of_mem hl)
    have hrw : U \ ⋃ l ∈ insert k s, f l '' closedBall 0 1 =
        (U \ ⋃ l ∈ s, f l '' closedBall 0 1) \ f k '' closedBall 0 1 := by
      rw [Finset.set_biUnion_insert, union_comm, sdiff_sdiff]
    rw [hrw]
    rcases hU k (Finset.mem_insert_self k s) with h | h
    · refine isPreconnected_diff_disc ih' (hf k) fun x hx => ⟨h hx, ?_⟩
      simp only [mem_iUnion, not_exists]
      rintro l hl ⟨w, -, rfl⟩
      exact hk (hdisj k l ⟨_, hx, w, rfl⟩ ▸ hl)
    · rwa [sdiff_eq_left.2 (h.symm.mono sdiff_le (image_subset_range _ _))]

namespace DiscSystem

variable {X K : Type} [TopologicalSpace X] [TopologicalSpace K] (D : DiscSystem X)
  (hX : IsTopologicalManifoldWithBoundary 3 X)

/-- On the unit disc the plane around an end is the end. -/
theorem endPlane_apply_of_norm_le (i : Fin D.num) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ((D.endPlane hX i b w : D.core) : X) =
      D.band (i, ⟨w, mem_closedBall_zero_iff.2 hw⟩, height b) := by
  refine congrArg D.band (Prod.ext rfl (Prod.ext (Subtype.ext ?_) ?_))
  · show (max 1 ‖w‖)⁻¹ • w = w
    rw [max_eq_left hw, inv_one, one_smul]
  · show height b * max 1 ‖w‖ = height b
    rw [max_eq_left hw, mul_one]

/-- Planes around two ends are disjoint. -/
theorem eq_of_endPlane_eq {k l : D.Side} {w w' : ℂ}
    (h : D.endPlane hX k.1 k.2 w = D.endPlane hX l.1 l.2 w') : k = l := by
  have h' := D.isOpenEmbedding.injective
    (congrArg (fun x : manifoldBoundary 3 D.core => ((x : D.core) : X)) h)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
  have h3 : height k.2 * max 1 ‖w‖ = height l.2 * max 1 ‖w'‖ := congrArg Prod.snd h2
  have hw : (0 : ℝ) < max 1 ‖w‖ := by positivity
  have hw' : (0 : ℝ) < max 1 ‖w'‖ := by positivity
  refine Prod.ext h1 ?_
  rcases hk : k.2 <;> rcases hl : l.2 <;> simp [hk, hl, height] at h3 ⊢ <;> linarith

/-- The plane around an end, read in the model of the core. -/
def corePlane (φ : K ≃ₜ D.core) (k : D.Side) : ℂ → manifoldBoundary 3 K :=
  (boundaryMap φ).symm ∘ D.endPlane hX k.1 k.2

/-- It is the plane around the end. -/
theorem apply_corePlane (φ : K ≃ₜ D.core) (k : D.Side) (w : ℂ) :
    φ (D.corePlane hX φ k w) = D.endPlane hX k.1 k.2 w :=
  congrArg Subtype.val ((boundaryMap φ).apply_symm_apply (D.endPlane hX k.1 k.2 w))

theorem isOpenEmbedding_corePlane (φ : K ≃ₜ D.core) (k : D.Side) :
    IsOpenEmbedding (D.corePlane hX φ k) :=
  (boundaryMap φ).symm.isOpenEmbedding.comp (D.isOpenEmbedding_endPlane hX k.1 k.2)

/-- Planes of two ends in the model are disjoint. -/
theorem eq_of_corePlane_eq (φ : K ≃ₜ D.core) {k l : D.Side} {w w' : ℂ}
    (h : D.corePlane hX φ k w = D.corePlane hX φ l w') : k = l :=
  D.eq_of_endPlane_eq hX ((boundaryMap φ).symm.injective h)

/-- On the unit disc it is the end. -/
theorem coe_apply_corePlane (φ : K ≃ₜ D.core) (k : D.Side) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (φ (D.corePlane hX φ k w) : X) =
      D.band (k.1, ⟨w, mem_closedBall_zero_iff.2 hw⟩, height k.2) :=
  (congrArg Subtype.val (D.apply_corePlane hX φ k w)).trans (D.endPlane_apply_of_norm_le hX _ _ hw)

end DiscSystem

/-- **The plane around an end lies in its labelled component.** -/
theorem Blueprint.IsProper.range_corePlane_subset {X K V ι : Type} [TopologicalSpace X]
    [TopologicalSpace K] [Finite V] {P : Blueprint K V ι} (hP : P.IsProper) (D : DiscSystem X)
    (hX : IsTopologicalManifoldWithBoundary 3 X) (φ : K ≃ₜ D.core) {k : D.Side} {v : V}
    (hk : ∀ z : Disc, ∃ x ∈ P.vert v, (φ x : X) = D.band (k.1, z, DiscSystem.height k.2)) :
    range (D.corePlane hX φ k) ⊆ Subtype.val ⁻¹' P.vert v := by
  obtain ⟨x, hx, hxe⟩ := hk ⟨0, by simp⟩
  have hx0 : x = (D.corePlane hX φ k 0 : K) := φ.injective (Subtype.ext
    (hxe.trans (D.coe_apply_corePlane hX φ k (w := 0) (by simp)).symm))
  have hpre : IsPreconnected (range fun w => (D.corePlane hX φ k w : K)) :=
    isPreconnected_range
      (continuous_subtype_val.comp (D.isOpenEmbedding_corePlane hX φ k).continuous)
  rintro _ ⟨w, rfl⟩
  exact hP.isColouring.subset_of_isPreconnected (x := (D.corePlane hX φ k 0 : K)) hpre
    (range_subset_iff.2 fun w => (D.corePlane hX φ k w).2) ⟨0, rfl⟩ (hx0 ▸ hx) ⟨w, rfl⟩

end LowDimensionalTopology

end
