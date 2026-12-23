/-
Smooth domains in three-space which are homeomorphic to handlebodies.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies

/-!
# Smooth domains which are handlebodies

A compact domain in three-space given by a regular level of a smooth function is a smooth handlebody
as soon as it is homeomorphic to a handlebody.

## Main result

* `Manifold3.isSmoothHandlebody_sublevel`
-/

noncomputable section

open Function Metric Set Topology
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of a closed subset of space with a handlebody carries frontier to frontier. -/
theorem mem_frontier_iff_handlebody {C : Set E3} (hC : IsClosed C) {g : ℕ} (e : C ≃ₜ handlebody g)
    (x : C) : (x : E3) ∈ frontier C ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  rw [← Canon.image_manifoldBoundary_eq_frontier (n := 3) (by simp) hC,
    ← Canon.image_manifoldBoundary_eq_frontier (n := 3) (by simp) (isCompact_handlebody g).isClosed,
    Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image,
    ← Canon.image_manifoldBoundary e, e.injective.mem_set_image]

/-- **Smooth domains which are handlebodies.**  If a compact sublevel set at a regular level of a
smooth function on space is homeomorphic to the handlebody of genus `g`, then it is a smooth
handlebody of genus `g`. -/
theorem isSmoothHandlebody_sublevel {g : ℕ} {ρ : E3 → ℝ} {ε : ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hN : IsCompact {x | ρ x ≤ ε}) (hreg : ∀ x, ρ x = ε → fderiv ℝ ρ x ≠ 0)
    (e : {x | ρ x ≤ ε} ≃ₜ handlebody g) : IsSmoothHandlebody g {x | ρ x ≤ ε} := by
  -- a function with the same domain which is constant far away
  obtain ⟨R, hR⟩ := hN.isBounded.subset_ball 0
  obtain ⟨χ, h1, h0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3)
    hN.isClosed (hR.trans (interior_maximal ball_subset_closedBall isOpen_ball))
  set τ : E3 → ℝ := fun x => 1 + χ x * (ρ x - ε - 1) with hτ
  have hτN : ∀ x, ρ x ≤ ε → τ =ᶠ[𝓝 x] fun y => ρ y - ε := fun x hx => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 h1) x hx] with y hy
    simp [hτ, hy]
  have hτ0 : ∀ x, ε < ρ x → 0 < τ x := fun x hx => by
    obtain ⟨h2, h3⟩ := hχ x
    have h4 : τ x = (1 - χ x) + χ x * (ρ x - ε) := by
      simp only [hτ]
      ring
    rcases h3.lt_or_eq with h3 | h3
    · have := mul_nonneg h2 (sub_pos.2 hx).le
      linarith
    · rw [h4, h3]
      linarith
  have hτs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ :=
    contMDiff_const.add (χ.contMDiff.mul ((hρ.sub contDiff_const).sub contDiff_const).contMDiff)
  have hle : ∀ x, τ x ≤ 0 ↔ ρ x ≤ ε := fun x => by
    refine ⟨fun hx => not_lt.1 fun h => (hτ0 x h).not_ge hx, fun hx => ?_⟩
    rw [(hτN x hx).self_of_nhds]
    exact sub_nonpos.2 hx
  have hzero : ∀ x, τ x = 0 ↔ ρ x = ε := fun x => by
    constructor <;> intro hx
    · have h2 := (hτN x ((hle x).1 hx.le)).self_of_nhds
      rw [hx] at h2
      linarith
    · exact (hτN x hx.le).self_of_nhds.trans (sub_eq_zero.2 hx)
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel_of_isCompact
    (.ofVectorSpace (Canon.euclideanOrientation 3)) hτs (fun x hx => by
      have h2 := (hzero x).1 hx
      rw [mfderiv_eq_fderiv, (hτN x h2.le).fderiv_eq, fderiv_sub_const]
      exact hreg x h2) one_half_pos ((isCompact_closedBall (0 : E3) R).of_isClosed_subset
        (isClosed_le hτs.continuous.abs continuous_const) fun x hx => by
          by_contra h
          have h2 : |τ x| ≤ 1 / 2 := hx
          simp only [hτ, h0 x h] at h2
          norm_num at h2)
  refine Bridge.isSmoothHandlebody_of_isSideBicollar (u' := m.collar) (.of_interior hN.isClosed
    m.isLocalDiffeomorph m.injective (fun p t => ?_) fun x hx => ?_) e
    (mem_frontier_iff_handlebody hN.isClosed e)
  · rw [← not_lt, ← m.pos_iff p t, not_lt]
    exact (hle _).symm
  · refine interior_maximal (s := {x | ρ x ≤ ε}) (fun y (hy : ρ y < ε) => le_of_lt hy)
      (isOpen_lt hρ.continuous continuous_const)
      (show ρ x < ε from lt_of_le_of_ne hx.1 fun h => hx.2 ?_)
    obtain ⟨⟨p, t⟩, rfl⟩ := m.zeros_subset ((hzero x).2 h)
    exact ⟨p, by rw [(m.zero_iff p t).1 ((hzero _).2 h)]⟩

end Manifold3
