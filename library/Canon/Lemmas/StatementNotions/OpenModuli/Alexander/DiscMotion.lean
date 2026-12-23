/-
Diffeomorphisms of the disc and motions of its boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.BoundaryAngle
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Motion
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.TopManifold.Boundary

/-!
# Diffeomorphisms of the disc

An orientation-preserving diffeomorphism of the disc ends a motion of the boundary circle which
fixes all boundary points that it fixes.

## Main results

* `StatementNotions.OpenModuli.hasMotion_of_disc`.
-/

open Set Function Topology Manifold Metric
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The boundary of a disc is the unit circle. -/
theorem mem_boundary_disc_iff (e : S ≃ₜ closedBall (0 : ℂ) 1) (x : S) :
    x ∈ (𝓡∂ 2).boundary S ↔ ‖(e x : ℂ)‖ = 1 := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.preimage_boundary e,
    TopManifold.boundary_complexClosedBall]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Motions of discs.** -/
theorem hasMotion_of_disc (e : S ≃ₜ closedBall (0 : ℂ) 1) {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (hφ : o.Preserves o φ) {K : Set S} (hK : ∀ x ∈ K, φ x = x) : HasMotion K φ := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
  -- the boundary is one circle
  let k : Circle → S := fun z => e.symm ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩
  have hk : Continuous k := e.symm.continuous.comp (by fun_prop)
  have hkb : ∀ z, (𝓡∂ 2).IsBoundaryPoint (k z) := fun z => (mem_boundary_disc_iff e _).2 (by
    simp [k, Circle.norm_coe])
  have hks : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ z, k z = x := fun x hx =>
    ⟨⟨e x, mem_sphere_zero_iff_norm.2 ((mem_boundary_disc_iff e x).1 hx)⟩, e.symm_apply_apply x⟩
  obtain ⟨c, hc, hinj, -, hsurj⟩ := exists_circle_collars o
  obtain ⟨i, y₀, hy₀⟩ := hsurj (k 1) (hkb 1)
  have hcs : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ y, x = c i (halfLineMk 0, y) := fun x hx => by
    obtain ⟨z, rfl⟩ := hks x hx
    exact exists_eq_end (hc i) hk hkb hy₀.symm z
  obtain ⟨y₁, hy₁⟩ := hcs (φ (c i (halfLineMk 0, 1)))
    (((φ.isLocalDiffeomorph _).isBoundaryPoint_iff (by simp)).1 (isBoundaryPoint_end (hc i) 1))
  obtain ⟨v, hv, hφv, hv0⟩ := exists_boundary_turn (hc i) (hinj i) hφ hy₁
  have hcc : Continuous fun y => c i (halfLineMk 0, y) :=
    (hc i).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hone : ∀ (g : (⊥ : Subgroup (Equiv.Perm S))) (x : S), g • x = x := fun g x => by
    rw [Subsingleton.elim g 1, one_smul]
  refine hasMotion_of_lift (X := S) (G := (⊥ : Subgroup (Equiv.Perm S))) (q := id) (κ := Unit)
    (c := fun _ y => ⟨c i (halfLineMk 0, y), isBoundaryPoint_end (hc i) y⟩)
    (l := fun _ θ => c i (halfLineMk 0, Circle.exp θ)) (u := fun _ θ => θ + v (Circle.exp θ))
    { IsQuotientMap.id with
      continuous_const_smul := fun g => continuous_id.congr fun x => (hone g x).symm
      apply_eq_iff_mem_orbit := fun {x y} =>
        ⟨fun h => ⟨1, (one_smul _ y).trans h.symm⟩, fun ⟨g, hg⟩ => hg.symm.trans (hone g y)⟩
      disjoint := fun x => ⟨univ, Filter.univ_mem, fun g _ => Subsingleton.elim g 1⟩ }
    φ.continuous (fun _ => rfl) (fun g x => by rw [hone, hone]) (fun _ => hcc.subtype_mk _)
    (fun _ _ y y' h => ⟨rfl, congrArg Prod.snd (hinj i (congrArg Subtype.val h))⟩)
    (fun x => ?_) (fun _ => hcc.comp Circle.exp.continuous) (fun _ _ => rfl)
    (fun _ => continuous_id.add (hv.comp Circle.exp.continuous)) (fun _ θ => ?_) (fun _ θ => ?_)
    fun _ θ hθ => ?_
  · obtain ⟨y, hy⟩ := hcs x x.2
    exact ⟨(), y, Subtype.ext hy.symm⟩
  · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    ring
  · rw [hφv, Circle.exp_add, mul_comm]
  · rw [hv0 _ (hK _ hθ), add_zero]

end StatementNotions.OpenModuli
