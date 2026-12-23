import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Manifold.SurfaceOrientation

/-!
# Orientation in a family of maps of the plane

Along a continuous family of maps that are injective on a disc about a point, the orientation at
that point does not change: the small circles about the images have one homotopy class in the
punctured plane.

## Main results

* `Canon.isPlaneOrientationPreservingAt_of_family`
-/

noncomputable section

open Set Metric Filter Topology
open scoped unitInterval

namespace Canon

/-- The orientation at a point does not change along a continuous family of maps that are
injective on a disc about it. -/
theorem isPlaneOrientationPreservingAt_of_family {H : I → ℂ → ℂ} {p : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn (fun x : I × ℂ => H x.1 x.2) (univ ×ˢ closedBall p R))
    (hi : ∀ t, InjOn (H t) (closedBall p R)) {a b : I}
    (ha : IsPlaneOrientationPreservingAt (H a) p) : IsPlaneOrientationPreservingAt (H b) p := by
  set e := Complex.orthonormalBasisOneI.repr
  set K : I → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t => e ∘ H t ∘ e.symm
  have hm : ∀ x ∈ closedBall (e p) R, e.symm x ∈ closedBall p R := fun x hx => by
    rw [mem_closedBall, ← e.dist_map, e.apply_symm_apply]
    exact hx
  have hKc : ∀ t, ContinuousOn (K t) (closedBall (e p) R) := fun t =>
    e.continuous.comp_continuousOn
      ((hc.comp (Continuous.prodMk_right t).continuousOn fun z hz => ⟨mem_univ _, hz⟩).comp
        e.symm.continuous.continuousOn hm)
  have hKi : ∀ t, InjOn (K t) (closedBall (e p) R) := fun t x hx y hy h =>
    e.symm.injective (hi t (hm x hx) (hm y hy) (e.injective h))
  obtain ⟨G, hG⟩ := exists_sphereMap (hKc a) (hKi a) (r := R) ⟨hR, le_rfl⟩
  obtain ⟨G', hG'⟩ := exists_sphereMap (hKc b) (hKi b) (r := R) ⟨hR, le_rfl⟩
  refine HasLocalClass.of_homotopic (hasLocalClass_of_injOn hR (hKc b) (hKi b) hG') ?_
  refine ContinuousMap.Homotopic.trans ?_ ((hasLocalClass_of_injOn hR (hKc a) (hKi a) hG).homotopic
    (isOrientationPreservingAt_iff.1 ha))
  let τ : I → I := fun s => ⟨(1 - (s : ℝ)) * b + s * a,
    convex_Icc 0 1 b.2 a.2 (by linarith [s.2.2]) s.2.1 (sub_add_cancel 1 _)⟩
  have hmem := fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    hm _ (add_smul_mem_closedBall (p := e p) u hR.le le_rfl)
  refine homotopic_of_family (fun s u =>
    K (τ (projIcc 0 1 zero_le_one s)) (e p + R • (u : EuclideanSpace ℝ (Fin 2))) -
      K (τ (projIcc 0 1 zero_le_one s)) (e p)) ?_ (fun s u h => ?_) (fun u => ?_) fun u => ?_
  · have hτ : Continuous τ := Continuous.subtype_mk (by fun_prop) _
    have hcomp : ∀ g : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ, Continuous g →
        (∀ x, g x ∈ closedBall p R) → Continuous fun x => e (H (τ x.1) (g x)) := fun g hg hg' =>
      e.continuous.comp (hc.comp_continuous ((hτ.comp continuous_fst).prodMk hg)
        fun x => ⟨mem_univ _, hg' x⟩)
    simp only [projIcc_val]
    exact (hcomp _ (e.symm.continuous.comp (by fun_prop)) fun x => hmem x.2).sub
      (hcomp _ continuous_const fun _ => hm _ (mem_closedBall_self hR.le))
  · exact add_smul_ne u hR _ (hKi _ (add_smul_mem_closedBall u hR.le le_rfl)
      (mem_closedBall_self hR.le) (sub_eq_zero.1 h))
  · simp [τ, hG']
  · simp [τ, hG]

end Canon

end
