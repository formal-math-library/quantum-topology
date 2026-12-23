/-
Solutions of the linearised equation on a half-line are tangent to the stable manifolds.
-/
import Canon.Lemmas.RefinedNotions.StableManifolds.HalfTangents
import Canon.Lemmas.RefinedNotions.StableManifolds.Reversal

/-!
# Tangent vectors of stable manifolds

On the reversed manifold trajectories run backwards, so what is known of unstable manifolds holds
for stable manifolds too.

## Main result

* `RefinedNotions.mem_halfTangentSpace_atTop`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Solutions on a half-line are tangent to the stable manifold**: let the linearised equation
along a trajectory be onto, in the blow-up or in its boundary.  Then the value at time zero of a
solution on `[0, ∞)` that decays modulo gauge is tangent to the stable manifold. -/
theorem mem_halfTangentSpace_atTop
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} (hab : ∀ c, a.IsRepresentedBy he u q c ∨
      b.IsRepresentedBy he u q c → IsNondegenerate he u q c) {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin he u q T γ) {v : ℝ → Tangent Y} (hvT : v ∈ T)
    (hv : IsHalfSolution he u q γ (Ici 0) atTop v) :
    v 0 ∈ halfTangentSpace he u q (Ici 0) atTop b (γ 0) := by
  have hT' (v : ℝ → Tangent Y) : (reverseVariation v ∈ T ↔ v ∈ T) ∧ (-v ∈ T ↔ v ∈ T) := by
    obtain rfl | ⟨-, rfl⟩ := hT
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · exact ⟨reverseVariation_mem_boundaryVariations v, forall_congr' fun _ => neg_eq_zero⟩
  have h1 := mem_halfTangentSpace_atBot (he := he.neg) (u := -u) hu.neg_section
    (fun x => neg_ne_zero.2 (hu0 x)) hq.reverse (a := mirrorClass he u q b)
    (b := mirrorClass he u q a) (BlownUp.mirror_involutive.surjective.forall.2 fun c hc =>
      (isNondegenerate_mirror he u q c).2 (hab c (hc.symm.imp isRepresentedBy_mirrorClass.1
        isRepresentedBy_mirrorClass.1))) (isTrajectory_reverse.2 hγ)
    (hT.imp_right (And.imp_left fun h t => h (-t)))
    ((isRegularWithin_reverse (fun v => (hT' v).1) fun v => (hT' v).2).2 hr) ((hT' v).1.2 hvT)
    (v := reverseVariation v) ⟨(isTangentAlong_reverse he).2 hv.isTangentAlong, fun t ht => by
      rw [linearisedFlow_reverse he u q γ v, Pi.neg_apply, reverseVariation,
        hv.linearisedFlow_eq_zero _ (show (0 : ℝ) ≤ -t from neg_nonneg.2 ht)]
      exact neg_eq_zero.2 (mirror_eq_zero_iff.2 rfl),
        (exists_tendsToTangent_reverse MonopoleFloer.map_neg_atBot).2 hv.exists_tendsToTangent⟩
  refine mem_halfTangentSpace_of_mirror (I := Iic 0) (I' := Ici 0) (fun t => by simp)
    MonopoleFloer.map_neg_atBot ?_
  rw [mirrorPath, reverseVariation, neg_zero] at h1
  exact h1

end RefinedNotions
