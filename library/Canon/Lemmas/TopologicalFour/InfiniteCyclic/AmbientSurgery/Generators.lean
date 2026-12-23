/-
Classes of maps to the circle are determined by their degrees along generating circles.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# Degrees along circles whose classes generate the first homology

## Main results

* `TopologicalFour.InfiniteCyclic.eq_zero_of_degree_eq_zero`: the classes of maps to the circle
  with degree zero along circles that generate the abelianised fundamental group are zero.
-/

open Topology Bruschlinsky FundamentalGroup

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- On a path-connected, locally path-connected space a class of maps to the circle with degree
zero along circles whose classes generate the abelianised fundamental group is zero. -/
theorem eq_zero_of_degree_eq_zero {N : Type*} [TopologicalSpace N] [PathConnectedSpace N]
    [LocallyPathConnectedSpace N] (x₀ : N) {κ : Type*} (c : κ → C(Circle, N))
    (v : κ → FundamentalGroup N x₀) (hv : ∀ k, RepresentsLoop (v k) (c k))
    (hgen : Subgroup.closure (Set.range fun k => Abelianization.of (v k)) = ⊤) (γ : H1 N)
    (hγ : ∀ k, degree (c k) γ = 0) : γ = 0 := by
  obtain ⟨u, rfl⟩ := cls_surjective γ
  have h : Abelianization.lift (loopDegree x₀ u) = 1 := by
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨q, hq⟩ := hv k
    rw [Abelianization.lift_apply_of, MonoidHom.one_apply, loopDegree_apply,
      ← Circle.fundamentalGroupEquiv_mulEquivOfPath (q.map u.continuous),
      ← map_fundamentalGroupMulEquivOfPath, hq]
    refine (Circle.fundamentalGroupEquiv_circleClass (u.comp (c k))).trans ?_
    have := hγ k
    rw [degree_cls] at this
    rw [this]
    rfl
  refine cls_eq_zero_iff.2 (isNull_of_loopDegree_eq_one x₀ (MonoidHom.ext fun a => ?_))
  exact (Abelianization.lift_apply_of (loopDegree x₀ u) a).symm.trans (DFunLike.congr_fun h _)

end TopologicalFour.InfiniteCyclic
