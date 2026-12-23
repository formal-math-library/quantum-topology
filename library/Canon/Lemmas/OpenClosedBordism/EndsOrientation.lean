/-
Orientation is forced by the parametrised ends of an open-closed cobordism.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.OpenClosedBordism.Equiv

/-!
# The ends force the orientation

A diffeomorphism of open-closed cobordisms which commutes with the embeddings of one end preserves
orientation on every component meeting that end.  So the clause on orientations in the equivalence
of cobordisms only concerns components without black boundary.

## Main results

* `OpenClosedBordism.preservesAt_inEnd_of_comm`: orientation is preserved at the incoming end.
* `OpenClosedBordism.preserves_of_comm_inEnd`: on a connected cobordism with nonempty incoming
  end it is preserved everywhere.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve} {W W' : OpenClosedBordism X Y}

/-- A diffeomorphism which commutes with the embeddings of the incoming ends preserves
orientation at the incoming end. -/
theorem preservesAt_inEnd_of_comm
    (ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier)
    (hi : ∀ x, ψ (W.inEnd x) = W'.inEnd x) (x : X.carrier) :
    W.orientation.PreservesAt W'.orientation ψ (W.inEnd x) := by
  obtain ⟨Φ, ε, hε, hΦo, -, hΦ⟩ := W'.exists_diffeomorph_collar_eq
    (c := ψ ∘ W.inCollar) (c' := W'.inCollar)
    (fun p => IsLocalDiffeomorphAt.comp quarterPlane W'.carrier
      (W.isLocalDiffeomorph_inCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_inCollar) W'.isLocalDiffeomorph_inCollar
    W'.injective_inCollar fun x => by
      simp only [comp_apply, inCollar_zero, hi x]
  refine (Orientation.preservesAt_or_neg W.orientation W'.orientation
    (((ψ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective)).resolve_right
      fun h => ?_
  have h0 : halfLineCoord (halfLineMk 0) < ε := by
    rwa [halfLineCoord_mk_of_nonneg le_rfl]
  have heq : (Φ ∘ ψ ∘ W.inCollar) =ᶠ[𝓝 (halfLineMk 0, x)] W'.inCollar := by
    filter_upwards [(isOpen_Iio.preimage
      (continuous_halfLineCoord.comp continuous_fst)).mem_nhds h0] with p hp
    exact hΦ p hp
  have hψc : (BordismB.halfLine.prod X.orientation).PreservesAt (-W'.orientation)
      (ψ ∘ W.inCollar) (halfLineMk 0, x) :=
    Orientation.PreservesAt.comp (by rw [inCollar_zero]; exact h) (W.preserves_inCollar _)
      ((ψ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))
  have hneg : (BordismB.halfLine.prod X.orientation).PreservesAt (-W'.orientation)
      (Φ ∘ ψ ∘ W.inCollar) (halfLineMk 0, x) :=
    Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2 (hΦo _)) hψc
      ((Φ.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      (((ψ.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp _
        ((W.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp)))
  exact (W'.preserves_inCollar _).not_neg (hneg.congr_of_eventuallyEq heq)

/-- On a connected cobordism with nonempty incoming end a diffeomorphism which commutes with the
embeddings of that end preserves orientation. -/
theorem preserves_of_comm_inEnd [PreconnectedSpace W.carrier]
    (ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ W'.carrier)
    (hi : ∀ x, ψ (W.inEnd x) = W'.inEnd x) (x : X.carrier) :
    W.orientation.Preserves W'.orientation ψ := fun _ =>
  (preservesAt_inEnd_of_comm ψ hi x).of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ (fun y _ => ψ.isLocalDiffeomorph y) (mem_univ _)
    (mem_univ _)

end OpenClosedBordism
