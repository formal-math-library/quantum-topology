/-
Double suspensions with homology in one degree are Moore spaces.
-/
import Canon.Lemmas.FundamentalGroup.Suspension
import Canon.Lemmas.SingularHomology.ReducedValues
import Canon.Lemmas.SingularHomology.Suspension
import Canon.Lemmas.Topology.CWComplex.Suspension
import Canon.Topology.MooreSpace

/-!
# Moore spaces from double suspensions

The reduced homology of a Moore space lies in one degree, and a Moore space is simply connected if
this degree is at least two.  A CW complex whose reduced homology lies in one degree need not be
simply connected, but its double suspension is a Moore space.

## Main results

* `Topology.isMooreSpace_iteratedSuspension_two`: **homology alone, after two suspensions.**
-/

open Set TopCat

namespace Topology

/-- **Homology alone, after two suspensions.**  If the reduced homology of a CW complex `X` is the
group `G` in the degree `n` and zero in all other degrees, then the double reduced suspension of `X`
at a vertex is a Moore space `M(G, n + 2)`. -/
theorem isMooreSpace_iteratedSuspension_two {X : PointedTopCat.{0}} [CWSpace X.right]
    (hX : X.pt ∈ (RelCWComplex.skeleton (univ : Set X.right) 0 : Set X.right)) {G : Type*}
    [AddCommGroup G] {n : ℕ} (hG : Nonempty (reducedSingularHomology ℤ X.right n ≃+ G))
    (h : ∀ k, k ≠ n → Subsingleton (reducedSingularHomology ℤ X.right k)) :
    IsMooreSpace G (n + 2) ((PointedTopCat.iteratedSuspension 2).obj X).right := by
  let Y := PointedTopCat.suspension.obj X
  change IsMooreSpace G (n + 2) (PointedTopCat.suspension.obj Y).right
  obtain ⟨_, hX'⟩ := PointedTopCat.exists_cwSpace_suspension hX
  obtain ⟨_, -⟩ := PointedTopCat.exists_cwSpace_suspension hX'
  have hw : X.IsWellPointed := ⟨isClosed_singleton, CWComplex.exists_deformation_to_point X.pt⟩
  have e₁ := hw.nonempty_reducedSingularHomology_suspension_linearEquiv ℤ
  have e₂ := hw.suspension.nonempty_reducedSingularHomology_suspension_linearEquiv ℤ
  have := PointedTopCat.pathConnectedSpace_right_suspension X
  have hs := hw.suspension.simplyConnectedSpace_suspension
  refine ⟨⟨(PointedTopCat.suspension.obj Y).pt⟩, inferInstance, ⟨inferInstance⟩, ?_, fun k hk => ?_,
    fun _ => hs⟩
  · exact ⟨((e₂ (n + 1)).some.trans (e₁ n).some).toAddEquiv.trans hG.some⟩
  obtain _ | _ | k := k
  · exact subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ _
  · have := subsingleton_reducedSingularHomology_zero_of_pathConnectedSpace ℤ Y.right
    exact (e₂ 0).some.toEquiv.subsingleton
  · have := h k fun h => hk (h ▸ rfl)
    exact ((e₂ (k + 1)).some.trans (e₁ k).some).toEquiv.subsingleton

end Topology
