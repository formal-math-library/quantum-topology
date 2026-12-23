/-
The strand added to a braid, in the two presentations of the braid groups.
-/
import Canon.Export.FiniteType.StrandInclusion
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Topology.Knot.Tangle.Category

/-!
# The strand added to a braid

The braid groups of the Coxeter matrices of type `A` and Artin's braid groups are isomorphic.  The
isomorphisms match the two homomorphisms that add a straight strand in the last place.

## Main results

* `SharedLemmasB.AddedStrand.artinEquiv_addStrand`: the two homomorphisms agree.
-/

namespace SharedLemmasB.AddedStrand

/-- Adding a straight strand in the last place is one operation for the two kinds of braid
groups. -/
theorem artinEquiv_addStrand (n : ℕ) (x : BraidGroup (n + 1)) :
    BraidGroup.artinEquiv (n + 2) (BraidGroup.addStrand n x) =
      Export.strandInclusion (n + 1) (BraidGroup.artinEquiv (n + 1) x) := by
  have h : (BraidGroup.artinEquiv (n + 2)).toMonoidHom.comp (BraidGroup.addStrand n) =
      (Export.strandInclusion (n + 1)).comp (BraidGroup.artinEquiv (n + 1)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    show BraidGroup.artinEquiv (n + 2) (BraidGroup.addStrand n (BraidGroup.sigma i)) =
      Export.strandInclusion (n + 1) (BraidGroup.artinEquiv (n + 1) (BraidGroup.sigma i))
    rw [BraidGroup.artinEquiv_sigma]
    exact BraidGroup.artinEquiv_sigma (n := n + 2) i.castSucc
  exact DFunLike.congr_fun h x

end SharedLemmasB.AddedStrand
