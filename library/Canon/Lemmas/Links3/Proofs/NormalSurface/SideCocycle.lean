import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscCounts
import Canon.Lemmas.FurtherNotions.SimplicialCocycle

/-!
# Edge values that add up on the sides are cocycles of the boundary

The search for odd discs runs over lists of values mod two at the pairs of labels of a listed
complex of tetrahedra, and tests whether they add up on the sides, the triangles of one tetrahedron
only.  The sides with their edges and vertices form a simplicial complex, the boundary, and the test
asks for a 1-cocycle on it with values in the group of order two.

## Main results

* `Published3.Links.SideCocycle.boundaryComplex`: the boundary of a complex of tetrahedra.
* `Published3.Links.SideCocycle.isSideBits_iff`: the test asks for a 1-cocycle on the boundary.
-/

open Canon NormalSurfaces.Haken Published2

namespace Published3.Links.SideCocycle

/-- **The boundary of a complex of tetrahedra**, on the vertices that lie on it: the non-empty sets
of vertices of the triangles that belong to one tetrahedron only. -/
def boundaryComplex {V : Type*} [LinearOrder V] (K : TetraComplex V) :
    AbstractSimplicialComplex {v : V // ∃ F, K.IsBoundaryTriangle F ∧ v ∈ F} where
  faces := {s | s.Nonempty ∧ ∃ F, K.IsBoundaryTriangle F ∧ ∀ v ∈ s, v.1 ∈ F}
  isRelLowerSet_faces := fun _ ⟨hs, F, hF, h⟩ =>
    ⟨hs, fun _ hu hne => ⟨hne, F, hF, fun v hv => h v (hu hv)⟩⟩
  singleton_mem v := by
    obtain ⟨F, hF, hv⟩ := v.2
    exact ⟨Finset.singleton_nonempty v, F, hF, by simpa using hv⟩

/-- **The test of the values on the sides.**  Values mod two at the pairs of labels pass the test if
and only if they are a 1-cocycle on the boundary of the listed complex. -/
theorem isSideBits_iff {N : ℕ} {ts : List (List ℕ)} {K : TetraComplex (Fin N)}
    (h : IsMemberList ts K) (s : List ℕ) : isSideBits N ts s = true ↔
      ∃! c : SimplicialCocycle (boundaryComplex K) (Multiplicative (ZMod 2)),
        ∀ a b, {a, b} ∈ boundaryComplex K → c a b = Multiplicative.ofAdd (bitFun N s a.1 b.1) := by
  rw [h.isSideBits_iff, SimplicialCocycle.existsUnique_iff]
  constructor
  · rintro H t ⟨-, F, hF, ht⟩ a ha b hb c hc
    exact congrArg Multiplicative.ofAdd (H F hF a (ht a ha) b (ht b hb) c (ht c hc))
  · intro H F hF a ha b hb c hc
    have e := H {⟨a, F, hF, ha⟩, ⟨b, F, hF, hb⟩, ⟨c, F, hF, hc⟩}
      ⟨by simp, F, hF, by simp [ha, hb, hc]⟩ ⟨a, F, hF, ha⟩ (by simp) ⟨b, F, hF, hb⟩ (by simp)
      ⟨c, F, hF, hc⟩ (by simp)
    rw [← ofAdd_add] at e
    exact Multiplicative.ofAdd.injective e

end Published3.Links.SideCocycle
