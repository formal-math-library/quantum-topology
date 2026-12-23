/-
Cocycles on patterned complexes.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.PatternedComplex
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Published3.PolyhedralGluing.Cochain

/-!
# Cocycles on a patterned complex

The signed numbers of points of a two-sided surface on the darts of a patterned complex are a
cocycle.  The cocycles of the proofs are the official cellular cocycles of degree one of the gluing
of polyhedra.

## Main result

* `Published3.Links.PatternedComplex.mem_oneCocycles_iff`: the two conditions are the same.
-/

namespace Published3.Links.PatternedComplex

/-- **Cocycles** of a patterned complex are the official cellular cocycles of its gluing of
polyhedra. -/
theorem mem_oneCocycles_iff {C : NormalSurfaces.Knottedness.PatternedComplex} {A : Type*}
    [AddCommGroup A] {z : Fin C.size → A} :
    z ∈ (gluing C).oneCocycles A ↔ C.IsCocycle z := by
  have h : ∀ d, ∑ᶠ e ∈ {e | C.next.SameCycle d e}, z e = ∑ e ∈ C.regionDarts d, z e := fun d => by
    rw [← finsum_mem_coe_finset]
    congr! 3
    simp [NormalSurfaces.Knottedness.PatternedComplex.SameRegion]
  exact ⟨fun hz => ⟨hz.1, fun d hd => hz.2.1 d ((C.glue_ne_iff d).2 hd),
      fun d => (h d).symm.trans (hz.2.2 d)⟩,
    fun hz => ⟨hz.flip, fun d hd => hz.glue d ((C.glue_ne_iff d).1 hd),
      fun d => (h d).trans (hz.rim d)⟩⟩

end Published3.Links.PatternedComplex
