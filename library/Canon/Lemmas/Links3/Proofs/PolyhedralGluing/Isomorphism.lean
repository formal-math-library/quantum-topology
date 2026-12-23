import Canon.Lemmas.Links3.PolyhedralGluing.SimplePattern
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.BoundaryEdge
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel
import Canon.Published3.PolyhedralGluing.Isomorphism

/-!
# Relabellings of patterned cell complexes

The certificate of knottedness uses patterned cell complexes.  When the marked edges lie in the
boundary, such a complex is an official gluing of polyhedra with a boundary pattern, some of whose
faces in the boundary are called caps.  The relabellings of complexes are the isomorphisms of these
gluings that carry caps to caps.

## Main definition

* `Published3.Links.PatternedComplex.patternedGluing`: the gluing with its pattern.

## Main result

* `Published3.Links.PatternedComplex.isRelabelling_iff`
-/

namespace Published3.Links.PatternedComplex

open NormalSurfaces.Knottedness

/-- The gluing of polyhedra with boundary pattern given by a patterned cell complex whose marked
edges lie in the boundary: the marked edges form the pattern. -/
def patternedGluing (C : PatternedComplex) (hC : ∀ d, C.mark d = true → C.IsOnBoundary d) :
    PatternedGluing (Fin C.size) :=
  .ofEdges (gluing C) {d | C.mark d = true} (fun d h => (C.mark_flip d).trans h)
    (fun d h => (C.mark_glue d).trans h) fun d h => (isOnBoundary_iff C d).1 (hC d h)

/-- **The relabellings** of patterned cell complexes whose marked edges lie in the boundary are the
isomorphisms of the gluings of polyhedra with boundary patterns that carry caps to caps. -/
theorem isRelabelling_iff {C C' : PatternedComplex} (hC : ∀ d, C.mark d = true → C.IsOnBoundary d)
    (hC' : ∀ d, C'.mark d = true → C'.IsOnBoundary d) (e : Fin C.size ≃ Fin C'.size) :
    PatternedComplex.IsRelabelling e ↔
      (patternedGluing C hC).IsIsomorphism (patternedGluing C' hC') e ∧
        ∀ d, C'.kind (e d) = .cap ↔ C.kind d = .cap := by
  constructor
  · intro h
    have hm (d : Fin C.size) :
        e d ∈ (patternedGluing C' hC').pattern ↔ d ∈ (patternedGluing C hC).pattern := by
      simp [patternedGluing, h.mark]
    exact ⟨⟨h.next, h.flip, h.glue, hm,
      PatternedGluing.vertexOf_apply_mem_iff rfl rfl h.next h.flip h.glue hm⟩,
      fun d => by rw [h.kind]⟩
  · rintro ⟨h, hc⟩
    have hglue : ∀ d, C'.glue (e d) = e (C.glue d) := h.glue
    have hg (d : Fin C.size) : C'.kind (e d) = .glued ↔ C.kind d = .glued := by
      rw [← C'.glue_ne_iff, ← C.glue_ne_iff, hglue, e.injective.ne_iff]
    refine ⟨fun d => ?_, h.flip, hglue, fun d => ?_,
      fun d => Bool.eq_iff_iff.2 (h.mem_pattern_iff d)⟩
    · rw [← C'.next_flip, ← C.next_flip]
      exact (congrArg C'.next (h.flip d)).trans (h.next _)
    · have h1 := hg d
      have h2 := hc d
      cases h3 : C.kind d <;> cases h4 : C'.kind (e d) <;> simp_all

end Published3.Links.PatternedComplex
