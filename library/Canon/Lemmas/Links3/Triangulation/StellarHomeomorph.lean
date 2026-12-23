/-
The homeomorphism of a stellar subdivision in barycentric coordinates.
-/
import Canon.Published2.StellarMove.Homeomorph
import Canon.Published3.Triangulation.StellarSubdivision

/-!
# The homeomorphism of a stellar subdivision

## Main statement

* `Published3.weights_eq_stellarHomeomorph`: the canonical homeomorphism from the realisation of a
  stellar subdivision to that of the complex, for a finite complex, in coordinates.
-/

open Finset Published2

namespace Published3

/-- The weights of a point of the realisation of a finite complex are a point of its standard
realisation. -/
theorem weights_mem_stdRealization {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V}
    (y : SimplicialRealization K.toPreAbstractSimplicialComplex) :
    (fun v => y.1.weights v) ∈ K.stdRealization := by
  refine Set.mem_biUnion y.2 ⟨⟨fun v => y.1.nonneg v, ?_⟩, fun v hv => ?_⟩
  exacts [(Finsupp.sum_fintype _ _ fun _ => rfl).symm.trans y.1.total,
    Finsupp.notMem_support_iff.1 hv]

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)} {hs : s ∈ K.faces}
  {h : 1 < s.card}

/-- The canonical homeomorphism from the realisation of a stellar subdivision of a finite complex to
the realisation of the complex is `stellarHomeomorph`: both have the same coordinates. -/
theorem weights_eq_stellarHomeomorph
    {e : SimplicialRealization (stellarComplex K s hs h).toPreAbstractSimplicialComplex ≃ₜ
      SimplicialRealization (K.toPreAbstractSimplicialComplex.map Fin.castSucc)}
    (he : StellarMove.IsCanonicalHomeomorph (s := s.image Fin.castSucc) (a := Fin.last n) e)
    (y : SimplicialRealization (stellarComplex K s hs h).toPreAbstractSimplicialComplex)
    (i : Fin n) : (e y).1.weights i.castSucc =
      (stellarHomeomorph K s hs h ⟨_, weights_mem_stdRealization y⟩).1 i := by
  refine (he y _).trans ?_
  rw [if_neg (Fin.castSucc_lt_last i).ne, card_image_of_injective _ (Fin.castSucc_injective n)]
  simp [stellarHomeomorph]

end Published3
