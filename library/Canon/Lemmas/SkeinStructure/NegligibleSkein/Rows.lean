/-
The labelled rows of Blanchet's category make up the whole of it.
-/
import Canon.SkeinStructure.NegligibleSkein

/-!
# The rows of labelled points

The objects of Blanchet's category `H^{(N,K,a)}` are the rows of oriented points labelled by the
diagrams of `C_{N,K}`.  `SkeinStructure.NegligibleSkeinCategory` also has every object isomorphic
to such a row; the rows alone, with the same morphisms, are an equivalent category.
-/

open CategoryTheory

universe w

namespace SkeinStructure

variable (k : Type w) [Field k] (N : ℕ) (a s : kˣ)

/-- **The rows alone.**  The category whose objects are the rows of oriented points labelled by
diagrams of `C_{N,K}`, with the morphisms between them, is equivalent to `H^{(N,K,a)}` by its
inclusion. -/
theorem isEquivalence_inducedFunctor_row (K : ℕ) :
    (inducedFunctor fun l : {l : List (YoungDiagram × Bool) // ∀ p ∈ l, p.1 ∈ levelDiagrams N K} =>
      (⟨row k N a s l.1, l.1, l.2, ⟨Iso.refl _⟩⟩ :
        NegligibleSkeinCategory k N a s K)).IsEquivalence where
  essSurj := ⟨fun X => by
    obtain ⟨l, hl, ⟨e⟩⟩ := X.2
    exact ⟨⟨l, hl⟩, ⟨(labelledObjects k N a s K).isoMk e.symm⟩⟩⟩

end SkeinStructure
