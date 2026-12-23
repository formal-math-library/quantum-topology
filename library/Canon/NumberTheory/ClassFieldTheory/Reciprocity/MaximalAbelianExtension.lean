import Mathlib.FieldTheory.Galois.Abelian

noncomputable section

section MaximalAbelian

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]

/-- The maximal abelian extension `K^ab` of `K` inside `Ω`: the composite (supremum of intermediate
fields) of all subextensions `L` of `Ω / K` that are finite and abelian Galois over `K`. For `Ω` an
algebraic closure of a number field `K` this is the `K^ab` of class field theory.
See more: milne-intro-shimura-varieties, p. 106, prose.
Original citation: Milne (2020), Class Field Theory, p. 19-20.
See more: Sharifi, Algebraic Number Theory, Notation 8.3.15.
See more: clay-harmonic-analysis-trace-formula, §11, unnumbered
See more: clay-harmonic-analysis-trace-formula, p. 340, unnumbered
Original citation: Milne (2020), Class Field Theory, p. 11.
See more: Sharifi, Algebraic Number Theory, Notation 8.3.15.
See more: milne-adt, Notations and Conventions, p. vii, prose.
See more: frenkel-lectures-langlands-cft, §1.2, unnumbered.
Catalogue: nt-def-maximal-abelian-extension. -/
def maximalAbelianExtension : IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsAbelianGalois K L), L

end MaximalAbelian
