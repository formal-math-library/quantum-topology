import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel

/-!
# Isogenies and their kernels as maps of group schemes

## Main definitions

* `SatakeTheory.MainEquivalence.isogenyHom`: the map of groups of a map of Hopf algebras.
* `SatakeTheory.MainEquivalence.kernelInclusion`: the inclusion of the kernel of an isogeny.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement
open _root_.MainEquivalence.IsIsogeny (kernelHom)

namespace SatakeTheory.MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

/-- An isogeny as a map of groups. -/
abbrev isogenyHom (φ : H₂ →ₐc[k] H₁) : hopfGroup k H₁ ⟶ hopfGroup k H₂ :=
  algHomEquivSpec (φ : H₂ →ₐ[k] H₁)

variable [IsAlgClosed k] [CharZero k] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]

/-- The functions on the kernel of an isogeny are the group algebra of the quotient of the
characters of the tori. -/
abbrev kernelInclusion (P₁ : Pinning k H₁ Λ₁) (f : Λ₂ →+ Λ₁) :
    hopfGroup k (AddMonoidAlgebra k (Λ₁ ⧸ f.range)) ⟶ hopfGroup k H₁ :=
  algHomEquivSpec (kernelHom P₁ f : H₁ →ₐ[k] AddMonoidAlgebra k (Λ₁ ⧸ f.range))

end SatakeTheory.MainEquivalence

end
