import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-!
# Normal homomorphisms as functions

Written out, the value of a normal homomorphism at an element names the ring, the algebra and the
adjoint on both sides. The local instance of this file puts these behind abbreviations: the terms
mean the same, are shorter, and are checked much faster.

## Main definitions

* `VonNeumannAlgebra.instHomCoe`: normal homomorphisms as functions.
-/

universe u

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K)

/-- The elements of a von Neumann algebra. -/
abbrev AlgElements : Type u := M.toStarSubalgebra

/-- The unital `*`-homomorphisms from `M` to `N`. -/
abbrev AlgHoms : Type u := M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra

/-- Unital `*`-homomorphisms as functions. -/
abbrev AlgHoms.funLike : FunLike (AlgHoms M N) (AlgElements M) (AlgElements N) :=
  StarAlgHom.instFunLike

variable {M N} in
/-- The unital `*`-homomorphism of a normal one. -/
abbrev AlgHoms.of (g : NormalStarAlgHom M N) : AlgHoms M N := g.toStarAlgHom

/-- Normal homomorphisms as functions. -/
local instance instHomCoe :
    CoeFun (NormalStarAlgHom M N) fun _ => AlgElements M → AlgElements N :=
  ⟨fun g => @DFunLike.coe (AlgHoms M N) (AlgElements M) (fun _ => AlgElements N)
    (AlgHoms.funLike M N) (AlgHoms.of g)⟩

end VonNeumannAlgebra
