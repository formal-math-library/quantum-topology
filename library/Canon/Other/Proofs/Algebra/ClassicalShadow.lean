import Canon.Other.Proofs.Algebra.CenterSpectrum
import Canon.Other.Proofs.Algebra.CentralCharacter

/-!
# The variety of classical shadows

For an algebra finite over an affine centre, the classical shadow of an irreducible representation
is the point of the maximal spectrum of the centre given by its central character.
-/

namespace Canon

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

/-- The variety of classical shadows of an algebra: the maximal spectrum of its centre, with the
Zariski topology.



-/
abbrev classicalShadowVariety : Type _ := MaximalSpectrum (Subalgebra.center k A)

variable {k A}

/-- The classical shadow of a class of irreducible representations: the point of the variety of
classical shadows given by its central character, that is the kernel of that character.

-/
noncomputable def Irrep.classicalShadow [IsAlgClosed k] (x : Irrep k A) :
    classicalShadowVariety k A :=
  toMaximalSpectrum x.centralCharacter

end Canon
