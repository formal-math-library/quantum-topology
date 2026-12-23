/-
Homomorphisms of von Neumann algebras as functions of elements.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule

/-!
# Homomorphisms of von Neumann algebras as functions of elements

A value `φ x` of a homomorphism of algebras of operators names the rings of both algebras, so it is
long to check. Here the same function has a name whose arguments are the two algebras alone. None of
the coercions below is an instance. A file that speaks of many values makes them local instances,

`attribute [local instance 2000] VonNeumannAlgebra.homFunCoe VonNeumannAlgebra.normalFunCoe
  VonNeumannAlgebra.actFunCoe VonNeumannAlgebra.rightActFunCoe`,

and its statements stay the same up to unfolding these names.

## Main definitions

* `VonNeumannAlgebra.homFun`: a homomorphism to another von Neumann algebra.
* `VonNeumannAlgebra.actFun`, `VonNeumannAlgebra.rightActFun`: a left and a right action.
-/

noncomputable section

universe u

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The elements of a von Neumann algebra. -/
abbrev Elements (M : VonNeumannAlgebra H) : Type u := M.toStarSubalgebra

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A homomorphism of von Neumann algebras as a function of elements. -/
def homFun (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) (x : M.Elements) : N.Elements :=
  f x

/-- An action on a space as a function of elements. -/
def actFun (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (x : M.Elements) : K →L[ℂ] K := f x

/-- A right action on a space as a function of elements. -/
def rightActFun (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)ᵐᵒᵖ) (x : M.Elements) :
    (K →L[ℂ] K)ᵐᵒᵖ := f x

variable (M N K)

/-- A value of a homomorphism is one of its function of elements. -/
@[reducible] def homFunCoe :
    CoeFun (M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) fun _ => M.Elements → N.Elements :=
  ⟨homFun⟩

/-- A value of a normal homomorphism is one of its function of elements. -/
@[reducible] def normalFunCoe : CoeFun (NormalStarAlgHom M N) fun _ => M.Elements → N.Elements :=
  ⟨fun f => homFun f.toStarAlgHom⟩

/-- A value of an action is one of its function of elements. -/
@[reducible] def actFunCoe :
    CoeFun (M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) fun _ => M.Elements → K →L[ℂ] K := ⟨actFun⟩

/-- A value of a right action is one of its function of elements. -/
@[reducible] def rightActFunCoe :
    CoeFun (M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)ᵐᵒᵖ) fun _ => M.Elements → (K →L[ℂ] K)ᵐᵒᵖ :=
  ⟨rightActFun⟩

end VonNeumannAlgebra

end
