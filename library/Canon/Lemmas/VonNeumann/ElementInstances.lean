/-
The structures on the elements of an algebra of operators, each found once.
-/
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Canon.Lemmas.VonNeumann.Elements

/-!
# Named structures on the elements of an algebra of operators

The elements of a `*`-algebra `S` of operators on `H` are a subtype of `H →L[ℂ] H`.  Found anew,
each instance on it compares the rings of operators once more, so here each has a name.  None of
them is an instance: a file that speaks of many elements makes them local instances,

`attribute [local instance] VonNeumannAlgebra.opSort VonNeumannAlgebra.elementsStar ...`,

and its statements stay the same up to unfolding these names.

The addition and the complex multiples of the elements of a von Neumann algebra,
`VonNeumannAlgebra.elementsAddCommMonoid` and `VonNeumannAlgebra.elementsModule`, are in
`Canon.Lemmas.VonNeumann.Elements`.

## Main definitions

* `VonNeumannAlgebra.Elems`: the type of elements.
* `VonNeumannAlgebra.elementsRing`, `VonNeumannAlgebra.elementsAlgebra`: its structures.
* `VonNeumannAlgebra.homCoe`, `VonNeumannAlgebra.actCoe`: homomorphisms as functions of elements.
-/

noncomputable section

universe u

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

attribute [local instance 10000] ContinuousLinearMap.instStarModuleId

/-- Being an element of an algebra of operators. -/
@[reducible] def IsElem (S : StarSubalgebra ℂ (H →L[ℂ] H)) (x : H →L[ℂ] H) : Prop := x ∈ S

/-- The elements of an algebra of operators. -/
abbrev Elems (S : StarSubalgebra ℂ (H →L[ℂ] H)) : Type u := Subtype (IsElem S)

variable (H) in
/-- An algebra of operators as the type of its elements. -/
@[reducible] def opSort : CoeSort (StarSubalgebra ℂ (H →L[ℂ] H)) (Type u) := ⟨Elems⟩

variable (M : StarSubalgebra ℂ (H →L[ℂ] H))

/-- The ring of elements. -/
@[reducible] def elementsRing : Ring (Elems M) := inferInstanceAs (Ring {x // x ∈ M})

attribute [local instance] elementsRing

/-- The semiring of elements. -/
@[reducible] def elementsSemiring : Semiring (Elems M) := (elementsRing M).toSemiring

attribute [local instance] elementsSemiring

/-- The ring of elements with the adjoint. -/
@[reducible] def elementsStarRing : StarRing (Elems M) := inferInstanceAs (StarRing {x // x ∈ M})

attribute [local instance] elementsStarRing

/-- The algebra of elements. -/
@[reducible] def elementsAlgebra : Algebra ℂ (Elems M) := inferInstanceAs (Algebra ℂ {x // x ∈ M})

attribute [local instance] elementsAlgebra

/-- The adjoint of an element. -/
@[reducible] def elementsStar : Star (Elems M) := inferInstanceAs (Star {x // x ∈ M})

attribute [local instance] elementsStar

/-- A normal homomorphism as a function of elements. -/
@[reducible] def homCoe (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    CoeFun (NormalStarAlgHom M N) fun _ => Elems M.toStarSubalgebra → Elems N.toStarSubalgebra :=
  ⟨fun f => DFunLike.coe (F := Elems M.toStarSubalgebra →⋆ₐ[ℂ] Elems N.toStarSubalgebra)
    f.toStarAlgHom⟩

/-- A homomorphism as a function of elements. -/
@[reducible] def actCoe {B : Type*} [Semiring B] [Algebra ℂ B] [Star B] :
    CoeFun (Elems M →⋆ₐ[ℂ] B) fun _ => Elems M → B :=
  ⟨fun f => DFunLike.coe (F := Elems M →⋆ₐ[ℂ] B) f⟩

end VonNeumannAlgebra

end
