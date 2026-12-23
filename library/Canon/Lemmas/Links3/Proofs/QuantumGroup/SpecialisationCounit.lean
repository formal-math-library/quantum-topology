import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Published3.QuantumGroup.SpecialisationHopf

/-!
# The counit of the specialised De Concini–Kac form

The counit of the specialised form was first obtained from the form over the functions regular at
`ζ`.  It is the counit of the official Hopf algebra, for every Cartan datum and every `ζ`.

## Main result

* `Published3.Links.SpecialisationCounit.counitSpec_eq`
-/

open QuantumGroup QuantumGroup.Uq TensorProduct

namespace Published3.Links.SpecialisationCounit

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- The official counit of the class of an element of the form is the value at `ζ` of its counit in
the generic quantum group. -/
theorem counit_mk (x : deConciniKacForm k k (RootDatum.rootLattice C)) (a : laurentSubalgebra k k)
    (h : counit (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x = a) :
    letI := deConciniKacHopfAlgebra k C ζ
    Coalgebra.counit (R := k) (deConciniKacSpecialization.mk k C ζ x) =
      deConciniKacSpecialization.evalAt k ζ a := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  refine (congrArg _ (DeConciniKac.toSpecialization_inclusion k C ζ x).symm).trans ?_
  exact counit_hopfAlgebraOfForm (K := RatFunc k) _ _ _ _ (DeConciniKac.baseChangeEquiv k C ζ) h

/-- **The counit of the specialised form** is that of the official Hopf algebra. -/
theorem counitSpec_eq :
    letI := deConciniKacHopfAlgebra k C ζ
    counitSpec k C ζ = Bialgebra.counitAlgHom k (deConciniKacSpecialization k C ζ) := by
  let := deConciniKacHopfAlgebra k C ζ
  refine AlgHom.ext_of_adjoin_eq_top (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact (counitSpec_E i).trans ((counit_mk k C ζ _ 0 (counit_E i)).trans (map_zero _)).symm
  · exact (counitSpec_F i).trans ((counit_mk k C ζ _ 0 (counit_F i)).trans (map_zero _)).symm
  · exact (counitSpec_K μ).trans ((counit_mk k C ζ _ 1 (counit_K μ)).trans (map_one _)).symm

end Published3.Links.SpecialisationCounit
