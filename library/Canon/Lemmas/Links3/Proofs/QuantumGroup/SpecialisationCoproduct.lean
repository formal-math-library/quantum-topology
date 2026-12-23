import Canon.Lemmas.QuantumGroup.DCK.SpecialisationComul
import Canon.Published3.QuantumGroup.SpecialisationHopf

/-!
# The coproduct of the specialised De Concini–Kac form

For finite type and good values `ζ` of the parameter, `QuantumGroup.Uq.comulSpec` is the coproduct
of the specialisation `U_ζ` that the generic quantum group induces.  It is the coproduct of the
official Hopf algebra structure of `U_ζ`.

## Main result

* `comulSpec_eq`: the two coproducts are equal.
-/

namespace Published3.Links.SpecialisationCoproduct

open QuantumGroup QuantumGroup.Uq TensorProduct Coalgebra

open deConciniKacSpecialization (E F K)

attribute [local instance] deConciniKacHopfAlgebra

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The official coproduct of the class of an element of the form comes from the generic quantum
group. -/
theorem comul_mk {ι : Type*} (s : Finset ι)
    (a b : ι → deConciniKacForm k k (RootDatum.rootLattice C))
    {x : deConciniKacForm k k (RootDatum.rootLattice C)}
    (h : comul (R := RatFunc k) x.1 = ∑ i ∈ s, (a i).1 ⊗ₜ (b i).1) :
    comul (R := k) (deConciniKacSpecialization.mk k C ζ x) =
      ∑ i ∈ s, deConciniKacSpecialization.mk k C ζ (a i) ⊗ₜ
        deConciniKacSpecialization.mk k C ζ (b i) := by
  let := fieldSpecializationAlgebra k k ζ
  have := isScalarTower (laurentSubalgebra k k) (genericParameter k) (RootDatum.rootLattice C)
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc k)
    (deConciniKacForm k k (RootDatum.rootLattice C))
  have e (y : deConciniKacForm k k (RootDatum.rootLattice C)) :
      DeConciniKac.baseChangeEquiv k C ζ (1 ⊗ₜ y) = deConciniKacSpecialization.mk k C ζ y :=
    DeConciniKac.toSpecialization_inclusion k C ζ y
  simp only [← e]
  exact comul_hopfAlgebraOfForm (K := RatFunc k) (deConciniKacForm k k (RootDatum.rootLattice C))
    (Checks.IntegralHopf.comul_mem_range _ k) (Checks.IntegralHopf.counit_mem_range _ k)
    (Checks.IntegralHopf.antipode_mem _ k) (DeConciniKac.baseChangeEquiv k C ζ) s a b h

/-- **The coproduct** of the specialised form. -/
theorem comulSpec_eq [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ) :
    comulSpec hC hζ = Bialgebra.comulAlgHom k (deConciniKacSpecialization k C ζ) := by
  refine AlgHom.ext_of_adjoin_eq_top (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · let e : deConciniKacForm k k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.E_mem _ k i⟩
    have h := comul_mk (ζ := ζ) Finset.univ ![e, 1] ![⟨_, Checks.IntegralHopf.K_mem _ k _⟩, e]
      (x := e) (by rw [Fin.sum_univ_two]; exact Uq.comul_E i)
    rw [Fin.sum_univ_two] at h
    exact (comulSpec_E hC hζ i).trans ((congrArg (fun z => _ + z ⊗ₜ _)
      (map_one (deConciniKacSpecialization.mk k C ζ)).symm).trans h.symm)
  · let f : deConciniKacForm k k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.F_mem _ k i⟩
    have h := comul_mk (ζ := ζ) Finset.univ ![f, ⟨_, Checks.IntegralHopf.K_mem _ k _⟩] ![1, f]
      (x := f) (by rw [Fin.sum_univ_two]; exact Uq.comul_F i)
    rw [Fin.sum_univ_two] at h
    exact (comulSpec_F hC hζ i).trans ((congrArg (fun z => _ ⊗ₜ z + _)
      (map_one (deConciniKacSpecialization.mk k C ζ)).symm).trans h.symm)
  · let t : deConciniKacForm k k (RootDatum.rootLattice C) := ⟨_, Checks.IntegralHopf.K_mem _ k μ⟩
    have h := comul_mk (ζ := ζ) {()} (fun _ => t) (fun _ => t) (x := t)
      (by rw [Finset.sum_singleton]; exact Uq.comul_K μ)
    rw [Finset.sum_singleton] at h
    exact (comulSpec_K hC hζ μ).trans h.symm

end Published3.Links.SpecialisationCoproduct
