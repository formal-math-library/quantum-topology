import Canon.Other.Proofs.Lemmas.Category.GradedModule.Induction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Classes
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing

/-!
# Induction along a black strand on Grothendieck groups

Induction along the addition of a black strand of colour `i` at the far right lengthens the triples
by one strand, so a linear map of `K₀(T^lam)` that sends triples to standard vectors carries it to
`F i`.

## Main statements

* `Canon.TensorProductAlgebra.map_inductionClass`: it becomes the action of `F i`.
* `Canon.TensorProductAlgebra.exists_projective_of_adjunction`: a left adjoint of restriction
  carries projectives to projectives, and their classes are acted on by `F i`.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory Stendhal GradedProjective GradedLeftModule QuantumGroup
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

section field

variable {k : Type v} [Field k] (P : KLRParameters D k) (lam : Fin ℓ → I → ℕ)

/-- A map that sends triples to standard vectors carries induction to `F i`. -/
theorem map_inductionClass
    (η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam)
    (hη : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ), η (K0.of P lam (projective P lam w)) =
      HighestWeightTensor.standardVector D lam w.val)
    (i : I) (x : K0 P lam) :
    η (inductionClass P lam i x) = (QuantumGroup.F i : QuantumGroup D.rootLattice qVar) • η x := by
  let Fη : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam :=
    { toFun := fun y => (QuantumGroup.F i : QuantumGroup D.rootLattice qVar) • η y
      map_add' := fun y z => by rw [map_add, smul_add]
      map_smul' := fun c y => by
        rw [map_smul, HighestWeightTensor.laurent_smul_def, RingHom.id_apply,
          HighestWeightTensor.laurent_smul_def, HighestWeightTensor.smul_def,
          HighestWeightTensor.smul_def, map_smul] }
  refine LinearMap.congr_fun (f := η ∘ₗ inductionClass P lam i) (g := Fη)
    (hom_ext_classOfList P lam fun l => ?_) x
  show η (inductionClass P lam i (classOfList P lam l)) =
    (QuantumGroup.F i : QuantumGroup D.rootLattice qVar) • η (classOfList P lam l)
  rw [inductionClass_classOfList]
  by_cases h : redCount l = ℓ
  · obtain ⟨ν, w, rfl⟩ := exists_triple_val.2 h
    rw [← show (w.appendBlack i).1 = w.1 ++ [some i] from rfl, classOfList_val, classOfList_val,
      hη, hη]
    exact HighestWeightTensor.standardVector_append_some lam w.1 i
  · rw [classOfList_of_redCount_ne P lam h, classOfList_of_redCount_ne P lam (by
      rwa [show [some i] = [i].map some from rfl, redCount_append_map_some]), map_zero, smul_zero]

/-- A left adjoint of restriction along the addition of a black strand carries the module of a
projective to that of a projective whose class is `F i` of the first. -/
theorem exists_projective_of_adjunction
    (η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam)
    (hη : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ), η (K0.of P lam (projective P lam w)) =
      HighestWeightTensor.standardVector D lam w.val)
    (ν : I →₀ ℕ) (i : I)
    {L : (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory ⥤
      (finiteDimensional.{max u v} (degreePiece P lam (ν + Finsupp.single i 1))).FullSubcategory}
    (adj : L ⊣ finiteRestrictFunctor (addStrand ν P lam i)
      fun _ _ h => addStrand_mem_degreePiece ν P lam i h)
    (Y : GradedProjective (degreePiece P lam ν))
    (hY : finiteDimensional (degreePiece P lam ν)
      (Y.toGradedModule (isInternal_quotient_degreePiece P lam ν))) :
    ∃ Z : GradedProjective (degreePiece P lam (ν + Finsupp.single i 1)),
      Nonempty ((L.obj ⟨Y.toGradedModule (isInternal_quotient_degreePiece P lam ν), hY⟩).obj ≅
        Z.toGradedModule (isInternal_quotient_degreePiece P lam _)) ∧
      η (K0.of P lam Z) =
        (QuantumGroup.F i : QuantumGroup D.rootLattice qVar) • η (K0.of P lam Y) :=
  ⟨inducedObj P lam i Y, ⟨Y.isoMapObjOfAdjunction (isInternal_quotient_degreePiece P lam ν)
    (addStrand ν P lam i) (fun _ _ hb => addStrand_mem_degreePiece ν P lam i hb)
    (isInternal_quotient_degreePiece P lam _) hY adj⟩,
    by rw [← inductionClass_of, map_inductionClass P lam η hη]⟩

end field

end Canon.TensorProductAlgebra

end
