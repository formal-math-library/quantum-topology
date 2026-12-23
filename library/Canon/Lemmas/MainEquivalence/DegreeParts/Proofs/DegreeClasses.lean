import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.EvaluatedTargets
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyFunctions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Colours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleStrata

/-!
# The classes of the functions by degrees

Let the functions of an affine family over `V × T` near finite subsets of a curve have degrees, with
weights the powers of a class `c` on `T`.  The functions of degree `i` at tuples of `i` points have
the class of a sheaf that does not depend on `T`, times the values of `c` at the points.

## Main results

* `MainEquivalence.FunctionDegrees.exists_sheafClass_atTuples`: these classes.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry
open Limits (terminal)

attribute [local instance] hasFiniteProducts_prestack

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The values of the universal local system of a family of classes. -/
theorem pullbackClass_restrictToTuple {B : Prestack k} {ι : Type u} [Fintype ι]
    (v : ι → SheafClasses B) : pullbackClass (restrictToTuple X B ι) (spreadClass X v) =
      valuesClass (universalMap X B) v := by
  rw [spreadClass, map_prod]
  refine Finset.prod_congr rfl fun j _ => (pullbackClass_pullbackClass _ _ _).trans ?_
  rw [restrictToTuple_entryValue] <;> rfl

variable {W' V T : Prestack k} {f : W' ⟶ prod V T}
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}

/-- **The classes of the functions of a degree** at tuples of points. -/
theorem FunctionDegrees.exists_sheafClass_atTuples (d : FunctionDegrees c β) (i : ℕ) :
    ∃ m : SheafClasses (prod (localSystems X V) (tuplesDeRham X (ULift.{u} (Fin i)))),
      Prestack.sheafClass (d.atTuples i).obj.as.as =
        pullbackClass (prod.map (localSystemsMap X (prod.fst V T)) (𝟙 _)) m *
          valuesClass (universalMap X (prod V T)) fun _ : ULift.{u} (Fin i) =>
            pullbackClass (prod.snd V T) (c : SheafClasses T) := by
  obtain _ | i := i
  · refine ⟨1, ?_⟩
    rw [map_one, one_mul, valuesClass, Finset.univ_eq_empty, Finset.prod_empty]
    exact (pullbackClass_sheafClass (terminal.from _) _).symm.trans
      ((congrArg _ (sheafClass_structureSheaf _)).trans (map_one _))
  · obtain ⟨M, e, -⟩ := d.isDegreePart i
    let q := spreadMap X (prod.fst V T) (ULift.{u} (Fin (i + 1)))
    let ℓ := spreadClass X fun _ : ULift.{u} (Fin (i + 1)) =>
      pullbackClass (prod.snd V T) (c : SheafClasses T)
    have h₁ : Prestack.sheafClass (d.sheaf i).obj.as.as =
        pullbackClass q (Prestack.sheafClass M.as.as) * ℓ :=
      (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(toSheafColours _).mapIso e.symm⟩).trans
        (sheafClass_twist q ℓ M)
    refine ⟨pullbackClass (restrictToTuple X V _) (Prestack.sheafClass M.as.as),
      (pullbackClass_sheafClass (restrictToTuple X _ _) _).symm.trans ((congrArg _ h₁).trans
        ((map_mul _ _ _).trans (congrArg₂ _ ?_ (pullbackClass_restrictToTuple _))))⟩
    exact (pullbackClass_pullbackClass _ _ _).trans ((congrArg (pullbackClass · _)
      (restrictToTuple_spreadMap X (prod.fst V T) _)).trans
        (pullbackClass_pullbackClass _ _ _).symm)

end MainEquivalence
