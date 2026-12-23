import Canon.Lemmas.Links3.Proofs.Subfactor.InducedProduct
import Canon.Published3.Frobenius.Pairing

/-!
# The induced bimodule of a subfactor as a Frobenius object

For a subalgebra `N` of a complex algebra `A`, a map `E : A → N` of bimodules and a finite dual
basis, the proof of the relations between the bimodules of a composite subfactor gives the bimodule
`A ⊗_N A` a multiplication, a unit, a counit and a pairing with itself, each written by hand.  Here
`E` and the dual basis are a Frobenius system, and those maps are the structure maps of its official
Frobenius object, with the pairing and the copairing of that object.

## Main results

* `mulAddHom_eq`: the multiplication.
* `toUnit_eq`, `ofUnit_eq`: the counit and the unit.
* `evaluation_eq`, `coevaluation_eq`, `exactPairing_eq`: the self-duality.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite FarTopology.Subfactor

open _root_.Subfactor Published2

universe u

namespace Published3.Links.InducedFrobenius

variable {A : Type u} [Ring A] [Algebra ℂ A] {N : Subalgebra ℂ A} {E : A →ₗ[ℂ] A}
  (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a) {ι : Type*} [Fintype ι] (c cs : ι → A)
  (hb : ∀ x, ∑ j, c j * E (cs j * x) = x) (hbs : ∀ x, ∑ j, E (x * c j) * cs j = x)

/-- The map `E`, with its values in `N`. -/
noncomputable def expectation : A →ₗ[ℂ] N :=
  LinearMap.codRestrict (Subalgebra.toSubmodule N) E hEN

/-- The map `E` and the dual basis, with its elements numbered, as a Frobenius system. -/
noncomputable def system : FrobeniusSystem N.val where
  E := expectation hEN
  map_mul_mul a x b :=
    Subtype.ext ((hEr _ b.2 _).trans (congrArg (· * (b : A)) (hEl _ a.2 x)))
  n := Fintype.card ι
  x := c ∘ (Fintype.equivFin ι).symm
  y := cs ∘ (Fintype.equivFin ι).symm
  sum_mul_map x := ((Fintype.equivFin ι).symm.sum_comp fun j => c j * E (cs j * x)).trans (hb x)
  sum_map_mul x := ((Fintype.equivFin ι).symm.sum_comp fun j => E (x * c j) * cs j).trans (hbs x)

/-- The biadditive multiplication of the proof is the multiplication of the Frobenius object on the
class of `s ⊗ t`. -/
theorem mulAddHom_eq (s t : inducedModule N) :
    inducedBimod.mulAddHom hEl hEr s t =
      (inducedFrobenius (system hEN hEl hEr c cs hb hbs)).mul.hom
        (inducedBimodule.tmul₂ s t) :=
  (bimodTensor.homOfBalanced_tmul (k := ℂ) (A := A) (B := A) (C := A) (X := inducedModule N)
    (Y := inducedModule N) (Z := inducedModule N) _ _ _ s t).symm.trans
    (congrArg (fun f => f.hom (inducedBimodule.tmul₂ s t))
      (InducedProduct.mul_eq (system hEN hEl hEr c cs hb hbs)))

/-- The map `[x ⊗ y] ↦ x y` of the proof is the counit of the Frobenius object. -/
theorem toUnit_eq : inducedBimod.toUnit =
    (inducedFrobenius (system hEN hEl hEr c cs hb hbs)).counit :=
  inducedBimodule.hom_ext fun x y =>
    (inducedBimod.toUnit_tmul x y).trans (inducedCounit_tmul N x y).symm

/-- The map `a ↦ a Ω` of the proof is the unit of the Frobenius object. -/
theorem ofUnit_eq :
    inducedBimod.ofUnit hEN c cs hb hbs =
      (inducedFrobenius (system hEN hEl hEr c cs hb hbs)).one := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective z
  exact congrArg ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • ·)
    ((Fintype.equivFin ι).symm.sum_comp fun j => inducedBimodule.tmul N (c j) (cs j)).symm

/-- The evaluation of the proof is the pairing of the Frobenius object. -/
theorem evaluation_eq :
    inducedBimod.evaluation hEl hEr =
      @Frobenius.pairing _ _ _ (inducedBimodule N)
        (inducedFrobenius (system hEN hEl hEr c cs hb hbs)) :=
  congrArg₂ (· ≫ ·) (InducedProduct.mul_eq (system hEN hEl hEr c cs hb hbs))
    (toUnit_eq hEN hEl hEr c cs hb hbs)

/-- The coevaluation of the proof is the copairing of the Frobenius object. -/
theorem coevaluation_eq :
    inducedBimod.coevaluation hEN c cs hb hbs =
      @Frobenius.copairing _ _ _ (inducedBimodule N)
        (inducedFrobenius (system hEN hEl hEr c cs hb hbs)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective z
  have h : (inducedUnit (system hEN hEl hEr c cs hb hbs)).hom (regularBimod.equiv ℂ A a) =
      ∑ j, inducedBimodule.tmul N (a * c j) (cs j) := by
    refine (congrArg (fun f => f.hom (regularBimod.equiv ℂ A a))
      (ofUnit_eq hEN hEl hEr c cs hb hbs)).symm.trans ?_
    change (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • ∑ j, inducedBimodule.tmul N (c j) (cs j) = _
    simp only [Finset.smul_sum, ← op_one, inducedBimodule.smul_tmul, mul_one]
  refine (inducedBimod.coevaluation_apply hEN c cs hb hbs a).trans ?_
  refine Eq.trans ?_ (congrArg (inducedComul N).hom h).symm
  rw [BimodCatB.hom_sum]
  exact Finset.sum_congr rfl fun j _ => (inducedComul_tmul N _ _).symm

/-- The self-duality of `A ⊗_N A` in the proof is given by the pairing and the copairing of the
Frobenius object. -/
theorem exactPairing_eq :
    (inducedBimod.exactPairing hEN hEl hEr c cs hb hbs).evaluation' =
        @Frobenius.pairing _ _ _ (inducedBimodule N)
          (inducedFrobenius (system hEN hEl hEr c cs hb hbs)) ∧
      (inducedBimod.exactPairing hEN hEl hEr c cs hb hbs).coevaluation' =
        @Frobenius.copairing _ _ _ (inducedBimodule N)
          (inducedFrobenius (system hEN hEl hEr c cs hb hbs)) :=
  ⟨evaluation_eq hEN hEl hEr c cs hb hbs, coevaluation_eq hEN hEl hEr c cs hb hbs⟩

end Published3.Links.InducedFrobenius
