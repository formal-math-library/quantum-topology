import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.UnitSection
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration

/-!
# The sheaves on tuples over the operators

The sheaves on the tuples of points of the curve, over colours of both kinds, form a coCartesian
fibration over the operators.  The structure sheaves are a section of it, and all operations carry
them to each other.

## Main definitions and results

* `SatakeTheory.isCoCartesianFibration_tupleFamily`
* `SatakeTheory.unitTuples`, `SatakeTheory.isCoCartesianEdge_unitTuples`: the structure sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
open LanglandsSpectral (LiftsAlongOutputs leftFibrations_lift_dgPoints tuple_homotopy_const
  isDiscreteLeftFibration_operationTuples isCoCartesianFibration_proj_of_liftsAlongOutputs
  hasPartitionExtensions_of_isCoCartesianFamily UnitPower.section_ UnitPower.section_comp_proj
  UnitPower.isCoCartesianEdge_section)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **Tuples lift backwards** along maps of operations that keep the labels of the output. -/
theorem liftsBackwardsAlong_operationTuples :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd) (operationTuples.toOperation X)
      (operationTuples.toAlgebras X) fun a => KeepsLabelsAt a.hom.post a.hom.map_root := by
  intro C θ hθ A γ hγ hA
  obtain ⟨τ, hτ₁, hτ⟩ := exists_tuple_lift θ hθ γ hγ
  refine ⟨τ, hτ₁, tuple_homotopy_const ?_ (by rw [ι₁_comp_assoc, hτ₁]), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hτ, lift_fst]
      exact hA
    · simp only [Category.assoc, hτ, lift_snd, whiskerRight_fst_assoc]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hτ).trans (lift_fst _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hτ).trans (lift_snd _ _))

/-- The dg points of tuples depend only on the output. -/
theorem liftsAlongOutputs_tuplePoints :
    LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
      (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X)
      (pullback.snd (operationTuples.toAlgebras X) (toAnimated k)) :=
  fun _ θ hθ => LiftsBackwardsAlong.pullback (liftsBackwardsAlong_operationTuples X) _ θ fun c =>
    keepsLabelsAt_of_eq_eqToHom (hθ c).choose_spec _

/-- The dg points of tuples form a left fibration over operations and dg algebras. -/
theorem leftFibrations_tuplePoints :
    leftFibrations (lift
      (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X)
      (pullback.snd (operationTuples.toAlgebras X) (toAnimated k))) :=
  leftFibrations_lift_dgPoints (operationTuples X).hom (toAnimated k)
    (isDiscreteLeftFibration_operationTuples X).leftFibrations

variable [CharZero k]

/-- The sheaves on tuples, over colours of both kinds. -/
abbrev tupleFamily : SSet.{u + 1} :=
  sheafFamily (operationTuples.toOperation X) (operationTuples.toAlgebras X)

/-- They lie over the operators. -/
abbrev tupleFamily.proj : tupleFamily X ⟶ nerve FactorisationOperad.{u + 1} :=
  sheafFamily.proj _ _

/-- **The sheaves on tuples form a coCartesian fibration** over the operators. -/
theorem isCoCartesianFibration_tupleFamily : IsCoCartesianFibration (tupleFamily.proj X) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs (leftFibrations_tuplePoints X)
    (liftsAlongOutputs_tuplePoints X) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)

/-- The structure sheaves on tuples. -/
def unitTuples : nerve FactorisationOperad.{u + 1} ⟶ tupleFamily X :=
  sectionFamilyOf _ _ (UnitPower.section_ k) (UnitPower.section_comp_proj k)
    fun e => UnitPower.isCoCartesianEdge_section e

/-- They lie over the tuples. -/
theorem unitTuples_proj : unitTuples X ≫ tupleFamily.proj X = 𝟙 _ :=
  rfl

/-- Along every operation they are carried to each other. -/
theorem isCoCartesianEdge_unitTuples (e : (nerve FactorisationOperad.{u + 1}) _⦋1⦌) :
    IsCoCartesianEdge (tupleFamily.proj X) ((unitTuples X).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_sectionFamilyOf _ _ _ _ _ (leftFibrations_tuplePoints X)
    (liftsAlongOutputs_tuplePoints X) hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm) e

end SatakeTheory

end
