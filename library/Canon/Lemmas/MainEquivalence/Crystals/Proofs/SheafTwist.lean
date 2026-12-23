import Canon.Lemmas.MainEquivalence.Crystals.TensorFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues

/-!
# Tensor products with a sheaf and values at dg points

The value of sheaves at a dg point is monoidal. So tensor products with a sheaf whose value there is
the algebra keep values.

## Main result

* `SatakeTheory.CoarseFunctor.nonempty_valueFunctor_iso_tensorClass`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
open LanglandsSpectral SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) {q : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Tensoring keeps values at dg points** where the value of the sheaf is the algebra. -/
theorem nonempty_valueFunctor_iso_tensorClass (hq : HasUnitValue hy (hoObj q)) :
    Nonempty (valueFunctor hy ≅ tensorClass (sheafClass q) ⋙ valueFunctor hy) := by
  have := quasicategory_dgAlgebra k
  have hY := (sheafTensor Y).isSymmetricMonoidal
  obtain ⟨K, _, ⟨κ⟩, ⟨ι⟩⟩ := exists_pointFunctor_iso hY hy
  let S := toSheafColours Y
  have : S.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  let κ' : evaluationColours hY y ⋙ K ≅ S.inv ⋙ valueFunctor hy := κ
  let ν : valueFunctor hy ≅ S ⋙ evaluationColours hY y ⋙ K :=
    Functor.isoWhiskerRight S.asEquivalence.unitIso (valueFunctor hy) ≪≫
      Functor.isoWhiskerLeft S κ'.symm
  obtain ⟨i⟩ := hq
  let j : 𝟙_ _ ≅ (evaluationColours hY y).obj (S.obj (hoObj q)) :=
    K.preimageIso (ι ≪≫ unitShiftZeroIso ≪≫ i.symm ≪≫ ν.app (hoObj q))
  obtain ⟨t⟩ := nonempty_tensorClass_comp_toColours_iso
    (hm := isCoCartesianFamily_moduleFamilyProj k) (S.obj (hoObj q)) (c := sheafClass q) rfl
  exact ⟨ν ≪≫ Functor.isoWhiskerLeft S (Functor.isoWhiskerRight (tensorLeftCompIso j) K).symm ≪≫
    Functor.isoWhiskerRight t.symm (evaluationColours hY y ⋙ K) ≪≫
      Functor.isoWhiskerLeft (tensorClass (sheafClass q)) ν.symm⟩

end SatakeTheory.CoarseFunctor

end
