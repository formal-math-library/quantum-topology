/-
The centre of the right modules over a connected étale algebra as a braided Deligne product.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.Condensation.LocalModRev
import Canon.TensorCat.RightModule.Monoidal

/-!
# The centre of the right modules over a connected étale algebra

The category `ProjMod A` moves the algebra by inverse braidings, so the factorization of its
centre is applied to the category with the reverse braiding and carried to the right modules
along a tensor equivalence, and to the local modules along a braided equivalence.

* `TensorCat.isCondensable_revBraided`: a condensable algebra is one for the reverse braiding.
* `TensorCat.exists_centreDecomposition_of_isTensorEquivalent`: the braided decomposition of the
  centre, given the tensor equivalence.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

open RevBraided

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A condensable algebra is condensable for the reverse braiding. -/
theorem isCondensable_revBraided (hA : IsCondensable k A) : IsCondensable k (of A) :=
  ⟨inferInstance, hA.2.1, hA.2.2⟩

/-- **The centre of the right modules is the braided product of the category and the reverse of
the local modules**, given that the right modules are tensor equivalent to the retracts of free
modules over the reverse braiding. -/
theorem exists_centreDecomposition_of_isTensorEquivalent (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable k A)
    (hR : IsTensorEquivalent k (ProjMod (of A)) (RightMod A))
    [Preadditive (DrinfeldCenter (RightMod A))] [Linear k (DrinfeldCenter (RightMod A))]
    (hI : DrinfeldCenter.IsInherited k (RightMod A)) :
    ∃ (T : C × LocalMod A ⥤ DrinfeldCenter (RightMod A)) (_ : T.Monoidal),
      IsDeligneProduct k T ∧
        @IsProdBraided C _ _ _ (LocalMod A) _ _ (reverseBraiding (LocalMod A))
          (DrinfeldCenter (RightMod A)) _ _ (reverseBraiding (DrinfeldCenter (RightMod A))) T _ := by
  have hA' := isCondensable_revBraided k A hA
  have hM' : HasTrivialMugerCenter (RevBraided C) := RevBraided.hasTrivialMugerCenter_iff.mpr hM
  have hs : IsSeparableAlgebra (of A) := hA'.2.1
  have hD := LocalMod.isDeligneProduct_central_prod_centerLift k hM' hA'
  have hB := LocalMod.isProdBraided_central_prod_centerLift (A := of A) hs
  have hZ := DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
    (DrinfeldCenter.isInherited k _) hI hR
  have hloc : @IsBraidedEquivalent k _ (LocalMod A) _ _ _ _ (LocalMod (of A)) _ _ _ _
      inferInstance (reverseBraiding _) :=
    (IsBraidedEquivalent.reverse (LocalMod.isBraidedEquivalent_toRev (A := A) k) :)
  let _ : BraidedCategory (LocalMod (of A)) := reverseBraiding _
  obtain ⟨T, hTm, hT, hTb⟩ :=
    exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k
      (C := RevBraided C) (D := LocalMod A) hD hB (IsBraidedEquivalent.refl _ _) hloc hZ
  exact ⟨T, hTm, hT, hTb.reverse⟩

end TensorCat
