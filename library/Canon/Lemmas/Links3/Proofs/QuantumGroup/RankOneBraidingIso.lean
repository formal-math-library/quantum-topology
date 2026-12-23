/-
The braiding isomorphism of modules of quantum `sl₂` is the official braiding.
-/
import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Braided

/-!
# The braiding isomorphism of modules of quantum `sl₂`

The proofs braid two modules of type one of quantum `sl₂` at a parameter `ζ = s ^ 2` by the
isomorphism `Canon.LusztigSpecialisation.rMatrixBraidingIso`.  It is the official braiding
`QuantumGroup.RestrictedUq.braiding` of type `A₁` at the root `s` of the parameter, written along
the only reduced word of the longest element.
-/

noncomputable section

namespace Published3.Links.RankOneBraidingIso

open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation QuantumGroup QuantumGroup.RestrictedUq
open CategoryTheory MonoidalCategory TensorProduct

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] {s : kˣ}
  {X Y : FinDimModule k (LusztigSpecialisation (CartanDatum.typeA 1).toOther
    (s ^ (CartanDatum.typeA 1).index))}

/-- **The braiding isomorphism** of two modules of type one is the official braiding.  The official
parameter `s ^ D` is `ζ = s ^ 2`, as the Cartan matrix of type `A₁` has determinant `D = 2`. -/
theorem rMatrixBraidingIso_hom
    (hX : Canon.LusztigSpecialisation.IsTypeOne (CartanDatum.typeA 1).toOther
      (s ^ (CartanDatum.typeA 1).index) X)
    (hY : Canon.LusztigSpecialisation.IsTypeOne (CartanDatum.typeA 1).toOther
      (s ^ (CartanDatum.typeA 1).index) Y)
    (hs : s ^ 2 = s ^ (CartanDatum.typeA 1).index) :
    (rMatrixBraidingIso hX hY hs).hom.hom.hom.hom =
      braiding (CartanDatum.typeA 1) s (otherRep (CartanDatum.typeA 1) _ X)
        (otherRep (CartanDatum.typeA 1) _ Y) [0] := by
  have hr : s ^ ((CartanDatum.typeA 1).index / (CartanDatum.typeA 1).toOther.weightDenominator) =
      s := by
    rw [CartanDatum.index_typeA_one, show (CartanDatum.typeA 1).toOther.weightDenominator = 2 from
      Canon.NaturalModule.weightDenominator_A1]
    exact zpow_one s
  have h := isRMatrixCommutor_iff_eq_braiding (s := s) ⟨0, rfl⟩
    CartanDatum.isLongestWord_typeA_one X Y hX hY (c := rMatrixSwap hX hY s)
  rw [hr] at h
  exact h.1 (isRMatrixCommutor_rMatrixSwap hX hY hs)

end Published3.Links.RankOneBraidingIso

end
