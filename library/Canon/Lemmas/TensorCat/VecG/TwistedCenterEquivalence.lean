/-
The Drinfeld centre of twisted graded vector spaces as graded vector spaces.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.TwistedCenterLift

/-!
# The Drinfeld centre of twisted graded vector spaces as graded vector spaces

Let `k` be an algebraically closed field, `G` a finite commutative group whose order is not
zero in `k`, with a 3-cocycle `ωG`, and `σ` a twisted pairing for a homomorphism `φ : H →* G`
from a finite commutative group (`TensorCat.VecG.IsTwistedPairing`). If an element of `H` is
determined by its image and its scalars, and `H` has at least as many elements as the square
of the order of `G`, then the functor `TensorCat.VecG.twistedCenterLift` is a braided
equivalence from the `H`-graded vector spaces, with the braiding scalars
`c x y = σ x (φ y)`, to the Drinfeld centre of the `G`-graded vector spaces
(`TensorCat.VecG.isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing`): it is fully
faithful, and the centre, of Frobenius–Perron dimension the square of the order of `G`, has no
room for a class of simple objects outside its image.
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

/-- **The Drinfeld centre of twisted graded vector spaces is pointed when it has enough
invertible objects.** Over an algebraically closed field, a twisted pairing for a
homomorphism `φ : H →* G` of finite commutative groups that separates the elements of `H`,
with `H` of order at least the square of the order of `G`, gives a braided equivalence from
the `H`-graded vector spaces with the abelian 3-cocycle of the pairing to the Drinfeld centre
of the `G`-graded vector spaces. -/
theorem isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing {k : Type u} [Field k]
    [IsAlgClosed k] {H : Type v₁} [CommGroup H] [Finite H] {G : Type v₂} [CommGroup G]
    [Fintype G] {ωH : mulCocycles₃ H kˣ} {ωG : mulCocycles₃ G kˣ} (φ : CocycleHom ωH ωG)
    {σ : H → G → kˣ} (hσ : IsTwistedPairing φ σ) (hG : (Fintype.card G : k) ≠ 0)
    (hsep : ∀ x y : H, φ.toMonoidHom x = φ.toMonoidHom y → (∀ u : G, σ x u = σ y u) → x = y)
    (hcard : Nat.card G ^ 2 ≤ Nat.card H) :
    IsBraidedEquivalent k (VecG k (mulAbelianCocycles₃.toCocycle hσ.abelianCocycle))
      (DrinfeldCenter (VecG k ωG)) := by
  have hZ : IsFusion k (DrinfeldCenter (VecG k ωG)) := isFusion_drinfeldCenter hG
  have hfull : (twistedCenterLift φ hσ).Full := twistedCenterLift_full φ hσ hsep
  have hess : (twistedCenterLift φ hσ).EssSurj := by
    refine essSurj_of_FPdimCat_le_rank k _ ?_
    rw [DrinfeldCenter.FPdimCat_eq_sq k, FPdimCat_eq, rank_eq]
    exact_mod_cast hcard
  have hE : (twistedCenterLift φ hσ).IsEquivalence := { }
  let _ : BraidedCategory (VecG k ωH) :=
    braidedOfScalars (fun x y => σ x (φ.toMonoidHom y)) hσ.isAbelianMulCocycle₃
  have key : IsBraidedEquivalent k (VecG k ωH) (DrinfeldCenter (VecG k ωG)) :=
    ⟨twistedCenterLift φ hσ,
      twistedCenterLiftBraided φ hσ (fun x y => σ x (φ.toMonoidHom y)) hσ.isAbelianMulCocycle₃
        (fun _ _ => rfl),
      IsTensorFunctor.of_isEquivalence _, hE⟩
  exact key

end VecG

end TensorCat
