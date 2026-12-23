/-
Chains on surfaces with rims in the categories between surfaces and filling systems.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.TorHomology
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Pairings
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Sieves
import Canon.Lemmas.StatementNotions.OpenModuli.Zigzag

/-!
# Surfaces with rims in the zigzag

The chains on surfaces with given rims, on such surfaces with chains of filling systems and on
chains of filling systems of such surfaces are quasi-isomorphic, compatibly with unions.

## Main results

* `StatementNotions.OpenModuli.OrientedCategory.Sieve.isHSplit_pairing_iff`
* `StatementNotions.OpenModuli.OrientedCategory.Sieve.hasTor_chains_iff`
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.DerivedExtension
open DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace OrientedCategory

variable {L : Type u} {S T : OrientedCategory L} {β β' : OpenBoundary L} {K : Type u} [Field K]
  [CharZero K] {d : ℤ} (F : S.Hom T)

/-- The pairing of chains on sieves is h-split in both of two categories that a quasi-isomorphism
joins or in none. -/
theorem Sieve.isHSplit_pairing_iff (hF : IsQuasiFullyFaithful (F.chainFunctor K d))
    {I : S.Sieve β} {I' : S.Sieve β'} {I'' : S.Sieve (β.union β')} {J : T.Sieve β} {J' : T.Sieve β'}
    {J'' : T.Sieve (β.union β')} (hI : I.HasUnions I' I'') (hJ : J.HasUnions J' J'')
    (h : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β).simplices _⦋n⦌),
      (J.part α).mem ((F.map α β).toFun n σ) ↔ (I.part α).mem σ)
    (h' : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β').simplices _⦋n⦌),
      (J'.part α).mem ((F.map α β').toFun n σ) ↔ (I'.part α).mem σ)
    (h'' : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α (β.union β')).simplices _⦋n⦌),
      (J''.part α).mem ((F.map α (β.union β')).toFun n σ) ↔ (I''.part α).mem σ) (k k' : ℤ) :
    ((Sieve.pairing (K := K) (d := d) hI).shift k k').IsHSplit ↔
      ((Sieve.pairing (K := K) (d := d) hJ).shift k k').IsHSplit :=
  Pairing.isHSplit_iff_of_functor F.splitting (barFlatResolution K _) F.surjective_obj hF
    (r := shiftOver (Sieve.map F h) k) (r' := shiftOver (Sieve.map F h') k')
    (r'' := shiftOver (Sieve.map F h'') (k + k'))
    (fun a => isHomologyIso_smul (Sieve.isHomologyIso_map F hF h a) k)
    (fun a => isHomologyIso_smul (Sieve.isHomologyIso_map F hF h' a) k')
    (fun a => isHomologyIso_smul (Sieve.isHomologyIso_map F hF h'' a) (k + k'))
    (Pairing.shift_comp F.splitting _ _ (Sieve.map_pairing F hI hJ h h' h'') k k')

/-- The derived tensor products of chains on sieves with field theories are the same in two
categories that a quasi-isomorphism joins. -/
theorem Sieve.hasTor_chains_iff (hF : IsQuasiFullyFaithful (F.chainFunctor K d))
    {I : S.Sieve β} {J : T.Sieve β}
    (h : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β).simplices _⦋n⦌),
      (J.part α).mem ((F.map α β).toFun n σ) ↔ (I.part α).mem σ)
    {Φ : LeftModule.{u, u, u, u} K (ChainCategory S K d)}
    {Ψ : LeftModule.{u, u, u, u} K (ChainCategory T K d)}
    {φ : Φ ⟶ (restrict (F.chainFunctor K d)).obj Ψ} (hφ : quasiIso φ) (k : ℤ)
    {H : ℤ → ModuleCat.{u} K} :
    HasTor (shiftFunctor (I.chains K d) k) Φ H ↔ HasTor (shiftFunctor (J.chains K d) k) Ψ H :=
  hasTor_iff_of_functor F.splitting (barFlatResolution K _) (barFlatResolution K _)
    F.surjective_obj hF (r := shiftOver (Sieve.map F h) k)
    (fun a => isHomologyIso_smul (Sieve.isHomologyIso_map F hF h a) k) hφ

end OrientedCategory

end StatementNotions.OpenModuli
