/-
Unions of surfaces with rims on chains.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.ShiftPairing
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Parts

/-!
# Chains on sieves

The chains on a sieve of an enriched category are a contravariant dg functor on the category of
chains.  Unions of morphisms pair the chains on two sieves.  Maps of enriched categories that are
quasi-isomorphisms on chains are quasi-isomorphisms on the chains on sieves.

## Main definitions

* `StatementNotions.OpenModuli.OrientedCategory.Sieve.chains`: the chains on a sieve.
* `StatementNotions.OpenModuli.OrientedCategory.Sieve.pairing`: the union of chains.
* `StatementNotions.OpenModuli.OrientedCategory.Sieve.map`: the map of chains.
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.DerivedExtension
open DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedCategory

open OrientedSimplicialSet

variable {L : Type u} {S T : OrientedCategory L} {β β' : OpenBoundary L}

variable (K : Type u) [Field K] (d : ℤ)

/-- The chains on a sieve as a contravariant dg functor. -/
abbrev Sieve.chains (I : S.Sieve β) : ContravariantFunctor.{u, u, u, u} K (ChainCategory S K d) :=
  (I.summand (.id K _)).functor

variable {K d}

theorem homPairing_mul (a a' b b' : ChainCategory S K d) (x : a ⟶ b) (x' : a' ⟶ b') :
    (homPairing (idSplitting K _) b b').mul a a' x x' = (S.union a.boundary b.boundary a'.boundary
      b'.boundary).cross K d x x' :=
  Category.id_comp (tensorHom (R := K) x x')

/-- The union of chains on two sieves consists of chains on the third. -/
theorem Sieve.proj_mul {I : S.Sieve β} {I' : S.Sieve β'} {I'' : S.Sieve (β.union β')}
    (h : I.HasUnions I' I'') (a a' : ChainCategory S K d)
    (x : (homFunctor (.id K (ChainCategory S K d)) ⟨β⟩).obj a)
    (x' : (homFunctor (.id K (ChainCategory S K d)) ⟨β'⟩).obj a') :
    (I''.summand (.id K _)).proj _ ((homPairing (idSplitting K _) (⟨β⟩ : ChainCategory S K d)
        ⟨β'⟩).mul a a' ((I.summand (.id K _)).proj a x) ((I'.summand (.id K _)).proj a' x')) =
      (homPairing (idSplitting K _) (⟨β⟩ : ChainCategory S K d) ⟨β'⟩).mul a a'
        ((I.summand (.id K _)).proj a x) ((I'.summand (.id K _)).proj a' x') := by
  have e := homPairing_mul a a' ⟨β⟩ ⟨β'⟩ ((I.part a.boundary).proj K d x)
    ((I'.part a'.boundary).proj K d x')
  exact (congrArg _ e).trans (((I.part a.boundary).proj_cross (I'.part a'.boundary)
    (I''.part (a.boundary.union a'.boundary)) _ (fun _ _ => h) x x').trans e.symm)

/-- The union of chains on two sieves. -/
def Sieve.pairing {I : S.Sieve β} {I' : S.Sieve β'} {I'' : S.Sieve (β.union β')}
    (h : I.HasUnions I' I'') : Pairing (I.chains K d) (I'.chains K d) (I''.chains K d) :=
  Summand.pairing _ _ _ (homPairing (idSplitting K _) (⟨β⟩ : ChainCategory S K d) ⟨β'⟩)
    (Sieve.proj_mul h)

variable (F : S.Hom T) {I : S.Sieve β} {J : T.Sieve β}

/-- The map of the chains on sieves that a map of enriched categories respects. -/
def Sieve.map (h : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β).simplices _⦋n⦌),
      (J.part α).mem ((F.map α β).toFun n σ) ↔ (I.part α).mem σ) :
    ContravariantFunctor.Hom (I.chains K d) (precomp (F.chainFunctor K d) (J.chains K d)) :=
  Summand.map _ _ (homTransformation (F.chainFunctor K d) ⟨β⟩) fun a x =>
    (I.part a.boundary).proj_mapChains (J.part a.boundary) _ h x

/-- Quasi-isomorphisms on chains are quasi-isomorphisms on the chains on sieves. -/
theorem Sieve.isHomologyIso_map (hF : IsQuasiFullyFaithful (F.chainFunctor K d))
    (h : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β).simplices _⦋n⦌),
      (J.part α).mem ((F.map α β).toFun n σ) ↔ (I.part α).mem σ) (a : ChainCategory S K d) :
    IsHomologyIso ((I.chains K d).d a) ((J.chains K d).d ((F.chainFunctor K d).obj a))
      ((Sieve.map F h).app a) :=
  Summand.isHomologyIso_map _ _ (fun a x => (I.part a.boundary).proj_mapChains
    (J.part a.boundary) _ h x) (hF a ⟨β⟩)

/-- The maps of chains respect unions. -/
theorem Sieve.map_pairing {I' : S.Sieve β'} {I'' : S.Sieve (β.union β')} {J' : T.Sieve β'}
    {J'' : T.Sieve (β.union β')} (hI : I.HasUnions I' I'') (hJ : J.HasUnions J' J'')
    (h : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β).simplices _⦋n⦌),
      (J.part α).mem ((F.map α β).toFun n σ) ↔ (I.part α).mem σ)
    (h' : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α β').simplices _⦋n⦌),
      (J'.part α).mem ((F.map α β').toFun n σ) ↔ (I'.part α).mem σ)
    (h'' : ∀ {α : OpenBoundary L} {n : ℕ} (σ : (S.hom α (β.union β')).simplices _⦋n⦌),
      (J''.part α).mem ((F.map α (β.union β')).toFun n σ) ↔ (I''.part α).mem σ)
    (a a' : ChainCategory S K d) (x : (I.chains K d).obj a) (x' : (I'.chains K d).obj a') :
    (Sieve.map F h'').app (tensorObj a a') ((Sieve.pairing hI).mul a a' x x') =
      (J''.chains K d).act ((F.splitting (K := K) (d := d)).ν a a') ((Sieve.pairing hJ).mul
        ((F.chainFunctor K d).obj a) ((F.chainFunctor K d).obj a') ((Sieve.map F h).app a x)
          ((Sieve.map F h').app a' x')) := by
  refine Eq.trans (Subtype.ext ?_) ((J''.chains K d).act_id _).symm
  exact (congrArg ((F.map _ _).mapChains K d) (homPairing_mul a a' ⟨β⟩ ⟨β'⟩ x.1 x'.1)).trans
    ((Hom.mapChains_cross _ _ _ _ _ F.map_union x.1 x'.1).trans (homPairing_mul
      ((F.chainFunctor K d).obj a) ((F.chainFunctor K d).obj a') ⟨β⟩ ⟨β'⟩ _ _).symm)

end StatementNotions.OpenModuli.OrientedCategory
