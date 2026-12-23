import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorFunctors

/-!
# Coefficients in the two factors of a product, for an isomorphic group

Let a group be isomorphic to a product of two groups, by an isomorphism that goes with the Langlands
functors.  Then the coefficients in the two factors are functors of half-twisted crystals for this
group, too.

## Main definitions

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.precomp`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsTheory LanglandsSpectral HopfAlgebra SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

section Squares

variable {A A' B B' C C' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
  [Category* C] [Category* C'] {κ : A ⥤ A'} {c : A ⥤ B} {c' : A' ⥤ B'} {q : B ⥤ B'} {κ₁ : A' ⥤ C}
  {c₁ : C ⥤ C'} {R : B' ⥤ C'}

/-- Two squares of functors side by side. -/
def pastedIso (i : κ ⋙ c' ≅ c ⋙ q) (j : κ₁ ⋙ c₁ ≅ c' ⋙ R) : (κ ⋙ κ₁) ⋙ c₁ ≅ c ⋙ q ⋙ R :=
  Functor.isoWhiskerLeft κ j ≪≫ Functor.isoWhiskerRight i R

/-- An equivalence and its inverse cancel between two functors. -/
def cancelledIso (κ : A ⥤ A') [κ.IsEquivalence] {l : C ⥤ A'} {κ₂ : A' ⥤ B} {F : C ⥤ B}
    (i : l ⋙ κ₂ ≅ F) : (l ⋙ κ.inv) ⋙ κ ⋙ κ₂ ≅ F :=
  Functor.isoWhiskerLeft l (Functor.isoWhiskerRight κ.asEquivalence.counitIso κ₂) ≪≫ i

end Squares

namespace LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

variable {H' Hd' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] [CommRing Hd']
  [HopfAlgebra k Hd'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {P' : Pinning k H' Λ'} {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {π₁ : Hd₁ →ₐc[k] Hd'} {π₂ : Hd₂ →ₐc[k] Hd'} {D : LanglandsDatum X P Pd}
  {D' : LanglandsDatum X P' Pd'} {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}

/-- Coefficients in the two factors of a product, for an isomorphic group. -/
def FactorFunctors.precomp (F : FactorFunctors π₁ π₂ D' D₁ D₂) {φ : Hd' →ₐc[k] Hd}
    {r : D.BG ⟶ D'.BG} (hr : IsInducedClassifyingMap φ D.η D'.η r) {q : D.Sheaves ⥤ D'.Sheaves}
    (adj : hoPull (localSystemsMap X r) ⊣ q) (κ : D.Crystals ⥤ D'.Crystals) [κ.IsEquivalence]
    (i : κ ⋙ D'.functor ≅ D.functor ⋙ q) :
    FactorFunctors (φ.comp π₁) (φ.comp π₂) D D₁ D₂ where
  q₁ := r ≫ F.q₁
  q₂ := r ≫ F.q₂
  R₁ := q ⋙ F.R₁
  R₂ := q ⋙ F.R₂
  l := F.l ⋙ κ.inv
  κ₁ := κ ⋙ F.κ₁
  κ₂ := κ ⋙ F.κ₂
  w := F.w
  isInduced₁ := Tori.isInducedClassifyingMap_comp hr F.isInduced₁
  isInduced₂ := Tori.isInducedClassifyingMap_comp hr F.isInduced₂
  adj₁ := (F.adj₁.comp adj).ofNatIsoLeft (hoPullComp (localSystemsMap_comp X r F.q₁).symm)
  adj₂ := (F.adj₂.comp adj).ofNatIsoLeft (hoPullComp (localSystemsMap_comp X r F.q₂).symm)
  adj := F.adj.comp κ.asEquivalence.symm.toAdjunction
  iso₁ := pastedIso i F.iso₁
  iso₂ := pastedIso i F.iso₂
  adjW := F.adjW
  iso := cancelledIso κ F.iso

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
