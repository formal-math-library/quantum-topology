import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemPoints
import Canon.MainEquivalence.DoubledGroup
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# The swap

The dual group of a doubled group `M` of `G` maps to that of `G` in two ways.  Let `σ` be an
irreducible local system of the dual group of `G`.  The *swap* says that the values of `M` at the
local system `(σ, σ)` that come from the first map also come from the second one.

## Main definitions

* `MainEquivalence.DoubledGroup.HasSwap`: the swap.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry LanglandsStatement ClassicalLanglands
  DerivedGeometry.Prestack HopfAlgebra LanglandsSpectral LanglandsTheory SatakeTheory.MainEquivalence

namespace MainEquivalence.DoubledGroup

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P' : Pinning k H' Λ'} {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}

/-- **The swap**: the values of `M` at the local systems `(σ, σ)`, `σ` irreducible, that come from
the first factor also come from the second one. -/
def HasSwap (M : DoubledGroup Z P Pd P' Pd') (D : LanglandsDatum X P Pd)
    (D' : LanglandsDatum X P' Pd')
    (f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj) : Prop :=
  ∀ (q₁ q₂ : D'.BG ⟶ D.BG) (d : D.BG ⟶ D'.BG), IsInducedClassifyingMap M.fst D'.η D.η q₁ →
    IsInducedClassifyingMap M.snd D'.η D.η q₂ → IsInducedClassifyingMap M.diagonal D.η D'.η d →
    ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k A.toBunPoint.algebra) → A.IsIrreducible →
    ∀ W, IsPointSheaf D'.LS ((Hom.points (localSystemsMap X d)).app _ (localSystemPoint f A).pt) W →
    ∀ (i : ℤ) (x : D'.Value W i), LanglandsDatum.ComesFrom (localSystemsMap X q₁) x →
      LanglandsDatum.ComesFrom (localSystemsMap X q₂) x

end MainEquivalence.DoubledGroup

end
