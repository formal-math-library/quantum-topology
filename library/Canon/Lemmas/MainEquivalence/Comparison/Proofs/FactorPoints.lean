import Canon.Lemmas.LanglandsTheory.Tori.Proofs.LocalSystemsProduct
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ValueLines

/-!
# Values at local systems of a product of groups

The values at a local system of a product of two groups contain the products of the values at its
components.  If the left adjoint of the Langlands functor of the second group is fully faithful,
then they contain the values at the first component.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.exists_values`
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.exists_values_of_isIso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor
open InfinityCat (IsStronglyInitial)
open LanglandsTheory LanglandsSpectral

namespace SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (F : FactorFunctors π₁ π₂ D D₁ D₂)
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
  (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
  (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k Hd R =>
    (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))
  {y : D.LS.points _⦋0⦌} (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves}
  (hN : IsPointSheaf D.LS y N) {N₁ : D₁.Sheaves}
  (hN₁ : IsPointSheaf D₁.LS ((Hom.points (localSystemsMap X F.q₁)).app _ y) N₁) {N₂ : D₂.Sheaves}
  (hN₂ : IsPointSheaf D₂.LS ((Hom.points (localSystemsMap X F.q₂)).app _ y) N₂)

include hG hGd hG₁ hGd₁ hG₂ hGd₂ hπ hy hN hN₁ hN₂

/-- **Products of values at the components of a local system** are independent.  Products with
sections of the second factor come from the first factor, and values that come from the second
factor are sums of products with constants of the first. -/
theorem exists_values :
    ∃ τ : ∀ i j m, i + j = m → D₁.Value N₁ i →ₗ[k] D₂.Value N₂ j →ₗ[k] D.Value N m,
      (∀ m, Function.Injective (DirectSum.toModule k {p : ℤ × ℤ // p.1 + p.2 = m} (D.Value N m)
        fun p => TensorProduct.lift (τ p.1.1 p.1.2 m p.2))) ∧
      (∀ m a v, ComesFrom (localSystemsMap X F.q₁) (τ m 0 m (add_zero m) a (ofSection v))) ∧
      ∀ m x, ComesFrom (localSystemsMap X F.q₂) x →
        x ∈ Submodule.span k {y | ∃ i j h, ∃ a ∈ D₁.constants N₁ i, ∃ b, y = τ i j m h a b} := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  obtain ⟨V⟩ := F.nonempty_valueProducts hG hGd hG₁ hGd₁ hG₂ hGd₂ (C := D.vacuumFunctor hG)
    (C₂ := D₂.vacuumFunctor hG₂) F.iso₂ (isCoCartesianFamily_moduleFamilyProj k)
  exact exists_values_of_valueProducts V
    (isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack)
    (isEquivalence_underlyingPullback_lift_localSystemsMap X D.isClassifyingStack
      D₂.isClassifyingStack D₁.isClassifyingStack (fun R => Prod.swap_bijective.comp (hπ R))
      F.isInduced₂ F.isInduced₁) hy hN hN₁ hN₂

/-- **The values at the first component of a local system** lie in its values, if the left adjoint
for the second factor is fully faithful. -/
theorem exists_values_of_isIso [IsIso D₂.adj.unit] :
    ∃ φ : ∀ m, D₁.Value N₁ m →ₗ[k] D.Value N m, (∀ m, Function.Injective (φ m)) ∧
      ∀ {Y : Prestack k} (q' : D₁.LS ⟶ Y) m a, ComesFrom q' a ↔
        ComesFrom (localSystemsMap X F.q₁ ≫ q') (φ m a) := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  obtain ⟨V⟩ := F.nonempty_valueProducts hG hGd hG₁ hGd₁ hG₂ hGd₂ (C := D.vacuumFunctor hG)
    (C₂ := D₂.vacuumFunctor hG₂) F.iso₂ (isCoCartesianFamily_moduleFamilyProj k)
  obtain ⟨v, hv, hb, h₀⟩ := exists_ofSection_ne_zero hG₂ hGd₂ D₂ (by
    have h := congrArg (fun g => g.app (Opposite.op ⦋0⦌) y)
      (Hom.points_proj (localSystemsMap X F.q₂))
    exact (congrArg IsStronglyInitial h).mpr hy) hN₂
  exact exists_values_of_line V
    (isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack)
    (isEquivalence_underlyingPullback_lift_localSystemsMap X D.isClassifyingStack
      D₂.isClassifyingStack D₁.isClassifyingStack (fun R => Prod.swap_bijective.comp (hπ R))
      F.isInduced₂ F.isInduced₁) hy hN hN₁ hN₂ hv hb h₀

end SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

end
