import Canon.Lemmas.MainEquivalence.Reducible.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductData

/-!
# Fully faithful left adjoints for products of groups

The left adjoint of every Langlands functor of a product of two reductive groups is fully faithful
if those of the factors are.

## Main results

* `SatakeTheory.MainEquivalence.HasInvertibleUnits.of_isProduct`
-/

universe u

open CategoryTheory AlgebraicGeometry LanglandsTheory LanglandsStatement HopfAlgebra TensorProduct
open _root_.MainEquivalence (isReductive_tensorProduct)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The unit of a Langlands functor and its left adjoint, if all units are invertible. -/
theorem HasInvertibleUnits.isIso_unit {H Hd Λ : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    (h : HasInvertibleUnits X P Pd) (D : LanglandsDatum X P Pd) : IsIso D.adj.unit :=
  h _ _ _ _ _ _ _ D.isLocallyFreeOfRank D.nonempty_iso D.isClassifyingStack D.isDetLine
    D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits D.hasLanglandsLaws _ D.adj

variable {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)] [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))]
  (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁) (h₁ : P₁.IsDual Pd₁)
  (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂) (h₂ : P₂.IsDual Pd₂)
  {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)}
  {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}
  (hQ : _root_.MainEquivalence.IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQd : _root_.MainEquivalence.IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)

include hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hQ hQd

/-- **The left adjoints of the Langlands functors of a product are fully faithful** if those of the
factors are. -/
theorem HasInvertibleUnits.of_isProduct (t₁ : HasInvertibleUnits X P₁ Pd₁)
    (t₂ : HasInvertibleUnits X P₂ Pd₂) : HasInvertibleUnits X Q Qd := by
  intro θ BG η L S coeff c hθ hθ₂ hη hL hS hcoeff hc hcL e adj
  let D : LanglandsDatum X Q Qd := ⟨θ, BG, η, L, S, coeff, c, e, hθ, hθ₂, hη, hL, hS, hcoeff, hc,
    hcL, adj⟩
  obtain ⟨D₁, D₂, -, E, -⟩ := exists_productCoefficients hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hQ hQd D
  have := t₁.isIso_unit D₁
  have := t₂.isIso_unit D₂
  obtain ⟨t⟩ := D.nonempty_comp_functor_iso (isReductive_tensorProduct hG₁ hG₂).1
    (isReductive_tensorProduct hGd₁ hGd₂).1
  exact E.isIso_unit hGd₁ hGd₂ (bijective_pointsPair_tensor Hd₂) t

end SatakeTheory.MainEquivalence

end
