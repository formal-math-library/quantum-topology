import Canon.Lemmas.MainEquivalence.AffineQuotient.GeneralLinearPairs
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DiagonalQuotient
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.PairsOfPaths
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.QuotientBaseChange

/-!
# Isomorphisms of vector bundles of torsors

A representation of `H` on `k ^ n` makes each torsor of `H` a vector bundle.  Pairs of torsors with
an isomorphism of their bundles are the quotient stack of `GL_n`, with `H × H` acting from the two
sides.

## Main results

* `MainEquivalence.IsTwoSidedMap.exists_isAffineQuotient_fibreProduct`: for any homomorphism.
* `MainEquivalence.exists_isAffineQuotient_fibreProduct`: for representations.
-/

universe u

open CategoryTheory DerivedGeometry FDComod HopfAlgebra InfinityCat SatakeTheory
open DerivedGeometry.Prestack SatakeTheory.DerivedFoundations
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] {C : Type u} [CommRing C] [HopfAlgebra k C]
  {φ : C →ₐc[k] H} {BG L : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηL : classifyingPoints k C ⟶ L.obj} {V : BG ⟶ L}

/-- **Pairs of torsors with an isomorphism of the induced torsors** are the quotient of the group
that acts on these by the two copies of `H`. -/
theorem IsTwoSidedMap.exists_isAffineQuotient_fibreProduct [Algebra.FiniteType k C]
    {c₀ : AffineCoaction k (C ⊗[k] C) R} {α : C →ₐ[k] R} (hα : IsTwoSidedMap c₀ α)
    (hbij : Function.Bijective α) {c : AffineCoaction k (H ⊗[k] H) R}
    (hc : c.coact = (Algebra.TensorProduct.map (Bialgebra.TensorProduct.map φ φ : C ⊗[k] C →ₐ[k]
      H ⊗[k] H) (.id k R)).comp c₀.coact) (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k C ηL) (hV : IsInducedClassifyingMap φ η ηL V) :
    ∃ ζ, IsAffineQuotient (productClassifyingMap η η) c ζ
      (prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V)) := by
  have {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
      Algebra.FiniteType k (A ⊗[k] A) := .trans (S := A) inferInstance inferInstance
  obtain ⟨ζ₀, h₀⟩ := hα.exists_isAffineQuotient hηL hbij
  obtain ⟨p, sq⟩ := exists_isPullback_fibreProduct V V
  exact h₀.exists_of_isPullback (isClassifyingStack_productClassifyingMap hηL hηL)
    (isClassifyingStack_productClassifyingMap hη hη) (isInducedClassifyingMap_prodMap hV)
    (a := .id k R) Function.bijective_id ((AlgHom.comp_id _).trans hc) sq

/-- **Pairs of torsors with an isomorphism of the vector bundles** of a representation are the
quotient stack of `GL_n`. -/
theorem exists_isAffineQuotient_fibreProduct {n : ℕ} {u : Fin n → Fin n → C}
    (hu : IsGeneralLinear (k := k) u) {v : Fin n → Fin n → H} (hv : IsComatrix (k := k) v)
    (hφ : ∀ i j, φ (u i j) = v i j) (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k C ηL) (hV : IsInducedClassifyingMap φ η ηL V) :
    ∃ ζ, IsAffineQuotient (productClassifyingMap η η)
      (generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
        (hv.map (i := includeRightBialgHom k H H))) ζ
      (prod.lift (fibreProduct.fst V V) (fibreProduct.snd V V)) := by
  obtain ⟨α, hbij, hα⟩ := hu.exists_isTwoSidedMap
  have : Algebra.FiniteType k C := .equiv (.trans (S := MvPolynomial (Fin n × Fin n) k)
    inferInstance (IsLocalization.finiteType_of_monoid_fg
      (.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det) _)) (AlgEquiv.ofBijective α hbij).symm
  exact hα.exists_isAffineQuotient_fibreProduct hbij (generalLinearCoaction_coact_eq _ _ _ _
    (Bialgebra.TensorProduct.map φ φ) (fun i j => hφ i j ▸ congrArg (φ (u i j) ⊗ₜ[k] ·) (map_one φ))
      fun i j => hφ i j ▸ congrArg (· ⊗ₜ[k] φ (u i j)) (map_one φ)) hη hηL hV

end MainEquivalence
