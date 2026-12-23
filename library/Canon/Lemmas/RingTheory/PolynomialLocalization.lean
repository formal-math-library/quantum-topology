/-
Principal opens of affine spaces over a field.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Regular
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.TensorRings

/-!
# Algebras that are principal localisations of polynomial rings

An algebra that is a localisation at one element of a polynomial ring in `d` variables over a
field has all its modules of projective dimension at most `d`.  Such algebras are closed under
tensor products, the numbers of variables adding, so this bound is available on every product of
intersections of charts of iterated bundles of lines.

## Main results

* `Algebra.IsPolynomialLocalization.tensor`
* `Algebra.IsPolynomialLocalization.hasProjectiveDimensionLE`
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Algebra

variable (k R : Type) [CommRing k] [CommRing R] [Algebra k R]

/-- `R` is the localisation at one element of the polynomial ring in `d` variables over `k`. -/
def IsPolynomialLocalization (d : ℕ) : Prop :=
  ∃ g : MvPolynomial (Fin d) k, Nonempty (Localization.Away g ≃ₐ[k] R)

namespace IsPolynomialLocalization

variable {k R} {S : Type} [CommRing S] [Algebra k S] {d e : ℕ}

/-- The property passes along isomorphisms. -/
theorem of_algEquiv (h : IsPolynomialLocalization k R d) (f : R ≃ₐ[k] S) :
    IsPolynomialLocalization k S d := by
  obtain ⟨g, ⟨u⟩⟩ := h
  exact ⟨g, ⟨u.trans f⟩⟩

/-- An algebra isomorphic to a localisation at one element of an algebra isomorphic to a
polynomial ring has the property. -/
theorem of_away {Q : Type} [CommRing Q] [Algebra k Q] (u : Q ≃ₐ[k] MvPolynomial (Fin d) k) (g : Q)
    [Algebra Q R] [IsScalarTower k Q R] [IsLocalization.Away g R] :
    IsPolynomialLocalization k R d :=
  ⟨u g, ⟨(IsLocalization.algEquivOfAlgEquiv (A := k) R (Localization.Away (u g)) u
    (M := Submonoid.powers g) (T := Submonoid.powers (u g))
    (Submonoid.map_powers _ _)).symm⟩⟩

/-- The scalars are such an algebra, in no variables. -/
theorem self : IsPolynomialLocalization k k 0 :=
  have : IsLocalization.Away (1 : k) k :=
    IsLocalization.away_of_isUnit_of_bijective k isUnit_one Function.bijective_id
  of_away (R := k) (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm 1

/-- Tensor products of such algebras are such, the numbers of variables adding. -/
theorem tensor (h : IsPolynomialLocalization k R d) (h' : IsPolynomialLocalization k S e) :
    IsPolynomialLocalization k (R ⊗[k] S) (d + e) := by
  obtain ⟨g, ⟨u⟩⟩ := h
  obtain ⟨g', ⟨u'⟩⟩ := h'
  let φ := IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (Localization.Away g)
  let ψ := IsScalarTower.toAlgHom k (MvPolynomial (Fin e) k) (Localization.Away g')
  let := (Algebra.TensorProduct.map φ ψ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k ⊗[k] MvPolynomial (Fin e) k)
      (Localization.Away g ⊗[k] Localization.Away g') :=
    IsScalarTower.of_algHom (Algebra.TensorProduct.map φ ψ)
  have : IsLocalization.Away (g ⊗ₜ[k] g') (Localization.Away g ⊗[k] Localization.Away g') :=
    Algebra.TensorProduct.isLocalizationAway_map φ ψ _ _
      (@IsLocalization'.mk _ _ _ _ _ φ.toRingHom.toAlgebra
        (inferInstance : IsLocalization.Away g (Localization.Away g)).1)
      (@IsLocalization'.mk _ _ _ _ _ ψ.toRingHom.toAlgebra
        (inferInstance : IsLocalization.Away g' (Localization.Away g')).1)
  exact (of_away ((MvPolynomial.tensorEquivSum k _ _ k).trans
    (MvPolynomial.renameEquiv k finSumFinEquiv)) (g ⊗ₜ[k] g')).of_algEquiv
      (Algebra.TensorProduct.congr u u')

/-- Over a field all modules over such an algebra have projective dimension at most `d`. -/
theorem hasProjectiveDimensionLE {k R : Type} [Field k] [CommRing R] [Algebra k R] {d : ℕ}
    (h : IsPolynomialLocalization k R d) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  obtain ⟨g, ⟨u⟩⟩ := h
  exact ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{0, 0} u.toRingEquiv
    (ModuleCat.forall_hasProjectiveDimensionLE_localization _
      (MvPolynomial.hasProjectiveDimensionLE.{0, 0} k d)) M

end IsPolynomialLocalization

end Algebra
