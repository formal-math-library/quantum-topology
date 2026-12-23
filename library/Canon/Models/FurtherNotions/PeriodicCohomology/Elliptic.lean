/-
Elliptic cohomology theories over algebras over the rational numbers.
-/
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup.Sanity
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.WeierstrassPoints
import Canon.Models.FurtherNotions.PeriodicCohomology.QuillenGroup
import Canon.Models.FurtherNotions.PeriodicCohomology.WeaklyPeriodic

/-!
# Elliptic cohomology over the rational numbers

Let `R` be an algebra over the rational numbers and `W` a Weierstrass curve over `R` with invertible
discriminant.  By the logarithm the formal group of `W` is additive, and so is the formal group of
periodic singular cohomology `∏ Hⁿ⁺²ᵏ(X; R)`.  So this theory is an elliptic cohomology theory for
the curve `W`.

## Main definitions

* `ComplementaryLemmas.PeriodicCohomology.ellipticTheory`.
-/

open CategoryTheory AlgebraicGeometry QuillenFormalGroupSanity

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

section Trivial

variable (R : Type) [CommRing R]

/-- The theory `∏ Hⁿ⁺²ᵏ(X; R)`. -/
abbrev periodicTheory : MultiplicativeCohomologyTheory.{0} :=
  (RingWeights.trivial R).theory

/-- The coefficient ring is `R`. -/
def coefficientEquiv : (periodicTheory R).coeff 0 ≃+* R :=
  .ofBijective (RingWeights.trivial R).coefficientHom
    ⟨(RingWeights.trivial R).coefficient_injective 0,
      fun r => (RingWeights.trivial R).exists_coefficient (n := 0) (k := 0) (by norm_num) r rfl⟩

/-- The group of degree `-2` of a point is free of rank one. -/
def lineEquiv : (periodicTheory R).self.coeff (-2) ≃ₗ[(periodicTheory R).coeff 0]
    (periodicTheory R).coeff 0 :=
  LinearEquiv.ofBijective
    { toFun l := (coefficientEquiv R).symm ((RingWeights.trivial R).lineValue l)
      map_add' l l' := by rw [map_add, map_add]
      map_smul' k l := (coefficientEquiv R).injective (by
        rw [RingEquiv.apply_symm_apply, RingHom.id_apply, smul_eq_mul, map_mul,
          RingEquiv.apply_symm_apply]
        exact (RingWeights.trivial R).lineValue_smul k l) } (by
    refine ⟨fun l l' h => ?_, fun k => ?_⟩
    · exact (RingWeights.trivial R).coefficient_injective (-2)
        ((coefficientEquiv R).symm.injective h)
    · obtain ⟨l, hl⟩ := (RingWeights.trivial R).exists_lineValue (s := coefficientEquiv R k) rfl
      exact ⟨l, (congrArg _ hl).trans ((coefficientEquiv R).symm_apply_apply k)⟩)

variable {R} in
/-- An algebra over the coefficient ring as an algebra over `R`. -/
def overRing (B : CommAlgCat.{0} ((periodicTheory R).coeff 0)) : CommAlgCat.{0} R :=
  (restrictCommAlg (coefficientEquiv R).toCommRingCatIso.inv).obj B

end Trivial

variable {R : Type} [CommRing R] [Algebra ℚ R] (W : WeierstrassCurve R) [W.IsElliptic]

open WeierstrassPoints FurtherNotions.WeierstrassScheme

/-- The points of the formal group of a Weierstrass curve as points of the formal group of the
cohomology theory. -/
def pointEquiv (B : CommAlgCat.{0} ((periodicTheory R).coeff 0)) :
    (ellipticCurve W).formalPoints (specOver R (overRing B)) ≃*
      Multiplicative (Landweber.nilpotentHom ((periodicTheory R).coeff 0)
        ((periodicTheory R).self.coeff (-2)) B) :=
  let e := Landweber.nilpotentHomEquiv (B := B) ((TensorProduct.lid _ _).trans (lineEquiv R))
  let t (q) : (FormalGroup.𝔾ₐ : FormalGroup ((periodicTheory R).coeff 0)).NilpotentPoint B :=
    (exists_logarithm W).choose (overRing B) q
  have ht (q r) : t (q * r) = t q + t r := Subtype.ext
    (((exists_logarithm W).choose_spec.2.1 (overRing B) q r).trans
      (Landweber.additive_add_val (t q) (t r)).symm)
  { (Equiv.ofBijective t ((exists_logarithm W).choose_spec.1 (overRing B))).trans
      e.symm.toEquiv with
    map_mul' q r := congrArg Multiplicative.ofAdd
      ((congrArg e.symm (ht q r)).trans (map_add e.symm _ _)) }

/-- **Elliptic cohomology over the rational numbers.**  Periodic singular cohomology with
coefficients in an algebra `R` over the rational numbers is an elliptic cohomology theory for every
Weierstrass curve over `R` with invertible discriminant. -/
def ellipticTheory : EllipticCohomologyTheory segreMap.{0} where
  R := .of R
  E := ellipticCurve W
  A := periodicTheory R
  isEven := RingWeights.isEven _
  weaklyPeriodic :=
    MultiplicativeCohomologyTheory.isWeaklyTwoPeriodic_of_isPeriodic (isPeriodic_trivial R)
  coeffIso := (coefficientEquiv R).toCommRingCatIso
  formalGroup := (RingWeights.trivial R).quillenFormalGroup
    (AddSubgroup.subset_closure ⟨1, 1, rfl, rfl, one_mul 1⟩) segreMap_unit_left segreMap_unit_right
  formalIso := NatIso.ofComponents (fun B => (pointEquiv W B).toGrpIso) fun {B C} f => by
    ext q
    let φ : overRing B →ₐ[R] overRing C :=
      ((restrictCommAlg (coefficientEquiv R).toCommRingCatIso.inv).map f).hom
    have h := (exists_logarithm W).choose_spec.2.2 (overRing B) (overRing C) φ q
    refine Subtype.ext (LinearMap.ext fun l => ?_)
    let k := lineEquiv R ((1 : (periodicTheory R).coeff 0) • l)
    exact (congrArg (fun c : C => k • c) h).trans (map_smul f.hom k _).symm

end ComplementaryLemmas.PeriodicCohomology
