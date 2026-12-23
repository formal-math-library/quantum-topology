import Canon.Lemmas.Supplements.EtaleCohomology.SmoothSections
import Canon.Lemmas.Supplements.WebsterWilliamson.SmoothMaps
import Canon.StatementNotions.WebsterWilliamson.OpenPart

/-!
# Functions whose zeros look like a cone

Let `c` be a function on the space of a quotient stack. Near some points let `c` be a homogeneous
polynomial in the coordinates of a smooth map to an affine space, up to units. Near the points where
the coordinates vanish, the open part where `c` is invertible has the cohomology of the open part of
the affine space where the polynomial is invertible.

## Main definitions and results

* `Supplements.WebsterWilliamson.ConeModel c`: a homogeneous polynomial and a smooth map to an
  affine space that describe `c`.
* `Supplements.WebsterWilliamson.ConeModel.isTorsionEquiv`: the cohomology in a strict
  localisation.
-/

open CategoryTheory WebsterWilliamson QuotientStack StatementNotions StatementNotions.EtaleCohomology
  Supplements.EtaleCohomology ComparisonTheorems.GeometricCanonicalBasis

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}

/-- On the open part where the function `a` is invertible, the function `c` is, up to units, a
homogeneous polynomial `g` in the coordinates `z` of a smooth map to an affine space. -/
structure ConeModel (c : SemiInvariant S) where
  /-- The index set of the coordinates. -/
  ι : Type
  [finite : Finite ι]
  /-- The coordinates of a smooth map. -/
  z (A : Type) [CommRing A] [Algebra k A] : S.Points A → ι → A
  /-- The function that is invertible on the open part. -/
  a (A : Type) [CommRing A] [Algebra k A] : S.Points A → A
  isSmoothMap : IsSmoothMap z a
  /-- The polynomial. -/
  g : MvPolynomial ι k
  /-- The degree of the polynomial. -/
  d : ℕ
  isHomogeneous : g.IsHomogeneous d
  associated {A : Type} [CommRing A] [Algebra k A] {y : S.Points A} : IsUnit (a A y) →
    Associated (MvPolynomial.aeval (z A y) g) (c.value y)

namespace ConeModel

attribute [local instance] finite

variable {c : SemiInvariant S} (M : ConeModel c)

/-- The point `P` of the spectrum of `R` lies in the open part, and the coordinates of the `R`-point
`x` vanish at `P`. -/
def IsApex {R : Type} [CommRing R] [Algebra k R] (x : S.Points R) (P : PrimeSpectrum R) : Prop :=
  M.a R x ∉ P.asIdeal ∧ ∀ i, M.z R x i ∈ P.asIdeal

/-- The functions over `F` on the complement of the zeros of the polynomial. -/
abbrev complement (F : Type) [Field F] [Algebra k F] : Type :=
  Localization.Away (M.g.map (algebraMap k F))

variable {H : CommAlgCat.{0} k} [Algebra.Smooth k H]
  (hH : (S.group ⋙ forget GrpCat).CorepresentableBy H) {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosed F] (J : UnitsResolution.{0, 0} F) {N : ℕ}
  (hN : (N : F) ≠ 0) {R : Type} [CommRing R] [Algebra k R] [Algebra F R] [IsScalarTower k F R]
  [Algebra.FiniteType F R] {x : S.Points R} (hx : IsSmooth x) (hax : IsUnit (M.a R x))
  {T T' : Type} [CommRing T] [CommRing T'] [Algebra F T] [Algebra R T] [IsScalarTower F R T]
  [IsLocalRing T] [HasEtaleSections T] [Algebra.WeaklyEtale R T] {ε : T →ₐ[F] F} [IsLocalHom ε]
  (hε : ∀ i, ε (algebraMap R T (M.z R x i)) = 0) [Algebra F T'] [Algebra T T']
  [IsScalarTower F T T'] [IsLocalization.Away (algebraMap R T (c.value x)) T']
  {φ : M.complement F →ₐ[F] T'} (hφ : ∀ i, φ (algebraMap (MvPolynomial M.ι F) _ (.X i)) =
    algebraMap T T' (algebraMap R T (M.z R x i)))

include hH hN hx hax hε hφ in
/-- Let `T` be a strict localisation of the ring `R` of a smooth point, at a value where the
coordinates vanish. The localisation of `T` where `c` is invertible has the cohomology of the
complement of the zeros of the polynomial. -/
theorem isTorsionEquiv : J.IsTorsionEquiv N φ := by
  obtain ⟨E, _, _, _, _, _, _, _, _, σ, t, _, _, hat, hX, hσ⟩ :=
    M.isSmoothMap.exists_section hH (F := F) hx hax
  let y : S.Points E := t • mapPoint (IsScalarTower.toAlgHom k R E) x
  let σ' : MvPolynomial M.ι F →ₐ[F] T := (IsScalarTower.toAlgHom F R T).comp
    ((σ.restrictScalars F).comp (IsScalarTower.toAlgHom F (MvPolynomial M.ι F) E))
  have hσ' (i : M.ι) : σ' (.X i) = algebraMap R T (M.z R x i) := congr_arg (algebraMap R T) (hσ i)
  have : IsLocalHom (ε : T →+* F) := ⟨fun t ht ↦ isUnit_of_map_unit ε t ht⟩
  refine isTorsionEquiv_of_isHomogeneous J hN (M.isHomogeneous.map (algebraMap k F)) (R := R)
    (E := E) σ (r := c.value x) (T := T) (ε := (ε : T →+* F)) ?_ ?_ ?_
  · have h₁ : (algebraMap (MvPolynomial M.ι F) E).comp (MvPolynomial.map (algebraMap k F)) =
        (MvPolynomial.aeval (M.z E y) : MvPolynomial M.ι k →ₐ[k] E) :=
      MvPolynomial.ringHom_ext (fun c ↦ by
        rw [RingHom.comp_apply, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F R E,
          ← IsScalarTower.algebraMap_apply k F R, ← IsScalarTower.algebraMap_apply k R E]
        exact (AlgHom.commutes (MvPolynomial.aeval (M.z E y)) c).symm) fun i ↦ by simp [hX, y]
    refine (congr_arg (Associated · _) congr($h₁ M.g)).mpr ?_
    refine (M.associated hat).trans ((c.associated_value_smul t _).trans ?_)
    rw [← c.map_value]
    rfl
  · have h₁ : ε.comp σ' = MvPolynomial.aeval 0 := MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, hσ', hε, MvPolynomial.aeval_X, Pi.zero_apply]
    exact fun p ↦ congr($h₁ p).trans (by simp)
  · have h₁ : φ.comp (IsScalarTower.toAlgHom F (MvPolynomial M.ι F) _) =
        (IsScalarTower.toAlgHom F T T').comp σ' := MvPolynomial.algHom_ext fun i ↦ by
      exact (hφ i).trans (congr_arg (algebraMap T T') (hσ' i).symm)
    exact fun p ↦ congr($h₁ p)

end ConeModel

end Supplements.WebsterWilliamson
