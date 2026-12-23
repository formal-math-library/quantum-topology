import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CrystalContraction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals

/-!
# The homology along a vector bundle is the fibre at zero

Let `A` be a smooth algebra with a scaling `h : A → A[X]` that retracts `A` to a smooth algebra `R`.
Let `K` be a complex of modules over the operators of `A` with isomorphic inverse images along `h`
and along the constants over the Laurent polynomials, so that it does not change under invertible
numbers. Then `K` has the same morphisms to complexes pulled back from `R` as its inverse image at
`X = 0`. There is no condition of finiteness. For algebras of polynomials over `R` the scaling
multiplies the variables.

## Main definitions

* `SatakeTheory.MainEquivalence.polynomialScaling`: the scaling of an algebra of polynomials.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_derivedPullback_of_scaling`: algebras with a scaling.
* `SatakeTheory.MainEquivalence.bijective_map_derivedPullback_zero`: algebras of polynomials.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open scoped Polynomial LaurentPolynomial

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor.Joint

variable {k : Type u} [Field k]

theorem isIso_prodSnd_point (Y : Prestack k) : IsIso (prod.snd (point k) Y) :=
  ⟨prod.lift (toPoint Y) (𝟙 Y), prod.hom_ext (LanglandsSpectral.hom_ext_point _ _)
    (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]), prod.lift_snd _ _⟩

variable (k) in
theorem smooth_laurentPolynomial (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    Algebra.Smooth k A[T;T⁻¹] := by
  have : Algebra.Smooth A A[X] := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k A[X] := .comp k A _
  have : Algebra.Smooth A[X] A[T;T⁻¹] := .of_isLocalization_Away (Polynomial.X : A[X])
  have : IsScalarTower k A[X] A[T;T⁻¹] := .of_algebraMap_eq fun r => by
    rw [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.algebraMap_apply, Polynomial.toLaurent_C]
  exact .comp k A[X] _

variable [CharZero k]

/-- The homology of a crystal along a scaling, without parameters. -/
theorem bijective_sheafPullback_of_scaling {A R : CommAlgCat.{u} k} {p : R ⟶ A} {i : A ⟶ R}
    {h : A ⟶ CommAlgCat.of k A[X]} (hpi : p ≫ i = 𝟙 R) (h₁ : h ≫ evalHom 1 = 𝟙 A)
    (h₀ : h ≫ evalHom 0 = i ≫ p) (hp : p ≫ h = p ≫ constantsHom A)
    (hi : h ≫ polynomialHom i = i ≫ constantsHom R)
    {K : qcohHo.obj (op ((affineDeRham k).obj (op A)))}
    (e : Nonempty ((sheafPullback ((affineDeRham k).map (h ≫ laurentHom A).op)).obj K ≅
      (sheafPullback ((affineDeRham k).map (constantsHom A ≫ laurentHom A).op)).obj K))
    (N : qcohHo.obj (op ((affineDeRham k).obj (op R)))) :
    Function.Bijective ((sheafPullback ((affineDeRham k).map i.op)).map :
      (K ⟶ (sheafPullback ((affineDeRham k).map p.op)).obj N) → _) := by
  let s (B : CommAlgCat.{u} k) := sheafPullback (prod.snd (point k) ((affineDeRham k).obj (op B)))
  have hs (B : CommAlgCat.{u} k) : (s B).IsEquivalence :=
    have := isIso_prodSnd_point ((affineDeRham k).obj (op B))
    isEquivalence_sheafPullback_of_isIso _
  have hs' {B C : CommAlgCat.{u} k} (f : B ⟶ C) :
      sheafPullback ((affineDeRham k).map f.op) ⋙ s C = s B ⋙ paramPullback (point k) f := by
    rw [← sheafPullback_comp, ← sheafPullback_comp, prod.map_snd]
  exact bijective_map_of_equivalences (eqToIso (hs' i)) (eqToIso (hs' p))
    (bijective_paramPullback_of_scaling _ hpi h₁ h₀ hp hi
      (nonempty_iso_of_squares (eqToIso (hs' _)) (eqToIso (hs' _)) e) _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R A : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A]

/-- **The homology of a complex along a scaling is its fibre at zero.** -/
theorem bijective_map_derivedPullback_of_scaling {p : R →ₐ[k] A} {i : A →ₐ[k] R} {h : A →ₐ[k] A[X]}
    (hpi : ∀ r, i (p r) = r) (h₁ : ∀ a, (h a).eval 1 = a) (h₀ : ∀ a, (h a).eval 0 = p (i a))
    (hp : ∀ r, h (p r) = Polynomial.C (p r))
    (hi : ∀ a, (h a).map i.toRingHom = Polynomial.C (i a))
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (e : Nonempty ((derivedPullback ((Polynomial.toLaurentAlg.restrictScalars k).comp h)).obj K ≅
      (derivedPullback (IsScalarTower.toAlgHom k A A[T;T⁻¹])).obj K))
    (N : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) :
    Function.Bijective ((derivedPullback i).map : (K ⟶ (derivedPullback p).obj N) → _) := by
  have := smooth_laurentPolynomial k A
  have hc : IsScalarTower.toAlgHom k A A[T;T⁻¹] = (Polynomial.toLaurentAlg.restrictScalars k).comp
      (IsScalarTower.toAlgHom k A A[X]) := AlgHom.ext fun a => (Polynomial.toLaurent_C a).symm
  rw [hc] at e
  have he := nonempty_iso_of_squares (derivedPullbackCompCrystal _) (derivedPullbackCompCrystal _) e
  refine bijective_map_of_equivalences (derivedPullbackCompCrystal i) (derivedPullbackCompCrystal p)
    (bijective_sheafPullback_of_scaling (A := .of k A) (R := .of k R) (p := CommAlgCat.ofHom p)
      (i := CommAlgCat.ofHom i) (h := CommAlgCat.ofHom h) ?_ ?_ ?_ ?_ ?_ he _)
  · exact CommAlgCat.hom_ext (AlgHom.ext hpi)
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => (Polynomial.aeval_def _ _).trans (h₁ a))
  · exact CommAlgCat.hom_ext (AlgHom.ext fun a => (Polynomial.aeval_def _ _).trans (h₀ a))
  · exact CommAlgCat.hom_ext (AlgHom.ext hp)
  · exact CommAlgCat.hom_ext (AlgHom.ext hi)

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
private theorem smooth_mvPolynomial {n : ℕ} : Algebra.Smooth k (MvPolynomial (Fin n) R) :=
  have : Algebra.Smooth R (MvPolynomial (Fin n) R) := ⟨inferInstance, inferInstance⟩
  .comp k R _

attribute [local instance] smooth_mvPolynomial

variable (R) in
/-- The scaling of an algebra of polynomials, which multiplies the variables. -/
def polynomialScaling (n : ℕ) : MvPolynomial (Fin n) R →ₐ[R] (MvPolynomial (Fin n) R)[X] :=
  MvPolynomial.aeval fun j => Polynomial.X * Polynomial.C (MvPolynomial.X j)

/-- **The homology along a vector bundle is the fibre at zero**, for complexes that do not change
under the scaling by invertible numbers. -/
theorem bijective_map_derivedPullback_zero {n : ℕ}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) R)))}
    (e : Nonempty ((derivedPullback ((Polynomial.toLaurentAlg.restrictScalars k).comp
        ((polynomialScaling R n).restrictScalars k))).obj K ≅
      (derivedPullback (IsScalarTower.toAlgHom k (MvPolynomial (Fin n) R) _)).obj K))
    (N : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) :
    Function.Bijective ((derivedPullback ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars
      k)).map : (K ⟶ (derivedPullback (IsScalarTower.toAlgHom k R _)).obj N) → _) := by
  let A := MvPolynomial (Fin n) R
  let i : A →ₐ[R] R := MvPolynomial.aeval (0 : Fin n → R)
  have hX (j) : i (MvPolynomial.X j) = 0 := MvPolynomial.aeval_X _ j
  have h₁ : ((Polynomial.aeval (1 : A)).restrictScalars R).comp (polynomialScaling R n) =
      AlgHom.id R _ := MvPolynomial.algHom_ext fun j => by simp [polynomialScaling]
  have h₀ : ((Polynomial.aeval (0 : A)).restrictScalars R).comp (polynomialScaling R n) =
      (Algebra.ofId R A).comp i := MvPolynomial.algHom_ext fun j => by simp [polynomialScaling, hX]
  have hi : (Polynomial.mapAlgHom i).comp (polynomialScaling R n) = (Algebra.ofId R R[X]).comp i :=
    MvPolynomial.algHom_ext fun j => by simp [polynomialScaling, hX]
  exact bijective_map_derivedPullback_of_scaling (MvPolynomial.aeval_C _) (DFunLike.congr_fun h₁)
    (DFunLike.congr_fun h₀) (MvPolynomial.aeval_C _) (DFunLike.congr_fun hi) e N

end SatakeTheory.MainEquivalence

end
