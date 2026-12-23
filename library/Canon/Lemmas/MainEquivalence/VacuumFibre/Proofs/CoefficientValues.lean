import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointValues
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.AlgebraIsomorphisms
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedAffineSpace
import Canon.Lemmas.MainEquivalence.VacuumFibre.FreeModuleMaps

/-!
# Coefficients without integral exponents are values

Let a point `a` of a prestack have free coordinates `v_1, .., v_r, u_1, .., u_s`, let the points of
`a` where all `v_i` are one be a constant family, with value `x` over the ground field, and let `F`
be a crystal without integral exponents for vector fields `E_i` that have weights on the coordinates
such that `v_i` has weight one for `E_i` and zero for the others. Then the coefficient of `F` at `a`
for the sum of the `v_i` is the value of `F` at `x`, up to a shift.

## Main results

* `SatakeTheory.MainEquivalence.exists_coefficient_equiv_value`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.ClassicalPrestack
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedCategory (freeObject homologyFunctor)
open SatakeTheory.CoarseFunctor (unitObject)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)
open scoped ModuleCat

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {X : ClassicalPrestack k}
  {s r : ℕ} {a b x : X.obj} [Algebra.Smooth k (X.p.obj a)] {t : Fin (s + r) → X.p.obj a}
  (ht : Function.Bijective (MvPolynomial.aeval (R := k) t))
  (hx : Function.Bijective (algebraMap k (X.p.obj x))) {m : a ⟶ b}
  (hm : ∀ i : Fin r, (X.p.map m).hom (t (first s i)) = 1)
  (hb : Function.Bijective (MvPolynomial.aeval (R := k)
    fun i : Fin s => (X.p.map m).hom (t (i.addNat r)))) (j : x ⟶ b)
  {c : Fin r → Fin (s + r) → ℤ} (hc : ∀ i j, c i (first s j) = if i = j then 1 else 0)
  {E : Fin r → Derivation k (X.p.obj a) (X.p.obj a)} (hE : ∀ i l, E i (t l) = c i l • t l)
  {α : Fin r → k} (hα : ∀ i (n : ℤ), α i ≠ n)
include ht hx hm hb j hc hE hα

/-- The coefficient has the cohomology of the value, as a complex over the operators of the
field. -/
theorem nonempty_homology_coefficient_iso [Algebra.Smooth k (X.p.obj x)]
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : ∀ i, integralExponents (relativeOperator k k _ (E i) +
      mulOperator (algebraMap k _ (-α i))) ((chartComplex a).obj F)) (p : ℤ) :
    Nonempty ((homologyFunctor _ p).obj (((coefficient a (Algebra.ofId k _)
        (∑ i : Fin r, t (first s i))).obj F)⟦(r : ℤ)⟧) ≅ (homologyFunctor _ p).obj
      ((directImage (Algebra.ofId k _)).obj ((chartComplex x).obj F))) := by
  let e : MvPolynomial (Fin (s + r)) k ≃ₐ[k] X.p.obj a := .ofBijective _ ht
  let e' : MvPolynomial (Fin s) k ≃ₐ[k] X.p.obj b := .ofBijective _ hb
  have hb' : Algebra.Smooth k (X.p.obj b) := .of_equiv e'
  have he (i) : e (.X i) = t i := MvPolynomial.aeval_X t i
  let K := (chartComplex a).obj F
  let M := (directImage e.toAlgHom).obj K
  -- the exponents of the complex over the operators of the polynomials
  have hM (i : Fin r) : integralExponents (weightOperator (c i) (-MvPolynomial.C (α i))) M := by
    obtain ⟨ρ, hρ, ⟨ι⟩⟩ := exists_directImage_algEquiv_iso e
    refine (integralExponents _).prop_of_iso (ι.symm.app K)
      (integralExponents_restrictScalars_iff.2 ?_)
    have h : ρ (weightOperator (c i) (-MvPolynomial.C (α i))) =
        relativeOperator k k _ (E i) + mulOperator (algebraMap k _ (-α i)) := by
      refine Subtype.ext (LinearMap.ext fun z => ?_)
      obtain ⟨q, rfl⟩ := e.surjective z
      have hq : e (weightField k (c i) q) = E i (e q) := by
        induction q using MvPolynomial.induction_on with
        | C a =>
          have h : e (MvPolynomial.C a) = algebraMap k _ a := e.commutes a
          rw [h, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X q l hq =>
          rw [Derivation.leibniz, map_mul, Derivation.leibniz, weightField_X, he, hE]
          simp [hq, he]
      have h : e (-MvPolynomial.C (α i)) = algebraMap k _ (-α i) := by
        rw [← map_neg]
        exact e.commutes _
      refine (hρ _ q).trans ((map_add e _ _).trans (congrArg₂ (· + ·) hq ?_))
      exact (map_mul e _ q).trans (congrArg (· * e q) h)
    exact h ▸ hF i
  let g : MvPolynomial (Fin (s + r)) k →ₐ[k] MvPolynomial (Fin s) k :=
    e'.symm.toAlgHom.comp ((X.p.map m).hom.comp e.toAlgHom)
  have he' (i) : e' (.X i) = (X.p.map m).hom (t (i.addNat r)) := MvPolynomial.aeval_X _ i
  have hg₁ (i : Fin r) : g (.X (first s i)) = 1 := by
    change e'.symm ((X.p.map m).hom (e (.X (first s i)))) = 1
    rw [he, hm, map_one]
  have hg₂ (i : Fin s) : g (.X (i.addNat r)) = .X i := by
    change e'.symm ((X.p.map m).hom (e (.X (i.addNat r)))) = .X i
    rw [he, ← he', e'.symm_apply_apply]
  let ψ : MvPolynomial (Fin (s + r)) k := ∑ i : Fin r, .X (first s i)
  have hψ : e ψ = ∑ i : Fin r, t (first s i) := by simp only [ψ, map_sum, he]
  -- the coefficient
  obtain ⟨i₁⟩ := nonempty_exponentialTwist_directImage_iso hc hα hg₁ hg₂ p
  obtain ⟨i₂⟩ := nonempty_exponentialTwist_directImage e.toAlgHom ψ
  let i₃ : exponentialTwist (e ψ) ⋙ directImage (Algebra.ofId k _) ≅
      directImage e.toAlgHom ⋙ exponentialTwist ψ ⋙ directImage (Algebra.ofId k _) :=
    Functor.isoWhiskerLeft (exponentialTwist (e ψ)) (eqToIso (congrArg directImage
      (Subsingleton.elim _ (e.toAlgHom.comp (Algebra.ofId k _)))) ≪≫
        directImageComp (Algebra.ofId k _) e.toAlgHom) ≪≫
      Functor.isoWhiskerRight i₂ (directImage (Algebra.ofId k _))
  -- the value
  obtain ⟨i₄⟩ := nonempty_chartComplex_iso m
  obtain ⟨i₅⟩ := nonempty_chartComplex_iso j
  obtain ⟨i₆⟩ := nonempty_directImage_iso_derivedPullback_symm e
  obtain ⟨i₇⟩ := nonempty_directImage_iso_derivedPullback_symm e'
  let f : X.p.obj x →ₐ[k] X.p.obj b := (X.p.map j).hom
  have hf : BunUnipotent.IsFreeExtension (X.p.map j) fun i => e' (.X i) := fun C i y => by
    refine ⟨CommAlgCat.ofHom ((MvPolynomial.aeval y).comp e'.symm.toAlgHom), ⟨?_, fun i => ?_⟩,
      fun h hh => ?_⟩
    · ext z
      obtain ⟨z, rfl⟩ := hx.2 z
      exact (AlgHom.commutes _ _).trans (i.hom.commutes z).symm
    · simp
    · have : h.hom.comp e'.toAlgHom = MvPolynomial.aeval y :=
        MvPolynomial.algHom_ext fun i => (hh.2 i).trans (MvPolynomial.aeval_X y i).symm
      ext z
      exact (congrArg h.hom (e'.apply_symm_apply z)).symm.trans (AlgHom.congr_fun this _)
  obtain ⟨_, _⟩ := hf.full_faithful_derivedPullback
  have : IsIso (directImageAdjunction f).unit := inferInstance
  have hg : g.comp e.symm.toAlgHom = e'.symm.toAlgHom.comp (X.p.map m).hom :=
    AlgHom.ext fun z => congrArg (fun z => e'.symm ((X.p.map m).hom z)) (e.apply_symm_apply z)
  let i₈ : (derivedPullback g).obj M ≅ (directImage e'.toAlgHom).obj ((chartComplex b).obj F) :=
    (derivedPullback g).mapIso (i₆.app K) ≪≫ (derivedPullbackComp e.symm.toAlgHom g ≪≫
      eqToIso (congrArg derivedPullback hg) ≪≫ (derivedPullbackComp _ _).symm).app K ≪≫
        (derivedPullback e'.symm.toAlgHom).mapIso (i₄.app F) ≪≫ i₇.symm.app _
  let i₉ : (directImage (Algebra.ofId k _)).obj ((directImage e'.toAlgHom).obj
      ((chartComplex b).obj F)) ≅
        (directImage (Algebra.ofId k _)).obj ((chartComplex x).obj F) :=
    ((directImageComp (Algebra.ofId k _) e'.toAlgHom).symm ≪≫ eqToIso (congrArg directImage
      (Subsingleton.elim _ (f.comp (Algebra.ofId k _)))) ≪≫ directImageComp _ f).app _ ≪≫
        (directImage (Algebra.ofId k _)).mapIso ((directImage f).mapIso (i₅.symm.app F) ≪≫
          (asIso (directImageAdjunction f).unit).symm.app _)
  rw [← hψ]
  exact ⟨(shiftFunctor _ (r : ℤ) ⋙ homologyFunctor _ p).mapIso (i₃.app K) ≪≫ i₁.app ⟨M, hM⟩ ≪≫
    (homologyFunctor _ p).mapIso ((directImage (Algebra.ofId k _)).mapIso i₈ ≪≫ i₉)⟩

/-- **Coefficients without integral exponents are values**: let a crystal have no integral exponents
for vector fields on an affine space that are adapted to some of the coordinates. Then its
coefficient for the sum of these coordinates is the value at the points where they are one, up to a
shift. -/
theorem exists_coefficient_equiv_value :
    ∃ n : ℤ, ∀ F, (∀ i, integralExponents (relativeOperator k k _ (E i) +
        mulOperator (algebraMap k _ (-α i))) ((chartComplex a).obj F)) → ∀ i : ℤ,
      Nonempty ((freeObject (differentialOperators k k) ⟶
        ((coefficient a (Algebra.ofId k _) (∑ i : Fin r, t (first s i))).obj F)⟦i⟧) ≃ₗ[k]
          ((unitObject _ : crystalsAt x) ⟶ ((valuesAt x).obj F)⟦i + n⟧)) := by
  let e : k ≃ₐ[k] X.p.obj x := .ofBijective (Algebra.ofId k _) hx
  have : Algebra.Smooth k (X.p.obj x) := .of_equiv e
  refine ⟨-r, fun F hF i => ?_⟩
  let T := (coefficient a (Algebra.ofId k _) (∑ i : Fin r, t (first s i))).obj F
  let K := (chartComplex x).obj F
  obtain ⟨i₁⟩ := nonempty_homology_coefficient_iso ht hx hm hb j hc hE hα hF (i + -r)
  obtain ⟨e₁⟩ := nonempty_freeObject_linearEquiv (k := k) (T⟦(r : ℤ)⟧) (i + -r)
  obtain ⟨e₂⟩ := nonempty_freeObject_linearEquiv (k := k) K (i + -r)
  obtain ⟨e₃⟩ := nonempty_valuesAt_linearEquiv hx F (i + -r)
  obtain ⟨ρ, -, ⟨i₂⟩⟩ := exists_directImage_algEquiv_iso e
  let H := homologyFunctor (ModuleCat.{u} (differentialOperators k k)) (i + -r)
  let N := (homologyFunctor (ModuleCat.{u} (differentialOperators k (X.p.obj x))) (i + -r)).obj K
  let i₃ : H.obj ((directImage (Algebra.ofId k _)).obj K) ≅ (restrictAlong ρ).obj N :=
    H.mapIso (i₂.app K) ≪≫ ((restrictAlong ρ).mapDerivedHomologyIso (i + -r)).app K
  let e₄ : (restrictAlong ρ).obj N ≃ₗ[k] N :=
    { AddEquiv.refl N with
      map_smul' z y := congrArg (· • (show N from y)) (ρ.commutes z) }
  let e₅ := Linear.homCongr k (Iso.refl (freeObject (differentialOperators k k)))
    ((shiftFunctorAdd' _ (r : ℤ) (i + -r) i (by ring)).app T)
  exact ⟨e₅.trans (e₁.trans (((i₁ ≪≫ i₃).toLinearEquiv.restrictScalars k).trans
    (e₄.trans (e₂.symm.trans e₃.symm))))⟩

end SatakeTheory.MainEquivalence

end
