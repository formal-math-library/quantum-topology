import Canon.Lemmas.MainEquivalence.Crystals.GluedSchemes
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CovectorFactors
import Canon.Lemmas.MainEquivalence.LineImages.CompletedLine
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ProductCharts

/-!
# Crystals on a completed line

The two affine lines in a completed line over a field are spectra of polynomials, and the spectrum
of the Laurent polynomials is their intersection.  Crystals on the completed line glue from those on
the two affine lines.

## Main definitions

* `SatakeTheory.MainEquivalence.specFunction`: a function on an affine scheme as a map to the line.
* `SatakeTheory.MainEquivalence.CompletedLine.schemeChart`: the two affine lines.

## Main result

* `SatakeTheory.MainEquivalence.CompletedLine.nonempty_gluedPair`: crystals glue.
-/

noncomputable section

universe u

open CategoryTheory Polynomial DerivedGeometry SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Scheme)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

section Functions

variable {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

theorem choose_exists_specMap (g : B →ₐ[k] C) : (exists_specMap (specMap g)).choose = g :=
  specMap_injective (exists_specMap (specMap g)).choose_spec

/-- A function on an affine scheme as a map to the line. -/
def specFunction (a : B) : (Scheme.schemePoints (CommRingCat.of k)).obj (spec k B) ⟶
    forget (CommAlgCat.{u} k) where
  app R := ↾fun y : spec k R ⟶ spec k B => (exists_specMap y).choose a
  naturality R R' f := by
    ext y
    obtain ⟨g, rfl⟩ := exists_specMap (k := k) (C := R) (y : spec k R ⟶ spec k B)
    have h : specMap f.hom ≫ specMap g = specMap (f.hom.comp g) := specMap_comp _ _
    change (exists_specMap (specMap f.hom ≫ specMap g)).choose a =
      f.hom ((exists_specMap (specMap g)).choose a)
    rw [h, choose_exists_specMap, choose_exists_specMap]
    rfl

/-- Its value at a point is that of the function. -/
theorem specFunction_specMap (a : B) {R : CommAlgCat.{u} k} (g : B →ₐ[k] R) :
    (specFunction (k := k) a).app R (specMap g) = g a :=
  congrArg (fun f : B →ₐ[k] R => f a) (choose_exists_specMap g)

/-- The inverse image of a function. -/
theorem pointsMap_comp_specFunction (a : B) (g : B →ₐ[k] C) :
    pointsMap (specMap g) ≫ specFunction a = specFunction (g a) := by
  ext R x
  obtain ⟨f, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k C)
  refine Eq.trans ?_ (specFunction_specMap (g a) f).symm
  exact (congrArg (ConcreteCategory.hom ((specFunction a).app R)) (specMap_comp f g)).trans
    (specFunction_specMap a (f.comp g))

variable (k) in
/-- The line is the spectrum of the polynomials, so it has the same crystals. -/
theorem isEquivalence_inverse_specFunction_X [CharZero k] :
    (inverse (specFunction (k := k) (X : k[X]))).IsEquivalence := by
  have (R : CommAlgCat.{u} k) : IsIso ((specFunction (k := k) (X : k[X])).app R) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun s => ⟨specMap (aeval (s : R)), ?_⟩⟩
    · obtain ⟨f, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k k[X])
      obtain ⟨g, rfl⟩ := exists_specMap (k := k) (C := R) (y : spec k R ⟶ spec k k[X])
      rw [specFunction_specMap, specFunction_specMap] at h
      exact congrArg specMap (Polynomial.algHom_ext h)
    · exact (specFunction_specMap _ _).trans (aeval_X s)
  have : IsIso (specFunction (k := k) (X : k[X])) := NatIso.isIso_of_isIso_app _
  exact isEquivalence_inverse _

end Functions

namespace CompletedLine

variable (L : CompletedLine k)

/-- The two affine lines of a completed line, as spectra of polynomials. -/
def schemeChart (i : Fin 2) :
    (Scheme.schemePoints (CommRingCat.of k)).obj (spec k k[X]) ⟶ L.points :=
  specFunction X ≫ L.chart i

theorem schemeChart_specMap (i : Fin 2) {R : CommAlgCat.{u} k} (g : k[X] →ₐ[k] R) :
    (L.schemeChart i).app R (specMap g) = (L.chart i).app R (g X) :=
  congrArg (ConcreteCategory.hom ((L.chart i).app R)) (specFunction_specMap X g)

theorem injective_schemeChart (i : Fin 2) (R : CommAlgCat.{u} k) :
    Function.Injective ((L.schemeChart i).app R) := fun x y h => by
  obtain ⟨f, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k k[X])
  obtain ⟨g, rfl⟩ := exists_specMap (k := k) (C := R) (y : spec k R ⟶ spec k k[X])
  rw [schemeChart_specMap, schemeChart_specMap] at h
  exact congrArg specMap (Polynomial.algHom_ext (L.injective_chart i R h))

variable {B : Type u} [CommRing B] [Algebra k B] {f₀ f₁ : k[X] →ₐ[k] B} (h : IsLaurentPair f₀ f₁)
include h

/-- The charts agree on the spectrum of the Laurent polynomials. -/
theorem schemeChart_square : pointsMap (specMap f₀) ≫ L.schemeChart 0 =
    pointsMap (specMap f₁) ≫ L.schemeChart 1 := by
  rw [schemeChart, schemeChart, ← Category.assoc, ← Category.assoc, pointsMap_comp_specFunction,
    pointsMap_comp_specFunction]
  ext R x
  obtain ⟨g, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k B)
  change (L.chart 0).app R ((specFunction (f₀ X)).app R (specMap g)) =
    (L.chart 1).app R ((specFunction (f₁ X)).app R (specMap g))
  rw [specFunction_specMap, specFunction_specMap, L.chart_eq_iff, ← map_mul, h.apply_X, map_one]

omit L in
/-- Inverse elements of an algebra define a homomorphism from the Laurent polynomials. -/
theorem exists_comp_eq_of_mul_eq_one {R : CommAlgCat.{u} k} {g₀ g₁ : k[X] →ₐ[k] R}
    (hg : g₀ X * g₁ X = 1) : ∃ g : B →ₐ[k] R, g.comp f₀ = g₀ ∧ g.comp f₁ = g₁ := by
  let := f₀.toRingHom.toAlgebra
  have := h.away₀
  have : IsScalarTower k k[X] B := .of_algebraMap_eq fun c => (f₀.commutes c).symm
  have hu (y : Submonoid.powers (X : k[X])) : IsUnit (g₀ y) := by
    obtain ⟨_, n, rfl⟩ := y
    rw [map_pow]
    exact (IsUnit.of_mul_eq_one _ hg).pow n
  let g : B →ₐ[k] R := IsLocalization.liftAlgHom hu
  have h₀ : g.comp f₀ = g₀ := AlgHom.ext fun x => IsLocalization.lift_eq _ x
  refine ⟨g, h₀, Polynomial.algHom_ext ?_⟩
  have h₁ : g₀ X * g (f₁ X) = 1 := by
    rw [← h₀, AlgHom.comp_apply, ← map_mul, h.apply_X, map_one]
  exact (left_inv_eq_right_inv ((mul_comm _ _).trans hg) h₁).symm

/-- **Crystals on a completed line glue** from those on the two affine lines. -/
theorem nonempty_gluedPair [CharZero k] : Nonempty (Triangulated.GluedPair
    (inverse (L.schemeChart 0)) (inverse (L.schemeChart 1)) (inverse (pointsMap (specMap f₀)))
      (inverse (pointsMap (specMap f₁)))) := by
  let := DivisionRing.toRatAlgebra (R := k)
  have hf {f f' : k[X] →ₐ[k] B} (h : IsLaurentPair f f') (R : CommAlgCat.{u} k) :
      Function.Injective ((pointsMap (specMap f)).app R) := fun x y hxy => by
    obtain ⟨a, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k B)
    obtain ⟨b, rfl⟩ := exists_specMap (k := k) (C := R) (y : spec k R ⟶ spec k B)
    have hab : specMap (a.comp f) = specMap (b.comp f) :=
      (specMap_comp a f).symm.trans (Eq.trans hxy (specMap_comp b f))
    let := f.toRingHom.toAlgebra
    have := h.away₀
    exact congrArg specMap (AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
      (Submonoid.powers (X : k[X])) (congrArg AlgHom.toRingHom (specMap_injective hab))))
  refine ⟨(exists_gluedPair_of_forall (L.schemeChart_square h) (L.injective_schemeChart 0)
    (L.injective_schemeChart 1) (hf h) (hf h.symm) (fun R x y hxy => ?_) fun R x => ?_).choose⟩
  · obtain ⟨a, rfl⟩ := exists_specMap (k := k) (C := R) (x : spec k R ⟶ spec k k[X])
    obtain ⟨b, rfl⟩ := exists_specMap (k := k) (C := R) (y : spec k R ⟶ spec k k[X])
    rw [schemeChart_specMap, schemeChart_specMap, L.chart_eq_iff] at hxy
    obtain ⟨g, rfl, rfl⟩ := exists_comp_eq_of_mul_eq_one h hxy
    exact ⟨specMap g, specMap_comp g f₀, specMap_comp g f₁⟩
  · obtain ⟨i, s, rfl⟩ := L.exists_chart R x
    have hs : (L.schemeChart i).app R (specMap (aeval s)) = (L.chart i).app R s := by
      rw [schemeChart_specMap, aeval_X]
    fin_cases i
    · exact .inl ⟨_, hs⟩
    · exact .inr ⟨_, hs⟩

end CompletedLine

end SatakeTheory.MainEquivalence

end
