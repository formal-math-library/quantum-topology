import Canon.Lemmas.MainEquivalence.Frame.CoordinatePullback
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Scalings are smooth

A map between smooth algebras is smooth if there are derivations of its target that are dual to
coordinates of its source. So algebra maps that multiply coordinates by powers of a new parameter
are smooth.

## Main definitions and results

* `LaurentPolynomial.extendDerivation`: derivations of Laurent polynomials.
* `DerivedGeometry.CoordinateSystem.formallySmooth_of_derivation`: the criterion.
* `DerivedGeometry.CoordinateSystem.smooth_of_scaling`: scalings.
-/

noncomputable section

universe u

open KaehlerDifferential LaurentPolynomial TensorProduct

namespace LaurentPolynomial

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (d : Derivation k R R) (n : ℤ)

/-- The linear map of Laurent polynomials that applies `d` to the coefficients and adds to that of
`T ^ i` its multiple by `n * i`. -/
def extendMap : R[T;T⁻¹] →ₗ[k] R[T;T⁻¹] :=
  (Finsupp.lsum k fun i : ℤ => (AddMonoidAlgebra.lsingle (S := R) i).comp
    (d.toLinearMap + (n * i) • LinearMap.id)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem extendMap_single (i : ℤ) (r : R) :
    extendMap d n (.single i r) = .single i (d r + (n * i) • r) := by
  refine (Finsupp.sum_single_index ?_).trans ?_
  · simp
  · rfl

/-- **The derivations of Laurent polynomials** that extend a derivation `d` of the coefficients and
multiply the variable by an integer. -/
def extendDerivation : Derivation k R[T;T⁻¹] R[T;T⁻¹] :=
  Derivation.mk' (extendMap d n) fun f g => by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f f' hf hf' => rw [add_mul, map_add, hf, hf', map_add, add_smul, smul_add]; abel
    | single i r =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add g g' hg hg' => rw [mul_add, map_add, hg, hg', map_add, add_smul, smul_add]; abel
      | single j s =>
        rw [AddMonoidAlgebra.single_mul_single, extendMap_single, extendMap_single,
          extendMap_single, smul_eq_mul, smul_eq_mul, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, add_comm j i, ← AddMonoidAlgebra.single_add,
          Derivation.leibniz]
        congr 1
        simp only [zsmul_eq_mul, smul_eq_mul]
        push_cast
        ring

theorem extendDerivation_single (i : ℤ) (r : R) :
    extendDerivation d n (.single i r) = .single i (d r + (n * i) • r) := extendMap_single d n i r

end LaurentPolynomial

/-- A derivation of an algebra as one of an isomorphic algebra. -/
def Derivation.conj {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (e : A ≃ₐ[k] B) (d : Derivation k A A) : Derivation k B B :=
  .mk' (e.toLinearMap ∘ₗ d.toLinearMap ∘ₗ e.symm.toLinearMap) fun s t => by
    change e (d (e.symm (s * t))) = s * e (d (e.symm t)) + t * e (d (e.symm s))
    simp

theorem Derivation.conj_apply {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (e : A ≃ₐ[k] B) (d : Derivation k A A) (a : A) : d.conj e (e a) = e (d a) :=
  congrArg (fun a => e (d a)) (e.symm_apply_apply a)

namespace DerivedGeometry.CoordinateSystem

section Derivation

variable {k A B ι : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Fintype ι] [DecidableEq ι] (c : CoordinateSystem k A ι)

/-- The chain rule for functions on which the coordinate derivations act as on coordinates. -/
theorem deriv_algHom {x : ι → A} (hx : ∀ i j, c.deriv i (x j) = if i = j then 1 else 0)
    (d : Derivation k B B) (φ : A →ₐ[k] B) (r : A) :
    d (φ r) = ∑ i, φ (c.deriv i r) * d (φ (x i)) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have h (r : A) : d (φ r) = ∑ i, φ (c.deriv i r) * d (φ (c.coord i)) := by
    refine (c.deriv_algebraMap d r).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Algebra.smul_def]
    rfl
  have hx' (j : ι) : d (φ (x j)) = d (φ (c.coord j)) := by
    rw [h, Finset.sum_eq_single j]
    · rw [hx, if_pos rfl, map_one, one_mul]
    · intro i _ hi
      rw [hx, if_neg hi, map_zero, zero_mul]
    · simp
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by rw [hx']

/-- **Smoothness by derivations** dual to the coordinates of the source. -/
theorem formallySmooth_of_derivation [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallySmooth k B] {D : ι → Derivation k B B}
    (h : ∀ i j, D i (algebraMap A B (c.coord j)) = if i = j then 1 else 0) :
    Algebra.FormallySmooth A B := by
  let l : Ω[B⁄k] →ₗ[B] B ⊗[A] Ω[A⁄k] :=
    ∑ i, (D i).liftKaehlerDifferential.smulRight (1 ⊗ₜ c.basis i)
  have hl : l ∘ₗ mapBaseChange k A B = LinearMap.id := (c.basis.baseChange B).ext fun j => by
    simp [l, c.basis_apply, h, ite_smul]
  have hm : Function.Injective (mapBaseChange k A B) :=
    Function.LeftInverse.injective (g := l) fun x => DFunLike.congr_fun hl x
  refine ⟨?_, ⟨fun x y => ?_⟩⟩
  · obtain ⟨-, i, hi⟩ := ((exact_mapBaseChange_map k A B).split_tfae'.out 1 0 rfl rfl).1
      ⟨map_surjective k A B, l, hl⟩
    exact .of_split i _ hi
  · have h₀ : Algebra.H1Cotangent.δ k A B = 0 := LinearMap.ext fun x => hm
      (((Algebra.H1Cotangent.exact_δ_mapBaseChange k A B).apply_apply_eq_zero x).trans
        (map_zero _).symm)
    obtain ⟨x, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k A B x).1 (DFunLike.congr_fun h₀ x)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k A B y).1 (DFunLike.congr_fun h₀ y)
    exact congrArg _ (Subsingleton.elim x y)

end Derivation

/-- Laurent polynomials are smooth over the coefficients. -/
theorem smooth_laurentPolynomial (R : Type*) [CommRing R] : Algebra.Smooth R R[T;T⁻¹] :=
  have : IsScalarTower R (Polynomial R) R[T;T⁻¹] :=
    .of_algebraMap_eq fun r => (Polynomial.toLaurent_C r).symm
  have : Algebra.Smooth R (Polynomial R) := ⟨inferInstance, inferInstance⟩
  have := Algebra.Smooth.of_isLocalization_Away (A := R[T;T⁻¹]) (Polynomial.X : Polynomial R)
  .comp R (Polynomial R) R[T;T⁻¹]

/-- Algebra maps that multiply coordinates by powers of a new parameter are smooth. -/
theorem smooth_of_scaling {k R S : Type u} {ι : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.Smooth k R] [Algebra.Smooth k S] [Fintype ι]
    [DecidableEq ι] (c : CoordinateSystem k R ι) {x : ι → R}
    (hx : ∀ i j, c.deriv i (x j) = if i = j then 1 else 0) (e : R[T;T⁻¹] ≃ₐ[k] S) {φ : R →ₐ[k] S}
    {m : ι → ℤ} (hφ : ∀ i, φ (x i) = e (.single (m i) (x i))) : φ.toRingHom.Smooth := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (φ.commutes c).symm
  let D (i : ι) : Derivation k S S := e (.single (-m i) 1) • (extendDerivation (c.deriv i) 0).conj e
  have hD (i j : ι) : D i (φ (x j)) = if i = j then 1 else 0 := by
    change e _ * (extendDerivation (c.deriv i) 0).conj e (φ (x j)) = _
    rw [hφ, Derivation.conj_apply, extendDerivation_single, hx, ← map_mul,
      AddMonoidAlgebra.single_mul_single, zero_mul, zero_smul, add_zero, one_mul]
    split_ifs with h
    · rw [h, neg_add_cancel]
      exact map_one e
    · rw [AddMonoidAlgebra.single_zero, map_zero]
  have := c.formallySmooth_of_derivation (B := S) (D := D) fun i j => by
    refine (c.deriv_algHom hx (D i) φ (c.coord j)).trans ?_
    simp [hD]
  exact ⟨this, .of_restrict_scalars_finitePresentation k R S⟩

end DerivedGeometry.CoordinateSystem

end
