/-
Polynomials with a linear form inverted.
-/
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Vectors pairing to a unit

For elements `f` of a ring `R` the vectors `x` over `R`-algebras with `∑ i, f i * x i` a unit are
represented by the polynomial ring over `R` with this linear form inverted.  It is smooth over
`R`, the elements `f` generate its unit ideal, and if they generate that of `R` it retracts to
`R`.

* `SatakeTheory.CoarseFunctor.Presentation.PairingAlgebra`: the algebra.
* `SatakeTheory.CoarseFunctor.Presentation.PairingAlgebra.existsUnique_algHom`: the maps out of it.
-/

noncomputable section

universe u

namespace SatakeTheory.CoarseFunctor.Presentation

open MvPolynomial

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ}

/-- The universal linear combination of the elements `f`. -/
def linearForm (f : Fin r → R) : MvPolynomial (Fin r) R := ∑ i, C (f i) * X i

/-- The polynomial ring with the linear form with coefficients `f` inverted. -/
def PairingAlgebra (f : Fin r → R) : Type u := Localization.Away (linearForm f)

namespace PairingAlgebra

variable (f : Fin r → R)

instance : CommRing (PairingAlgebra f) := inferInstanceAs (CommRing (Localization.Away _))

instance {K : Type*} [CommSemiring K] [Algebra K (MvPolynomial (Fin r) R)] :
    Algebra K (PairingAlgebra f) :=
  inferInstanceAs (Algebra K (Localization.Away (linearForm f)))

instance : IsLocalization.Away (linearForm f) (PairingAlgebra f) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (linearForm f)))

instance {K K' : Type*} [CommSemiring K] [CommSemiring K'] [Algebra K K']
    [Algebra K (MvPolynomial (Fin r) R)] [Algebra K' (MvPolynomial (Fin r) R)]
    [IsScalarTower K K' (MvPolynomial (Fin r) R)] : IsScalarTower K K' (PairingAlgebra f) :=
  inferInstanceAs (IsScalarTower K K' (Localization.Away (linearForm f)))

/-- The coordinates of the universal vector. -/
def coord (i : Fin r) : PairingAlgebra f := algebraMap (MvPolynomial (Fin r) R) _ (X i)

/-- The pairing with the universal vector is a unit. -/
theorem isUnit_sum : IsUnit (∑ i, algebraMap R (PairingAlgebra f) (f i) * coord f i) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := PairingAlgebra f) (linearForm f)
  simpa [linearForm, coord, MvPolynomial.algebraMap_eq,
    IsScalarTower.algebraMap_apply R (MvPolynomial (Fin r) R) (PairingAlgebra f)] using h

variable {f}

/-- Maps out of the algebra are determined on the base and the coordinates. -/
theorem algHom_ext {S : Type*} [CommRing S] [Algebra k S] {ψ ψ' : PairingAlgebra f →ₐ[k] S}
    (h : ψ.comp (IsScalarTower.toAlgHom k R _) = ψ'.comp (IsScalarTower.toAlgHom k R _))
    (hx : ∀ i, ψ (coord f i) = ψ' (coord f i)) : ψ = ψ' := by
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
    (Submonoid.powers (linearForm f)) (MvPolynomial.ringHom_ext (fun a ↦ ?_) hx))
  simpa [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin r) R) (PairingAlgebra f),
    MvPolynomial.algebraMap_eq] using AlgHom.congr_fun h a

/-- Maps out of the algebra are vectors pairing with `f` to a unit. -/
theorem existsUnique_algHom {S : Type*} [CommRing S] [Algebra k S] (χ : R →ₐ[k] S)
    (y : Fin r → S) (h : IsUnit (∑ i, χ (f i) * y i)) :
    ∃! ψ : PairingAlgebra f →ₐ[k] S,
      ψ.comp (IsScalarTower.toAlgHom k R _) = χ ∧ ∀ i, ψ (coord f i) = y i := by
  let e : MvPolynomial (Fin r) R →ₐ[k] S := aevalTower χ y
  have he : e (linearForm f) = ∑ i, χ (f i) * y i := by simp [e, linearForm]
  let ψ : PairingAlgebra f →ₐ[k] S := IsLocalization.liftAlgHom
    (M := Submonoid.powers (linearForm f)) (f := e)
    fun z ↦ by obtain ⟨z, j, rfl⟩ := z; simpa [he] using h.pow j
  have hψ : ∀ z, ψ (algebraMap _ _ z) = e z := fun z ↦ IsLocalization.lift_eq _ z
  have h₁ : ψ.comp (IsScalarTower.toAlgHom k R _) = χ := AlgHom.ext fun a ↦ by
    rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
      IsScalarTower.algebraMap_apply R (MvPolynomial (Fin r) R), hψ, MvPolynomial.algebraMap_eq,
      aevalTower_C]
  have h₂ : ∀ i, ψ (coord f i) = y i := fun i ↦ (hψ _).trans (aevalTower_X χ y i)
  exact ⟨ψ, ⟨h₁, h₂⟩, fun ψ' h' ↦
    algHom_ext (h'.1.trans h₁.symm) fun i ↦ (h'.2 i).trans (h₂ i).symm⟩

/-- The elements `f` generate the unit ideal of the algebra. -/
theorem span_eq_top : Ideal.span (Set.range fun i ↦ algebraMap R (PairingAlgebra f) (f i)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.sum_mem _ fun i _ ↦
    Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)) (isUnit_sum f)

/-- The algebra is smooth over the base. -/
instance : Algebra.Smooth R (PairingAlgebra f) :=
  have : Algebra.Smooth (MvPolynomial (Fin r) R) (PairingAlgebra f) :=
    .of_isLocalization_Away (linearForm f)
  have : Algebra.Smooth R (MvPolynomial (Fin r) R) := ⟨inferInstance, inferInstance⟩
  .comp R (MvPolynomial (Fin r) R) _

/-- If the parts of `R` where a member of `f` is inverted are smooth, so is the algebra. -/
theorem smooth_of_away (h : ∀ i, Algebra.Smooth k (Localization.Away (f i))) :
    Algebra.Smooth k (PairingAlgebra f) := by
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ span_eq_top ?_
  rintro ⟨_, i, rfl⟩
  have h₁ := RingHom.Smooth.propertyIsLocal.localizationAwayPreserves
    (algebraMap R (PairingAlgebra f)) (f i) (Localization.Away (f i))
    (Localization.Away (algebraMap R (PairingAlgebra f) (f i)))
    (RingHom.smooth_algebraMap.2 inferInstance)
  have h₂ := (RingHom.smooth_algebraMap.2 (h i)).comp h₁
  convert h₂ using 1
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply k R (PairingAlgebra f),
    IsScalarTower.algebraMap_apply k R (Localization.Away (f i)), IsLocalization.Away.map,
    IsLocalization.map_eq]

end PairingAlgebra

end SatakeTheory.CoarseFunctor.Presentation
