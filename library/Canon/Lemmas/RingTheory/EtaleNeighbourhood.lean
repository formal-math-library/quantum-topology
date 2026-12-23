/-
Common étale neighbourhoods of a rational point.
-/
import Canon.Lemmas.RingTheory.EssSmooth
import Mathlib.RingTheory.Filtration

/-!
# Common étale neighbourhoods

Two étale algebras over the functions on a smooth variety, with rational points over one point of
the variety, map to one regular local ring that is étale over these functions.  The maps to such a
ring are determined by the points.

## Main results

* `Algebra.FormallyEtale.exists_isRegularLocalRing`
* `Algebra.FormallyUnramified.eq_of_isLocalHom`
-/

universe u

open scoped TensorProduct

namespace Algebra

variable {k : Type*} {H : Type u} [Field k] [CommRing H]

/-- **Maps of an unramified algebra to a local ring** are determined by their values at the closed
point. -/
theorem FormallyUnramified.eq_of_isLocalHom {A R : Type*} [CommRing A] [Algebra H A]
    [FormallyUnramified H A] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra H R]
    (π : R →+* k) [IsLocalHom π] {f g : A →ₐ[H] R} (h : ∀ a, π (f a) = π (g a)) : f = g := by
  refine FormallyUnramified.ext_of_iInf (RingHom.ker π) ?_ fun a => ?_
  · refine Ideal.iInf_pow_eq_bot_of_isLocalRing _ (RingHom.ker_ne_top π)
  · rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, RingHom.mem_ker, map_sub, h, sub_self]

variable [Algebra k H] [EssFiniteType k H] [FormallySmooth k H]

/-- The local ring of an étale algebra at a rational point. -/
theorem FormallyEtale.exists_isRegularLocalRing_of_point (A : Type u) [CommRing A] [Algebra H A]
    [EssFiniteType H A] [FormallyEtale H A] (p : A →+* k) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra H R) (f : A →ₐ[H] R) (π : R →+* k),
      IsRegularLocalRing R ∧ EssFiniteType H R ∧ FormallyEtale H R ∧ IsLocalHom π ∧
        ∀ a, π (f a) = p a := by
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p
  let _ : Algebra k A := ((algebraMap H A).comp (algebraMap k H)).toAlgebra
  have : IsScalarTower k H A := .of_algebraMap_eq fun _ => rfl
  have : EssFiniteType k A := .comp k H A
  have : FormallySmooth k A := .comp k H A
  let R := Localization.AtPrime (RingHom.ker p)
  have : FormallyEtale A R := .of_isLocalization (RingHom.ker p).primeCompl
  have hp (y : (RingHom.ker p).primeCompl) : IsUnit (p y) := IsUnit.mk0 _ y.2
  refine ⟨R, inferInstance, inferInstance, IsScalarTower.toAlgHom H A R, IsLocalization.lift hp,
    FormallySmooth.isRegularLocalRing k _, .comp H A R, .comp H A R, ⟨fun x hx => ?_⟩,
    fun a => IsLocalization.lift_eq hp a⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker p).primeCompl x
  refine (IsLocalization.AtPrime.isUnit_mk'_iff R (RingHom.ker p) a s).2 fun ha => hx.ne_zero ?_
  rw [IsLocalization.lift_mk', (RingHom.mem_ker).1 ha, zero_mul]

/-- **A common étale neighbourhood** of two étale algebras with rational points over one point. -/
theorem FormallyEtale.exists_isRegularLocalRing {A B : Type u} [CommRing A] [CommRing B]
    [Algebra H A] [Algebra H B] [EssFiniteType H A] [EssFiniteType H B] [FormallyEtale H A]
    [FormallyEtale H B] (p : A →+* k) (q : B →+* k)
    (h : ∀ x, p (algebraMap H A x) = q (algebraMap H B x)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra H R) (f : A →ₐ[H] R) (g : B →ₐ[H] R)
      (π : R →+* k), IsRegularLocalRing R ∧ EssFiniteType H R ∧ FormallyEtale H R ∧ IsLocalHom π ∧
        (∀ a, π (f a) = p a) ∧ ∀ b, π (g b) = q b := by
  let _ : Algebra H k := (p.comp (algebraMap H A)).toAlgebra
  let p' : A →ₐ[H] k := { p with commutes' := fun _ => rfl }
  let q' : B →ₐ[H] k := { q with commutes' := fun x => (h x).symm }
  have : EssFiniteType H (A ⊗[H] B) := .comp H A _
  have : FormallyEtale H (A ⊗[H] B) := .comp H A _
  obtain ⟨R, _, _, f, π, hR, h₁, h₂, hπ, hf⟩ := exists_isRegularLocalRing_of_point (k := k) (H := H)
    (A ⊗[H] B) (Algebra.TensorProduct.productMap p' q').toRingHom
  refine ⟨R, _, _, f.comp Algebra.TensorProduct.includeLeft,
    f.comp Algebra.TensorProduct.includeRight, π, hR, h₁, h₂, hπ, fun a => (hf _).trans ?_,
    fun b => (hf _).trans ?_⟩
  · exact Algebra.TensorProduct.productMap_left_apply p' q' a
  · exact Algebra.TensorProduct.productMap_right_apply p' q' b

end Algebra
