/-
Functionals on Dedekind domains whose pairing has a given radical.
-/
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite

/-!
# Dualising functionals

On a Dedekind domain over an infinite field there is for every element `s ≠ 0` a functional `τ`
such that the pairing `τ (a * b)` has the multiples of `s` as its radical.  This remains so with
coefficients in an algebra.

* `SatakeTheory.CoarseFunctor.IsDualising`: these functionals.
* `SatakeTheory.CoarseFunctor.exists_isDualising`: they exist.
* `SatakeTheory.CoarseFunctor.IsDualising.dvd_of_forall`: coefficients.
-/

open TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A functional on an algebra whose pairing has the multiples of an element as its radical. -/
def IsDualising (s : A) (τ : A →ₗ[k] k) : Prop :=
  ∀ a, (∀ b, τ (a * b) = 0) ↔ s ∣ a

/-- A non-zero element of a Dedekind domain over an infinite field has a dualising functional. -/
theorem exists_isDualising [Infinite k] [IsDedekindDomain A] {s : A} (hs : s ≠ 0) :
    ∃ τ : A →ₗ[k] k, IsDualising s τ := by
  let I : Ideal A := Ideal.span {s}
  have : Fintype {J // J ∣ I} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd I (by simpa [I] using hs)
  let ann (J : Ideal A) : Subspace k (Module.Dual k A) := (J.restrictScalars k).dualAnnihilator
  let p (J : {J : {J // J ∣ I} // J.1 ≠ I}) : Subspace k (ann I) :=
    (ann J.1.1).comap (ann I).subtype
  have hp : ⋃ J, (p J : Set (ann I)) ≠ Set.univ := fun h ↦ by
    obtain ⟨⟨⟨J, hJ⟩, hne⟩, htop⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    refine hne (le_antisymm ?_ (Ideal.dvd_iff_le.1 hJ))
    exact (Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := I.restrictScalars k)
      (W' := J.restrictScalars k)).1 fun φ hφ ↦ (htop.ge trivial : (⟨φ, hφ⟩ : ann I) ∈ p _)
  obtain ⟨τ, hτ⟩ := (Set.ne_univ_iff_exists_notMem _).1 hp
  have hI : ∀ a ∈ I, τ.1 a = 0 := (Submodule.mem_dualAnnihilator _).1 τ.2
  let J : Ideal A :=
    { carrier := {a | ∀ b, τ.1 (a * b) = 0}
      add_mem' := fun ha hb x ↦ by rw [add_mul, map_add, ha, hb, add_zero]
      zero_mem' := fun x ↦ by rw [zero_mul, map_zero]
      smul_mem' := fun c a ha b ↦ by rw [smul_eq_mul, mul_assoc, mul_left_comm]; exact ha _ }
  have hle : I ≤ J := fun a ha b ↦ hI _ (I.mul_mem_right b ha)
  have hJ : J = I := by
    by_contra hne
    refine hτ (Set.mem_iUnion.2 ⟨⟨⟨J, Ideal.dvd_iff_le.2 hle⟩, hne⟩, ?_⟩)
    exact (Submodule.mem_dualAnnihilator _).2 fun a ha ↦ by simpa using ha 1
  exact ⟨τ.1, fun a ↦ (Iff.of_eq (congrArg (a ∈ ·) hJ)).trans Ideal.mem_span_singleton⟩

variable {R : Type*} [CommRing R] [Algebra k R]

variable (R) in
/-- A functional with coefficients. -/
noncomputable def extendFunctional (τ : A →ₗ[k] k) : R ⊗[k] A →ₗ[R] R :=
  (AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ τ.baseChange R

/-- The values of a functional with coefficients. -/
@[simp]
theorem extendFunctional_tmul (τ : A →ₗ[k] k) (r : R) (a : A) :
    extendFunctional R τ (r ⊗ₜ a) = τ a • r := by
  simp [extendFunctional]

/-- Linear maps of the coefficients commute with a functional with coefficients. -/
theorem extendFunctional_rTensor {R' : Type*} [CommRing R'] [Algebra k R'] (τ : A →ₗ[k] k)
    (d : R →ₗ[k] R') (x : R ⊗[k] A) :
    extendFunctional R' τ (d.rTensor A x) = d (extendFunctional R τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp

namespace IsDualising

variable {s : A} {τ : A →ₗ[k] k} (hτ : IsDualising s τ)

include hτ

/-- A dualising functional with coefficients vanishes on the multiples of the element. -/
theorem extendFunctional_mul (x : R ⊗[k] A) : extendFunctional R τ (1 ⊗ₜ s * x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | tmul r a => simp [(hτ s).2 dvd_rfl a]

/-- The radical of the pairing of a dualising functional with coefficients. -/
theorem dvd_of_forall {x : R ⊗[k] A} (hx : ∀ b : A, extendFunctional R τ (x * 1 ⊗ₜ b) = 0) :
    (1 : R) ⊗ₜ[k] s ∣ x := by
  let e := Module.Free.chooseBasis k R
  obtain ⟨f, rfl⟩ := (equivFinsuppOfBasisLeft (N := A) e).symm.surjective x
  have hf (i) : s ∣ f i := (hτ _).1 fun b ↦ by
    have h : extendFunctional R τ ((equivFinsuppOfBasisLeft e).symm f * 1 ⊗ₜ b) =
        Finsupp.linearCombination k e (f.mapRange (τ ∘ (· * b)) (by simp)) := by
      rw [equivFinsuppOfBasisLeft_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hx b] at h
    simpa using (congrArg (fun r ↦ e.repr r i) h).symm
  rw [equivFinsuppOfBasisLeft_symm_apply]
  exact Finset.dvd_sum fun i _ ↦ by
    obtain ⟨b, hb⟩ := hf i
    exact ⟨e i ⊗ₜ b, by simp [hb]⟩

end IsDualising

end SatakeTheory.CoarseFunctor
