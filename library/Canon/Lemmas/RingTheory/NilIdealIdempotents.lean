/-
Rings that are finite-dimensional modulo a nil ideal: primitive idempotents and locality.
-/
import Canon.Lemmas.RingTheory.PrimitiveIdempotents
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Rings that are finite-dimensional modulo a nil ideal

Let `R` be an algebra over a field `k`, not necessarily commutative, and let `J` be a two-sided
ideal of `R` all of whose elements are nilpotent, with `R ⧸ J` of finite dimension over `k`.
Idempotents and units lift from `R ⧸ J` to `R`, so `R` inherits from the finite-dimensional
algebra `R ⧸ J` the decomposition of the unit into primitive idempotents and the criterion for
locality.  The ideal is given as a `k`-subspace `J` of `R` that is stable under multiplication
on both sides, so that the quotient `R ⧸ J` is the quotient vector space.

## Main results

* `RingHom.isUnit_of_isUnit_map_of_ker_isNilpotent`: units lift along a surjective ring
  homomorphism with nil kernel.
* `IsLocalRing.of_surjective_of_ker_isNilpotent`: a nonzero ring that maps onto a local ring
  with nil kernel is local.
* `FiniteDimensional.exists_completeOrthogonalIdempotents_primitive_of_nil`: the unit of `R` is
  a sum of finitely many pairwise orthogonal primitive idempotents.
* `FiniteDimensional.isLocalRing_of_forall_idempotent_of_nil`: if `R` is not zero and `0` and
  `1` are its only idempotents, `R` is a local ring.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

section Lift

variable {R S : Type*} [Ring R] [Ring S]

/-- Units lift along a surjective ring homomorphism whose kernel consists of nilpotent
elements. -/
theorem RingHom.isUnit_of_isUnit_map_of_ker_isNilpotent (f : R →+* S)
    (hf : Function.Surjective f) (h : ∀ x ∈ RingHom.ker f, IsNilpotent x) {a : R}
    (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨b, hb⟩ := hf (↑u⁻¹ : S)
  have h1 : IsUnit (a * b) := by
    have hn : IsNilpotent (1 - a * b) := h _ (by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, ← hu, hb, Units.mul_inv, sub_self])
    simpa using hn.isUnit_one_sub
  have h2 : IsUnit (b * a) := by
    have hn : IsNilpotent (1 - b * a) := h _ (by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, ← hu, hb, Units.inv_mul, sub_self])
    simpa using hn.isUnit_one_sub
  obtain ⟨v, hv⟩ := h1
  obtain ⟨w, hw⟩ := h2
  have hr : a * (b * ↑v⁻¹) = 1 := by rw [← mul_assoc, ← hv, Units.mul_inv]
  have hl : (↑w⁻¹ * b) * a = 1 := by rw [mul_assoc, ← hw, Units.inv_mul]
  have heq : (↑w⁻¹ * b : R) = b * ↑v⁻¹ := by
    calc (↑w⁻¹ * b : R) = (↑w⁻¹ * b) * (a * (b * ↑v⁻¹)) := by rw [hr, mul_one]
      _ = ((↑w⁻¹ * b) * a) * (b * ↑v⁻¹) := (mul_assoc _ _ _).symm
      _ = b * ↑v⁻¹ := by rw [hl, one_mul]
  exact isUnit_iff_exists.2 ⟨b * ↑v⁻¹, hr, by rw [← heq, hl]⟩

/-- A nonzero ring that maps onto a local ring with a kernel consisting of nilpotent elements
is a local ring. -/
theorem IsLocalRing.of_surjective_of_ker_isNilpotent [Nontrivial R] [IsLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f) (h : ∀ x ∈ RingHom.ker f, IsNilpotent x) :
    IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (IsLocalRing.isUnit_or_isUnit_of_add_one (a := f a) (b := f (1 - a))
      (by rw [← map_add, add_sub_cancel, map_one])).imp
      (f.isUnit_of_isUnit_map_of_ker_isNilpotent hf h)
      (f.isUnit_of_isUnit_map_of_ker_isNilpotent hf h)

end Lift

namespace FiniteDimensional

variable (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R] (J : Submodule k R)
  [FiniteDimensional k (R ⧸ J)]

/-- A subspace of an algebra that is stable under multiplication on both sides, as a two-sided
ideal; the quotient ring is finite-dimensional when the quotient space is. -/
theorem exists_ideal_of_submodule (hl : ∀ a : R, ∀ x ∈ J, a * x ∈ J)
    (hr : ∀ a : R, ∀ x ∈ J, x * a ∈ J) :
    ∃ (I : Ideal R) (_ : I.IsTwoSided), (∀ x, x ∈ I ↔ x ∈ J) ∧ FiniteDimensional k (R ⧸ I) := by
  let I : Ideal R :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun a x hx => hl a x hx }
  have hI : I.IsTwoSided := ⟨fun {x} a hx => hr a x hx⟩
  refine ⟨I, hI, fun x => Iff.rfl, ?_⟩
  have hle : J ≤ LinearMap.ker (Ideal.Quotient.mkₐ k I).toLinearMap := fun x hx => by
    rw [LinearMap.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  refine Module.Finite.of_surjective (J.liftQ (Ideal.Quotient.mkₐ k I).toLinearMap hle) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨J.mkQ x, rfl⟩

include k in
/-- In an algebra that is finite-dimensional modulo a nil two-sided ideal, the unit is a sum of
finitely many pairwise orthogonal primitive idempotents: nonzero idempotents `e i` such that the
only idempotents `g` with `e i * g = g = g * e i` are `0` and `e i`. -/
theorem exists_completeOrthogonalIdempotents_primitive_of_nil
    (hl : ∀ a : R, ∀ x ∈ J, a * x ∈ J) (hr : ∀ a : R, ∀ x ∈ J, x * a ∈ J)
    (hnil : ∀ x ∈ J, IsNilpotent x) :
    ∃ (n : ℕ) (e : Fin n → R), CompleteOrthogonalIdempotents e ∧ ∀ i, e i ≠ 0 ∧
      ∀ g : R, IsIdempotentElem g → e i * g = g → g * e i = g → g = 0 ∨ g = e i := by
  obtain ⟨I, hI, hIJ, hfd⟩ := exists_ideal_of_submodule k J hl hr
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk I), IsNilpotent x := fun x hx =>
    hnil x ((hIJ x).1 (by rwa [Ideal.mk_ker] at hx))
  obtain ⟨n, e', he', hprim⟩ := exists_completeOrthogonalIdempotents_primitive k (E := R ⧸ I)
  obtain ⟨e, he, hee'⟩ := he'.lift_of_isNilpotent_ker (Ideal.Quotient.mk I) hker
    fun i => Ideal.Quotient.mk_surjective (e' i)
  have hmk : ∀ i, Ideal.Quotient.mk I (e i) = e' i := fun i => congrFun hee' i
  have hzero : ∀ g : R, IsIdempotentElem g → Ideal.Quotient.mk I g = 0 → g = 0 := fun g hg h0 =>
    hg.eq_zero_of_isNilpotent (hker g (by rwa [RingHom.mem_ker]))
  refine ⟨n, e, he, fun i => ⟨fun h0 => (hprim i).1 ?_, fun g hg hlg hrg => ?_⟩⟩
  · rw [← hmk, h0, map_zero]
  · rcases (hprim i).2 (Ideal.Quotient.mk I g) (hg.map _)
      (by rw [← hmk, ← map_mul, hlg]) (by rw [← hmk, ← map_mul, hrg]) with h0 | h1
    · exact Or.inl (hzero g hg h0)
    · right
      have hidem : IsIdempotentElem (e i - g) := by
        show (e i - g) * (e i - g) = e i - g
        rw [mul_sub, sub_mul, sub_mul, (he.idem i).eq, hlg, hrg, hg.eq, sub_self, sub_zero]
      have h2 := hzero (e i - g) hidem (by rw [map_sub, hmk, h1, sub_self])
      exact (sub_eq_zero.1 h2).symm

include k in
/-- A nonzero algebra that is finite-dimensional modulo a nil two-sided ideal and whose only
idempotents are `0` and `1` is a local ring. -/
theorem isLocalRing_of_forall_idempotent_of_nil [Nontrivial R]
    (hl : ∀ a : R, ∀ x ∈ J, a * x ∈ J) (hr : ∀ a : R, ∀ x ∈ J, x * a ∈ J)
    (hnil : ∀ x ∈ J, IsNilpotent x) (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsLocalRing R := by
  obtain ⟨I, hI, hIJ, hfd⟩ := exists_ideal_of_submodule k J hl hr
  have hker : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk I), IsNilpotent x := fun x hx =>
    hnil x ((hIJ x).1 (by rwa [Ideal.mk_ker] at hx))
  have hnt : Nontrivial (R ⧸ I) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h1 : IsNilpotent (1 : R) := hker 1 (by rw [RingHom.mem_ker, map_one, h10])
    exact one_ne_zero (IsIdempotentElem.one.eq_zero_of_isNilpotent h1)
  have hidem : ∀ e : R ⧸ I, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk I)
      hker e' (Ideal.Quotient.mk_surjective e') he'
    rcases h e he with h0 | h1
    · exact Or.inl (by rw [h0, map_zero])
    · exact Or.inr (by rw [h1, map_one])
  have hloc : IsLocalRing (R ⧸ I) := isLocalRing_of_forall_idempotent k hidem
  exact IsLocalRing.of_surjective_of_ker_isNilpotent (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective hker

end FiniteDimensional
