import Canon.NumberTheory.NumberField.Order.Singularity
import Canon.NumberTheory.NumberField.Order.ClassGroup
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.RegularLocalRing.Defs

open NumberField IsLocalRing
open scoped nonZeroDivisors

namespace SingularitySanity

section Nonsingular

/-- In the ring of integers `𝒪_K` of a number field, every nonzero prime ideal is
nonsingular.
Catalogue: nt-def-regular-nonsingular-local-ring-point. -/
theorem ringOfIntegers_isNonsingular (K : Type*) [Field K] [NumberField K] (p : Ideal (𝓞 K))
    [p.IsPrime] (hp : p ≠ ⊥) : p.IsNonsingular :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hp _

/-- Degenerate case: the zero prime of a domain is never nonsingular (`A_0` is the fraction
field, not a DVR), as the source's ⸢nonzero prime⸣ requires.
Catalogue: nt-def-regular-nonsingular-local-ring-point. -/
theorem not_isNonsingular_bot (A : Type*) [CommRing A] [IsDomain A] :
    ¬ (⊥ : Ideal A).IsNonsingular := by
  intro h
  have : IsDiscreteValuationRing (Localization.AtPrime (⊥ : Ideal A)) := h
  apply IsDiscreteValuationRing.not_isField (Localization.AtPrime (⊥ : Ideal A))
  simp only [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_bot]

/-- Agreement: at a nonsingular prime `p`, the local ring `A_p` is a regular local ring in
Mathlib's sense.
Catalogue: nt-def-regular-nonsingular-local-ring-point. -/
theorem isRegularLocalRing_of_isNonsingular {A : Type*} [CommRing A] [IsDomain A] (p : Ideal A)
    [p.IsPrime] (h : p.IsNonsingular) : IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsDiscreteValuationRing (Localization.AtPrime p) := h
  infer_instance

end Nonsingular

section PlaneSingularity

/-- Test (negative half): the maximal ideal of a discrete valuation ring, where
`dim m/m² = 1` (a nonsingular point), is not a plane singularity.
Catalogue: nt-def-plane-singularity. -/
theorem not_isPlaneSingularity_maximalIdeal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : ¬ (maximalIdeal R).IsPlaneSingularity := by
  have h : Module.finrank (R ⧸ maximalIdeal R) (maximalIdeal R).Cotangent = 1 :=
    IsLocalRing.finrank_CotangentSpace_eq_one R
  unfold Ideal.IsPlaneSingularity
  rw [h]
  decide

/-- Degenerate case: the zero prime of a domain is not a plane singularity (`0/0² = 0`).
Catalogue: nt-def-plane-singularity. -/
theorem not_isPlaneSingularity_bot (A : Type*) [CommRing A] [IsDomain A] :
    ¬ (⊥ : Ideal A).IsPlaneSingularity := by
  have : Subsingleton (⊥ : Ideal A).Cotangent :=
    (Ideal.cotangent_subsingleton_iff _).mpr (by simp only [IsIdempotentElem, Submodule.mul_bot])
  unfold Ideal.IsPlaneSingularity
  rw [Module.finrank_zero_of_subsingleton]
  decide

/-- The augmentation ideal `m = 0 × k²` of the trivial square-zero extension `k ⊕ k²` of a field
`k` (the ring `k[x,y]/(x,y)²`) is prime, with residue field `k`. -/
instance kerIdeal_isPrime (k : Type*) [Field k] :
    (TrivSqZeroExt.kerIdeal k (Fin 2 → k)).IsPrime :=
  RingHom.ker_isPrime (TrivSqZeroExt.fstHom k k (Fin 2 → k))

open TrivSqZeroExt in
/-- Test (positive half): the augmentation ideal `m` of `k[x,y]/(x,y)² = k ⊕ k²` is a plane
singularity. Since `m² = 0`, `m/m² = m ≅ k²` over `A/m = k`, of dimension `2`.
Catalogue: nt-def-plane-singularity. -/
theorem isPlaneSingularity_kerIdeal (k : Type*) [Field k] :
    (kerIdeal k (Fin 2 → k)).IsPlaneSingularity := by
  set m := kerIdeal k (Fin 2 → k)
  have hinj : Function.Injective m.toCotangent := by
    intro x y hxy
    rw [Ideal.toCotangent_eq, kerIdeal_sq, Ideal.mem_bot, sub_eq_zero] at hxy
    exact Subtype.ext hxy
  let e : m ≃ₗ[TrivSqZeroExt k (Fin 2 → k)] m.Cotangent :=
    LinearEquiv.ofBijective m.toCotangent ⟨hinj, m.toCotangent_surjective⟩
  let f : m ≃+ (Fin 2 → k) :=
    { toFun := fun x => (x : TrivSqZeroExt k (Fin 2 → k)).snd
      invFun := fun v => ⟨inr v, (mem_kerIdeal_iff_inr k _ _).mpr rfl⟩
      left_inv := fun x => Subtype.ext ((mem_kerIdeal_iff_inr k _ _).mp x.2).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let i : TrivSqZeroExt k (Fin 2 → k) ⧸ m → k :=
    Ideal.Quotient.lift m (fstHom k k (Fin 2 → k)).toRingHom fun _ ha => ha
  have hi : Function.Bijective i := by
    refine ⟨fun a b hab => ?_, fun r => ⟨Ideal.Quotient.mk m (inl r), rfl⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    show fstHom k k (Fin 2 → k) (a - b) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hab
  have hc : ∀ r c, (e.symm.toAddEquiv.trans f) (r • c) =
      i r • (e.symm.toAddEquiv.trans f) c := by
    intro r c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x, rfl⟩ := e.surjective c
    show f (e.symm (Ideal.Quotient.mk m a • e x)) =
      i (Ideal.Quotient.mk m a) • f (e.symm (e x))
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul, e.symm_apply_apply,
      e.symm_apply_apply]
    show (a * x).snd = a.fst • (x : TrivSqZeroExt k (Fin 2 → k)).snd
    rw [snd_mul, ((mem_kerIdeal_iff_inr k _ _).mp x.2)]
    simp only [snd_inr, fst_inr, MulOpposite.op_zero, zero_smul, add_zero]
  unfold Ideal.IsPlaneSingularity Module.finrank
  rw [rank_eq_of_equiv_equiv i (e.symm.toAddEquiv.trans f) hi hc, ← Module.finrank,
    Module.finrank_fin_fun]

end PlaneSingularity

section MultiplierRing

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]

/-- The multiplier ring of the unit ideal is the ring itself, `R_A = A`.
Catalogue: nt-def-multiplier-ring. -/
theorem multiplierRing_one : (1 : FractionalIdeal S P).multiplierRing = ⊥ := by
  ext x
  show (∀ y ∈ (1 : FractionalIdeal S P), x * y ∈ (1 : FractionalIdeal S P)) ↔
    x ∈ (⊥ : Subalgebra R P)
  rw [Algebra.mem_bot]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff S).mp
      (mul_one x ▸ h 1 ((FractionalIdeal.mem_one_iff S).mpr ⟨1, map_one _⟩))
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩ y hy
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff S).mp hy
    exact (FractionalIdeal.mem_one_iff S).mpr ⟨r * s, map_mul _ _ _⟩

/-- The multiplier ring of an invertible fractional ideal is the ring itself.
Catalogue: nt-def-multiplier-ring. -/
theorem multiplierRing_eq_bot_of_isUnit [IsLocalization S P] {I : FractionalIdeal S P}
    (hI : IsUnit I) :
    I.multiplierRing = ⊥ := by
  obtain ⟨J, hJ⟩ := hI.exists_right_inv
  refine le_antisymm (fun x hx => ?_) bot_le
  replace hx : ∀ y ∈ I, x * y ∈ I := hx
  have hxI : FractionalIdeal.spanSingleton S x * I ≤ I := by
    refine FractionalIdeal.mul_le.mpr fun a ha b hb => ?_
    obtain ⟨z, rfl⟩ := (FractionalIdeal.mem_spanSingleton S).mp ha
    rw [smul_mul_assoc]
    exact (I : Submodule R P).smul_mem z (hx b hb)
  have hx1 : FractionalIdeal.spanSingleton S x ≤ 1 := by
    calc FractionalIdeal.spanSingleton S x
        = FractionalIdeal.spanSingleton S x * I * J := by rw [mul_assoc, hJ, mul_one]
      _ ≤ I * J := FractionalIdeal.mul_le.mpr fun a ha b hb =>
          FractionalIdeal.mul_mem_mul (hxI ha) hb
      _ = 1 := hJ
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff S).mp
    (hx1 (FractionalIdeal.mem_spanSingleton_self S x))
  exact Algebra.mem_bot.mpr ⟨r, hr⟩

/-- Characterisation (easiest instance): a fractional ideal that is itself a ring (contains `1`
and is closed under products), such as `𝒪_K` viewed as a fractional ideal of an order, is its own
multiplier ring.
Catalogue: nt-def-multiplier-ring. -/
theorem coe_multiplierRing_of_isRing {I : FractionalIdeal S P} (h1 : (1 : P) ∈ I)
    (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) : (I.multiplierRing : Set P) = I := by
  ext x
  show (∀ y ∈ I, x * y ∈ I) ↔ x ∈ I
  exact ⟨fun h => mul_one x ▸ h 1 h1, fun hx y hy => hmul x hx y hy⟩

/-- Agreement: a fractional ideal of `R` in `K` is proper (in the sense of
`FractionalIdeal.IsProper`) exactly when it is nonzero with multiplier ring `R`.
Catalogue: nt-def-multiplier-ring. -/
theorem isProper_iff_multiplierRing_eq_bot {K : Type*} [Field K] [Algebra R K]
    (I : FractionalIdeal R⁰ K) : I.IsProper ↔ I ≠ 0 ∧ I.multiplierRing = ⊥ := by
  unfold FractionalIdeal.IsProper
  refine and_congr_right fun _ => ?_
  rw [eq_bot_iff]
  exact ⟨fun h x hx => Algebra.mem_bot.mpr (h x hx), fun h x hx => Algebra.mem_bot.mp (h hx)⟩

/-- Agreement: the underlying submodule of the multiplier ring is Mathlib's submodule quotient
`I / I` (`Submodule.mem_div_iff_forall_mul_mem`).
Catalogue: nt-def-multiplier-ring. -/
theorem toSubmodule_multiplierRing (I : FractionalIdeal S P) :
    Subalgebra.toSubmodule I.multiplierRing = (I : Submodule R P) / I := by
  ext x
  show (∀ y ∈ I, x * y ∈ I) ↔ x ∈ (I : Submodule R P) / I
  exact Submodule.mem_div_iff_forall_mul_mem.symm

end MultiplierRing

section NonsingularAt

/-- Every domain (in particular every order) is nonsingular at `q = 1`, vacuously: no
prime ideal contains `1`.
Catalogue: nt-def-order-nonsingular-at-an-integer-q. -/
theorem isNonsingularAt_one (A : Type*) [CommRing A] [IsDomain A] : Ring.IsNonsingularAt A 1 := by
  intro p hp h1
  rw [Nat.cast_one] at h1
  exact absurd (p.eq_top_of_isUnit_mem h1 isUnit_one) hp.ne_top

/-- Degenerate case: no domain is nonsingular at `q = 0`, since the zero prime contains `0`.
Catalogue: nt-def-order-nonsingular-at-an-integer-q. -/
theorem not_isNonsingularAt_zero (A : Type*) [CommRing A] [IsDomain A] :
    ¬ Ring.IsNonsingularAt A 0 := by
  intro h
  exact not_isNonsingular_bot A (h ⊥ (by rw [Nat.cast_zero]; exact (⊥ : Ideal A).zero_mem))

/-- The maximal order `𝒪_K` is nonsingular at every positive integer `q`.
Catalogue: nt-def-order-nonsingular-at-an-integer-q. -/
theorem ringOfIntegers_isNonsingularAt (K : Type*) [Field K] [NumberField K] {q : ℕ}
    (hq : 0 < q) : Ring.IsNonsingularAt (𝓞 K) q := by
  intro p _ hqp
  refine ringOfIntegers_isNonsingular K p fun hp => ?_
  rw [hp, Ideal.mem_bot, Nat.cast_eq_zero] at hqp
  exact hq.ne' hqp

end NonsingularAt

end SingularitySanity
