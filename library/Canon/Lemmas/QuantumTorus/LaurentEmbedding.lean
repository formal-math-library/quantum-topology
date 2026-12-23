/-
The skew field of a quantum torus inside its Laurent series.
-/
import Canon.Lemmas.Cluster.SeedMutation
import Canon.Lemmas.Skein.QuantumTorusLattice
import Mathlib.RingTheory.LaurentSeries

/-!
# The skew field of a quantum torus inside its Laurent series

A functional `ℓ` on the lattice of a quantum torus embeds the skew field of fractions in the
division ring of its Laurent series, with the generator `e y` in the degree `ℓ y`.  Every power
series has a value there at a generator `e v` with `ℓ v = 1`.  So the conjugation by the quantum
dilogarithm of a generator makes sense, although the series is not an element of the skew field.

## Main definitions

* `Skein.QuantumTorus.seriesAt`: the value of a power series at an element of degree one.
* `Skein.QuantumTorus.laurentEmbed`: the skew field of fractions in its Laurent series.

## Main results

* `Skein.QuantumTorus.seriesAt_mul_laurentEmbed`: how a power series with the difference relation
  of the quantum dilogarithm passes a generator.
-/

noncomputable section

namespace Skein.QuantumTorus

open Cluster

section Laurent

variable {D : Type*} [DivisionRing D]

/-- A Laurent series with coefficients in a division ring is invertible or zero. -/
theorem isUnit_or_eq_zero (x : LaurentSeries D) : IsUnit x ∨ x = 0 := by
  refine or_iff_not_imp_right.2 fun hx => ?_
  rw [← LaurentSeries.single_order_mul_powerSeriesPart x]
  refine IsUnit.mul ⟨⟨.single x.order 1, .single (-x.order) 1, ?_, ?_⟩, rfl⟩
    ((PowerSeries.isUnit_iff_constantCoeff.2 ?_).map (HahnSeries.ofPowerSeries ℤ D))
  · rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  · rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      isUnit_iff_ne_zero]
    simpa using hx

/-- The Laurent series with coefficients in a division ring form a division ring. -/
abbrev laurentDivisionRing : DivisionRing (LaurentSeries D) :=
  .ofIsUnitOrEqZero isUnit_or_eq_zero

attribute [local instance] laurentDivisionRing

variable {R : Type*} [CommRing R] [Algebra R D]

/-- The power series `f` in an element `x` of degree one, as a Laurent series. -/
def seriesAt (f : PowerSeries R) (x : D) : LaurentSeries D :=
  HahnSeries.ofPowerSeries ℤ D (PowerSeries.mk fun n => PowerSeries.coeff n f • x ^ n)

/-- The value of a product is the product of the values. -/
theorem seriesAt_mul (f g : PowerSeries R) (x : D) :
    seriesAt (f * g) x = seriesAt f x * seriesAt g x := by
  rw [seriesAt, seriesAt, seriesAt, ← map_mul]
  congr 1
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_mul_smul_comm, ← pow_add,
    Finset.HasAntidiagonal.mem_antidiagonal.1 hp]

/-- The value of `1 + c X`. -/
theorem seriesAt_one_add (c : R) (x : D) :
    seriesAt (1 + PowerSeries.C c * PowerSeries.X) x = 1 + HahnSeries.single 1 (c • x) := by
  have h : (PowerSeries.mk fun n =>
      PowerSeries.coeff n (1 + PowerSeries.C c * PowerSeries.X) • x ^ n) =
        1 + PowerSeries.C (c • x) * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_one]
  rw [seriesAt, h, map_add, map_one, map_mul, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- If `x y = c y x`, then a power series in `x` passes `y` as `f(x) y = y f(c x)`. -/
theorem seriesAt_mul_single (f : PowerSeries R) {x y : D} {c : R} (h : x * y = c • (y * x))
    (n : ℤ) : seriesAt f x * HahnSeries.single n y =
      HahnSeries.single n y * seriesAt (PowerSeries.rescale c f) x := by
  have hpow : ∀ m : ℕ, x ^ m * y = c ^ m • (y * x ^ m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ, ← pow_succ']
  have hy : HahnSeries.single n y =
      HahnSeries.single n 1 * HahnSeries.ofPowerSeries ℤ D (PowerSeries.C y) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero,
      one_mul]
  have hc : ∀ z : LaurentSeries D, z * HahnSeries.single n 1 = HahnSeries.single n 1 * z :=
    fun z => by
      ext m
      rw [← sub_add_cancel m n, HahnSeries.coeff_mul_single_add, HahnSeries.coeff_single_mul_add,
        one_mul, mul_one]
  rw [hy, ← mul_assoc, hc, mul_assoc, mul_assoc, seriesAt, seriesAt, ← map_mul, ← map_mul]
  congr 2
  ext m
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_rescale, smul_mul_assoc, hpow, smul_smul, mul_smul_comm, mul_comm]

/-- The value of a series that is not zero, at an element that is not zero, is not zero. -/
theorem seriesAt_ne_zero [FaithfulSMul R D] {f : PowerSeries R} (hf : f ≠ 0) {x : D} (hx : x ≠ 0) :
    seriesAt f x ≠ 0 := by
  obtain ⟨n, hn⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.2 hf
  intro h
  have h0 := (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  have h1 := congrArg (PowerSeries.coeff n) h0
  rw [PowerSeries.coeff_mk, map_zero, Algebra.smul_def] at h1
  exact hn ((FaithfulSMul.algebraMap_eq_zero_iff R D).1
    ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ hx)))

end Laurent

section Series

variable {R : Type*} [CommRing R]

/-- A power series with the difference relation `ψ(q ^ 2 x) = (1 + q x) ψ(x)` satisfies, for every
integer `s`, the relation `ψ(q ^ (2 (s + 1)) x) = (1 + q ^ (2 s + 1) x) ψ(q ^ (2 s) x)`. -/
theorem rescale_add_one {p : Rˣ} {ψ : PowerSeries R}
    (hψ : PowerSeries.rescale ((p : R) ^ 2) ψ = (1 + PowerSeries.C (p : R) * PowerSeries.X) * ψ)
    (s : ℤ) : PowerSeries.rescale ((p ^ (2 * (s + 1)) : Rˣ) : R) ψ =
      (1 + PowerSeries.C ((p ^ (2 * s + 1) : Rˣ) : R) * PowerSeries.X) *
        PowerSeries.rescale ((p ^ (2 * s) : Rˣ) : R) ψ := by
  have h1 : ((p ^ (2 * (s + 1)) : Rˣ) : R) = (p : R) ^ 2 * ((p ^ (2 * s) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    congr 2
    push_cast
    ring
  have h2 : ((p ^ (2 * s + 1) : Rˣ) : R) = ((p ^ (2 * s) : Rˣ) : R) * p := by
    rw [zpow_add_one, Units.val_mul]
  have h3 : PowerSeries.rescale ((p ^ (2 * s) : Rˣ) : R) (PowerSeries.C (p : R)) =
      PowerSeries.C (p : R) := by
    ext n
    rcases n with _ | n <;> simp [PowerSeries.coeff_C]
  rw [h1, PowerSeries.rescale_mul, RingHom.comp_apply, hψ, map_mul, map_add, map_one, map_mul,
    PowerSeries.rescale_X, h2, h3, map_mul]
  ring

end Series

section Embedding

variable {R : Type*} [CommRing R] [IsDomain R] {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ]

/-- The quantum torus in the Laurent series: `e y` in the degree `ℓ y`. -/
def laurentHom (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (ℓ : Λ →+ ℤ) :
    QuantumTorus R q ω →ₐ[R] LaurentSeries (FractionField R q ω) :=
  QuantumTorus.lift (fun y => HahnSeries.single (ℓ y) (toFractionField q ω (e q ω y)))
    (fun a b => by
      rw [HahnSeries.single_mul_single, FractionField.toFractionField_e_mul, map_add]
      exact (HahnSeries.single.linearMap (R := R) (ℓ a + ℓ b)).map_smul _ _)
    (by rw [map_zero, e_zero, map_one, HahnSeries.single_zero_one])

variable {q : Rˣ} {ω : Λ →+ Λ →+ ℤ} {ℓ : Λ →+ ℤ}

/-- The value on a generator. -/
theorem laurentHom_e (y : Λ) : laurentHom q ω ℓ (e q ω y) =
    HahnSeries.single (ℓ y) (toFractionField q ω (e q ω y)) :=
  lift_e _ _ _ y

/-- The quantum torus embeds in the Laurent series. -/
theorem laurentHom_injective : Function.Injective (laurentHom q ω ℓ) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP => (basis q ω).ext_elem fun y => ?_
  set π := (basis q ω).constr R fun z => if ℓ z = ℓ y then e q ω z else 0
  have hπ : ∀ z, π (e q ω z) = if ℓ z = ℓ y then e q ω z else 0 := fun z => by
    rw [← basis_apply, Module.Basis.constr_basis, basis_apply]
  have h1 := LinearMap.congr_fun (linearMap_ext (f := (toFractionField q ω).toLinearMap ∘ₗ π)
    (g := HahnSeries.coeff.linearMap (ℓ y) ∘ₗ (laurentHom q ω ℓ).toLinearMap) fun a => by
      change toFractionField q ω (π (e q ω a)) = (laurentHom q ω ℓ (e q ω a)).coeff (ℓ y)
      rw [hπ, laurentHom_e]
      split_ifs with h
      · rw [← h, HahnSeries.coeff_single_same]
      · rw [map_zero, HahnSeries.coeff_single_of_ne (Ne.symm h)]) P
  have h2 := LinearMap.congr_fun (linearMap_ext (f := (basis q ω).coord y ∘ₗ π)
    (g := (basis q ω).coord y) fun a => by
      change (basis q ω).coord y (π (e q ω a)) = (basis q ω).coord y (e q ω a)
      rw [hπ]
      split_ifs with h
      · rfl
      · rw [map_zero, ← basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (fun h' => h (by rw [h']))]) P
  have h3 : π P = 0 := toFractionField_eq_zero_iff.1 (h1.trans (by
    change (laurentHom q ω ℓ P).coeff (ℓ y) = 0
    rw [hP, HahnSeries.coeff_zero]))
  rw [map_zero, Finsupp.zero_apply]
  exact h2.symm.trans ((congrArg ((basis q ω).coord y) h3).trans (map_zero _))

attribute [local instance] laurentDivisionRing

/-- The skew field of fractions in the Laurent series: `e y` in the degree `ℓ y`. -/
def laurentEmbed (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (ℓ : Λ →+ ℤ) :
    FractionField R q ω →ₐ[R] LaurentSeries (FractionField R q ω) :=
  FractionField.lift (laurentHom q ω ℓ) laurentHom_injective

/-- The value on a generator. -/
theorem laurentEmbed_e (y : Λ) : laurentEmbed q ω ℓ (toFractionField q ω (e q ω y)) =
    HahnSeries.single (ℓ y) (toFractionField q ω (e q ω y)) := by
  rw [laurentEmbed, FractionField.lift_toFractionField, laurentHom_e]

/-- The skew field of fractions embeds in the Laurent series. -/
theorem laurentEmbed_injective : Function.Injective (laurentEmbed q ω ℓ) :=
  FractionField.lift_injective _ _

end Embedding

/-- The scalars embed in the skew field of fractions. -/
theorem FractionField.faithfulSMul {R : Type*} [CommRing R] [IsDomain R] {Λ : Type*}
    [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {q : Rˣ} :
    FaithfulSMul R (FractionField R q ω) :=
  (faithfulSMul_iff_algebraMap_injective R _).2
    (toFractionField_injective.comp QuantumTorus.algebraMap_injective)

/-- Two algebra maps on the skew field of fractions differ by the conjugation by `u` if they do so
on the generators. -/
theorem eq_conj {R : Type*} [CommRing R] [IsDomain R] {Λ : Type*} [AddCommGroup Λ]
    [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {q : Rˣ} {E : Type*} [DivisionRing E] [Algebra R E]
    {f g : FractionField R q ω →ₐ[R] E} {u : E} (hu : u ≠ 0)
    (h : ∀ y, g (toFractionField q ω (e q ω y)) =
      u * f (toFractionField q ω (e q ω y)) * u⁻¹) (x : FractionField R q ω) :
    g x = u * f x * u⁻¹ :=
  DFunLike.congr_fun (FractionField.algHom_ext_e
    (ψ := (MulSemiringAction.toAlgHom R E (ConjAct.toConjAct (Units.mk0 u hu))).comp f) h) x

section Conjugation

attribute [local instance] laurentDivisionRing

variable {R : Type*} [CommRing R] [IsDomain R] {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ]
  {ω : Λ →+ Λ →+ ℤ} {q qk : Rˣ} {ℓ : Λ →+ ℤ}

/-- The image of a factor `1 + p ^ (2 a + 1) • e v` is the value of a series. -/
theorem laurentEmbed_dilogFactor {v : Λ} (hv : ℓ v = 1) (p : Rˣ) (a : ℤ) :
    laurentEmbed q ω ℓ (dilogFactor p (toFractionField q ω (e q ω v)) a) =
      seriesAt (1 + PowerSeries.C ((p ^ (2 * a + 1) : Rˣ) : R) * PowerSeries.X)
        (toFractionField q ω (e q ω v)) := by
  rw [seriesAt_one_add, dilogFactor, map_add, map_one, map_smul, laurentEmbed_e, hv]
  exact congrArg _ ((HahnSeries.single.linearMap (R := R) (1 : ℤ)).map_smul _ _).symm

/-- The ratio of quantum dilogarithms is a ratio of power series: for a power series `ψ` with the
difference relation, `ψ(p ^ (2 s) X) = G s * ψ(X)`. -/
theorem seriesAt_rescale {v : Λ} (hv : ℓ v = 1) {p : Rˣ} {ψ : PowerSeries R}
    (hψ : PowerSeries.rescale ((p : R) ^ 2) ψ = (1 + PowerSeries.C (p : R) * PowerSeries.X) * ψ)
    (s : ℤ) :
    seriesAt (PowerSeries.rescale ((p ^ (2 * s) : Rˣ) : R) ψ) (toFractionField q ω (e q ω v)) =
      laurentEmbed q ω ℓ (dilogRatio p (toFractionField q ω (e q ω v)) s) *
        seriesAt ψ (toFractionField q ω (e q ω v)) := by
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  have hne := dilogFactor_e_ne_zero (R := R) (q := q) (ω := ω) p hv0
  have hcomm : ∀ a c : ℤ, Commute (dilogFactor p (toFractionField q ω (e q ω v)) a)
      (dilogRatio p (toFractionField q ω (e q ω v)) c) := fun a c =>
    DilogTwist.commute_factor (DilogTwist.commute_ratio (Commute.refl _) c).symm a
  induction s using Int.induction_on with
  | zero => simp [dilogRatio_zero]
  | succ s ih =>
    rw [rescale_add_one hψ, seriesAt_mul, ih, ← laurentEmbed_dilogFactor hv, ← mul_assoc, ← map_mul,
      (hcomm _ _).eq, dilogRatio_add_one hne]
  | pred s ih =>
    have h1 := rescale_add_one hψ (-(s : ℤ) - 1)
    have h2 := dilogRatio_add_one hne (-(s : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2, seriesAt_mul, ← laurentEmbed_dilogFactor hv (q := q) (ω := ω),
      ← (hcomm _ _).eq, map_mul, mul_assoc] at ih
    exact mul_left_cancel₀ ((map_ne_zero_iff _ laurentEmbed_injective).2 (hne _)) ih

/-- Passing a generator `e y` through the series: `ψ(X) e y = e y G(-s y) ψ(X)` in a direction
`(v, s)` for the parameter `p`. -/
theorem seriesAt_mul_laurentEmbed {v : Λ} (hv : ℓ v = 1) {p : Rˣ} {ψ : PowerSeries R}
    (hψ : PowerSeries.rescale ((p : R) ^ 2) ψ = (1 + PowerSeries.C (p : R) * PowerSeries.X) * ψ)
    {s : Λ →+ ℤ} (hs : DilogTwist.IsDirection q p ω v s) (y : Λ) :
    seriesAt ψ (toFractionField q ω (e q ω v)) *
        laurentEmbed q ω ℓ (toFractionField q ω (e q ω y)) =
      laurentEmbed q ω ℓ (toFractionField q ω (e q ω y) *
        dilogRatio p (toFractionField q ω (e q ω v)) (-s y)) *
          seriesAt ψ (toFractionField q ω (e q ω v)) := by
  have h := hs.mul_comm (toFractionField q ω) y
  have h1 : toFractionField q ω (e q ω v) * toFractionField q ω (e q ω y) =
      ((p ^ (2 * -s y) : Rˣ) : R) • (toFractionField q ω (e q ω y) *
        toFractionField q ω (e q ω v)) := by
    rw [h, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add, mul_neg, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul]
  rw [laurentEmbed_e, seriesAt_mul_single ψ h1, seriesAt_rescale hv hψ, map_mul, laurentEmbed_e,
    mul_assoc]

end Conjugation

end Skein.QuantumTorus

end
