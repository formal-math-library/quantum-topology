import Canon.Lemmas.AlgebraicGeometry.PositiveChart
import Mathlib.Algebra.Algebra.Rat

/-!
# The sheared plane: charts related by transition maps which are not monomial

The complement `U` of the curve `1 + x = 0` in the two-dimensional split torus over `ℚ`, with
coordinates `x` and `y`, has for each integer `s` the chart with coordinates `x` and
`y (1 + x) ^ s`: the shear `(x, y) ↦ (x, y (1 + x) ^ s)` is an automorphism of `U`, and followed
by the inclusion of `U` in the torus it is an open immersion with dense image. In the chart `s`
a character of the chart `t` is a character times a power of `1 + x`, a quotient of two sums of
characters which is not a character when `s ≠ t`.

## Main definitions

* `PositiveChart.ShearRing`: the ring of regular functions of `U`, the localization of
  `ℚ[x, x⁻¹, y, y⁻¹]` at `1 + x`.
* `PositiveChart.shearHom`: the homomorphism from the regular functions of the torus to those
  of `U` which sends `x` to `x` and `y` to `y (1 + x) ^ s`.
* `PositiveChart.shearChart`: the chart of `U` with coordinates `x` and `y (1 + x) ^ s`.

## Main results

* `Scheme.PartialIso.coordinateHom_symm_partialIso`: the coordinates of the chart inverse to a
  dominant open immersion of affine schemes.
* `PositiveChart.chartSum_shearChart`: the sums of characters in the chart `s`.
* `PositiveChart.basicOpen_le_domain_shearChart`: the chart `s` is defined wherever `1 + x`
  does not vanish.
* `PositiveChart.isQuotient_shearChart`: the transition maps between the charts are positive.
-/

open CategoryTheory AddMonoidAlgebra

namespace AlgebraicGeometry.Scheme.PartialIso

variable {A B : CommRingCat.{0}}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The coordinates of the chart inverse to a dominant open immersion `Spec B ⟶ Spec A` of
affine schemes, given by a ring homomorphism `g : A ⟶ B`: a regular function on `Spec A` is
sent to its image by `g`, as a rational function on `Spec B`. -/
theorem coordinateHom_symm_partialIso [IsDomain B] (g : A ⟶ B) [IsOpenImmersion (Spec.map g)]
    [IsDominant (Spec.map g)] (a : A) :
    coordinateHom (Scheme.Hom.partialIso (Spec.map g)).symm a =
      algebraMap B (Spec B).functionField (g.hom a) := by
  have h1 : Spec.map (CommRingCat.ofHom
      (coordinateHom (Scheme.Hom.partialIso (Spec.map g)).symm)) =
      Spec.map (g ≫ StructureSheaf.toStalk B _) := by
    rw [specMap_coordinateHom, Spec.map_comp, ← Spec.fromSpecStalk_eq']
    simp
    rfl
  exact congrArg (fun φ => φ.hom a) (Spec.map_injective h1)

end AlgebraicGeometry.Scheme.PartialIso

namespace AlgebraicGeometry.PositiveChart

section Ring

/-- The sum of characters `1 + x` of the two-dimensional torus with coordinates `x`, `y`. -/
noncomputable def shearDivisor : AddMonoidAlgebra ℕ (ℤ × ℤ) := 1 + single (1, 0) 1

/-- The regular function `1 + x` on the two-dimensional torus over `ℚ`. -/
noncomputable def shearFunction : AddMonoidAlgebra ℚ (ℤ × ℤ) := 1 + single (1, 0) 1

theorem ratSum_shearDivisor : ratSum (ℤ × ℤ) shearDivisor = shearFunction := by
  unfold shearDivisor shearFunction
  rw [map_add, map_one, ratSum_single, Nat.cast_one]

theorem shearFunction_ne_zero : shearFunction ≠ 0 := fun h => by
  have h1 := congrArg (unitValue (ℤ × ℤ)) h
  have h2 : shearFunction = 1 + single (1, 0) 1 := rfl
  rw [h2, map_add, map_one, unitValue_single, map_zero] at h1
  norm_num at h1

theorem shearDivisor_ne_zero : shearDivisor ≠ 0 := fun h =>
  shearFunction_ne_zero (by rw [← ratSum_shearDivisor, h, map_zero])

/-- The ring of regular functions on the complement of the curve `1 + x = 0` in the
two-dimensional torus over `ℚ`: the localization of `ℚ[x, x⁻¹, y, y⁻¹]` at `1 + x`. -/
abbrev ShearRing : Type := Localization.Away shearFunction

/-- The ring of regular functions of the complement of the curve `1 + x = 0` is a domain. -/
theorem isDomain_shearRing : IsDomain ShearRing :=
  haveI := isDomain_rat (ℤ × ℤ)
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors shearFunction_ne_zero)

/-- The function `1 + x`, which is invertible on the complement of the curve `1 + x = 0`. -/
noncomputable def shearUnit : ShearRingˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := ShearRing) shearFunction).unit

theorem shearUnit_val : (shearUnit : ShearRing) =
    algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing shearFunction :=
  rfl

/-- A character of the torus is an invertible function on the complement of the curve
`1 + x = 0`. -/
theorem isUnit_algebraMap_single (v : ℤ × ℤ) :
    IsUnit (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single v 1)) := by
  refine IsUnit.of_mul_eq_one
    (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single (-v) 1)) ?_
  rw [← map_mul, single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def,
    map_one]

end Ring

section Hom

/-- The shear `(x, y) ↦ (x, y (1 + x) ^ s)` of the complement of the curve `1 + x = 0` in the
two-dimensional torus, on characters: the character `x ^ m y ^ n` goes to the function
`x ^ m y ^ n (1 + x) ^ (s n)`. -/
noncomputable def shearMonoidHom (s : ℤ) : Multiplicative (ℤ × ℤ) →* ShearRing where
  toFun v := algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single v.toAdd 1) *
    ((shearUnit ^ (s * v.toAdd.2) : ShearRingˣ) : ShearRing)
  map_one' := by
    change algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single 0 1) *
      ((shearUnit ^ (s * 0) : ShearRingˣ) : ShearRing) = 1
    rw [mul_zero, zpow_zero, Units.val_one, mul_one, ← AddMonoidAlgebra.one_def, map_one]
  map_mul' v w := by
    change algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single (v.toAdd + w.toAdd) 1) *
      ((shearUnit ^ (s * (v.toAdd.2 + w.toAdd.2)) : ShearRingˣ) : ShearRing) = _
    rw [mul_add, zpow_add, Units.val_mul,
      show (single (v.toAdd + w.toAdd) (1 : ℚ) : AddMonoidAlgebra ℚ (ℤ × ℤ)) =
        single v.toAdd 1 * single w.toAdd 1 by rw [single_mul_single, mul_one], map_mul]
    ring

/-- The shear `(x, y) ↦ (x, y (1 + x) ^ s)`, on regular functions of the torus: the
homomorphism of `ℚ`-algebras which sends `x` to `x` and `y` to `y (1 + x) ^ s`. -/
noncomputable def shearHom (s : ℤ) : AddMonoidAlgebra ℚ (ℤ × ℤ) →ₐ[ℚ] ShearRing :=
  AddMonoidAlgebra.lift ℚ ShearRing (ℤ × ℤ) (shearMonoidHom s)

theorem shearHom_single (s : ℤ) (v : ℤ × ℤ) :
    shearHom s (single v 1) =
      algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single v 1) *
        ((shearUnit ^ (s * v.2) : ShearRingˣ) : ShearRing) := by
  rw [shearHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem shearHom_shearFunction (s : ℤ) :
    shearHom s shearFunction = (shearUnit : ShearRing) := by
  have h : shearFunction = 1 + single (1, 0) 1 := rfl
  rw [shearUnit_val]
  refine (congrArg (shearHom s) h).trans
    (Eq.trans ?_ (congrArg (algebraMap _ ShearRing) h.symm))
  rw [map_add, map_add, map_one, map_one, shearHom_single, mul_zero, zpow_zero, Units.val_one,
    mul_one]

/-- The shear with `s = 0` is the inclusion of the complement of the curve `1 + x = 0` in the
torus. -/
theorem shearHom_zero (r : AddMonoidAlgebra ℚ (ℤ × ℤ)) :
    shearHom 0 r = algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing r := by
  have h : shearHom 0 =
      IsScalarTower.toAlgHom ℚ (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing := by
    refine AddMonoidAlgebra.algHom_ext (fun v => ?_) (Subsingleton.elim _ _)
    rw [shearHom_single, zero_mul, zpow_zero, Units.val_one, mul_one]
    rfl
  rw [h]
  rfl

/-- The shear of a character times a power of `1 + x`. -/
theorem shearHom_ratSum_single_mul_pow (s : ℤ) (v : ℤ × ℤ) (k : ℕ) :
    shearHom s (ratSum (ℤ × ℤ) (single v 1 * shearDivisor ^ k)) =
      algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing (single v 1) *
        ((shearUnit ^ (s * v.2 + k) : ShearRingˣ) : ShearRing) := by
  rw [map_mul, map_pow, ratSum_single, ratSum_shearDivisor, Nat.cast_one, map_mul, map_pow,
    shearHom_single, shearHom_shearFunction, mul_assoc, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]

theorem single_mul_shearDivisor_pow_ne_zero (v : ℤ × ℤ) (k : ℕ) :
    single v 1 * shearDivisor ^ k ≠ 0 := fun h => by
  have := isDomain_shearRing
  have h1 := shearHom_ratSum_single_mul_pow 0 v k
  rw [h, map_zero, map_zero] at h1
  exact ((isUnit_algebraMap_single v).mul (Units.isUnit _)).ne_zero h1.symm

end Hom

section Automorphism

/-- The shear `(x, y) ↦ (x, y (1 + x) ^ s)`, on regular functions of the complement of the
curve `1 + x = 0`. -/
noncomputable def shearAut (s : ℤ) : ShearRing →+* ShearRing :=
  IsLocalization.Away.lift shearFunction (g := (shearHom s : _ →+* ShearRing))
    (by
      change IsUnit (shearHom s shearFunction)
      rw [shearHom_shearFunction]
      exact shearUnit.isUnit)

theorem shearAut_algebraMap (s : ℤ) (r : AddMonoidAlgebra ℚ (ℤ × ℤ)) :
    shearAut s (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing r) = shearHom s r :=
  IsLocalization.Away.lift_eq _ _ r

theorem shearAut_shearUnit_zpow (s k : ℤ) :
    shearAut s ((shearUnit ^ k : ShearRingˣ) : ShearRing) =
      ((shearUnit ^ k : ShearRingˣ) : ShearRing) := by
  have h : Units.map (shearAut s : ShearRing →* ShearRing) shearUnit = shearUnit := by
    ext
    rw [Units.coe_map]
    change shearAut s (shearUnit : ShearRing) = _
    rw [shearUnit_val, shearAut_algebraMap, shearHom_shearFunction, shearUnit_val]
  have h2 := congrArg (fun u : ShearRingˣ => (u : ShearRing))
    (map_zpow (Units.map (shearAut s : ShearRing →* ShearRing)) shearUnit k)
  simp only [h, Units.coe_map] at h2
  exact h2

theorem shearAut_shearHom (s t : ℤ) (r : AddMonoidAlgebra ℚ (ℤ × ℤ)) :
    shearAut s (shearHom t r) = shearHom (s + t) r := by
  have h : (shearAut s).comp (shearHom t : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing) =
      (shearHom (s + t) : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing) := by
    refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) fun v => ?_
    · change shearAut s (shearHom t (single 0 b)) = shearHom (s + t) (single 0 b)
      rw [show (single 0 b : AddMonoidAlgebra ℚ (ℤ × ℤ)) = algebraMap ℚ _ b from rfl,
        AlgHom.commutes, AlgHom.commutes, RingHom.map_rat_algebraMap]
    · change shearAut s (shearHom t (single v 1)) = shearHom (s + t) (single v 1)
      rw [shearHom_single, map_mul, shearAut_algebraMap, shearAut_shearUnit_zpow, shearHom_single,
        shearHom_single, mul_assoc, ← Units.val_mul, ← zpow_add, add_mul]
  exact congrArg (fun φ : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing => φ r) h

theorem shearAut_shearAut (s t : ℤ) (z : ShearRing) :
    shearAut s (shearAut t z) = shearAut (s + t) z := by
  have h : (shearAut s).comp (shearAut t) = shearAut (s + t) :=
    IsLocalization.ringHom_ext (Submonoid.powers shearFunction) (RingHom.ext fun r => by
      change shearAut s (shearAut t (algebraMap _ ShearRing r)) =
        shearAut (s + t) (algebraMap _ ShearRing r)
      rw [shearAut_algebraMap, shearAut_algebraMap, shearAut_shearHom])
  exact congrArg (fun φ : ShearRing →+* ShearRing => φ z) h

theorem shearAut_zero (z : ShearRing) : shearAut 0 z = z := by
  have h : shearAut 0 = RingHom.id ShearRing :=
    IsLocalization.ringHom_ext (Submonoid.powers shearFunction) (RingHom.ext fun r => by
      change shearAut 0 (algebraMap _ ShearRing r) = algebraMap _ ShearRing r
      rw [shearAut_algebraMap, shearHom_zero])
  exact congrArg (fun φ : ShearRing →+* ShearRing => φ z) h

/-- The shear `(x, y) ↦ (x, y (1 + x) ^ s)` is an automorphism of the ring of regular functions
of the complement of the curve `1 + x = 0`; its inverse is the shear with `-s`. -/
noncomputable def shearEquiv (s : ℤ) : ShearRing ≃+* ShearRing :=
  RingEquiv.ofRingHom (shearAut s) (shearAut (-s))
    (RingHom.ext fun z => by
      change shearAut s (shearAut (-s) z) = z
      rw [shearAut_shearAut, add_neg_cancel, shearAut_zero])
    (RingHom.ext fun z => by
      change shearAut (-s) (shearAut s z) = z
      rw [shearAut_shearAut, neg_add_cancel, shearAut_zero])

/-- The shear of the torus is the inclusion of the complement of the curve `1 + x = 0`
followed by the shear of the complement. -/
theorem ofHom_shearHom (s : ℤ) :
    CommRingCat.ofHom (shearHom s : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing) =
      CommRingCat.ofHom (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing) ≫
        (shearEquiv s).toCommRingCatIso.hom :=
  CommRingCat.hom_ext (RingHom.ext fun r => (shearAut_algebraMap s r).symm)

end Automorphism

section Chart

/-- The image of the complement of the curve `1 + x = 0` in the torus is the set of the points
at which `1 + x` does not vanish. -/
theorem range_specMap_algebraMap_shearRing :
    Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing))) =
      (PrimeSpectrum.basicOpen shearFunction :
        Set (PrimeSpectrum (AddMonoidAlgebra ℚ (ℤ × ℤ)))) :=
  PrimeSpectrum.localization_away_comap_range ShearRing shearFunction

/-- The inclusion of the complement of the curve `1 + x = 0` in the torus is dominant. -/
theorem isDominant_specMap_algebraMap_shearRing :
    IsDominant (Spec.map (CommRingCat.ofHom
      (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing))) := by
  have := isDomain_rat (ℤ × ℤ)
  refine ⟨?_⟩
  rw [DenseRange, range_specMap_algebraMap_shearRing]
  refine (PrimeSpectrum.basicOpen shearFunction).2.dense ?_
  rw [Set.nonempty_iff_ne_empty]
  intro h0
  have h1 : PrimeSpectrum.basicOpen shearFunction = ⊥ := TopologicalSpace.Opens.ext h0
  rw [PrimeSpectrum.basicOpen_eq_bot_iff, isNilpotent_iff_eq_zero] at h1
  exact shearFunction_ne_zero h1

/-- The shear `(x, y) ↦ (x, y (1 + x) ^ s)` gives an open immersion of the complement of the
curve `1 + x = 0` in the torus. -/
theorem isOpenImmersion_specMap_shearHom (s : ℤ) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (shearHom s : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing))) := by
  rw [ofHom_shearHom, Spec.map_comp]
  infer_instance

/-- The shear `(x, y) ↦ (x, y (1 + x) ^ s)` gives a dominant morphism from the complement of
the curve `1 + x = 0` to the torus. -/
theorem isDominant_specMap_shearHom (s : ℤ) :
    IsDominant (Spec.map (CommRingCat.ofHom
      (shearHom s : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing))) := by
  have := isDominant_specMap_algebraMap_shearRing
  rw [ofHom_shearHom, Spec.map_comp]
  infer_instance

attribute [local instance] isOpenImmersion_specMap_shearHom isDominant_specMap_shearHom
  isDomain_shearRing

/-- The chart of the complement of the curve `1 + x = 0` in the two-dimensional torus given by
the coordinates `x` and `y (1 + x) ^ s`: the inverse of the open immersion of the complement
in the torus which these two functions define. -/
noncomputable def shearChart (s : ℤ) :
    (Spec (CommRingCat.of (AddMonoidAlgebra ℚ (ℤ × ℤ)))).PartialIso
      (Spec (CommRingCat.of ShearRing)) :=
  (Scheme.Hom.partialIso (Spec.map (CommRingCat.ofHom
    (shearHom s : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing)))).symm

/-- The regular functions on the complement of the curve `1 + x = 0`, as rational
functions. -/
noncomputable def shearRegular :
    ShearRing →+* (Spec (CommRingCat.of ShearRing)).functionField :=
  @algebraMap (CommRingCat.of ShearRing) (Spec (CommRingCat.of ShearRing)).functionField _ _
    (instAlgebraCarrierFunctionFieldSpec (CommRingCat.of ShearRing))

/-- A regular function on the complement of the curve `1 + x = 0` is determined by its
rational function. -/
theorem shearRegular_injective : Function.Injective shearRegular :=
  letI := instAlgebraCarrierFunctionFieldSpec (CommRingCat.of ShearRing)
  haveI := functionField_isFractionRing_of_affine (CommRingCat.of ShearRing)
  IsFractionRing.injective (CommRingCat.of ShearRing)
    (Spec (CommRingCat.of ShearRing)).functionField

/-- In the chart with coordinates `x` and `y (1 + x) ^ s`, a sum of characters is its image by
the shear, as a rational function. -/
theorem chartSum_shearChart (s : ℤ) (a : AddMonoidAlgebra ℕ (ℤ × ℤ)) :
    chartSum (shearChart s) a = shearRegular (shearHom s (ratSum (ℤ × ℤ) a)) :=
  Scheme.PartialIso.coordinateHom_symm_partialIso
    (A := CommRingCat.of (AddMonoidAlgebra ℚ (ℤ × ℤ))) (B := CommRingCat.of ShearRing)
    (CommRingCat.ofHom (shearHom s : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing)) _

/-- The chart with coordinates `x` and `y (1 + x) ^ s` is defined wherever the sum of characters
`1 + x` does not vanish. -/
theorem basicOpen_le_domain_shearChart (s : ℤ) :
    PrimeSpectrum.basicOpen (ratSum (ℤ × ℤ) shearDivisor) ≤
      (shearChart s).toRationalMap.domain := by
  intro x hx
  rw [ratSum_shearDivisor] at hx
  obtain ⟨y, rfl⟩ : x ∈ Set.range (Spec.map (CommRingCat.ofHom
      (algebraMap (AddMonoidAlgebra ℚ (ℤ × ℤ)) ShearRing))) := by
    rw [range_specMap_algebraMap_shearRing]
    exact hx
  refine Scheme.PartialIso.source_le_domain (shearChart s) ?_
  change _ ∈ Set.range (Spec.map (CommRingCat.ofHom
    (shearHom s : AddMonoidAlgebra ℚ (ℤ × ℤ) →+* ShearRing)))
  refine ⟨Spec.map (shearEquiv s).toCommRingCatIso.inv y, ?_⟩
  rw [ofHom_shearHom, Spec.map_comp, Scheme.Hom.comp_apply]
  congr 1
  rw [← Scheme.Hom.comp_apply, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  rfl

/-- The transition maps between the charts with coordinates `x`, `y (1 + x) ^ s` are positive:
a character of the chart `t` is, in the chart `s`, a quotient of two non-empty sums of
characters. -/
theorem isQuotient_shearChart (s t : ℤ) (v : ℤ × ℤ) :
    IsQuotient (chartSum (shearChart s)) (chartSum (shearChart t) (single v 1)) := by
  refine ⟨single v 1 * shearDivisor ^ ((t - s) * v.2).toNat,
    single 0 1 * shearDivisor ^ (-((t - s) * v.2)).toNat,
    single_mul_shearDivisor_pow_ne_zero _ _, single_mul_shearDivisor_pow_ne_zero _ _, ?_⟩
  have h0 := shearHom_ratSum_single_mul_pow t v 0
  rw [pow_zero, mul_one, Nat.cast_zero, add_zero] at h0
  rw [chartSum_shearChart, chartSum_shearChart, chartSum_shearChart, ← map_mul, h0,
    shearHom_ratSum_single_mul_pow, shearHom_ratSum_single_mul_pow, ← AddMonoidAlgebra.one_def,
    map_one, one_mul, mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 4
  have h1 := ((t - s) * v.2).toNat_sub_toNat_neg
  rw [Prod.snd_zero, mul_zero, zero_add]
  linear_combination (-1 : ℤ) * h1

end Chart

end AlgebraicGeometry.PositiveChart
