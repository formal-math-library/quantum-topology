/-
Power maps of the unit quaternions.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.BergerMetric
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DihedralGroup

/-!
# Power maps of the unit quaternions

For odd `k` the map `z + w j ↦ (z ^ k + w ^ k j) / ‖z ^ k + w ^ k j‖` of the unit quaternions is
smooth and multiplies on the left by the elements of the binary dihedral groups, on which it is a
homomorphism.

## Main definitions

* `StatementNotions.Berger.IsHolonomyMap`: smooth maps that are multiplicative from a group.
* `StatementNotions.Berger.power`: the power map.

## Main results

* `StatementNotions.Berger.isHolonomyMap_power`: the power map is multiplicative from the binary
  dihedral groups.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set
open scoped Quaternion Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- A smooth self-map of the unit quaternions that is **multiplicative from `Γ`**. -/
structure IsHolonomyMap (Γ : Subgroup S3) (u : S3 → S3) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ u
  /-- Factors in `Γ` come out on the left. -/
  map_mul : ∀ γ ∈ Γ, ∀ x, u (γ * x) = u γ * u x

/-- The quaternion `z + w j`. -/
def ofPair : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨p.1.re, p.1.im, p.2.re, p.2.im⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c p => Quaternion.ext _ _ (Complex.re_ofReal_mul c p.1)
        (Complex.im_ofReal_mul c p.1) (Complex.re_ofReal_mul c p.2) (Complex.im_ofReal_mul c p.2) }

@[simp] theorem re_ofPair (p : ℂ × ℂ) : (ofPair p).re = p.1.re := rfl

@[simp] theorem imI_ofPair (p : ℂ × ℂ) : (ofPair p).imI = p.1.im := rfl

@[simp] theorem imJ_ofPair (p : ℂ × ℂ) : (ofPair p).imJ = p.2.re := rfl

@[simp] theorem imK_ofPair (p : ℂ × ℂ) : (ofPair p).imK = p.2.im := rfl

/-- The complex numbers `z` and `w` of the quaternion `z + w j`. -/
def toPair : ℍ[ℝ] →L[ℝ] ℂ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun c q => Prod.ext
        (Complex.ext (Complex.re_ofReal_mul c ⟨q.re, q.imI⟩).symm
          (Complex.im_ofReal_mul c ⟨q.re, q.imI⟩).symm)
        (Complex.ext (Complex.re_ofReal_mul c ⟨q.imJ, q.imK⟩).symm
          (Complex.im_ofReal_mul c ⟨q.imJ, q.imK⟩).symm) }

theorem toPair_ofPair (p : ℂ × ℂ) : toPair (ofPair p) = p := rfl

theorem ofPair_toPair (q : ℍ[ℝ]) : ofPair (toPair q) = q := rfl

theorem circle_mul_ofPair (θ : ℝ) (z w : ℂ) : (circle θ : ℍ[ℝ]) * ofPair (z, w) =
    ofPair (Complex.exp (θ * Complex.I) * z, Complex.exp (θ * Complex.I) * w) := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
    simp [coe_circle, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem unitJ_mul_ofPair (z w : ℂ) :
    (unitJ : ℍ[ℝ]) * ofPair (z, w) = ofPair (-conj w, conj z) := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_unitJ]

/-- The powers of the two complex numbers of a quaternion. -/
def powerVector (k : ℕ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  ofPair ((toPair q).1 ^ k, (toPair q).2 ^ k)

theorem contDiff_powerVector (k : ℕ) : ContDiff ℝ ∞ (powerVector k) :=
  ofPair.contDiff.comp ((toPair.contDiff.fst.pow k).prodMk (toPair.contDiff.snd.pow k))

theorem powerVector_ne_zero (k : ℕ) {q : ℍ[ℝ]} (hq : q ≠ 0) : powerVector k q ≠ 0 := by
  intro h
  have h1 : ((toPair q).1 ^ k, (toPair q).2 ^ k) = (0 : ℂ × ℂ) := congrArg toPair h
  have h2 : toPair q = 0 := Prod.ext (eq_zero_of_pow_eq_zero (congrArg Prod.fst h1))
    (eq_zero_of_pow_eq_zero (congrArg Prod.snd h1))
  exact hq ((ofPair_toPair q).symm.trans ((congrArg ofPair h2).trans (map_zero ofPair)))

theorem powerVector_circle_mul (k : ℕ) (θ : ℝ) (q : ℍ[ℝ]) :
    powerVector k (circle θ * q) = circle (k * θ) * powerVector k q := by
  have h := circle_mul_ofPair θ (toPair q).1 (toPair q).2
  rw [powerVector, powerVector, circle_mul_ofPair,
    show toPair (circle θ * q) = _ from (congrArg toPair h).trans (toPair_ofPair _), mul_pow,
    mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

theorem powerVector_unitJ_mul {k : ℕ} (hk : Odd k) (q : ℍ[ℝ]) :
    powerVector k (unitJ * q) = unitJ * powerVector k q := by
  have h := unitJ_mul_ofPair (toPair q).1 (toPair q).2
  rw [powerVector, powerVector, unitJ_mul_ofPair,
    show toPair (unitJ * q) = _ from (congrArg toPair h).trans (toPair_ofPair _), hk.neg_pow,
    map_pow, map_pow]

/-- **The power map** `z + w j ↦ (z ^ k + w ^ k j) / ‖z ^ k + w ^ k j‖`. -/
def power (k : ℕ) (x : S3) : S3 :=
  ⟨‖powerVector k x‖⁻¹ • powerVector k x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (powerVector_ne_zero k (ne_zero_of_mem_unit_sphere x))⟩

theorem coe_power (k : ℕ) (x : S3) :
    (power k x : ℍ[ℝ]) = ‖powerVector k x‖⁻¹ • powerVector k x := rfl

theorem contMDiff_power (k : ℕ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (power k) := by
  refine ContMDiff.codRestrict_sphere (fun x => ?_) _
  have h := powerVector_ne_zero k (ne_zero_of_mem_unit_sphere x)
  have h1 : ContDiffAt ℝ ∞ (fun q => ‖powerVector k q‖⁻¹ • powerVector k q) (x : ℍ[ℝ]) :=
    (((contDiff_powerVector k).contDiffAt.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul
      (contDiff_powerVector k).contDiffAt
  exact h1.contMDiffAt.comp x (contMDiff_coe_sphere x)

/-- The power map on products with a point of the circle. -/
theorem power_circle_mul (k : ℕ) (θ : ℝ) (x : S3) :
    power k (circle θ * x) = circle (k * θ) * power k x := Subtype.ext <| by
  rw [coe_power, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, powerVector_circle_mul,
    norm_mul, mem_sphere_zero_iff_norm.1 (circle (k * θ)).2, one_mul, coe_power, mul_smul_comm]

/-- The power map on products with `j`. -/
theorem power_unitJ_mul {k : ℕ} (hk : Odd k) (x : S3) :
    power k (unitJ * x) = unitJ * power k x := Subtype.ext <| by
  rw [coe_power, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, powerVector_unitJ_mul hk,
    norm_mul, mem_sphere_zero_iff_norm.1 unitJ.2, one_mul, coe_power, mul_smul_comm]

theorem power_one {k : ℕ} (hk : Odd k) : power k 1 = 1 := Subtype.ext <| by
  have h : powerVector k ((1 : S3) : ℍ[ℝ]) = 1 := by
    have h1 : toPair ((1 : S3) : ℍ[ℝ]) = (1, 0) := rfl
    rw [powerVector, h1, one_pow, zero_pow hk.pos.ne']
    rfl
  rw [coe_power, h, norm_one, inv_one, one_smul, Metric.unitSphere.coe_one]

/-- **The power map on the circle.** -/
theorem power_circle {k : ℕ} (hk : Odd k) (θ : ℝ) : power k (circle θ) = circle (k * θ) := by
  have h := power_circle_mul k θ 1
  rwa [mul_one, power_one hk, mul_one] at h

/-- The power map fixes `j`. -/
theorem power_unitJ {k : ℕ} (hk : Odd k) : power k unitJ = unitJ := by
  have h := power_unitJ_mul hk 1
  rwa [mul_one, power_one hk, mul_one] at h

theorem power_circle_mul_unitJ {k : ℕ} (hk : Odd k) (θ : ℝ) :
    power k (circle θ * unitJ) = circle (k * θ) * unitJ := by
  rw [power_circle_mul, power_unitJ hk]

/-- **The power map is multiplicative from the binary dihedral groups.** -/
theorem isHolonomyMap_power {k : ℕ} (hk : Odd k) (l : ℕ) :
    IsHolonomyMap (dihedral l) (power k) where
  contMDiff := contMDiff_power k
  map_mul := by
    rintro _ ⟨θ, -, rfl | rfl⟩ x
    · rw [power_circle_mul, power_circle hk]
    · rw [mul_assoc, power_circle_mul, power_unitJ_mul hk, power_circle_mul_unitJ hk, mul_assoc]

/-- The power map with an exponent `1` modulo `4` fixes the group with eight elements. -/
theorem power_eq_self {k : ℕ} (hk : k % 4 = 1) {γ : S3} (hγ : γ ∈ dihedral 1) :
    power k γ = γ := by
  have hodd : Odd k := Nat.odd_iff.2 (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
  obtain ⟨θ, ⟨s, hs⟩, h⟩ := hγ
  have h1 : circle ((4 * m + 1 : ℕ) * θ) = circle θ := by
    refine circle_eq_circle_iff.2 ⟨m * s, ?_⟩
    push_cast at hs ⊢
    linear_combination (2 * (m : ℝ)) * hs
  rcases h with rfl | rfl
  · rw [power_circle hodd, h1]
  · rw [power_circle_mul_unitJ hodd, h1]

/-- The power map with an exponent divisible by `l` carries the group of `l` to that with eight
elements. -/
theorem power_mem_dihedral_one {k l : ℕ} (hk : Odd k) (h : l ∣ k) {γ : S3} (hγ : γ ∈ dihedral l) :
    power k γ ∈ dihedral 1 := by
  obtain ⟨θ, ⟨s, hs⟩, hγ⟩ := hγ
  obtain ⟨m, rfl⟩ := h
  refine ⟨(l * m : ℕ) * θ, ⟨m * s, ?_⟩, hγ.imp ?_ ?_⟩
  · push_cast
    linear_combination (m : ℝ) * hs
  · rintro rfl
    exact power_circle hk θ
  · rintro rfl
    exact power_circle_mul_unitJ hk θ

/-! ### The rotations of the binary dihedral groups -/

theorem turn_circle_zero (θ : ℝ) :
    turn (circle θ) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
  imag_injective <| by
    rw [imag_turn]
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle]
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ

theorem turn_circle_one (θ : ℝ) : turn (circle θ) (EuclideanSpace.single 1 1) =
    Real.cos (2 * θ) • EuclideanSpace.single 1 1 + Real.sin (2 * θ) • EuclideanSpace.single 2 1 :=
  imag_injective <| by
    rw [imag_turn, Real.cos_two_mul', Real.sin_two_mul]
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle] <;> ring

theorem turn_circle_two (θ : ℝ) : turn (circle θ) (EuclideanSpace.single 2 1) =
    -Real.sin (2 * θ) • EuclideanSpace.single 1 1 + Real.cos (2 * θ) • EuclideanSpace.single 2 1 :=
  imag_injective <| by
    rw [imag_turn, Real.cos_two_mul', Real.sin_two_mul]
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle] <;> ring

theorem turn_unitJ (a : EuclideanSpace ℝ (Fin 3)) : turn unitJ a = !₂[-a 0, a 1, -a 2] :=
  imag_injective <| by
    rw [imag_turn]
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_unitJ]

/-- The power map keeps the sign with which an element of the group turns the first axis. -/
theorem exists_sign_turn_power {k l : ℕ} (hk : Odd k) {γ : S3} (hγ : γ ∈ dihedral l) :
    ∃ ε : ℝ, ε ^ 2 = 1 ∧ turn γ (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1 ∧
      turn (power k γ) (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1 := by
  have hJ : turn unitJ (EuclideanSpace.single 0 1) = (-1 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [turn_unitJ]
    ext i
    fin_cases i <;> simp
  obtain ⟨θ, -, rfl | rfl⟩ := hγ
  · exact ⟨1, one_pow 2, by rw [turn_circle_zero, one_smul],
      by rw [power_circle hk, turn_circle_zero, one_smul]⟩
  · exact ⟨-1, by norm_num, by rw [turn_mul, hJ, map_smul, turn_circle_zero],
      by rw [power_circle_mul_unitJ hk, turn_mul, hJ, map_smul, turn_circle_zero]⟩

/-- The binary dihedral groups keep the fibres of the Berger metrics. -/
theorem preservesFibre_dihedral (l : ℕ) : PreservesFibre (dihedral l) := fun γ hγ => by
  obtain ⟨ε, hε, h, -⟩ := exists_sign_turn_power odd_one hγ
  rcases mul_self_eq_one_iff.1 ((sq ε).symm.trans hε) with rfl | rfl
  · exact Or.inl (h.trans (one_smul _ _))
  · exact Or.inr (h.trans (neg_one_smul _ _))

end StatementNotions.Berger

end
