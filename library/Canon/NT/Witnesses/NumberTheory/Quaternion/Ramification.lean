import Canon.NumberTheory.Quaternion.Ramification
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Quaternion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

open scoped TensorProduct Quaternion

namespace NT.Witnesses.NumberTheory.Quaternion.Ramification

/-- In `ZMod 8` a sum of four squares with one term equal to `1` is never `0`. -/
theorem zmod_eight_sum_sq (a b c d : ZMod 8) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1 := by
  revert a b c d
  decide

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The coefficientwise image of a rational quaternion in `ℍ[K]`. -/
def quatMapFun (x : ℍ[ℚ]) : ℍ[K] :=
  ⟨algebraMap ℚ K x.re, algebraMap ℚ K x.imI, algebraMap ℚ K x.imJ, algebraMap ℚ K x.imK⟩

@[simp] theorem quatMapFun_re (x : ℍ[ℚ]) : (quatMapFun K x).re = algebraMap ℚ K x.re := rfl
@[simp] theorem quatMapFun_imI (x : ℍ[ℚ]) : (quatMapFun K x).imI = algebraMap ℚ K x.imI := rfl
@[simp] theorem quatMapFun_imJ (x : ℍ[ℚ]) : (quatMapFun K x).imJ = algebraMap ℚ K x.imJ := rfl
@[simp] theorem quatMapFun_imK (x : ℍ[ℚ]) : (quatMapFun K x).imK = algebraMap ℚ K x.imK := rfl

/-- The Hamilton quaternions over `ℚ` map into the Hamilton quaternions over `K`. -/
def quatMapRing : ℍ[ℚ] →+* ℍ[K] where
  toFun := quatMapFun K
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp only [quatMapFun_re, quatMapFun_imI, quatMapFun_imJ, quatMapFun_imK,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, map_sub,
      map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext <;> simp only [quatMapFun_re, quatMapFun_imI, quatMapFun_imJ, quatMapFun_imK,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, map_add]
/-- `quatMapRing` as a map of `ℚ`-algebras. -/
def quatMap : ℍ[ℚ] →ₐ[ℚ] ℍ[K] := (quatMapRing K).toRatAlgHom

/-- The unit `i` of `ℍ[ℚ]`. -/
def quatI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩
/-- The unit `j` of `ℍ[ℚ]`. -/
def quatJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
/-- The unit `k` of `ℍ[ℚ]`. -/
def quatK : ℍ[ℚ] := ⟨0, 0, 0, 1⟩

@[simp] theorem quatI_re : quatI.re = 0 := rfl
@[simp] theorem quatI_imI : quatI.imI = 1 := rfl
@[simp] theorem quatI_imJ : quatI.imJ = 0 := rfl
@[simp] theorem quatI_imK : quatI.imK = 0 := rfl
@[simp] theorem quatJ_re : quatJ.re = 0 := rfl
@[simp] theorem quatJ_imI : quatJ.imI = 0 := rfl
@[simp] theorem quatJ_imJ : quatJ.imJ = 1 := rfl
@[simp] theorem quatJ_imK : quatJ.imK = 0 := rfl
@[simp] theorem quatK_re : quatK.re = 0 := rfl
@[simp] theorem quatK_imI : quatK.imI = 0 := rfl
@[simp] theorem quatK_imJ : quatK.imJ = 0 := rfl
@[simp] theorem quatK_imK : quatK.imK = 1 := rfl

@[simp] theorem quatMap_apply (x : ℍ[ℚ]) : quatMap K x = quatMapFun K x := rfl

/-- Base change of the Hamilton quaternions: `K ⊗[ℚ] ℍ[ℚ] → ℍ[K]`, `a ⊗ x ↦ a • x`. -/
def baseChangeHom : K ⊗[ℚ] ℍ[ℚ] →ₐ[K] ℍ[K] :=
  Algebra.TensorProduct.lift (Algebra.ofId K ℍ[K]) (quatMap K)
    fun a y => by
      simpa [Algebra.ofId_apply] using Algebra.commute_algebraMap_left a (quatMap K y)

theorem baseChangeHom_tmul (a : K) (x : ℍ[ℚ]) :
    baseChangeHom K (a ⊗ₜ x) = a • quatMapFun K x := by
  change Algebra.ofId K ℍ[K] a * quatMap K x = _
  rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, quatMap_apply]

theorem baseChangeHom_surjective : Function.Surjective (baseChangeHom K) := by
  intro x
  refine ⟨x.re ⊗ₜ 1 + x.imI ⊗ₜ quatI + x.imJ ⊗ₜ quatJ + x.imK ⊗ₜ quatK, ?_⟩
  simp only [map_add, baseChangeHom_tmul]
  ext <;> simp

theorem baseChangeHom_bijective : Function.Bijective (baseChangeHom K) := by
  refine ⟨?_, baseChangeHom_surjective K⟩
  have h : Module.finrank K (K ⊗[ℚ] ℍ[ℚ]) = Module.finrank K ℍ[K] := by
    rw [Module.finrank_baseChange, Quaternion.finrank_eq_four, Quaternion.finrank_eq_four]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h
    (f := (baseChangeHom K).toLinearMap)).mpr (baseChangeHom_surjective K)

/-- `K ⊗[ℚ] ℍ[ℚ] ≃ₐ[K] ℍ[K]`. -/
noncomputable def baseChangeEquiv : K ⊗[ℚ] ℍ[ℚ] ≃ₐ[K] ℍ[K] :=
  AlgEquiv.ofBijective (baseChangeHom K) (baseChangeHom_bijective K)

/-- `ℍ[ℚ]` is ramified at the place with completion `K` iff `ℍ[K]` is a division algebra. -/
theorem isRamifiedAt_iff : Rat.IsRamifiedAt K ℍ[ℚ] ↔ ∀ x : ℍ[K], x ≠ 0 → IsUnit x := by
  let e := baseChangeEquiv K
  constructor
  · intro h x hx
    have hx' : e.symm x ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hx
    simpa using (h.2 _ hx').map e
  · intro h
    refine ⟨e.toEquiv.nontrivial, fun x hx => ?_⟩
    have hx' : e x ≠ 0 := (map_ne_zero_iff _ e.injective).mpr hx
    simpa using (h _ hx').map e.symm

/-- A quaternion with nonzero reduced norm is a unit. -/
theorem isUnit_of_normSq_ne_zero (K : Type*) [Field K] {x : ℍ[K]} (h : Quaternion.normSq x ≠ 0) :
    IsUnit x := by
  refine ⟨⟨x, star x * (((Quaternion.normSq x)⁻¹ : K) : ℍ[K]), ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_mul, mul_inv_cancel₀ h,
      Quaternion.coe_one]
  · rw [mul_assoc, Quaternion.coe_commutes, ← mul_assoc, Quaternion.star_mul_self,
      ← Quaternion.coe_mul, mul_inv_cancel₀ h, Quaternion.coe_one]

/-- Over `ℚ_[2]` the form `x₀² + x₁² + x₂² + x₃²` is anisotropic (reduce mod 8). -/
theorem padic_two_sum_four_sq (v : Fin 4 → ℚ_[2])
    (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0) (i : Fin 4) : v i = 0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  by_cases hvj : v j = 0
  · have := hj i (Finset.mem_univ _)
    rw [hvj, norm_zero] at this
    exact norm_le_zero_iff.mp this
  exfalso
  let w : Fin 4 → ℤ_[2] := fun i => ⟨v i / v j, by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hvj)]
    exact hj i (Finset.mem_univ _)⟩
  have hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by
    apply PadicInt.ext
    simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_zero]
    change (v 0 / v j) ^ 2 + (v 1 / v j) ^ 2 + (v 2 / v j) ^ 2 + (v 3 / v j) ^ 2 = 0
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, h, zero_div]
  have hwj : w j = 1 := PadicInt.ext (by change v j / v j = 1; exact div_self hvj)
  have h8 := congrArg (PadicInt.toZModPow 3) hw
  simp only [map_add, map_pow, map_zero] at h8
  obtain ⟨k0, k1, k2, k3⟩ := zmod_eight_sum_sq _ _ _ _ h8
  have h1 : PadicInt.toZModPow 3 (w j) = 1 := by rw [hwj, map_one]
  fin_cases j
  exacts [k0 h1, k1 h1, k2 h1, k3 h1]

/-- `ℍ[ℚ]` is ramified at `2`: `ℍ[ℚ_[2]]` is a division algebra. -/
theorem isRamifiedAt_padic_two : Rat.IsRamifiedAt ℚ_[2] ℍ[ℚ] := by
  rw [isRamifiedAt_iff]
  intro x hx
  refine isUnit_of_normSq_ne_zero _ fun h0 => hx ?_
  rw [Quaternion.normSq_def'] at h0
  have key := padic_two_sum_four_sq ![x.re, x.imI, x.imJ, x.imK] (by simpa using h0)
  ext
  exacts [key 0, key 1, key 2, key 3]

/-- `ℍ[ℚ]` is ramified at `∞`: `ℍ[ℝ]` is a division algebra. -/
theorem isRamifiedAt_real : Rat.IsRamifiedAt ℝ ℍ[ℚ] :=
  (isRamifiedAt_iff ℝ).mpr fun _ hx =>
    isUnit_of_normSq_ne_zero ℝ (fun h0 => hx (Quaternion.normSq_eq_zero.mp h0))

/-- For an odd prime `q`, `2 ≠ 0` in `ZMod q`. -/
theorem two_ne_zero_zmod (q : ℕ) [hq : Fact q.Prime] (h2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h2 ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp h')

/-- For an odd prime `q`, `-1` is a sum of two squares in `ℤ_[q]` (mod `q`, then Hensel). -/
theorem exists_sq_add_sq_add_one_eq_zero (q : ℕ) [Fact q.Prime] (h2 : q ≠ 2) :
    ∃ z B : ℤ_[q], z ^ 2 + B ^ 2 + 1 = 0 := by
  have main : ∀ a b : ZMod q, a ^ 2 + b ^ 2 = -1 → a ≠ 0 →
      ∃ z B : ℤ_[q], z ^ 2 + B ^ 2 + 1 = 0 := by
    intro a b hab ha
    set A : ℤ_[q] := (a.val : ℤ_[q])
    set B : ℤ_[q] := (b.val : ℤ_[q])
    have hA : PadicInt.toZMod A = a := by simp [A]
    have hB : PadicInt.toZMod B = b := by simp [B]
    obtain ⟨c, hc⟩ : ∃ c : ℤ_[q], c = B ^ 2 + 1 := ⟨_, rfl⟩
    set F : Polynomial ℤ_[q] := Polynomial.X ^ 2 + Polynomial.C c
    have hF : ∀ y, F.aeval y = y ^ 2 + B ^ 2 + 1 := fun y => by simp [F, hc, add_assoc]
    have hF' : F.derivative.aeval A = 2 * A := by
      simp [F]
      exact Or.inl one_add_one_eq_two
    have h1 : ‖F.aeval A‖ < 1 := by
      rw [hF, ← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
        RingHom.mem_ker]
      simp only [map_add, map_pow, map_one, hA, hB]
      linear_combination hab
    have h2' : ‖F.derivative.aeval A‖ = 1 := by
      rw [hF', ← PadicInt.isUnit_iff, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, map_mul, hA, map_ofNat]
      exact mul_ne_zero (two_ne_zero_zmod q h2) ha
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := A) (by rw [h2', one_pow]; exact h1)
    exact ⟨z, B, (hF z).symm.trans hz⟩
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq q (-1)
  by_cases ha : a = 0
  · refine main b a (by rw [add_comm]; exact hab) fun hb => ?_
    rw [ha, hb] at hab
    have h0 : (-1 : ZMod q) = 0 := by rw [← hab]; ring
    exact one_ne_zero (neg_eq_zero.mp h0)
  · exact main a b hab ha

/-- The pure quaternion `a i + b j + c k`. -/
def pureQuat {L : Type*} [CommRing L] (a b c : L) : ℍ[L] := ⟨0, a, b, c⟩

section pureQuat
variable {L : Type*} [CommRing L] (a b c : L)
@[simp] theorem pureQuat_re : (pureQuat a b c).re = 0 := rfl
@[simp] theorem pureQuat_imI : (pureQuat a b c).imI = a := rfl
@[simp] theorem pureQuat_imJ : (pureQuat a b c).imJ = b := rfl
@[simp] theorem pureQuat_imK : (pureQuat a b c).imK = c := rfl
end pureQuat

/-- For an odd prime `q`, `ℍ[ℚ]` is split at `q`: `ℍ[ℚ_[q]]` has a nonzero nilpotent. -/
theorem not_isRamifiedAt_padic (q : ℕ) [Fact q.Prime] (h2 : q ≠ 2) :
    ¬ Rat.IsRamifiedAt ℚ_[q] ℍ[ℚ] := by
  obtain ⟨z, B, hz⟩ := exists_sq_add_sq_add_one_eq_zero q h2
  have hz' : (z : ℚ_[q]) ^ 2 + (B : ℚ_[q]) ^ 2 + 1 = 0 := by
    have := congrArg (fun t : ℤ_[q] => (t : ℚ_[q])) hz
    simpa using this
  set y : ℍ[ℚ_[q]] := pureQuat (z : ℚ_[q]) (B : ℚ_[q]) 1
  have hy : y ≠ 0 := fun h => one_ne_zero (congrArg QuaternionAlgebra.imK h)
  have hyy : y * y = 0 := by
    ext <;> simp [y] <;> first | ring1 | linear_combination (-1 : ℚ_[q]) * hz'
  rw [isRamifiedAt_iff]
  intro h
  exact hy ((h y hy).mul_right_eq_zero.mp hyy)

/-- The centre of `ℍ[ℚ]` is `ℚ`. -/
theorem isCentral_quaternion : Algebra.IsCentral ℚ ℍ[ℚ] := by
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  have hi := hz quatI
  have hj := hz quatJ
  have e1 := congrArg QuaternionAlgebra.imJ hi
  have e2 := congrArg QuaternionAlgebra.imK hi
  have e3 := congrArg QuaternionAlgebra.imK hj
  simp at e1 e2 e3
  rw [Algebra.mem_bot]
  refine ⟨z.re, ?_⟩
  ext <;> simp <;> linarith

/-- The Hamilton quaternions `ℍ[ℚ] = (-1, -1)_ℚ` form a quaternion algebra over `ℚ` ramified
exactly at `2` and `∞`: central, simple, of dimension 4, a division algebra over `ℝ` and `ℚ_[2]`,
split over `ℚ_[q]` for every odd prime `q`. See more: J. Voight, Quaternion Algebras, GTM 288,
§14.5. -/
theorem hamilton_isQuaternionAlgebraRamifiedAtPrimeAndInfinity :
    Rat.IsQuaternionAlgebraRamifiedAtPrimeAndInfinity ℍ[ℚ] 2 where
  isCentral := isCentral_quaternion
  isSimpleRing := inferInstance
  finrank_eq_four := Quaternion.finrank_eq_four
  isRamifiedAt_real := isRamifiedAt_real
  isRamifiedAt_padic_iff q _ := by
    constructor
    · intro h
      by_contra hq
      exact not_isRamifiedAt_padic q hq h
    · rintro rfl
      exact isRamifiedAt_padic_two

end NT.Witnesses.NumberTheory.Quaternion.Ramification
