import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Assembly
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Integral
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPowerCoproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# Leading terms at one index

If `x - θ_i^(n) y` is a left multiple of `θ_i^(n+1)`, the string components of `x` below `n`
vanish and the one at `n` is the bottom component of `y`. A left multiple of `θ_i` whose image
under `ẽ i` is a multiple of `q` in `L(∞)` is one too.

## Main statements

* `Canon.NegativeHalf.kerComponent_of_leading`
* `Canon.NegativeHalf.mem_qMul_of_kerComponent_zero_eq_zero`
-/

noncomputable section

namespace Canon.NegativeHalf

open CrystalLattice

variable {I : Type*} {D : CartanDatum I} {i : I}

lemma kerComponent_zero_eq_zero_iff {x : NegativeHalf D} :
    kerComponent D i 0 x = 0 ↔ ∃ z, x = theta i * z := by
  refine ⟨fun h => ?_, fun ⟨z, hz⟩ => ?_⟩
  · simpa using exists_theta_pow_mul_eq (i := i) (n := 1) fun a ha => by
      rwa [show a = 0 by omega]
  · rw [hz, ← pow_one (theta i)]
    exact kerComponent_theta_pow_mul one_pos z

/-- On `θ_i^(n) y` the component at `n` is the bottom component of `y`. -/
lemma kerComponent_dividedPower_mul_right {n a : ℕ} (ha : a ≤ n) (y : NegativeHalf D) :
    kerComponent D i a (dividedPower i n * y) = if a = n then kerComponent D i 0 y else 0 := by
  have h : kerComponent D i a ∘ₗ LinearMap.mulLeft (RatFunc ℚ) (dividedPower i n) =
      if a = n then kerComponent D i 0 else 0 := by
    refine linearMap_ext_dividedPower_mul (i := i) fun b u hu => ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, dividedPower_mul,
      smul_mul_assoc, map_smul, kerComponent_dividedPower_mul hu]
    split_ifs with h1 h2
    · rw [kerComponent_dividedPower_mul hu, if_pos (by omega), show b = 0 by omega, Nat.add_zero,
        qBinom_self, one_smul]
    · omega
    · rw [kerComponent_dividedPower_mul hu, if_neg (by omega), smul_zero]
    · simp
  have := LinearMap.congr_fun h y
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
  rw [this]
  split_ifs <;> simp

/-- The components of a vector with leading term `θ_i^(n) y`. -/
lemma kerComponent_of_leading {n a : ℕ} (ha : a ≤ n) {x y : NegativeHalf D}
    (h : ∃ z, x - dividedPower i n * y = theta i ^ (n + 1) * z) :
    kerComponent D i a x = if a = n then kerComponent D i 0 y else 0 := by
  obtain ⟨z, hz⟩ := h
  rw [sub_eq_iff_eq_add.1 hz, map_add, kerComponent_dividedPower_mul_right ha,
    kerComponent_theta_pow_mul (by omega), zero_add]

/-- `f̃ i` after `ẽ i` removes the bottom component. -/
lemma kashiwaraF_kashiwaraE (x : NegativeHalf D) :
    kashiwaraF D i (kashiwaraE D i x) = x - kerComponent D i 0 x := by
  refine LinearMap.congr_fun (linearMap_ext_dividedPower_mul (i := i)
    (f := kashiwaraF D i ∘ₗ kashiwaraE D i) (g := LinearMap.id - kerComponent D i 0)
    fun b u hu => ?_) x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, kerComponent_dividedPower_mul hu]
  rcases b with _ | b
  · simp [dividedPower, qFactorial_zero, kashiwaraE_eq_zero hu]
  · simp [kashiwaraE_dividedPower_mul hu, kashiwaraF_dividedPower_mul hu]

/-- A left multiple of `θ_i` that `ẽ i` sends into `qL(∞)` lies in `qL(∞)`. -/
lemma mem_qMul_of_kerComponent_zero_eq_zero {x : NegativeHalf D}
    (h : kerComponent D i 0 x = 0)
    (hx : kashiwaraE D i x ∈ qMul (crystalLattice D)) : x ∈ qMul (crystalLattice D) := by
  have := map_mem_qMul (kashiwaraF D i) (map_mem_wordLattice i) hx
  rwa [kashiwaraF_kashiwaraE, h, sub_zero] at this

end Canon.NegativeHalf

end
