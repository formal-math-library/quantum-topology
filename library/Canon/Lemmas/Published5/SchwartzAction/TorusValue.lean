import Canon.Lemmas.Published5.SchwartzAction.FlipOrbit
import Canon.Lemmas.QuantumTorus.DilogRatio
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Laurent polynomials in the exponentials of the generators

## Main definitions

* `Published5.SchwartzAction.torusValue χ F A`: the value of the Laurent polynomial `A` at the
  vector with the extended orbit `F`.

## Main results

* `Published5.SchwartzAction.isValue_aeval`: a polynomial in one generator acts as a function of it.
-/

open Complex FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped Real

noncomputable section

namespace Published5.SchwartzAction

variable {R : Type*} [CommRing R] {q : Rˣ} {ι : Type*} [Fintype ι]
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The value of a Laurent polynomial in the exponentials of the generators at the vector with the
extended orbit `F`: the monomial with the exponents `m` has the value `F (-i m)`. -/
def torusValue (χ : R →+* ℂ) (F : (ι → ℂ) → H) : Skein.QuantumTorus R q ω →+ H :=
  AddMonoidHom.mk' (fun A => ((basis q ω).repr A).sum fun m a => χ a • F fun i => -(I * m i))
    fun A B => by
      rw [map_add]
      exact Finsupp.sum_add_index' (fun m => by simp) fun m a b => by rw [map_add, add_smul]

omit [Fintype ι] in
/-- The value of a multiple of a Laurent polynomial. -/
theorem torusValue_smul (χ : R →+* ℂ) (F : (ι → ℂ) → H) (r : R) (A : Skein.QuantumTorus R q ω) :
    torusValue χ F (r • A) = χ r • torusValue χ F A := by
  show (((basis q ω).repr (r • A)).sum fun m a => χ a • F fun i => -(I * m i)) =
    χ r • ((basis q ω).repr A).sum fun m a => χ a • F fun i => -(I * m i)
  rw [map_smul, Finsupp.smul_sum, Finsupp.sum_smul_index' fun m => by simp]
  simp only [smul_eq_mul, map_mul, mul_smul]

omit [Fintype ι] in
/-- The value of a monomial. -/
theorem torusValue_e (χ : R →+* ℂ) (F : (ι → ℂ) → H) (m : ι → ℤ) :
    torusValue χ F (e q ω m) = F fun i => -(I * m i) := by
  show (((basis q ω).repr (e q ω m)).sum fun m a => χ a • F fun i => -(I * m i)) = _
  rw [← basis_apply, Module.Basis.repr_self, Finsupp.sum_single_index (by simp), map_one, one_smul]

omit [Fintype ι] in
/-- The value of a Laurent polynomial depends only on the values of its monomials. -/
theorem torusValue_congr {χ : R →+* ℂ} {F G : (ι → ℂ) → H} {A : Skein.QuantumTorus R q ω}
    (h : ∀ m ∈ ((basis q ω).repr A).support, (F fun i => -(I * m i)) = G fun i => -(I * m i)) :
    torusValue χ F A = torusValue χ G A :=
  Finset.sum_congr rfl fun m hm => congrArg _ (h m hm)

/-- The powers of a generator. -/
theorem e_pow {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ} {a : Λ} (ha : ω a a = 0) (j : ℕ) :
    e q ω a ^ j = e q ω (j • a) := by
  induction j with
  | zero => rw [pow_zero, zero_smul, e_zero]
  | succ j ih =>
    rw [pow_succ, ih, e_mul_e, succ_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, ha, smul_zero,
      zpow_zero, Units.val_one, one_smul]

/-- A power of a parameter on the unit circle. -/
theorem map_zpow_eq_exp {ħ : ℝ} {χ : R →+* ℂ} (hχ : χ q = cexp (π * ħ * I)) (n : ℤ) :
    χ ((q ^ n : Rˣ) : R) = cexp (π * ħ * n * I) := by
  have h : χ ((q ^ n : Rˣ) : R) = (χ q) ^ n := by
    have h1 := congrArg Units.val (map_zpow (Units.map (χ : R →* ℂ)) q n)
    rwa [Units.val_zpow_eq_zpow_val] at h1
  rw [h, hχ, ← Complex.exp_int_mul]
  congr 1
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {W : (ι → ℝ) → H →L[ℂ] H} {M : ι → ι → ℝ} {b : ι → ℤ} {k : ι → ℝ} {ħ β s : ℝ} {x : H}
  {F : (ι → ℂ) → H}

/-- A polynomial in the exponential of a generator acts on a monomial as a function of the
generator. -/
theorem isValue_aeval {χ : R →+* ℂ} (hχ : χ q = cexp (π * ħ * I))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hb : ω b b = 0)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hk : ∀ i, k i = b i) (hβ : 0 < β)
    (hkβ : ∀ i, |k i| ≤ β) (hs : 0 < s) (P : Polynomial R)
    (hF : IsTubeOrbit W ((P.natDegree + 1) * β + s) x F) {m : ι → ℤ}
    (hm : (fun i => -(I * m i)) ∈ tube ι s) :
    hU.IsValue (fun t => P.eval₂ χ (cexp t)) (F fun i => -(I * m i))
      (torusValue χ F (Polynomial.aeval (e q ω b) P * e q ω m)) := by
  have hFm := hF.apply hW (by positivity) hs hm
  have key : ∀ j ∈ Finset.range (P.natDegree + 1), hU.IsValue
      (χ (P.coeff j) • fun t : ℝ => cexp (I * (-I * j) * t)) (F fun i => -(I * m i))
      (χ (P.coeff j) • torusValue χ F (e q ω (j • b) * e q ω m)) := fun j hj => by
    have e1 : (fun i => -I * j * (k i : ℂ)) = fun i => -I * ((j • b) i : ℂ) :=
      funext fun i => by rw [hk]; simp [mul_assoc]
    have h1 := hFm.isValue (by positivity) hU (z := -I * j) (fun i => by
      have h2 : (-I * j * (k i : ℂ)).im = -(j * k i) := by simp
      have h3 : (j : ℝ) < P.natDegree + 1 := by exact_mod_cast Finset.mem_range.1 hj
      rw [h2, abs_neg, abs_mul, Nat.abs_cast]
      calc (j : ℝ) * |k i| ≤ j * β := by gcongr; exact hkβ i
        _ < (P.natDegree + 1) * β := by gcongr)
    have h2 := h1.smul (χ (P.coeff j))
    convert h2 using 2
    have e2 : (fun i => -(I * m i)) = fun i => -I * (m i : ℂ) := funext fun i => by ring
    rw [e_mul_e, torusValue_smul, torusValue_e, map_zpow_eq_exp hχ, e1, e2, complexForm_mul_left,
      complexForm_mul_right, hM]
    congr 2
    · linear_combination (π * ħ * ω (j • b) m * I : ℂ) * I_mul_I
    · funext i
      simp only [Pi.add_apply, Int.cast_add]
      ring
  convert UnitaryGroup.IsValue.sum _ key using 1
  · ext t
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_nat_mul]
    congr 2
    linear_combination (j * t : ℂ) * I_mul_I
  · rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, torusValue_smul, e_pow hb]

end Published5.SchwartzAction
