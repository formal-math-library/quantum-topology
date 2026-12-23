import Canon.Lemmas.Published5.SchwartzAction.TorusValue

/-!
# The quantum dilogarithm of a generator and monomials

Let `b` be an exponent and `q = t ^ D` a power of the parameter `t` of the quantum torus.  The
quantum dilogarithm of the generator of `b` moves past a monomial of weight `D j` or `-D j` for `b`
at the price of `j` factors `1 + q ^ (2 a + 1) • e b`.

## Main results

* `Published5.SchwartzAction.torusValue_eq_of_nonneg`,
  `Published5.SchwartzAction.torusValue_eq_of_nonpos`: the monomials of positive and of negative
  weight.
-/

open Complex FurtherTheory FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped Real

noncomputable section

namespace Published5.SchwartzAction

section Polynomial

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- The degree of a product of factors. -/
theorem natDegree_dilogPoly_le (c : R) (j : ℕ) :
    (dilogPoly q (c • Polynomial.X : Polynomial R) j).natDegree ≤ j := by
  induction j with
  | zero => simp [dilogPoly_zero]
  | succ j ih =>
    rw [dilogPoly_succ]
    refine Polynomial.natDegree_mul_le.trans (add_le_add ih ?_)
    rw [dilogFactor, smul_smul]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_smul_le _ _).trans Polynomial.natDegree_X_le

/-- The value of a product of factors. -/
theorem eval₂_dilogPoly (χ : R →+* ℂ) (c : R) (z : ℂ) (j : ℕ) :
    (dilogPoly q (c • Polynomial.X : Polynomial R) j).eval₂ χ z =
      ∏ a ∈ Finset.range j, (1 + χ q ^ (2 * a + 1) * χ c * z) := by
  induction j with
  | zero => simp [dilogPoly_zero]
  | succ j ih =>
    rw [dilogPoly_succ, Polynomial.eval₂_mul, ih, Finset.prod_range_succ, dilogFactor, smul_smul,
      Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_smul, Polynomial.eval₂_X,
      map_mul]
    have h : (((q ^ (2 * (j : ℤ) + 1) : Rˣ)) : R) = (q : R) ^ (2 * j + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
      push_cast
      rfl
    rw [h, map_pow]

end Polynomial

variable {R : Type*} [CommRing R] {t q : Rˣ} {ι : Type*} [Fintype ι]
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {W : (ι → ℝ) → H →L[ℂ] H} {M : ι → ι → ℝ} {b : ι → ℤ} {k : ι → ℝ}
  {ħ β r s : ℝ} {x : H} {F G : (ι → ℂ) → H} {χ : R →+* ℂ}

/-- A product of factors acts on a monomial as a function of the generator. -/
theorem isValue_dilogPoly (hχ : χ t = cexp (π * ħ * I))
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hb : ω b b = 0)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hk : ∀ i, k i = b i) (hβ : 0 < β)
    (hkβ : ∀ i, |k i| ≤ β) (hs : 0 < s) (j : ℕ) (c : R)
    (hF : IsTubeOrbit W ((j + 1) * β + s) x F) {m : ι → ℤ}
    (hm : (fun i => -(I * m i)) ∈ tube ι s) :
    hU.IsValue (fun t => ∏ a ∈ Finset.range j, (1 + χ q ^ (2 * a + 1) * χ c * cexp t))
      (F fun i => -(I * m i))
      (torusValue χ F (dilogPoly q (c • e t ω b) j * e t ω m)) := by
  have h1 : (((dilogPoly q (c • Polynomial.X : Polynomial R) j).natDegree : ℕ) : ℝ) ≤ j := by
    exact_mod_cast natDegree_dilogPoly_le c j
  have h2 := isValue_aeval hχ hM hb hW hU hk hβ hkβ hs (dilogPoly q (c • Polynomial.X) j)
    (hF.mono (by gcongr)) hm
  rw [map_dilogPoly, map_smul, Polynomial.aeval_X] at h2
  simpa only [eval₂_dilogPoly] using h2

/-- The commutator of a generator with a monomial. -/
theorem commutatorForm_monomial (hω : ∀ a b, ω b a = -ω a b)
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hk : ∀ i, k i = b i) (m : ι → ℤ) :
    commutatorForm M k (fun i => -(I * m i)) = 2 * π * ħ * ω m b * I := by
  have e1 : (fun i => -(I * m i)) = fun i => -I * (m i : ℂ) := funext fun i => by ring
  have e2 : (fun i => (k i : ℂ)) = fun i => (b i : ℂ) := funext fun i => by rw [hk, ofReal_intCast]
  rw [commutatorForm, e1, e2, complexForm_mul_left, complexForm_mul_right, hM, hM, hω m]
  push_cast
  ring

/-- The quantum dilogarithm of a generator and a monomial of weight `j ≥ 0`. -/
theorem torusValue_eq_of_nonneg {D : ℕ} (hD : 0 < D) (hħ : 0 < ħ) (hχ : χ t = cexp (π * ħ * I))
    (hω : ∀ a b, ω b a = -ω a b)
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hk : ∀ i, k i = b i) (hβ : 0 < β)
    (hkβ : ∀ i, |k i| ≤ β) (hs : 0 < s) {j : ℕ} (hjħ : 2 * j * (D * ħ) ≤ 1)
    (hF : IsTubeOrbit W ((j + 1) * β + s) x F) {m : ι → ℤ}
    (hm : (fun i => -(I * m i)) ∈ tube ι s) (hj : ω m b = D * j)
    (hFG : hU.IsValue (fun t => fockGoncharovPhi (D * ħ)
      (t + commutatorForm M k fun i => -(I * m i))) (F fun i => -(I * m i))
      (G fun i => -(I * m i))) :
    torusValue χ G (e t ω m) = hU.calculus (fockGoncharovPhiLine (D * ħ))
      (torusValue χ F (dilogPoly (t ^ D) (e t ω b) j * e t ω m)) := by
  have hb : ω b b = 0 := by have := hω b b; omega
  have h1 := (isValue_dilogPoly (q := t ^ D) hχ hM hb hW hU hk hβ hkβ hs j 1 hF hm).bounded_comp
    (fockGoncharovPhiLine (D * ħ))
  rw [one_smul] at h1
  rw [torusValue_e]
  refine UnitaryGroup.IsValue.unique ?_ h1
  convert hFG using 1
  ext τ
  have hq : χ ((t ^ D : Rˣ) : R) = cexp (π * (D * ħ : ℝ) * I) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hχ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e3 : commutatorForm M k (fun i => -(I * m i)) = 2 * π * (D * ħ : ℝ) * j * I := by
    rw [commutatorForm_monomial hω hM hk, hj]
    push_cast
    ring
  rw [e3, Pi.mul_apply, fockGoncharovPhi_add_nat (by positivity) τ hjħ,
    fockGoncharovPhi_ofReal (by positivity), mul_comm, hq]
  simp only [map_one, mul_one]

/-- The quantum dilogarithm of a generator and a monomial of weight `-j ≤ 0`. -/
theorem torusValue_eq_of_nonpos {D : ℕ} (hD : 0 < D) (hħ : 0 < ħ) (hχ : χ t = cexp (π * ħ * I))
    (hω : ∀ a b, ω b a = -ω a b)
    (hM : ∀ m n : ι → ℤ, complexForm M (fun i => m i) (fun i => n i) = π * ħ * ω m n)
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) (hk : ∀ i, k i = b i) (hβ : 0 < β)
    (hkβ : ∀ i, |k i| ≤ β) (hs : 0 < s) {j : ℕ} (hjħ : 2 * j * (D * ħ) ≤ 1) {y : H}
    (hG : IsTubeOrbit W ((j + 1) * β + s) y G) {m : ι → ℤ}
    (hm : (fun i => -(I * m i)) ∈ tube ι s) (hj : ω m b = -(D * j))
    (hFG : hU.IsValue (fun t => fockGoncharovPhi (D * ħ)
      (t + commutatorForm M k fun i => -(I * m i))) (F fun i => -(I * m i))
      (G fun i => -(I * m i))) :
    torusValue χ G (dilogPoly (t ^ D) (((((t ^ D) ^ (-2 * j : ℤ) : Rˣ) : R)) • e t ω b) j *
      e t ω m) = hU.calculus (fockGoncharovPhiLine (D * ħ)) (torusValue χ F (e t ω m)) := by
  have hb : ω b b = 0 := by have := hω b b; omega
  have hDħ : 0 < D * ħ := by positivity
  have h1 := isValue_dilogPoly (q := t ^ D) hχ hM hb hW hU hk hβ hkβ hs j
    ((((t ^ D) ^ (-2 * j : ℤ) : Rˣ) : R)) hG hm
  rw [torusValue_e]
  have hq : χ ((t ^ D : Rˣ) : R) = cexp (π * (D * ħ : ℝ) * I) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hχ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have key : ∀ τ : ℝ, (∏ a ∈ Finset.range j, (1 + χ ((t ^ D : Rˣ) : R) ^ (2 * a + 1) *
      χ ((((t ^ D) ^ (-2 * j : ℤ) : Rˣ) : R)) * cexp τ)) *
        fockGoncharovPhi (D * ħ) (τ + commutatorForm M k fun i => -(I * m i)) =
      fockGoncharovPhiLine (D * ħ) τ := fun τ => by
    rw [commutatorForm_monomial hω hM hk, hj, ← fockGoncharovPhi_ofReal hDħ,
      ← fockGoncharovPhi_sub_nat hDħ τ hjħ, ← Finset.prod_range_reflect]
    congr 1
    · refine Finset.prod_congr rfl fun a ha => ?_
      rw [map_zpow_eq_exp hq, hq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 3
      have h2 : a + (j - 1 - a) + 1 = j := by have := Finset.mem_range.1 ha; omega
      have h3 : ((j - 1 - a : ℕ) : ℂ) = j - 1 - a := by
        rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
        exact_mod_cast (by omega : j - 1 - a + a + 1 = j)
      push_cast
      rw [h3]
      ring
    · congr 1
      push_cast
      ring
  refine UnitaryGroup.IsValue.unique (hFG.comp h1 (g := UnitaryGroup.gaussian 0 *
    fockGoncharovPhiLine (D * ħ)) fun t => ?_) ?_
  · rw [key t]; rfl
  · convert UnitaryGroup.IsValue.of_bounded (hU := hU) (fockGoncharovPhiLine (D * ħ)) _ using 1
    ext t
    exact key t

end Published5.SchwartzAction
