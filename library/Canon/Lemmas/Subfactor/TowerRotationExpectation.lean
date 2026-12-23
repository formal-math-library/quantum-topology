import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerRotation
import Canon.Lemmas.Subfactor.TowerDescent
import Canon.Lemmas.Subfactor.MarkovConstant
import Canon.Subfactor.RenormalizedProduct

/-!
# The rotation of a Jones tower through conditional expectations

Jones defines the rotation of the level `M_k` of the tower of an extremal subfactor by
`ρ x = δ² E_(M_k) (v * E_(M') (x * v))` with `v = E (k + 1) * ⋯ * E 1`. This file evaluates such
expressions for arbitrary maps `E₁`, `E₂` that are conditional expectations preserving the trace
(`Subfactor.IsTraceExpectation`), onto a level and onto the relative commutant of `T 1`.

## Main statements

* `Subfactor.Tower.apply_eq_smul_sum`: in a tower that is extremal at the bottom, the conditional
  expectation onto `(T 1)' ∩ T j` is `y ↦ τ • ∑ i, a i * y * b i` on `(T 0)' ∩ T j`.
* `Subfactor.Tower.apply_mul_apply_mem_relativeCommutant`: `E₁ (v * E₂ x)` commutes with `T 0`.
* `Subfactor.Tower.smul_apply_mul_apply_eq_apply_sum`: Jones's formula for the rotation on
  `(T 0)' ∩ T (k + 1)` in terms of dual bases.
* `Subfactor.Tower.smul_apply_mul_apply_eq_rot`: there it is the rotation by two strings
  `Subfactor.Tower.rot`.
* `Subfactor.rotationFormula_zero_one`, `Subfactor.rotationFormula_one_e`,
  `Subfactor.rotationFormula_two_one`: three values; `Subfactor.rotationFormula_commutant_zero`,
  `Subfactor.rotationFormula_swap`: the values of two variants of the formula.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {E₁ E₂ : B → B}

/-! ### Conditional expectations between levels -/

/-- A conditional expectation of `T (k + 1)` onto `T k` that preserves the trace is the function
`cexp T tr k` on `T (k + 1)`. -/
theorem apply_eq_cexp (h : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T k) (T (k + 1)) E₁) {x : B} (hx : x ∈ T (k + 1)) :
    E₁ x = cexp T tr k x :=
  hE₁.apply_eq_of_forall_tr_mul hx (cexp_mem T tr k x) fun _ hz => tr_mul_cexp h hx hz

/-- A conditional expectation of `T (k + 2)` onto `T (k + 1)` that preserves the trace sends
`x * e (k + 1) * y` to `τ • (x * y)`. -/
theorem apply_mul_e_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁) {x y : B} (hx : x ∈ T (k + 1))
    (hy : y ∈ T (k + 1)) : E₁ (x * e (k + 1) * y) = tr (e 1) • (x * y) := by
  rw [apply_eq_cexp h hE₁ (mul_mem (mul_mem (h.mono (k + 1) hx) (h.e_mem k)) (h.mono (k + 1) hy)),
    cexp_mul_e_mul h hx hy]

/-! ### Dual bases -/

/-- For `z` commuting with `T 0`, the element `∑ j, a j * z * b j` is the same for all dual bases
`a`, `b` of `T 1` over `T 0`. -/
theorem IsBasisPair.sum_mul_mul_eq (h : IsAlgebraicJonesTower T e tr) {n n' : ℕ}
    {a b : Fin n → B} {a' b' : Fin n' → B} (hab : IsBasisPair T e a b)
    (hab' : IsBasisPair T e a' b') {z : B} (hz : ∀ x ∈ T 0, z * x = x * z) :
    ∑ j, a j * z * b j = ∑ i, a' i * z * b' i := by
  have h1 : ∀ j, a j = ∑ i, a' i * cexp T tr 0 (b' i * a j) := fun j =>
    (hab'.sum_mul_cexp h (hab.1 j)).symm
  have h2 : ∀ i, ∑ j, cexp T tr 0 (b' i * a j) * b j = b' i := fun i =>
    hab.sum_cexp_mul h (hab'.2.1 i)
  calc ∑ j, a j * z * b j
      = ∑ j, ∑ i, a' i * cexp T tr 0 (b' i * a j) * z * b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [h1 j]
        rw [Finset.sum_mul, Finset.sum_mul]
    _ = ∑ i, ∑ j, a' i * z * (cexp T tr 0 (b' i * a j) * b j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc (a' i) (cexp T tr 0 _) z, ← hz _ (cexp_mem T tr 0 _), ← mul_assoc,
          mul_assoc (a' i * z)]
    _ = ∑ i, a' i * z * b' i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, h2 i]

/-! ### The conditional expectation onto the commutant of `T 1` -/

section Extremal

variable {n : ℕ} {a b : Fin n → B}

/-- In a tower that is extremal at the bottom, a conditional expectation of `T j` onto
`(T 1)' ∩ T j` that preserves the trace is `y ↦ τ • ∑ i, a i * y * b i` on `(T 0)' ∩ T j`. -/
theorem apply_eq_smul_sum (h : IsAlgebraicJonesTower T e tr) (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B))
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) {j : ℕ}
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T j)) (T j) E₂) {y : B}
    (hy : y ∈ relativeCommutant (T 0) (T j)) : E₂ y = tr (e 1) • ∑ i, a i * y * b i := by
  have hF := isTraceExpectation_sum_mul_mul h hab hext hc0 j
  exact hE₂.apply_eq_of_forall_tr_mul (mem_of_mem_relativeCommutant hy) (hF.apply_mem y hy).1
    (hF.apply_mem y hy).2

/-- In a tower that is extremal at the bottom, the conditional expectation onto `(T 1)' ∩ T j`
sends `w * e 1` to `τ • w`, for `w` in `(T 1)' ∩ T j`. -/
theorem apply_mul_e_one (h : IsAlgebraicJonesTower T e tr) (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B))
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) {j : ℕ} (hj : 2 ≤ j)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T j)) (T j) E₂) {w : B}
    (hw : w ∈ relativeCommutant (T 1) (T j)) : E₂ (w * e 1) = tr (e 1) • w := by
  have hw' := mem_relativeCommutant_iff.1 hw
  have he : e 1 ∈ relativeCommutant (T 0) (T j) :=
    mem_relativeCommutant_iff.2 ⟨h.e_mem_of_le (k := 0) hj, fun s hs => (h.e_commute 0 hs).symm⟩
  have hy : w * e 1 ∈ relativeCommutant (T 0) (T j) :=
    mul_mem (mem_relativeCommutant_of_le (h.mono 0) le_rfl hw) he
  have h1 : ∀ i, a i * (w * e 1) * b i = w * (a i * e 1 * b i) := fun i => by
    rw [← mul_assoc, hw'.2 _ (hab.1 i)]
    simp only [mul_assoc]
  rw [apply_eq_smul_sum h hab hext hc0 hE₂ hy, Finset.sum_congr rfl fun i _ => h1 i,
    ← Finset.mul_sum, hab.2.2, mul_one]

end Extremal

/-! ### The formula of the rotation -/

/-- **The values commute with `T 0`.** For conditional expectations `E₁` onto `T (k + 1)` and
`E₂` onto `(T 1)' ∩ T (k + 2)`, an element `v` of `(T 0)' ∩ T (k + 2)` and `x` in `T (k + 2)`,
the element `E₁ (v * E₂ x)` lies in `(T 0)' ∩ T (k + 1)`. -/
theorem apply_mul_apply_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) {x v : B}
    (hx : x ∈ T (k + 2)) (hv : v ∈ relativeCommutant (T 0) (T (k + 2))) :
    E₁ (v * E₂ x) ∈ relativeCommutant (T 0) (T (k + 1)) := by
  have h2 : E₂ x ∈ relativeCommutant (T 0) (T (k + 2)) :=
    mem_relativeCommutant_of_le (h.mono 0) le_rfl (hE₂.apply_mem x hx).1
  have h3 := mul_mem hv h2
  rw [apply_eq_cexp h hE₁ (mem_of_mem_relativeCommutant h3)]
  exact cexp_mem_relativeCommutant h (Nat.zero_le _) h3

section Extremal

variable {n : ℕ} {a b : Fin n → B}

/-- **Jones's formula in dual bases.** In a tower that is extremal at the bottom, for `c² τ = 1`,
an element `v` of `(T 0)' ∩ T (k + 2)`, `x` in `(T 0)' ∩ T (k + 2)` and any dual bases `a'`, `b'`
of `T 1` over `T 0`: `c² • E₁ (v * E₂ (x * v)) = E₁ (v * ∑ i, a' i * x * v * b' i)`. -/
theorem smul_apply_mul_apply_eq_apply_sum (h : IsAlgebraicJonesTower T e tr)
    (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B))
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) {c : ℂ}
    (hc : c ^ 2 * tr (e 1) = 1) {n' : ℕ} {a' b' : Fin n' → B} (hab' : IsBasisPair T e a' b')
    {x v : B} (hx : x ∈ relativeCommutant (T 0) (T (k + 2)))
    (hv : v ∈ relativeCommutant (T 0) (T (k + 2))) :
    c ^ 2 • E₁ (v * E₂ (x * v)) = E₁ (v * ∑ i, a' i * x * v * b' i) := by
  have hy : x * v ∈ relativeCommutant (T 0) (T (k + 2)) := mul_mem hx hv
  have hy' := mem_relativeCommutant_iff.1 hy
  have hv2 : v ∈ T (k + 2) := mem_of_mem_relativeCommutant hv
  have hS : ∑ i, a' i * (x * v) * b' i ∈ T (k + 2) :=
    sum_mem fun i _ => mul_mem (mul_mem (h.mono_le (by omega) (hab'.1 i)) hy'.1)
      (h.mono_le (by omega) (hab'.2.1 i))
  have h1 : ∑ i, a' i * x * v * b' i = ∑ i, a' i * (x * v) * b' i :=
    Finset.sum_congr rfl fun i _ => by rw [mul_assoc (a' i) x v]
  rw [apply_eq_smul_sum h hab hext hc0 hE₂ hy,
    hab.sum_mul_mul_eq h hab' fun s hs => (hy'.2 s hs).symm, mul_smul_comm,
    hE₁.apply_smul _ (mul_mem hv2 hS), smul_smul, hc, one_smul, h1]

/-- **The rotation by two strings.** In a tower that is extremal at the bottom, for `c² τ = 1` and
`v = c ^ (k + 1) • (e (k + 1) * ⋯ * e 1)`, the map `x ↦ c² • E₁ (v * E₂ (x * v))` is the rotation
`rot T e tr (k + 1)` on `(T 0)' ∩ T (k + 1)`. -/
theorem smul_apply_mul_apply_eq_rot (h : IsAlgebraicJonesTower T e tr)
    (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ j, a j * y * b j = ((tr (e 1))⁻¹ * tr y) • (1 : B))
    (hc0 : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B)) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) {c : ℂ}
    (hc : c ^ 2 * tr (e 1) = 1) {x : B} (hx : x ∈ relativeCommutant (T 0) (T (k + 1))) :
    c ^ 2 • E₁ (c ^ (k + 1) • down e 1 (k + 1) * E₂ (x * c ^ (k + 1) • down e 1 (k + 1))) =
      rot T e tr (k + 1) x := by
  have ha : ∀ i, a i ∈ T (k + 2) := fun i => h.mono_le (by omega) (hab.1 i)
  have hb1 : ∀ i, b i ∈ T (k + 1) := fun i => h.mono_le (by omega) (hab.2.1 i)
  have hx2 : x ∈ T (k + 2) := h.mono (k + 1) (mem_of_mem_relativeCommutant hx)
  have hV : down e 1 (k + 1) ∈ T (k + 2) := down_one_mem h (k + 1)
  have hVc : down e 1 (k + 1) ∈ relativeCommutant (T 0) (T (k + 2)) :=
    down_mem_relativeCommutant h le_rfl (k + 1) (by omega)
  have hxc : x ∈ relativeCommutant (T 0) (T (k + 2)) :=
    mem_relativeCommutant_of_le le_rfl (h.mono (k + 1)) hx
  have hvc : c ^ (k + 1) • down e 1 (k + 1) ∈ relativeCommutant (T 0) (T (k + 2)) :=
    (relativeCommutant (T 0) (T (k + 2))).smul_mem hVc _
  have hm : ∀ i, down e 1 (k + 1) * a i * x * down e 1 (k + 1) ∈ T (k + 2) := fun i =>
    mul_mem (mul_mem (mul_mem hV (ha i)) hx2) hV
  have h1 : c ^ (k + 1) • down e 1 (k + 1) *
      ∑ i, a i * x * c ^ (k + 1) • down e 1 (k + 1) * b i =
      (c ^ (k + 1) * c ^ (k + 1)) •
        ∑ i, down e 1 (k + 1) * a i * x * down e 1 (k + 1) * b i := by
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [mul_assoc]
  have h2 : ∑ i, down e 1 (k + 1) * a i * x * down e 1 (k + 1) * b i ∈ T (k + 2) :=
    sum_mem fun i _ => mul_mem (hm i) (h.mono (k + 1) (hb1 i))
  have hc2 : c ^ 2 = (tr (e 1))⁻¹ := eq_inv_of_mul_eq_one_left hc
  rw [smul_apply_mul_apply_eq_apply_sum h hab hext hc0 hE₁ hE₂ hc hab hxc hvc, h1,
    hE₁.apply_smul _ h2, apply_eq_cexp h hE₁ h2, cexp_sum h _ _ fun i _ =>
      mul_mem (hm i) (h.mono (k + 1) (hb1 i)),
    Finset.sum_congr rfl fun i _ => cexp_mul_right h (hb1 i) (hm i),
    rot_eq_sum h hab (Nat.le_add_left 1 k) hx, ← hc2, ← pow_mul, ← pow_add]
  congr 2
  omega

end Extremal

end Tower

/-! ### In the Jones tower of a subfactor -/

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {E₁ E₂ : B → B}

open Tower

/-- The square of `δ` times the Markov constant is `1`. -/
theorem jonesDelta_sq_mul_tr_e_one (hJ : IsJonesTower N M T e tr) :
    (jonesDelta N M : ℂ) ^ 2 * tr (e 1) = 1 := by
  have h2 : jonesDelta N M ^ 2 = (VonNeumannAlgebra.jonesIndex N M).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  rw [← Complex.ofReal_pow, h2]
  exact hJ.toReal_jonesIndex_mul_tr_e

/-- At index `9`, `δ = 3`. -/
theorem jonesDelta_of_jonesIndex_eq_nine (h : VonNeumannAlgebra.jonesIndex N M = 9) :
    jonesDelta N M = 3 := by
  rw [jonesDelta, h, ENNReal.toReal_ofNat, show (9 : ℝ) = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The product `v_k` of the renormalised Jones projections is `δ ^ k` times the descending word
`e k * ⋯ * e 1`. -/
theorem coe_renormalizedProduct (hJ : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProduct hJ k : B) = (jonesDelta N M : ℂ) ^ k • down e 1 k := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, down_zero]
    rfl
  | succ k ih =>
    rw [← smul_down_one_succ, ← ih]
    rfl

/-- The product `v_k` lies in `(T 0)' ∩ T (k + 1)`. -/
theorem coe_renormalizedProduct_mem_relativeCommutant (hJ : IsJonesTower N M T e tr) (k : ℕ) :
    (renormalizedProduct hJ k : B) ∈ relativeCommutant (T 0) (T (k + 1)) := by
  rw [coe_renormalizedProduct]
  exact (relativeCommutant (T 0) (T (k + 1))).smul_mem
    (down_mem_relativeCommutant hJ.isAlgebraic le_rfl k (by omega)) _

/-- **The rotation maps into the relative commutant of `N`.** For conditional expectations `E₁`
and `E₂` as in the definition of the rotation and every `x` in `T (k + 1)`, the element
`E₁ (v * E₂ (x * v))` lies in `(T 0)' ∩ T (k + 1)`. -/
theorem rotationFormula_mem_relativeCommutant (hJ : IsJonesTower N M T e tr) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) {x : B}
    (hx : x ∈ T (k + 1)) :
    E₁ ((renormalizedProduct hJ (k + 1) : B) * E₂ (x * renormalizedProduct hJ (k + 1))) ∈
      relativeCommutant (T 0) (T (k + 1)) :=
  apply_mul_apply_mem_relativeCommutant hJ.isAlgebraic hE₁ hE₂
    (mul_mem (hJ.level_le_succ (k + 1) hx) (renormalizedProduct hJ (k + 1)).2)
    (coe_renormalizedProduct_mem_relativeCommutant hJ (k + 1))

/-- **Jones's formula in dual bases**, for the tower of an extremal inclusion: on
`(T 0)' ∩ T (k + 1)` the rotation is `x ↦ E₁ (v * ∑ i, a i * x * v * b i)` for any dual bases
`a`, `b` of `T 1` over `T 0`. -/
theorem rotationFormula_eq_apply_sum (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    {k : ℕ} (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) {n : ℕ}
    {a b : Fin n → B} (hab : IsBasisPair T e a b) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T (k + 1))) :
    (jonesDelta N M : ℂ) ^ 2 •
        E₁ ((renormalizedProduct hJ (k + 1) : B) * E₂ (x * renormalizedProduct hJ (k + 1))) =
      E₁ ((renormalizedProduct hJ (k + 1) : B) *
        ∑ i, a i * x * (renormalizedProduct hJ (k + 1) : B) * b i) := by
  obtain ⟨n₀, a₀, b₀, hab₀, hext₀⟩ := exists_isBasisPair_of_isExtremal hJ hext
  exact smul_apply_mul_apply_eq_apply_sum hJ.isAlgebraic hab₀ hext₀
    (exists_eq_smul_one_of_mem_relativeCommutant_zero hJ) hE₁ hE₂ (jonesDelta_sq_mul_tr_e_one hJ)
    hab (mem_relativeCommutant_of_le le_rfl (hJ.level_le_succ (k + 1)) hx)
    (coe_renormalizedProduct_mem_relativeCommutant hJ (k + 1))

/-- **The rotation by two strings**, for the tower of an extremal inclusion: on
`(T 0)' ∩ T (k + 1)` the rotation is `Tower.rot T e tr (k + 1)`. -/
theorem rotationFormula_eq_rot (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) {x : B}
    (hx : x ∈ relativeCommutant (T 0) (T (k + 1))) :
    (jonesDelta N M : ℂ) ^ 2 •
        E₁ ((renormalizedProduct hJ (k + 1) : B) * E₂ (x * renormalizedProduct hJ (k + 1))) =
      rot T e tr (k + 1) x := by
  obtain ⟨n₀, a₀, b₀, hab₀, hext₀⟩ := exists_isBasisPair_of_isExtremal hJ hext
  rw [coe_renormalizedProduct]
  exact smul_apply_mul_apply_eq_rot hJ.isAlgebraic hab₀ hext₀
    (exists_eq_smul_one_of_mem_relativeCommutant_zero hJ) hE₁ hE₂ (jonesDelta_sq_mul_tr_e_one hJ)
    hx

/-! ### Values -/

/-- In the tower of an extremal inclusion, the conditional expectation onto `(T 1)' ∩ T j` sends
`s • (w * e 1)` to `(s * τ) • w`, for `w` in `(T 1)' ∩ T j`. -/
theorem apply_smul_mul_e_one_of_isExtremal (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    {j : ℕ} (hj : 2 ≤ j)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T j)) (T j) E₂) (s : ℂ) {w : B}
    (hw : w ∈ relativeCommutant (T 1) (T j)) : E₂ (s • (w * e 1)) = (s * tr (e 1)) • w := by
  obtain ⟨n₀, a₀, b₀, hab₀, hext₀⟩ := exists_isBasisPair_of_isExtremal hJ hext
  rw [hE₂.apply_smul s (mul_mem (mem_of_mem_relativeCommutant hw)
      (hJ.isAlgebraic.e_mem_of_le (k := 0) hj)),
    apply_mul_e_one hJ.isAlgebraic hab₀ hext₀
      (exists_eq_smul_one_of_mem_relativeCommutant_zero hJ) hj hE₂ hw, smul_smul]

/-- A conditional expectation of `T (k + 2)` onto `T (k + 1)` sends `s • (x * e (k + 1) * y)` to
`(s * τ) • (x * y)`. -/
theorem Tower.apply_smul_mul_e_mul (h : IsAlgebraicJonesTower T e tr) {k : ℕ}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁) (s : ℂ) {x y : B}
    (hx : x ∈ T (k + 1)) (hy : y ∈ T (k + 1)) :
    E₁ (s • (x * e (k + 1) * y)) = (s * tr (e 1)) • (x * y) := by
  rw [hE₁.apply_smul s (mul_mem (mul_mem (h.mono (k + 1) hx) (h.e_mem k)) (h.mono (k + 1) hy)),
    apply_mul_e_mul h hE₁ hx hy, smul_smul]

/-- `v_1 = δ • e 1`. -/
theorem coe_renormalizedProduct_one (hJ : IsJonesTower N M T e tr) :
    (renormalizedProduct hJ 1 : B) = (jonesDelta N M : ℂ) • e 1 :=
  (mul_one _ : (jonesDelta N M : ℂ) • e 1 * 1 = _)

/-- `v_2 = (δ • e 2) * (δ • e 1)`. -/
theorem coe_renormalizedProduct_two (hJ : IsJonesTower N M T e tr) :
    (renormalizedProduct hJ 2 : B) =
      (jonesDelta N M : ℂ) • e 2 * (jonesDelta N M : ℂ) • e 1 := by
  rw [← coe_renormalizedProduct_one hJ]
  rfl

/-- `v_3 = (δ • e 3) * ((δ • e 2) * (δ • e 1))`. -/
theorem coe_renormalizedProduct_three (hJ : IsJonesTower N M T e tr) :
    (renormalizedProduct hJ 3 : B) =
      (jonesDelta N M : ℂ) • e 3 * ((jonesDelta N M : ℂ) • e 2 * (jonesDelta N M : ℂ) • e 1) := by
  rw [← coe_renormalizedProduct_two hJ]
  rfl

/-- **The rotation fixes the unit of `M`.** In the tower of an extremal inclusion,
`δ² • E₁ (v_1 * E₂ (1 * v_1)) = 1`. -/
theorem rotationFormula_zero_one (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (hE₁ : IsTraceExpectation tr (T 1) (T 2) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T 2)) (T 2) E₂) :
    (jonesDelta N M : ℂ) ^ 2 •
      E₁ ((renormalizedProduct hJ 1 : B) * E₂ (1 * renormalizedProduct hJ 1)) = 1 := by
  have h := hJ.isAlgebraic
  have hD := jonesDelta_sq_mul_tr_e_one hJ
  set D : ℂ := (jonesDelta N M : ℂ)
  have h1 : (1 : B) * D • e 1 = D • (1 * e 1) := by rw [mul_smul_comm]
  have h2 : D • e 1 * (D * tr (e 1)) • (1 : B) = (D * (D * tr (e 1))) • (1 * e 1 * 1) := by
    simp only [smul_mul_smul_comm, mul_one, one_mul]
  rw [coe_renormalizedProduct_one, h1,
    apply_smul_mul_e_one_of_isExtremal hJ hext le_rfl hE₂ D (one_mem _), h2,
    apply_smul_mul_e_mul h hE₁ _ (one_mem _) (one_mem _), smul_smul, mul_one]
  have h3 : D ^ 2 * (D * (D * tr (e 1)) * tr (e 1)) = 1 := by
    calc D ^ 2 * (D * (D * tr (e 1)) * tr (e 1)) = (D ^ 2 * tr (e 1)) ^ 2 := by ring
      _ = 1 := by rw [hD, one_pow]
  rw [h3, one_smul]

/-- **The rotation fixes the first Jones projection.** In the tower of an extremal inclusion,
`δ² • E₁ (v_2 * E₂ (e 1 * v_2)) = e 1`. -/
theorem rotationFormula_one_e (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (hE₁ : IsTraceExpectation tr (T 2) (T 3) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T 3)) (T 3) E₂) :
    (jonesDelta N M : ℂ) ^ 2 •
      E₁ ((renormalizedProduct hJ 2 : B) * E₂ (e 1 * renormalizedProduct hJ 2)) = e 1 := by
  have h := hJ.isAlgebraic
  have hD := jonesDelta_sq_mul_tr_e_one hJ
  set D : ℂ := (jonesDelta N M : ℂ)
  have h1 : e 1 * (D • e 2 * D • e 1) = (D * D * tr (e 1)) • (1 * e 1) := by
    rw [smul_mul_smul_comm, mul_smul_comm, ← mul_assoc, h.e_mul_e_succ_mul_e 0, smul_smul,
      one_mul]
  have h2 : D • e 2 * D • e 1 * (D * D * tr (e 1) * tr (e 1)) • (1 : B) =
      (D * D * (D * D * tr (e 1) * tr (e 1))) • (1 * e 2 * e 1) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, one_mul]
  rw [coe_renormalizedProduct_two, h1,
    apply_smul_mul_e_one_of_isExtremal hJ hext (by norm_num) hE₂ _ (one_mem _), h2,
    apply_smul_mul_e_mul h hE₁ _ (one_mem _) (h.e_mem 0), smul_smul, one_mul]
  have h3 : D ^ 2 * (D * D * (D * D * tr (e 1) * tr (e 1)) * tr (e 1)) = 1 := by
    calc D ^ 2 * (D * D * (D * D * tr (e 1) * tr (e 1)) * tr (e 1))
        = (D ^ 2 * tr (e 1)) ^ 3 := by ring
      _ = 1 := by rw [hD, one_pow]
  rw [h3, one_smul]

/-- **The rotation of the unit of `M_2`.** In the tower of an extremal inclusion,
`δ² • E₁ (v_3 * E₂ (1 * v_3)) = δ² • (e 1 * e 2)`: the product `E 1 * E 2` of the renormalised
Jones projections, not `E 2 * E 1`. -/
theorem rotationFormula_two_one (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (hE₁ : IsTraceExpectation tr (T 3) (T 4) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T 4)) (T 4) E₂) :
    (jonesDelta N M : ℂ) ^ 2 •
        E₁ ((renormalizedProduct hJ 3 : B) * E₂ (1 * renormalizedProduct hJ 3)) =
      (jonesDelta N M : ℂ) ^ 2 • (e 1 * e 2) := by
  have h := hJ.isAlgebraic
  have hD := jonesDelta_sq_mul_tr_e_one hJ
  set D : ℂ := (jonesDelta N M : ℂ)
  have hw : e 3 * e 2 ∈ relativeCommutant (T 1) (T 4) :=
    mem_relativeCommutant_iff.2 ⟨mul_mem (h.e_mem 2) (h.e_mem_of_le (k := 1) (by norm_num)),
      fun s hs => by
        rw [← mul_assoc, ← h.e_commute_of_le (k := 2) (by norm_num) hs, mul_assoc,
          ← h.e_commute 1 hs, mul_assoc]⟩
  have h1 : (1 : B) * (D • e 3 * (D • e 2 * D • e 1)) = (D * (D * D)) • (e 3 * e 2 * e 1) := by
    rw [one_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc]
  have h13 : e 1 * e 3 = e 3 * e 1 := h.e_mul_comm (i := 1) (j := 3) le_rfl (by norm_num)
  have h2 : D • e 3 * (D • e 2 * D • e 1) * (D * (D * D) * tr (e 1)) • (e 3 * e 2) =
      (D * (D * D) * (D * (D * D) * tr (e 1)) * tr (e 1)) • (1 * e 3 * (e 1 * e 2)) := by
    have h4 : e 3 * e 2 * e 1 * (e 3 * e 2) = tr (e 1) • (1 * e 3 * (e 1 * e 2)) := by
      calc e 3 * e 2 * e 1 * (e 3 * e 2) = e 3 * e 2 * (e 1 * e 3) * e 2 := by
            simp only [mul_assoc]
        _ = e 3 * e 2 * e 3 * (e 1 * e 2) := by rw [h13]; simp only [mul_assoc]
        _ = tr (e 1) • (1 * e 3 * (e 1 * e 2)) := by
            rw [h.e_succ_mul_e_mul_e_succ 1, smul_mul_assoc, one_mul]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      ← mul_assoc (e 3) (e 2) (e 1), h4, smul_smul]
  rw [coe_renormalizedProduct_three, h1,
    apply_smul_mul_e_one_of_isExtremal hJ hext (by norm_num) hE₂ _ hw, h2,
    apply_smul_mul_e_mul h hE₁ _ (one_mem _)
      (mul_mem (h.e_mem_of_le (k := 0) (by norm_num)) (h.e_mem 1)), smul_smul, one_mul]
  congr 1
  calc D ^ 2 * (D * (D * D) * (D * (D * D) * tr (e 1)) * tr (e 1) * tr (e 1))
      = D ^ 2 * (D ^ 2 * tr (e 1)) ^ 3 := by ring
    _ = D ^ 2 := by rw [hD, one_pow, mul_one]

/-- **With the commutant of `N` in place of that of `M`.** If `E'` is the conditional expectation
onto `(T 0)' ∩ T 2`, then `δ² • E₁ (v_1 * E' (1 * v_1))` is `δ² • 1`. -/
theorem rotationFormula_commutant_zero (hJ : IsJonesTower N M T e tr)
    (hE₁ : IsTraceExpectation tr (T 1) (T 2) E₁) {E' : B → B}
    (hE' : IsTraceExpectation tr (relativeCommutant (T 0) (T 2)) (T 2) E') :
    (jonesDelta N M : ℂ) ^ 2 •
        E₁ ((renormalizedProduct hJ 1 : B) * E' (1 * renormalizedProduct hJ 1)) =
      (jonesDelta N M : ℂ) ^ 2 • (1 : B) := by
  have h := hJ.isAlgebraic
  have hD := jonesDelta_sq_mul_tr_e_one hJ
  have hv : (1 : B) * renormalizedProduct hJ 1 ∈ relativeCommutant (T 0) (T 2) := by
    rw [one_mul]
    exact coe_renormalizedProduct_mem_relativeCommutant hJ 1
  rw [hE'.apply_eq_of_forall_tr_mul (hE'.le hv) hv fun _ _ => rfl, one_mul,
    coe_renormalizedProduct_one]
  set D : ℂ := (jonesDelta N M : ℂ)
  have h2 : D • e 1 * D • e 1 = (D * D) • (1 * e 1 * 1) := by
    rw [smul_mul_smul_comm, h.e_mul_self 0, mul_one, one_mul]
  rw [h2, apply_smul_mul_e_mul h hE₁ _ (one_mem _) (one_mem _), mul_one]
  congr 1
  have h3 : D * D * tr (e 1) = 1 := by rw [← sq]; exact hD
  rw [h3, one_smul]

/-- **With the factors under the inner expectation exchanged.** In the tower of an extremal
inclusion, `δ² • E₁ (v_2 * E₂ (v_2 * e 1))` is `1`, not `e 1`. -/
theorem rotationFormula_swap (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (hE₁ : IsTraceExpectation tr (T 2) (T 3) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T 3)) (T 3) E₂) :
    (jonesDelta N M : ℂ) ^ 2 •
      E₁ ((renormalizedProduct hJ 2 : B) * E₂ (renormalizedProduct hJ 2 * e 1)) = 1 := by
  have h := hJ.isAlgebraic
  have hD := jonesDelta_sq_mul_tr_e_one hJ
  set D : ℂ := (jonesDelta N M : ℂ)
  have hw : e 2 ∈ relativeCommutant (T 1) (T 3) :=
    mem_relativeCommutant_iff.2 ⟨h.e_mem 1, fun s hs => (h.e_commute 1 hs).symm⟩
  have h1 : D • e 2 * D • e 1 * e 1 = (D * D) • (e 2 * e 1) := by
    rw [smul_mul_smul_comm, smul_mul_assoc, mul_assoc, h.e_mul_self 0]
  have h2 : D • e 2 * D • e 1 * (D * D * tr (e 1)) • e 2 =
      (D * D * (D * D * tr (e 1)) * tr (e 1)) • (1 * e 2 * 1) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h.e_succ_mul_e_mul_e_succ 0, smul_smul, one_mul,
      mul_one]
  rw [coe_renormalizedProduct_two, h1,
    apply_smul_mul_e_one_of_isExtremal hJ hext (by norm_num) hE₂ _ hw, h2,
    apply_smul_mul_e_mul h hE₁ _ (one_mem _) (one_mem _), smul_smul, mul_one]
  have h3 : D ^ 2 * (D * D * (D * D * tr (e 1)) * tr (e 1) * tr (e 1)) = 1 := by
    calc D ^ 2 * (D * D * (D * D * tr (e 1)) * tr (e 1) * tr (e 1))
        = (D ^ 2 * tr (e 1)) ^ 3 := by ring
      _ = 1 := by rw [hD, one_pow]
  rw [h3, one_smul]

end Subfactor
