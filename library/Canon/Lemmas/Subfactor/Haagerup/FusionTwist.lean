import Canon.Lemmas.Subfactor.Haagerup.Twist
import Canon.Lemmas.Subfactor.Haagerup.DualBasis

/-!
# The model of the Haagerup subfactor: the twist and the pairings in the matrices

For an Izumi system `S` the big algebra of the model is the sum of the small algebra, the matrices
`Γ(a, 0)`, and of the kernel of the algebraic expectation `Γ(a, y) ↦ Γ(a, 0)`
(`Haagerup.IzumiSystem.expect`), the matrices `Γ(0, y)`. The kernel is best written through

`Ψ q = √d / √(d - 1) • Γ(0, ρ(q) s)`  (`Haagerup.IzumiSystem.Ψ`),

the matrix of `q ψ` for the isometry `ψ` that generates the big algebra over the small one:

* `Γ(a, 0) Ψ(q) = Ψ(a q)` and `Ψ(q) Γ(b, 0) = Ψ(q ρ(b))`;
* `Ψ(q) Ψ(q') = Γ(c q ρ(q') s, 0) + Ψ(q ρ(q') t₀)` with `c = √d / (d - 1)`
  (`Haagerup.IzumiSystem.Ψ_mul_Ψ`).

With the families `u l = √(d - 1) • Γ(0, y_l)`, `v l = Ψ(y_l⋆)`, `t l = Ψ(α₁ (y_l⋆))` over the four
generators `y_l = S.yGen l` of the part of degree `1`, the algebraic twist
`y ↦ ∑ l, κ (E (y u_l)) t_l` (`Haagerup.IzumiSystem.twistAlg`; `κ` the row twist, `E` the
expectation) is `Ψ(q) ↦ Ψ(α₁ q)` (`Haagerup.IzumiSystem.twistAlg_Ψ`) and the two twisted pairings
(`Haagerup.IzumiSystem.pairAlg`) are `(Ψ(q), Ψ(q')) ↦ Ψ(q ρ(q') t_g)`, `g = 1, 2`: this is the
decomposition of `ρ²` into the identity and the three `α_g ∘ ρ`, read through the isometries `s`
and `t_g`.
-/

open Cuntz

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### Scalars -/

/-- The square root of `d - 1` is not zero. -/
theorem sqrt_d_sub_one_ne_zero : (Real.sqrt (d - 1) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (by linarith [three_lt_d])).ne'

/-- `d - 1` is not zero as a complex number. -/
theorem d_sub_one_ne_zero : (d : ℂ) - 1 ≠ 0 := by
  rw [← sqrt_d_sub_one_mul_self]
  exact mul_ne_zero sqrt_d_sub_one_ne_zero sqrt_d_sub_one_ne_zero

/-! ### More relations of the model -/

/-- `ρ(s)⋆ s = 1 / d`. -/
theorem star_ρ_s_mul_s : star (S.ρ S.s) * S.s = ((d : ℂ)⁻¹) • (1 : A) := by
  have h := congrArg star S.star_s_mul_ρ_s
  rw [star_mul, star_star, star_smul, star_one] at h
  rw [h]
  congr 1
  rw [star_inv₀]
  congr 1
  exact Complex.conj_ofReal d

/-- `ρ(ρ(x)) t₀ = t₀ ρ(x)`. -/
theorem ρ_ρ_mul_t_zero (x : A) : S.ρ (S.ρ x) * S.t 0 = S.t 0 * S.ρ x := by
  rw [S.ρ_ρ_mul_t, S.α_zero]

/-- The third power of `α 1` is the identity. -/
theorem α_one_α_one_α_one (x : A) : S.α 1 (S.α 1 (S.α 1 x)) = x := by
  rw [← S.α_add, ← S.α_add]
  have h : (1 + 1 + 1 : ZMod 3) = 0 := by decide
  rw [h, S.α_zero]

/-- `α (-g)` undoes `α g`. -/
theorem α_neg_α (g : ZMod 3) (x : A) : S.α (-g) (S.α g x) = x := by
  rw [← S.α_add, neg_add_cancel, S.α_zero]

/-! ### The expectation, the twist and the pairings -/

/-- The algebraic expectation on 2×2 matrices: `T ↦ Γ(T 0 0, 0)`; on the big algebra it is
`Γ(a, y) ↦ Γ(a, 0)`. -/
noncomputable def expect (T : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) A :=
  S.Γ (T 0 0) 0

/-- The algebraic twist in a finite left basis: `y ↦ ∑ l, κ (E (y u_l)) t_l` with `κ` the row
twist `g = 1`. -/
noncomputable def twistAlg {ι : Type} [Fintype ι] (u t : ι → Matrix (Fin 2) (Fin 2) A)
    (y : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) A :=
  ∑ l, S.rowTwist 1 (S.expect (y * u l)) * t l

/-- The three algebraic pairings: the product, and for `g = 1, 2` the part outside the small
algebra of `T^g y * T^{-g} y'`, carried back by `T^{-g}` (`T` the algebraic twist). -/
noncomputable def pairAlg {ι : Type} [Fintype ι] (u t : ι → Matrix (Fin 2) (Fin 2) A) :
    Fin 3 → Matrix (Fin 2) (Fin 2) A → Matrix (Fin 2) (Fin 2) A → Matrix (Fin 2) (Fin 2) A :=
  let T := S.twistAlg u t
  ![fun y y' => y * y',
    fun y y' => T (T (T y * T (T y') - S.expect (T y * T (T y')))),
    fun y y' => T (T (T y) * T y' - S.expect (T (T y) * T y'))]

/-- The expectation of `S.Γ a y` is `S.Γ a 0`. -/
theorem expect_Γ (a y : A) : S.expect (S.Γ a y) = S.Γ a 0 := rfl

/-- The expectation `S.expect` is additive. -/
theorem expect_add (T T' : Matrix (Fin 2) (Fin 2) A) :
    S.expect (T + T') = S.expect T + S.expect T' :=
  S.Γ_zero_add _ _

/-- The row twist of `Γ(a, 0)` is `Γ(α g a, 0)`. -/
theorem rowTwist_Γ_zero (g : ZMod 3) (a : A) : S.rowTwist g (S.Γ a 0) = S.Γ (S.α g a) 0 := by
  have h := S.rowTwist_Γ_zero_mul g a 1
  rwa [mul_one, rowTwist_one, mul_one] at h

/-- The pairing `S.pairAlg u t 1`, spelled out with the twist `S.twistAlg` and the expectation. -/
theorem pairAlg_one {ι : Type} [Fintype ι] (u t : ι → Matrix (Fin 2) (Fin 2) A)
    (y y' : Matrix (Fin 2) (Fin 2) A) :
    S.pairAlg u t 1 y y' =
      S.twistAlg u t (S.twistAlg u t (S.twistAlg u t y * S.twistAlg u t (S.twistAlg u t y') -
        S.expect (S.twistAlg u t y * S.twistAlg u t (S.twistAlg u t y')))) := rfl

/-- The pairing `S.pairAlg u t 2`, spelled out with the twist `S.twistAlg` and the expectation. -/
theorem pairAlg_two {ι : Type} [Fintype ι] (u t : ι → Matrix (Fin 2) (Fin 2) A)
    (y y' : Matrix (Fin 2) (Fin 2) A) :
    S.pairAlg u t 2 y y' =
      S.twistAlg u t (S.twistAlg u t (S.twistAlg u t y) * S.twistAlg u t y' -
        S.expect (S.twistAlg u t (S.twistAlg u t y) * S.twistAlg u t y')) := rfl

/-! ### The matrices `Ψ(q)` -/

/-- The matrix `Ψ(q) = √d / √(d - 1) • Γ(0, ρ(q) s)`, linear in `q`. -/
noncomputable def Ψ : A →ₗ[ℂ] Matrix (Fin 2) (Fin 2) A where
  toFun q := ((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹) • S.Γ 0 (S.ρ q * S.s)
  map_add' q q' := by
    have h := S.Γ_add 0 (S.ρ q * S.s) 0 (S.ρ q' * S.s)
    rw [add_zero] at h
    rw [map_add, add_mul, h, smul_add]
  map_smul' c q := by
    have h := S.Γ_smul c 0 (S.ρ q * S.s)
    rw [smul_zero] at h
    rw [map_smul, smul_mul_assoc, h, smul_comm, RingHom.id_apply]

/-- The element `S.Ψ q` is `S.Γ 0 (S.ρ q * S.s)` multiplied by `√d / √(d - 1)`. -/
theorem Ψ_apply (q : A) :
    S.Ψ q = ((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹) • S.Γ 0 (S.ρ q * S.s) := rfl

/-- The matrices `Γ(0, y)` are of the form `Ψ(q)`. -/
theorem Γ_zero_eq_Ψ (y : A) :
    S.Γ 0 y = S.Ψ (((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)) • (star S.s * S.ρ y)) := by
  have h1 : S.ρ (star S.s * S.ρ y) * S.s = ((d : ℂ)⁻¹) • y := by
    rw [map_mul, map_star, mul_assoc, S.ρ_ρ_mul_s, ← mul_assoc, S.star_ρ_s_mul_s, smul_mul_assoc,
      one_mul]
  have h2 := S.Γ_smul ((d : ℂ)⁻¹) 0 y
  rw [smul_zero] at h2
  have hr := sqrt_d_ne_zero
  have he := sqrt_d_sub_one_ne_zero
  have h3 : (Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ) *
      ((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹) * (d : ℂ)⁻¹ = 1 := by
    rw [← sqrt_d_mul_self]
    field_simp
  rw [map_smul, Ψ_apply, h1, h2, smul_smul, smul_smul, h3, one_smul]

/-- `S.Ψ q` lies in the big algebra when `q` has degree `-1`. -/
theorem Ψ_mem_bigAlg {q : A} (hq : q ∈ S.gr (-1)) : S.Ψ q ∈ S.bigAlg := by
  rw [Ψ_apply]
  exact S.bigAlg.smul_mem (S.mem_bigAlg_iff.mpr ⟨0, zero_mem _, _,
    S.mul_mem_gr_of_eq (S.ρ_mem_gr hq) S.s_mem_gr (by norm_num), rfl⟩) _

/-- The upper left entry of `S.Ψ q` is zero. -/
theorem Ψ_apply_zero_zero (q : A) : S.Ψ q 0 0 = 0 := by
  rw [Ψ_apply]
  simp [Γ]

/-- The upper right entry of `S.Ψ q` is `q` divided by `√(d - 1)`. -/
theorem Ψ_apply_zero_one (q : A) : S.Ψ q 0 1 = ((Real.sqrt (d - 1) : ℂ)⁻¹) • q := by
  have h1 : star S.s * S.ρ (S.ρ q * S.s) = ((d : ℂ)⁻¹) • q := by
    rw [map_mul, ← mul_assoc, star_s_mul_ρ_ρ, mul_assoc, S.star_s_mul_ρ_s, mul_smul_comm,
      mul_one]
  have hr := sqrt_d_ne_zero
  have he := sqrt_d_sub_one_ne_zero
  have h2 : (Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹ * (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ =
      (Real.sqrt (d - 1) : ℂ)⁻¹ := by
    rw [← sqrt_d_mul_self]
    field_simp
  have h3 : S.Ψ q 0 1 = ((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹) •
      ((Real.sqrt d : ℂ) • (star S.s * S.ρ (S.ρ q * S.s))) := rfl
  rw [h3, h1, smul_smul, smul_smul, h2]

/-- The expectation of `S.Ψ q` is zero. -/
theorem expect_Ψ (q : A) : S.expect (S.Ψ q) = 0 := by
  rw [expect, Ψ_apply_zero_zero, Γ_zero_zero]

/-- `Γ(a, 0) Ψ(q) = Ψ(a q)`. -/
theorem Γ_zero_mul_Ψ (a q : A) : S.Γ a 0 * S.Ψ q = S.Ψ (a * q) := by
  rw [Ψ_apply, Ψ_apply, mul_smul_comm, Γ_mul]
  simp [mul_assoc]

/-- `Ψ(q) Γ(b, 0) = Ψ(q ρ(b))`. -/
theorem Ψ_mul_Γ_zero (q b : A) : S.Ψ q * S.Γ b 0 = S.Ψ (q * S.ρ b) := by
  have h : S.ρ (q * S.ρ b) * S.s = S.ρ q * S.s * b := by
    rw [map_mul, mul_assoc, S.ρ_ρ_mul_s, mul_assoc]
  rw [Ψ_apply, Ψ_apply, smul_mul_assoc, Γ_mul, h]
  simp

/-- `Ψ(q) Ψ(q') = Γ(c q ρ(q') s, 0) + Ψ(q ρ(q') t₀)` with `c = √d / (d - 1)`. -/
theorem Ψ_mul_Ψ (q q' : A) :
    S.Ψ q * S.Ψ q' = S.Γ (((Real.sqrt d : ℂ) * ((d : ℂ) - 1)⁻¹) • (q * S.ρ q' * S.s)) 0 +
      S.Ψ (q * S.ρ q' * S.t 0) := by
  have h1 : star S.s * S.ρ (S.ρ q * S.s) * (S.ρ q' * S.s) = ((d : ℂ)⁻¹) • (q * S.ρ q' * S.s) := by
    rw [map_mul, ← mul_assoc (star S.s), star_s_mul_ρ_ρ, mul_assoc q, S.star_s_mul_ρ_s,
      mul_smul_comm, mul_one, smul_mul_assoc, mul_assoc]
  have h2 : star (S.t 0) * S.ρ (S.ρ q * S.s) * (S.ρ q' * S.s) =
      ((Real.sqrt d : ℂ)⁻¹) • (S.ρ (q * S.ρ q' * S.t 0) * S.s) := by
    have hR : S.ρ (q * S.ρ q' * S.t 0) * S.s = S.ρ q * (S.t 0 * (S.ρ q' * S.s)) := by
      rw [map_mul, map_mul, mul_assoc, S.ρ_t_mul_s, neg_zero, mul_assoc, ← mul_assoc (S.ρ (S.ρ q')),
        S.ρ_ρ_mul_t_zero, mul_assoc]
    rw [hR, map_mul, ← mul_assoc (star (S.t 0)), star_t_mul_ρ_ρ, mul_assoc (S.ρ q),
      S.star_t_mul_ρ_s, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hr := sqrt_d_ne_zero
  have he := sqrt_d_sub_one_ne_zero
  have h3 := S.Γ_add (((Real.sqrt d : ℂ) * (d : ℂ)⁻¹) • (q * S.ρ q' * S.s)) 0 0
    (((Real.sqrt (d - 1) : ℂ) * (Real.sqrt d : ℂ)⁻¹) • (S.ρ (q * S.ρ q' * S.t 0) * S.s))
  rw [add_zero, zero_add] at h3
  have h4 := S.Γ_smul ((Real.sqrt (d - 1) : ℂ) * (Real.sqrt d : ℂ)⁻¹) 0
    (S.ρ (q * S.ρ q' * S.t 0) * S.s)
  rw [smul_zero] at h4
  have e1 : (Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹ *
      ((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹) * ((Real.sqrt d : ℂ) * (d : ℂ)⁻¹) =
      (Real.sqrt d : ℂ) * ((d : ℂ) - 1)⁻¹ := by
    rw [← sqrt_d_sub_one_mul_self, ← sqrt_d_mul_self]
    field_simp
  have e2 : (Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹ *
      ((Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹) *
      ((Real.sqrt (d - 1) : ℂ) * (Real.sqrt d : ℂ)⁻¹) =
      (Real.sqrt d : ℂ) * (Real.sqrt (d - 1) : ℂ)⁻¹ := by
    field_simp
  rw [Ψ_apply, Ψ_apply, Ψ_apply, smul_mul_smul_comm, Γ_mul, zero_mul, map_zero, zero_mul, mul_zero,
    zero_add, zero_add, zero_add, h1, h2, smul_smul, smul_smul, h3, h4, smul_add, smul_smul, e2,
    ← S.Γ_zero_smul, smul_smul, e1]

/-- The product of `S.Ψ q` and `S.Ψ q'`, minus its expectation, is `S.Ψ (q * S.ρ q' * S.t 0)`. -/
theorem Ψ_mul_Ψ_sub_expect (q q' : A) :
    S.Ψ q * S.Ψ q' - S.expect (S.Ψ q * S.Ψ q') = S.Ψ (q * S.ρ q' * S.t 0) := by
  rw [Ψ_mul_Ψ, expect_add, expect_Γ, expect_Ψ, add_zero, add_sub_cancel_left]

/-! ### The families of the twist -/

/-- The coefficient family: `u l = √(d - 1) • Γ(0, y_l)`. -/
noncomputable def fusU (l : Letter) : Matrix (Fin 2) (Fin 2) A :=
  (Real.sqrt (d - 1) : ℂ) • S.Γ 0 (S.yGen l)

/-- The left basis of the kernel of the expectation: `v l = Ψ(y_l⋆)`. -/
noncomputable def fusV (l : Letter) : Matrix (Fin 2) (Fin 2) A :=
  S.Ψ (star (S.yGen l))

/-- The twisted basis: `t l = Ψ(α₁ (y_l⋆))`. -/
noncomputable def fusT (l : Letter) : Matrix (Fin 2) (Fin 2) A :=
  S.Ψ (S.α 1 (star (S.yGen l)))

/-- The elements `S.fusU l` lie in the big algebra. -/
theorem fusU_mem_bigAlg (l : Letter) : S.fusU l ∈ S.bigAlg :=
  S.bigAlg.smul_mem (S.mem_bigAlg_iff.mpr ⟨0, zero_mem _, _, S.yGen_mem_gr l, rfl⟩) _

/-- The elements `S.fusV l` lie in the big algebra. -/
theorem fusV_mem_bigAlg (l : Letter) : S.fusV l ∈ S.bigAlg :=
  S.Ψ_mem_bigAlg (S.star_mem_gr_of_eq (S.yGen_mem_gr l) rfl)

/-- The elements `S.fusT l` lie in the big algebra. -/
theorem fusT_mem_bigAlg (l : Letter) : S.fusT l ∈ S.bigAlg :=
  S.Ψ_mem_bigAlg (S.α_mem_graded 1 (-1) _ (S.star_mem_gr_of_eq (S.yGen_mem_gr l) rfl))

/-- `E (Ψ(q) u_l) = Γ(q y_l, 0)`. -/
theorem expect_Ψ_mul_fusU (q : A) (l : Letter) :
    S.expect (S.Ψ q * S.fusU l) = S.Γ (q * S.yGen l) 0 := by
  have h : (S.Ψ q * S.fusU l) 0 0 = q * S.yGen l := by
    have h1 : S.fusU l 1 0 = (Real.sqrt (d - 1) : ℂ) • S.yGen l := rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two, Ψ_apply_zero_zero, Ψ_apply_zero_one, h1, zero_mul,
      zero_add, smul_mul_smul_comm, inv_mul_cancel₀ sqrt_d_sub_one_ne_zero, one_smul]
  rw [expect, h]

/-- The family `v` is a left basis of the kernel of the expectation in the big algebra, with the
coefficients `E (y u_l)`. -/
theorem sum_expect_mul_fusU_mul_fusV {y : Matrix (Fin 2) (Fin 2) A} (hy : y ∈ S.bigAlg)
    (h : S.expect y = 0) : ∑ l, S.expect (y * S.fusU l) * S.fusV l = y := by
  obtain ⟨a, -, y', -, rfl⟩ := S.mem_bigAlg_iff.mp hy
  have ha : a = 0 := by
    have h1 := congrFun (congrFun h 0) 0
    exact h1
  subst ha
  rw [Γ_zero_eq_Ψ]
  simp only [expect_Ψ_mul_fusU, fusV, Γ_zero_mul_Ψ, ← map_sum, mul_assoc, ← Finset.mul_sum,
    S.sum_yGen_mul_star, mul_one]

/-- The algebraic twist is `Ψ(q) ↦ Ψ(α₁ q)`. -/
theorem twistAlg_Ψ (q : A) : S.twistAlg S.fusU S.fusT (S.Ψ q) = S.Ψ (S.α 1 q) := by
  have h : ∑ l, S.α 1 (q * S.yGen l) * S.α 1 (star (S.yGen l)) = S.α 1 q := by
    simp only [← map_mul, ← map_sum, mul_assoc, ← Finset.mul_sum, S.sum_yGen_mul_star, mul_one]
  simp only [twistAlg, expect_Ψ_mul_fusU, rowTwist_Γ_zero, fusT, Γ_zero_mul_Ψ, ← map_sum, h]

/-- The twist of the basis `v` is the family `t`. -/
theorem twistAlg_fusV (k : Letter) : S.twistAlg S.fusU S.fusT (S.fusV k) = S.fusT k :=
  S.twistAlg_Ψ _

/-- The twist is twisted linear on the right: `T (v_k Γ(n, 0)) = t_k Γ(α₋₁ n, 0)`. -/
theorem twistAlg_fusV_mul_Γ_zero (k : Letter) (n : A) :
    S.twistAlg S.fusU S.fusT (S.fusV k * S.Γ n 0) = S.fusT k * S.Γ (S.α (-1) n) 0 := by
  rw [fusV, Ψ_mul_Γ_zero, twistAlg_Ψ, fusT, Ψ_mul_Γ_zero, map_mul, S.α_ρ]

/-- The twist has order three on the family `t`. -/
theorem twistAlg_twistAlg_fusT (k : Letter) :
    S.twistAlg S.fusU S.fusT (S.twistAlg S.fusU S.fusT (S.fusT k)) = S.fusV k := by
  rw [fusT, twistAlg_Ψ, twistAlg_Ψ, α_one_α_one_α_one, fusV]

/-- The first twisted pairing: `(Ψ(q), Ψ(q')) ↦ Ψ(q ρ(q') t₁)`. -/
theorem pairAlg_one_Ψ (q q' : A) :
    S.pairAlg S.fusU S.fusT 1 (S.Ψ q) (S.Ψ q') = S.Ψ (q * S.ρ q' * S.t 1) := by
  have h1 : S.α 1 (S.α 1 (S.ρ (S.α 1 (S.α 1 q')))) = S.ρ q' := by
    rw [S.α_ρ, S.α_ρ, α_neg_α, α_neg_α]
  have h2 : S.α 1 (S.α 1 (S.t 0)) = S.t 1 := by
    rw [S.α_t, S.α_t]
    rfl
  rw [pairAlg_one, twistAlg_Ψ, twistAlg_Ψ, twistAlg_Ψ, Ψ_mul_Ψ_sub_expect, twistAlg_Ψ, twistAlg_Ψ,
    map_mul (S.α 1), map_mul (S.α 1), map_mul (S.α 1), map_mul (S.α 1), α_one_α_one_α_one, h1, h2]

/-- The second twisted pairing: `(Ψ(q), Ψ(q')) ↦ Ψ(q ρ(q') t₂)`. -/
theorem pairAlg_two_Ψ (q q' : A) :
    S.pairAlg S.fusU S.fusT 2 (S.Ψ q) (S.Ψ q') = S.Ψ (q * S.ρ q' * S.t 2) := by
  have h1 : S.α 1 (S.ρ (S.α 1 q')) = S.ρ q' := by
    rw [S.α_ρ, α_neg_α]
  have h2 : S.α 1 (S.t 0) = S.t 2 := by
    rw [S.α_t]
    rfl
  rw [pairAlg_two, twistAlg_Ψ, twistAlg_Ψ, twistAlg_Ψ, Ψ_mul_Ψ_sub_expect, twistAlg_Ψ,
    map_mul (S.α 1), map_mul (S.α 1), α_one_α_one_α_one, h1, h2]

end IzumiSystem

end Haagerup
