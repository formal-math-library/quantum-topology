import Canon.Lemmas.Subfactor.Haagerup.FusionTwist

/-!
# The model of the Haagerup subfactor: the families of the fusion lemma

For an Izumi system `S` the matrices `Ψ(q)` of `Canon.Lemmas.Subfactor.Haagerup.FusionTwist`
multiply by `Ψ(q) Ψ(q') = Γ(c q ρ(q') s, 0) + Ψ(q ρ(q') t₀)` and the two twisted pairings are
`(Ψ(q), Ψ(q')) ↦ Ψ(q ρ(q') t_g)`, `g = 1, 2`. So the map
`Ψ(q) ⊗ Ψ(q') ↦ (q ρ(q') s, q ρ(q') t₀, q ρ(q') t₁, q ρ(q') t₂)` is inverted, on generators, by the
two families

`a i = Ψ(c⁻¹ s⋆ ρ(y_i))`,  `b g l i = Ψ(y_l⋆ t_g⋆ ρ(y_i))`  (`y_l = S.yGen l`, `c = √d / (d - 1)`),

paired with the basis `v i = Ψ(y_i⋆)`: the identities are `s⋆ s = 1`, `s⋆ t_g = 0`,
`t_g⋆ t_h = δ`, `∑ y_l y_l⋆ = 1` and `s s⋆ + ∑ t_g t_g⋆ = 1`
(`Haagerup.IzumiSystem.sum_fusA_mul_fusV`, `sum_pairAlg_fusA_fusV`, `sum_fusB_mul_fusV`,
`sum_pairAlg_one_fusB_fusV`, `sum_pairAlg_two_fusB_fusV`, `expect_mul_fusA_add_sum`).

`Haagerup.IzumiSystem.exists_fusion_families` collects, for the families `u`, `v`, `t`, `a`, `b`,
the matrix forms of all hypotheses of the abstract fusion lemma
`Subfactor.exists_fusion_of_twist`.
-/

open Cuntz

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### Sums over the generators of the part of degree `1` -/

/-- The map `a ↦ S.Γ a 0` commutes with finite sums. -/
theorem sum_Γ_zero {ι : Type*} (s : Finset ι) (f : ι → A) :
    ∑ i ∈ s, S.Γ (f i) 0 = S.Γ (∑ i ∈ s, f i) 0 := by
  have h := S.Γ_sum s f (fun _ => 0)
  rw [Finset.sum_const_zero] at h
  exact h.symm

/-- The generators `S.yGen l` resolve the identity: `∑ l, yGen l * (star (yGen l) * z) = z`. -/
theorem sum_yGen_mul_star_mul (z : A) : ∑ l, S.yGen l * (star (S.yGen l) * z) = z := by
  simp only [← mul_assoc, ← Finset.sum_mul, S.sum_yGen_mul_star, one_mul]

/-- The images under `S.ρ` of the generators `S.yGen l` resolve the identity in the same way. -/
theorem sum_ρ_yGen_mul_ρ_star_mul (z : A) :
    ∑ l, S.ρ (S.yGen l) * (S.ρ (star (S.yGen l)) * z) = z := by
  have h : ∑ l, S.ρ (S.yGen l) * S.ρ (star (S.yGen l)) = 1 := by
    simp only [← map_mul, ← map_sum, S.sum_yGen_mul_star, map_one]
  simp only [← mul_assoc, ← Finset.sum_mul, h, one_mul]

/-! ### The families of the inverse -/

/-- The first family of the inverse: `a i = Ψ(c⁻¹ s⋆ ρ(y_i))` with `c = √d / (d - 1)`. -/
noncomputable def fusA (i : Letter) : Matrix (Fin 2) (Fin 2) A :=
  S.Ψ ((((d : ℂ) - 1) * (Real.sqrt d : ℂ)⁻¹) • (star S.s * S.ρ (S.yGen i)))

/-- The second family of the inverse: `b g l i = Ψ(y_l⋆ t_g⋆ ρ(y_i))`. -/
noncomputable def fusB (g : ZMod 3) (l i : Letter) : Matrix (Fin 2) (Fin 2) A :=
  S.Ψ (star (S.yGen l) * star (S.t g) * S.ρ (S.yGen i))

/-- The elements `S.fusA i` lie in the big algebra. -/
theorem fusA_mem_bigAlg (i : Letter) : S.fusA i ∈ S.bigAlg :=
  S.Ψ_mem_bigAlg (Submodule.smul_mem _ _ (S.mul_mem_gr_of_eq
    (S.star_mem_gr_of_eq S.s_mem_gr rfl) (S.ρ_mem_gr (S.yGen_mem_gr i)) (by norm_num)))

/-- The elements `S.fusB g l i` lie in the big algebra. -/
theorem fusB_mem_bigAlg (g : ZMod 3) (l i : Letter) : S.fusB g l i ∈ S.bigAlg :=
  S.Ψ_mem_bigAlg (S.mul_mem_gr_of_eq (S.mul_mem_gr_of_eq
    (S.star_mem_gr_of_eq (S.yGen_mem_gr l) rfl) (S.star_mem_gr_of_eq (S.t_mem_gr g) rfl) rfl)
    (S.ρ_mem_gr (S.yGen_mem_gr i)) (by norm_num))

/-- The scalar of the family `a` is the inverse of the scalar of `Ψ(q) Ψ(q')`. -/
theorem sqrt_d_mul_inv_mul :
    (Real.sqrt d : ℂ) * ((d : ℂ) - 1)⁻¹ * (((d : ℂ) - 1) * (Real.sqrt d : ℂ)⁻¹) = 1 := by
  have hr := sqrt_d_ne_zero
  have he := d_sub_one_ne_zero
  field_simp

/-- `∑ i, a i * v i = 1`. -/
theorem sum_fusA_mul_fusV : ∑ i, S.fusA i * S.fusV i = 1 := by
  have h : (Real.sqrt d : ℂ) * (((d : ℂ) - 1)⁻¹ * (((d : ℂ) - 1) * (Real.sqrt d : ℂ)⁻¹)) = 1 := by
    rw [← mul_assoc]
    exact sqrt_d_mul_inv_mul
  simp only [fusA, fusV, Ψ_mul_Ψ, Finset.sum_add_distrib, sum_Γ_zero, ← map_sum]
  simp only [smul_mul_assoc, smul_smul, h, one_smul, mul_assoc, ← Finset.smul_sum,
    ← Finset.mul_sum, sum_ρ_yGen_mul_ρ_star_mul, star_s_mul_s, star_s_mul_t, smul_zero, map_zero,
    add_zero, Γ_one]

/-- The twisted pairings vanish on the family `a`: `∑ i, G_g (a i, v i) = 0` for `g = 1, 2`. -/
theorem sum_pairAlg_fusA_fusV {g : Fin 3} (hg : g ≠ 0) :
    ∑ i, S.pairAlg S.fusU S.fusT g (S.fusA i) (S.fusV i) = 0 := by
  fin_cases g
  · exact absurd rfl hg
  · show ∑ i, S.pairAlg S.fusU S.fusT 1 (S.fusA i) (S.fusV i) = 0
    simp only [fusA, fusV, pairAlg_one_Ψ, ← map_sum]
    simp only [smul_mul_assoc, mul_assoc, ← Finset.smul_sum, ← Finset.mul_sum,
      sum_ρ_yGen_mul_ρ_star_mul, star_s_mul_t, smul_zero, map_zero]
  · show ∑ i, S.pairAlg S.fusU S.fusT 2 (S.fusA i) (S.fusV i) = 0
    simp only [fusA, fusV, pairAlg_two_Ψ, ← map_sum]
    simp only [smul_mul_assoc, mul_assoc, ← Finset.smul_sum, ← Finset.mul_sum,
      sum_ρ_yGen_mul_ρ_star_mul, star_s_mul_t, smul_zero, map_zero]

/-- `∑ i, b g l i * v i = δ_{g,0} v l`. -/
theorem sum_fusB_mul_fusV (g : ZMod 3) (l : Letter) :
    ∑ i, S.fusB g l i * S.fusV i = if g = 0 then S.fusV l else 0 := by
  simp only [fusB, fusV, Ψ_mul_Ψ, Finset.sum_add_distrib, sum_Γ_zero, ← map_sum]
  simp only [mul_assoc, ← Finset.smul_sum, ← Finset.mul_sum, sum_ρ_yGen_mul_ρ_star_mul,
    star_t_mul_s, mul_zero, smul_zero, Γ_zero_zero, zero_add, star_t_mul_t]
  split_ifs <;> simp

/-- `∑ i, G_1 (b g l i, v i) = δ_{g,1} v l`. -/
theorem sum_pairAlg_one_fusB_fusV (g : ZMod 3) (l : Letter) :
    ∑ i, S.pairAlg S.fusU S.fusT 1 (S.fusB g l i) (S.fusV i) = if g = 1 then S.fusV l else 0 := by
  simp only [fusB, fusV, pairAlg_one_Ψ, ← map_sum]
  simp only [mul_assoc, ← Finset.mul_sum, sum_ρ_yGen_mul_ρ_star_mul, star_t_mul_t]
  split_ifs <;> simp

/-- `∑ i, G_2 (b g l i, v i) = δ_{g,2} v l`. -/
theorem sum_pairAlg_two_fusB_fusV (g : ZMod 3) (l : Letter) :
    ∑ i, S.pairAlg S.fusU S.fusT 2 (S.fusB g l i) (S.fusV i) = if g = 2 then S.fusV l else 0 := by
  simp only [fusB, fusV, pairAlg_two_Ψ, ← map_sum]
  simp only [mul_assoc, ← Finset.mul_sum, sum_ρ_yGen_mul_ρ_star_mul, star_t_mul_t]
  split_ifs <;> simp

/-- One term of the inverse identity: `∑ l, E (Ψ(w t_g) u_l) b g l i = Ψ(w t_g t_g⋆ ρ(y_i))`. -/
theorem sum_expect_mul_fusU_mul_fusB (w : A) (g : ZMod 3) (i : Letter) :
    ∑ l, S.expect (S.Ψ (w * S.t g) * S.fusU l) * S.fusB g l i =
      S.Ψ (w * (S.t g * (star (S.t g) * S.ρ (S.yGen i)))) := by
  simp only [expect_Ψ_mul_fusU, fusB, Γ_zero_mul_Ψ, ← map_sum]
  simp only [mul_assoc, ← Finset.mul_sum, sum_yGen_mul_star_mul]

/-- The inverse identity: the components of `v k ⊗ v j` under the product and the pairings,
expanded in the families `a` and `b`, give back `v k E (v j u_i)`. Both sides are
`Ψ(y_k⋆ ρ(y_j⋆ y_i))`, by `s s⋆ + ∑ t_g t_g⋆ = 1`. -/
theorem expect_mul_fusA_add_sum (k j i : Letter) :
    S.expect (S.fusV k * S.fusV j) * S.fusA i +
      ∑ g : Fin 3, ∑ l, S.expect ((if g = 0 then S.fusV k * S.fusV j -
        S.expect (S.fusV k * S.fusV j) else S.pairAlg S.fusU S.fusT g (S.fusV k) (S.fusV j)) *
          S.fusU l) * ![S.fusB 0, S.fusB 1, S.fusB 2] g l i =
      S.fusV k * S.expect (S.fusV j * S.fusU i) := by
  have h0 : S.fusV k * S.fusV j - S.expect (S.fusV k * S.fusV j) =
      S.Ψ (star (S.yGen k) * S.ρ (star (S.yGen j)) * S.t 0) := S.Ψ_mul_Ψ_sub_expect _ _
  have h1 : S.pairAlg S.fusU S.fusT 1 (S.fusV k) (S.fusV j) =
      S.Ψ (star (S.yGen k) * S.ρ (star (S.yGen j)) * S.t 1) := S.pairAlg_one_Ψ _ _
  have h2 : S.pairAlg S.fusU S.fusT 2 (S.fusV k) (S.fusV j) =
      S.Ψ (star (S.yGen k) * S.ρ (star (S.yGen j)) * S.t 2) := S.pairAlg_two_Ψ _ _
  have hE : S.expect (S.fusV k * S.fusV j) * S.fusA i =
      S.Ψ (star (S.yGen k) * S.ρ (star (S.yGen j)) * (S.s * (star S.s * S.ρ (S.yGen i)))) := by
    rw [fusV, fusV, Ψ_mul_Ψ, expect_add, expect_Γ, expect_Ψ, add_zero, fusA, Γ_zero_mul_Ψ,
      smul_mul_smul_comm, sqrt_d_mul_inv_mul, one_smul]
    simp only [mul_assoc]
  have hsum : S.s * star S.s + (S.t 0 * star (S.t 0) + S.t 1 * star (S.t 1) +
      S.t 2 * star (S.t 2)) = 1 :=
    (congrArg (S.s * star S.s + ·)
      (Fin.sum_univ_three fun g : ZMod 3 => S.t g * star (S.t g))).symm.trans S.s_mul_star_add_sum
  have hR : S.fusV k * S.expect (S.fusV j * S.fusU i) =
      S.Ψ (star (S.yGen k) * S.ρ (star (S.yGen j)) * S.ρ (S.yGen i)) := by
    rw [fusV, fusV, expect_Ψ_mul_fusU, Ψ_mul_Γ_zero, map_mul S.ρ, mul_assoc]
  rw [Fin.sum_univ_three, hE, hR]
  simp only [Fin.isValue, if_true, h0, one_ne_zero, if_false, h1, Fin.reduceEq, h2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [sum_expect_mul_fusU_mul_fusB, sum_expect_mul_fusU_mul_fusB, sum_expect_mul_fusU_mul_fusB,
    ← map_add, ← map_add, ← map_add, ← mul_add, ← mul_add, ← mul_add, ← mul_assoc S.s,
    ← mul_assoc (S.t 0), ← mul_assoc (S.t 1), ← mul_assoc (S.t 2), ← add_mul, ← add_mul, ← add_mul,
    hsum, one_mul]

/-! ### The hypotheses of the fusion lemma -/

/-- **The families of the fusion lemma exist in the big algebra of the model**: the matrix forms
of the hypotheses of `Subfactor.exists_fusion_of_twist`, for the algebraic expectation, the row
twist, and the families `u`, `v`, `t`, `a`, `b`. -/
theorem exists_fusion_families :
    ∃ (u v t a : Letter → Matrix (Fin 2) (Fin 2) A)
      (b : Fin 3 → Letter → Letter → Matrix (Fin 2) (Fin 2) A),
      (∀ i, u i ∈ S.bigAlg ∧ v i ∈ S.bigAlg ∧ t i ∈ S.bigAlg ∧ a i ∈ S.bigAlg) ∧
      (∀ g l i, b g l i ∈ S.bigAlg) ∧
      (∀ i, S.expect (v i) = 0 ∧ S.expect (t i) = 0 ∧ S.expect (a i) = 0) ∧
      (∀ g l i, S.expect (b g l i) = 0) ∧
      (∀ y ∈ S.bigAlg, S.expect y = 0 → ∑ i, S.expect (y * u i) * v i = y) ∧
      (∀ k, S.twistAlg u t (v k) = t k) ∧
      (∀ k, ∀ n ∈ S.gr 0, S.twistAlg u t (v k * S.Γ n 0) = t k * S.Γ (S.α (-1) n) 0) ∧
      (∀ k, S.twistAlg u t (S.twistAlg u t (t k)) = v k) ∧
      ∑ i, a i * v i = 1 ∧
      (∀ g : Fin 3, g ≠ 0 → ∑ i, S.pairAlg u t g (a i) (v i) = 0) ∧
      (∀ g l, ∑ i, b g l i * v i = if g = 0 then v l else 0) ∧
      (∀ g l, ∀ g' : Fin 3, g' ≠ 0 →
        ∑ i, S.pairAlg u t g' (b g l i) (v i) = if g = g' then v l else 0) ∧
      ∀ k j i, S.expect (v k * v j) * a i +
          ∑ g : Fin 3, ∑ l, S.expect ((if g = 0 then v k * v j - S.expect (v k * v j)
            else S.pairAlg u t g (v k) (v j)) * u l) * b g l i =
        v k * S.expect (v j * u i) := by
  refine ⟨S.fusU, S.fusV, S.fusT, S.fusA, ![S.fusB 0, S.fusB 1, S.fusB 2],
    fun i => ⟨S.fusU_mem_bigAlg i, S.fusV_mem_bigAlg i, S.fusT_mem_bigAlg i, S.fusA_mem_bigAlg i⟩,
    fun g l i => ?_, fun i => ⟨S.expect_Ψ _, S.expect_Ψ _, S.expect_Ψ _⟩, fun g l i => ?_,
    fun y hy h => S.sum_expect_mul_fusU_mul_fusV hy h, S.twistAlg_fusV,
    fun k n _ => S.twistAlg_fusV_mul_Γ_zero k n, S.twistAlg_twistAlg_fusT, S.sum_fusA_mul_fusV,
    fun g hg => S.sum_pairAlg_fusA_fusV hg, fun g l => ?_, fun g l g' hg' => ?_,
    S.expect_mul_fusA_add_sum⟩
  · fin_cases g <;> exact S.fusB_mem_bigAlg _ l i
  · fin_cases g <;> exact S.expect_Ψ _
  · fin_cases g
    · exact S.sum_fusB_mul_fusV 0 l
    · exact (S.sum_fusB_mul_fusV 1 l).trans (if_neg (by decide))
    · exact (S.sum_fusB_mul_fusV 2 l).trans (if_neg (by decide))
  · fin_cases g' <;> fin_cases g
    · exact absurd rfl hg'
    · exact absurd rfl hg'
    · exact absurd rfl hg'
    · exact (S.sum_pairAlg_one_fusB_fusV 0 l).trans (if_neg (by decide))
    · exact S.sum_pairAlg_one_fusB_fusV 1 l
    · exact (S.sum_pairAlg_one_fusB_fusV 2 l).trans (if_neg (by decide))
    · exact (S.sum_pairAlg_two_fusB_fusV 0 l).trans (if_neg (by decide))
    · exact (S.sum_pairAlg_two_fusB_fusV 1 l).trans (if_neg (by decide))
    · exact S.sum_pairAlg_two_fusB_fusV 2 l

end IzumiSystem

end Haagerup
