import Canon.Lemmas.VonNeumann.TracialGNS
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compactness for intertwining matrices over the algebra of a tracial datum

Let `D` be the data of a Gelfand–Naimark–Segal construction of a tracial state whose tracial
functional is faithful on the algebra. Rectangular matrices over the algebra give vectors in the
Hilbert space of matrices of vectors, a finite orthogonal sum of copies of `D.Space`. For an
increasing sequence `V n` of finite-dimensional spaces of such matrices, each stable under the
left and right multiplications by the pairs of a `*`-closed set `S n` of pairs of square
matrices, the orthogonal projections to the vectors of the `V n` carry a matrix of operators of
the von Neumann algebra that intertwines all pairs to elements of the `V n` that intertwine the
pairs of `S n`. A stability estimate towards a finite-dimensional space `F` then places the
matrix of operators in `F`.

## Main statements

* `TracialData.exists_map_rep_eq_of_stability`: the compactness statement for intertwiners.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Filter Topology

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- For an operator `T` of the von Neumann algebra and elements `b`, `c` of the algebra,
`⟪c b⋆, T Ω⟫ = ⟪c, T b⟫`: the von Neumann algebra commutes with the right multiplications. -/
private theorem inner_vec_mul_star_apply_Ω {T : D.Space →L[ℂ] D.Space} (hT : T ∈ D.vnAlg)
    (b c : D.alg) : ⟪D.vec (c * star b), T D.Ω⟫_ℂ = ⟪D.vec c, T (D.vec b)⟫_ℂ := by
  have h1 : ⟪D.vec (c * star b), T D.Ω⟫_ℂ = ⟪D.Ω, (D.rep b * (star (D.rep c) * T)) D.Ω⟫_ℂ := by
    rw [← rep_Ω, rep_mul, rep_star, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.adjoint_inner_left (D.rep b), ContinuousLinearMap.adjoint_inner_right]
  have h2 : ⟪D.vec c, T (D.vec b)⟫_ℂ = ⟪D.Ω, ((star (D.rep c) * T) * D.rep b) D.Ω⟫_ℂ := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, rep_Ω, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, rep_Ω]
  rw [h1, h2]
  exact D.isTrace_vnAlg.mul_comm (D.rep_mem_vnAlg b)
    (mul_mem (star_mem (D.rep_mem_vnAlg c)) hT)

variable {J J' : Type*}

/-- The vector of a matrix over the algebra, in the Hilbert space of matrices of vectors. -/
private noncomputable def vecMat [Fintype J] [Fintype J'] (D : TracialData H₀) :
    Matrix J' J D.alg →ₗ[ℂ] PiLp 2 (fun _ : J' × J => D.Space) where
  toFun v := WithLp.toLp 2 (fun p => D.vec (v p.1 p.2))
  map_add' v w := by
    ext p
    simp [vec_add]
  map_smul' c v := by
    ext p
    simp [vec_smul]

/-- The vector at `Ω` of a matrix of operators, in the Hilbert space of matrices of vectors. -/
private noncomputable def vecOp [Fintype J] [Fintype J'] (D : TracialData H₀)
    (T : Matrix J' J (D.Space →L[ℂ] D.Space)) : PiLp 2 (fun _ : J' × J => D.Space) :=
  WithLp.toLp 2 (fun p => T p.1 p.2 D.Ω)

variable [Fintype J] [Fintype J']

/-- The entries of the vector of a matrix over the algebra. -/
private theorem vecMat_apply (v : Matrix J' J D.alg) (p : J' × J) :
    D.vecMat v p = D.vec (v p.1 p.2) := rfl

/-- The entries of the vector of a matrix of operators. -/
private theorem vecOp_apply (T : Matrix J' J (D.Space →L[ℂ] D.Space)) (p : J' × J) :
    D.vecOp T p = T p.1 p.2 D.Ω := rfl

/-- Left multiplication by a square matrix over the algebra has the left multiplication by its
adjoint as adjoint on the vectors of matrices. -/
private theorem inner_vecMat_mul_left (a : Matrix J' J' D.alg) (v w : Matrix J' J D.alg) :
    ⟪D.vecMat v, D.vecMat (a * w)⟫_ℂ = ⟪D.vecMat (star a * v), D.vecMat w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [vecMat_apply, inner_vec, Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum,
    star_sum, Finset.sum_mul, map_sum, star_mul, star_star, mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

/-- Right multiplication by a square matrix over the algebra has the right multiplication by its
adjoint as adjoint on the vectors of matrices, the functional being tracial. -/
private theorem inner_vecMat_mul_right (a : Matrix J J D.alg) (v w : Matrix J' J D.alg) :
    ⟪D.vecMat v, D.vecMat (w * a)⟫_ℂ = ⟪D.vecMat (v * star a), D.vecMat w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [vecMat_apply, inner_vec, Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum,
    star_sum, Finset.sum_mul, map_sum, star_mul, star_star, mul_assoc]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  rw [← mul_assoc, D.tr_mul_comm]

/-- Pairing with the vector of a matrix of operators, a left multiplication by the adjoint of a
square matrix over the algebra moves to the matrix of operators. -/
private theorem inner_vecMat_star_mul_vecOp {T : Matrix J' J (D.Space →L[ℂ] D.Space)}
    (a : Matrix J' J' D.alg) (v : Matrix J' J D.alg) :
    ⟪D.vecMat (star a * v), D.vecOp T⟫_ℂ = ⟪D.vecMat v, D.vecOp (a.map D.rep * T)⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [vecMat_apply, vecOp_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply,
    vec_sum, sum_inner, sum_apply, inner_sum, mul_apply_eq_comp]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [← rep_vec, rep_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- Pairing with the vector of a matrix of operators of the von Neumann algebra, a right
multiplication by the adjoint of a square matrix over the algebra moves to the matrix of
operators. -/
private theorem inner_vecMat_mul_star_vecOp {T : Matrix J' J (D.Space →L[ℂ] D.Space)}
    (hT : ∀ j k, T j k ∈ D.vnAlg) (a : Matrix J J D.alg) (v : Matrix J' J D.alg) :
    ⟪D.vecMat (v * star a), D.vecOp T⟫_ℂ = ⟪D.vecMat v, D.vecOp (T * a.map D.rep)⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [vecMat_apply, vecOp_apply, Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply,
    vec_sum, sum_inner, sum_apply, inner_sum, mul_apply_eq_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [inner_vec_mul_star_apply_Ω (hT j i), rep_Ω]

/-- The squared distance of the vectors of two matrices over the algebra. -/
private theorem norm_vecMat_sub_sq (v w : Matrix J' J D.alg) :
    ‖D.vecMat v - D.vecMat w‖ ^ 2 = ∑ j, ∑ k, ‖D.vec (v j k) - D.vec (w j k)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

/-- The squared distance of the vector of a matrix of operators to that of a matrix over the
algebra. -/
private theorem norm_vecOp_sub_vecMat_sq (T : Matrix J' J (D.Space →L[ℂ] D.Space))
    (w : Matrix J' J D.alg) :
    ‖D.vecOp T - D.vecMat w‖ ^ 2 = ∑ j, ∑ k, ‖T j k D.Ω - D.vec (w j k)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  rfl

/-- **Compactness for intertwiners.** Let the tracial functional be faithful. Let `S n` be
`*`-closed sets of pairs `(a', a)` of square matrices over the algebra, `V n` an increasing
sequence of finite-dimensional spaces of `J' × J` matrices over the algebra with `a' v` and `v a`
in `V n` for `v` in `V n` and `(a', a)` in `S n`, and `F` a finite-dimensional space of such
matrices. Suppose that an element `ξ` of `V n` with `a' ξ = ξ a` for the pairs of `S n` is as
close to `F`, up to the constant `C`, as it is to any `ζ` in `V (n + m₀)` with the same property
for `S (n + m₀)`, the distances being the sums of the squared distances of the vectors of the
entries. Then a `J' × J` matrix `T` of operators of the von Neumann algebra that is, at the
vector `Ω`, a limit of elements of the `V n` and satisfies `a' T = T a` for all pairs of all
`S n` is the matrix of the operators of an element of `F`. -/
theorem exists_map_rep_eq_of_stability (hfaith : ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0)
    (S : ℕ → Set (Matrix J' J' D.alg × Matrix J J D.alg))
    (hSstar : ∀ n, ∀ p ∈ S n, (star p.1, star p.2) ∈ S n)
    (V : ℕ → Submodule ℂ (Matrix J' J D.alg)) (hV : Monotone V)
    (hVfin : ∀ n, FiniteDimensional ℂ (V n))
    (hSV : ∀ n, ∀ p ∈ S n, ∀ v ∈ V n, p.1 * v ∈ V n ∧ v * p.2 ∈ V n)
    (F : Submodule ℂ (Matrix J' J D.alg)) [FiniteDimensional ℂ F] {C : ℝ} {m₀ : ℕ}
    (hstab : ∀ n, ∀ ξ ∈ V n, (∀ p ∈ S n, p.1 * ξ = ξ * p.2) →
      ∀ ζ ∈ V (n + m₀), (∀ p ∈ S (n + m₀), p.1 * ζ = ζ * p.2) →
        ∃ φ ∈ F, ∑ j, ∑ k, ‖D.vec (ξ j k) - D.vec (φ j k)‖ ^ 2 ≤
          C * ∑ j, ∑ k, ‖D.vec (ξ j k) - D.vec (ζ j k)‖ ^ 2)
    {T : Matrix J' J (D.Space →L[ℂ] D.Space)} (hT : ∀ j k, T j k ∈ D.vnAlg)
    (hTV : ∀ ε > 0, ∃ n, ∃ v ∈ V n, ∀ j k, ‖T j k D.Ω - D.vec (v j k)‖ < ε)
    (hcomm : ∀ n, ∀ p ∈ S n, p.1.map D.rep * T = T * p.2.map D.rep) :
    ∃ φ ∈ F, T = φ.map D.rep := by
  -- the orthogonal projections of the vector of `T` to the vectors of the `V n`
  have hproj : ∀ n, ∃ ξ ∈ V n, ∀ w ∈ V n, ⟪D.vecMat w, D.vecOp T - D.vecMat ξ⟫_ℂ = 0 ∧
      ‖D.vecOp T - D.vecMat ξ‖ ≤ ‖D.vecOp T - D.vecMat w‖ := by
    intro n
    have hfin : FiniteDimensional ℂ ((V n).map D.vecMat) := inferInstance
    obtain ⟨ξ, hξV, hξ⟩ := Submodule.mem_map.mp
      (((V n).map D.vecMat).starProjection_apply_mem (D.vecOp T))
    refine ⟨ξ, hξV, fun w hw => ⟨?_, ?_⟩⟩
    · rw [hξ, inner_eq_zero_symm]
      exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_map_of_mem hw)
    · rw [hξ, Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
        (⟨D.vecMat w, Submodule.mem_map_of_mem hw⟩ : (V n).map D.vecMat)
  choose ξ hξV hξ using hproj
  -- the projections intertwine the pairs of `S n`
  have hint : ∀ n, ∀ p ∈ S n, p.1 * ξ n = ξ n * p.2 := by
    intro n p hp
    have hδV : p.1 * ξ n - ξ n * p.2 ∈ V n :=
      sub_mem (hSV n p hp _ (hξV n)).1 (hSV n p hp _ (hξV n)).2
    have hstarV := hSV n _ (hSstar n p hp) _ hδV
    have h1 : ⟪D.vecMat (p.1 * ξ n - ξ n * p.2), D.vecMat (p.1 * ξ n)⟫_ℂ
        = ⟪D.vecMat (p.1 * ξ n - ξ n * p.2), D.vecOp (p.1.map D.rep * T)⟫_ℂ := by
      rw [inner_vecMat_mul_left, ← inner_vecMat_star_mul_vecOp, ← sub_eq_zero, ← inner_sub_right,
        ← neg_sub (D.vecOp T), inner_neg_right, neg_eq_zero]
      exact (hξ n _ hstarV.1).1
    have h2 : ⟪D.vecMat (p.1 * ξ n - ξ n * p.2), D.vecMat (ξ n * p.2)⟫_ℂ
        = ⟪D.vecMat (p.1 * ξ n - ξ n * p.2), D.vecOp (T * p.2.map D.rep)⟫_ℂ := by
      rw [inner_vecMat_mul_right, ← inner_vecMat_mul_star_vecOp hT, ← sub_eq_zero,
        ← inner_sub_right, ← neg_sub (D.vecOp T), inner_neg_right, neg_eq_zero]
      exact (hξ n _ hstarV.2).1
    have h3 : D.vecMat (p.1 * ξ n - ξ n * p.2) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      nth_rewrite 2 [map_sub]
      rw [inner_sub_right, h1, h2, hcomm n p hp, sub_self]
    rw [← sub_eq_zero]
    refine Matrix.ext (fun j k => ?_)
    have h4 : D.vec ((p.1 * ξ n - ξ n * p.2) j k) = 0 := by
      rw [← vecMat_apply (p.1 * ξ n - ξ n * p.2) (j, k), h3]
      rfl
    exact hfaith _ ((D.vec_eq_zero_iff _).mp h4)
  -- the projections converge to the vector of `T`
  have hlim : Tendsto (fun n => D.vecMat (ξ n)) atTop (𝓝 (D.vecOp T)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hc : (0 : ℝ) < Fintype.card (J' × J) + 1 := by positivity
    obtain ⟨n₁, v, hv, hlt⟩ := hTV (ε / (Fintype.card (J' × J) + 1)) (div_pos hε hc)
    refine ⟨n₁, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm, norm_sub_rev]
    refine lt_of_le_of_lt ((hξ n v (hV hn hv)).2) ?_
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [norm_vecOp_sub_vecMat_sq, ← Fintype.sum_prod_type (f := fun p : J' × J =>
      ‖T p.1 p.2 D.Ω - D.vec (v p.1 p.2)‖ ^ 2)]
    set e := ε / (Fintype.card (J' × J) + 1) with he
    have he0 : 0 < e := div_pos hε hc
    have hεe : ε = e * (Fintype.card (J' × J) + 1) := by
      rw [he]
      field_simp
    calc ∑ p : J' × J, ‖T p.1 p.2 D.Ω - D.vec (v p.1 p.2)‖ ^ 2
        ≤ ∑ _p : J' × J, e ^ 2 :=
          Finset.sum_le_sum (fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hlt p.1 p.2).le 2)
      _ = Fintype.card (J' × J) * e ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ε ^ 2 := by
          rw [hεe]
          nlinarith [sq_pos_of_pos he0, (Nat.cast_nonneg (Fintype.card (J' × J)) : (0 : ℝ) ≤ _),
            mul_pos (sq_pos_of_pos he0) hc]
  -- stability gives elements of `F` whose vectors have the same limit
  have hφ : ∀ n, ∃ φ ∈ F, ‖D.vecMat (ξ n) - D.vecMat φ‖ ^ 2
      ≤ C * ‖D.vecMat (ξ n) - D.vecMat (ξ (n + m₀))‖ ^ 2 := by
    intro n
    obtain ⟨φ, hφF, hle⟩ := hstab n (ξ n) (hξV n) (hint n) (ξ (n + m₀)) (hξV _) (hint _)
    exact ⟨φ, hφF, by rw [norm_vecMat_sub_sq, norm_vecMat_sub_sq]; exact hle⟩
  choose φ hφF hφ using hφ
  have hlimφ : Tendsto (fun n => D.vecMat (φ n)) atTop (𝓝 (D.vecOp T)) := by
    have h1 : Tendsto (fun n => D.vecMat (ξ n) - D.vecMat (ξ (n + m₀))) atTop (𝓝 0) := by
      have h2 := hlim.sub ((tendsto_add_atTop_iff_nat m₀).mpr hlim)
      rwa [sub_self] at h2
    have h3 : Tendsto (fun n => |C| * ‖D.vecMat (ξ n) - D.vecMat (ξ (n + m₀))‖ ^ 2) atTop
        (𝓝 0) := by
      have h4 := (h1.norm.pow 2).const_mul |C|
      rwa [norm_zero, zero_pow two_ne_zero, mul_zero] at h4
    have h5 : Tendsto (fun n => ‖D.vecMat (ξ n) - D.vecMat (φ n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) (fun n => (hφ n).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))) h3
    have h6 : Tendsto (fun n => D.vecMat (ξ n) - D.vecMat (φ n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h7 : Tendsto (fun n => Real.sqrt (‖D.vecMat (ξ n) - D.vecMat (φ n)‖ ^ 2)) atTop
          (𝓝 0) := by
        have h9 := (Real.continuous_sqrt.tendsto 0).comp h5
        rwa [Real.sqrt_zero] at h9
      exact h7.congr fun n => Real.sqrt_sq (norm_nonneg _)
    have h8 := hlim.sub h6
    rw [sub_zero] at h8
    exact h8.congr fun n => sub_sub_cancel _ _
  -- the vectors of `F` form a closed set
  have hclosed : IsClosed
      ((F.map D.vecMat : Submodule ℂ _) : Set (PiLp 2 fun _ : J' × J => D.Space)) :=
    Submodule.closed_of_finiteDimensional _
  obtain ⟨ψ, hψF, hψ⟩ := Submodule.mem_map.mp (hclosed.mem_of_tendsto hlimφ
    (Filter.Eventually.of_forall (fun n => Submodule.mem_map_of_mem (hφF n))))
  refine ⟨ψ, hψF, Matrix.ext (fun j k => ?_)⟩
  refine D.eq_of_apply_Ω_eq (hT j k) (D.rep_mem_vnAlg _) ?_
  rw [Matrix.map_apply, rep_Ω, ← vecMat_apply ψ (j, k), hψ]
  rfl

end TracialData
