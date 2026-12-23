/-
The profile of the model knot solution is regular at the boundary.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.RegularRepresentation
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Factorisation
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique

/-!
# The profile of the model knot solution at the boundary

The profile of the model solution of a label is `log s · t₀ + w(s)`, and `w` is smooth up to
`s = 0`, without logarithms: in an orthonormal basis of joint eigenvectors of the torus the equation
is a system of Toda type, so sums of the eigenvalues are logarithms of analytic functions.

## Main results

* `KapustinWitten.exists_diagonal_of_commute`: commuting Hermitian matrices are diagonal in one
  orthonormal basis, which orders the values of one of them.
* `KapustinWitten.exists_profile_remainder`: the profile is `log s · t₀` and a smooth function.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten

/-- The logarithm of an analytic function that is positive for `s > 0` is a multiple of `log s` and
a smooth function. -/
theorem exists_contDiffAt_remainder {f S : ℝ → ℝ} {d : ℝ} (hf : AnalyticAt ℝ f 0)
    (hfS : ∀ s, 0 < s → f s = Real.exp (2 * S s))
    (hlim : Tendsto (fun s => S s - d * Real.log s) (𝓝[>] 0) (𝓝 0)) :
    ∃ w : ℝ → ℝ, ContDiffAt ℝ ∞ w 0 ∧ ∀ᶠ s in 𝓝[>] 0, S s = d * Real.log s + w s := by
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨k, g, hg, hg0, hk⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h => by
    obtain ⟨s, hs, hs0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hpos).exists
    rw [hfS s hs0] at hs
    exact (Real.exp_pos _).ne' hs
  have hk' : ∀ᶠ s in 𝓝[>] (0 : ℝ), Real.exp (2 * S s) = s ^ k * g s := by
    filter_upwards [hk.filter_mono nhdsWithin_le_nhds, hpos] with s hs h0
    rw [← hfS s h0, hs, sub_zero, smul_eq_mul]
  -- the limit of `s ^ (k - 2 d) g(s)`
  have h1 : Tendsto (fun s : ℝ => Real.exp (((k : ℝ) - 2 * d) * Real.log s) * g s) (𝓝[>] 0)
      (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto _).comp (hlim.const_mul 2)
    rw [mul_zero, Real.exp_zero] at h
    refine h.congr' ?_
    filter_upwards [hk', hpos] with s hs h0
    rw [Function.comp_apply, mul_sub, Real.exp_sub, hs, sub_mul, Real.exp_sub,
      ← Real.log_pow, Real.exp_log (pow_pos h0 k), mul_assoc 2 d]
    ring
  have hgl : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => Real.exp (((k : ℝ) - 2 * d) * Real.log s)) (𝓝[>] 0)
      (𝓝 (1 / g 0)) := by
    refine (h1.div hgl hg0).congr' ?_
    filter_upwards [hgl.eventually_ne hg0] with s hs
    exact mul_div_cancel_right₀ _ hs
  have hkd : (k : ℝ) - 2 * d = 0 := by
    rcases lt_trichotomy ((k : ℝ) - 2 * d) 0 with h | h | h
    · exact absurd h2 (not_tendsto_nhds_of_tendsto_atTop
        (Real.tendsto_exp_atTop.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg h)) _)
    · exact h
    · exact absurd (tendsto_nhds_unique h2 (Real.tendsto_exp_atBot.comp
        (Real.tendsto_log_nhdsGT_zero.const_mul_atBot h))) (one_div_ne_zero hg0)
  simp only [hkd, zero_mul, Real.exp_zero, one_mul] at h1
  have hg1 : g 0 = 1 := tendsto_nhds_unique hgl h1
  refine ⟨fun s => Real.log (g s) / 2, (hg.contDiffAt.log hg0).div_const 2, ?_⟩
  filter_upwards [hk', hpos, hgl.eventually_ne hg0] with s hs h0 hgs
  have h3 := congrArg Real.log hs
  rw [Real.log_exp, Real.log_mul (pow_pos h0 k).ne' hgs, Real.log_pow] at h3
  linear_combination h3 / 2 + hkd * Real.log s / 2

/-- The solution of a system of Toda type is a multiple of `log s` and a function smooth up to
`s = 0`. -/
theorem TodaFactorisation.exists_contDiffAt_remainder {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    (hE : ∀ i j, j ≤ i → E i j = 0) {θ θ' θ'' : ℝ → Fin N → ℝ}
    (hθ : ∀ s, 0 < s → ∀ i, HasDerivAt (fun s => θ s i) (θ' s i) s)
    (hθ' : ∀ s, 0 < s → ∀ i, HasDerivAt (fun s => θ' s i) (θ'' s i) s)
    (heq : ∀ s, 0 < s → E * lowering E (θ s) - lowering E (θ s) * E =
      diagonal fun i => ((2 * θ'' s i : ℝ) : ℂ)) {d : Fin N → ℝ}
    (hlim : ∀ i, Tendsto (fun s => θ s i - d i * Real.log s) (𝓝[>] 0) (𝓝 0)) :
    ∃ w : ℝ → Fin N → ℝ, ContDiffAt ℝ ∞ w 0 ∧
      ∀ᶠ s in 𝓝[>] 0, ∀ i, θ s i = d i * Real.log s + w s i := by
  have key : ∀ r : ℕ, ∃ w : ℝ → ℝ, ContDiffAt ℝ ∞ w 0 ∧ ∀ᶠ s in 𝓝[>] 0,
      (∑ i : Fin N, if r ≤ i then θ s i else 0) =
        (∑ i : Fin N, if r ≤ i then d i else 0) * Real.log s + w s := fun r => by
    obtain ⟨f, hf, hfS⟩ := exists_analytic_exp_sum hE hθ hθ' heq r
    refine KapustinWitten.exists_contDiffAt_remainder (hf 0) hfS ?_
    have h := tendsto_finsetSum
      (f := fun (i : Fin N) s => if r ≤ i then θ s i - d i * Real.log s else 0)
      (a := fun _ => 0) Finset.univ fun i _ => by
        split_ifs
        exacts [hlim i, tendsto_const_nhds]
    rw [Finset.sum_const_zero] at h
    refine h.congr fun s => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  choose w hw hwe using key
  refine ⟨fun s i => w i s - w (i + 1) s, contDiffAt_pi.2 fun i => (hw i).sub (hw (i + 1)), ?_⟩
  filter_upwards [eventually_all.2 fun i : Fin N => hwe i,
    eventually_all.2 fun i : Fin N => hwe (i + 1)] with s h1 h2 i
  have hsum : ∀ x : Fin N → ℝ, (∑ j : Fin N, if (i : ℕ) ≤ j then x j else 0) -
      (∑ j : Fin N, if (i : ℕ) + 1 ≤ j then x j else 0) = x i := fun x => by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      split_ifs <;> simp <;> omega
    · simp
  linear_combination h1 i - h2 i - hsum (θ s) + hsum d * Real.log s

/-- Commuting Hermitian matrices are diagonal in a unitary basis, in which the eigenvalues of one of
them do not decrease. -/
theorem exists_diagonal_of_commute {n κ : Type*} [Fintype n] [DecidableEq n]
    {X : κ → Matrix n n ℂ} (hX : ∀ k, (X k).IsHermitian) (hc : ∀ j k, X j * X k = X k * X j)
    (k₀ : κ) : ∃ (N : ℕ) (U : Matrix n (Fin N) ℂ) (x : κ → Fin N → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ k, Uᴴ * X k * U = diagonal fun i => (x k i : ℂ)) ∧ Monotone (x k₀) := by
  obtain ⟨v, γ, hv⟩ := FurtherNotions.WalkerWang.exists_orthonormalBasis_eigenvectors
    (A := fun k => toEuclideanLin (X k)) (fun k => isSymmetric_toEuclideanLin_iff.2 (hX k))
    fun j k => by
      refine LinearMap.ext fun y => ?_
      simp only [Module.End.mul_apply, toLpLin_apply, mulVec_mulVec, hc j k]
  set σ := Tuple.sort fun a => (γ a k₀).re
  set U : Matrix n (Fin (Module.finrank ℂ (EuclideanSpace ℂ n))) ℂ := .of fun k i => v (σ i) k
  have h1 : Uᴴ * U = 1 := by
    ext i j
    have h := orthonormal_iff_ite.1 v.orthonormal (σ i) (σ j)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [σ.injective.eq_iff] at h
    rw [Matrix.one_apply, ← h, Matrix.mul_apply, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 : U * Uᴴ = 1 := (mul_eq_one_comm_of_card_eq _ _ _ (by simp)).1 h1
  have h3 : ∀ k, Uᴴ * X k * U = diagonal fun i => γ (σ i) k := fun k => by
    have h : X k * U = U * diagonal fun i => γ (σ i) k := by
      ext l i
      have h := congrFun (congrArg WithLp.ofLp (hv (σ i) k)) l
      rw [mul_diagonal, mul_comm]
      exact h
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  refine ⟨_, U, fun k i => (γ (σ i) k).re, h1, h2, fun k => ?_,
    Tuple.monotone_sort fun a => (γ a k₀).re⟩
  rw [h3]
  refine congrArg diagonal (funext fun i => ?_)
  have h : (Uᴴ * X k * U)ᴴ = Uᴴ * X k * U := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hX k).eq,
      Matrix.mul_assoc]
  have hi := congrFun (congrFun (h3 k ▸ h) i) i
  rw [diagonal_conjTranspose, diagonal_apply_eq, diagonal_apply_eq] at hi
  exact (Complex.conj_eq_iff_re.1 hi).symm

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}

/-- The force of the roots is half a commutator. -/
theorem I_smul_rootForce (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (D : RootData G t H e Λ m h) (X : Matrix n n ℂ) :
    Complex.I • rootForce e Λ h X = (1 / 2 : ℂ) •
      ((∑ a, (Real.exp (-Λ a X) : ℂ) • e a) * (∑ a, (Real.exp (-Λ a X) : ℂ) • e a)ᴴ -
        (∑ a, (Real.exp (-Λ a X) : ℂ) • e a)ᴴ * ∑ a, (Real.exp (-Λ a X) : ℂ) • e a) := by
  set W := ∑ a, (Real.exp (-Λ a X) : ℂ) • e a
  have h1 := commutator_parts_rootSum hG ht D fun a => (Real.exp (-Λ a X) : ℂ)
  have h2 : rootForce e Λ h X = -(skewPart n W * crossPart n W - crossPart n W * skewPart n W) := by
    rw [h1, rootForce]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    rw [Complex.normSq_ofReal, ← Real.exp_add]
    ring_nf
  have h3 : skewPart n W * crossPart n W - crossPart n W * skewPart n W =
      (Complex.I / 2) • (W * Wᴴ - Wᴴ * W) := by
    simp only [skewPart_apply, crossPart_apply, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
      mul_sub, sub_mul]
    module
  rw [h2, h3, smul_neg, smul_smul, ← neg_smul]
  congr 1
  linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I

/-- **The profile is regular at the boundary.**  The profile of the model solution of a label is the
sum of `log s · t₀` and of a function that is smooth up to `s = 0`. -/
theorem exists_profile_remainder (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (D : RootData G t H e Λ m h) {q : ℝ → Matrix n n ℂ}
    (hq : ∀ s, 0 < s → q s ∈ knotTorus G t ∧ DifferentiableAt ℝ q s ∧
      HasDerivAt (deriv q) (rootForce e Λ h (q s)) s)
    (h0 : Tendsto (fun s => q s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0)) :
    ∃ w : ℝ → Matrix n n ℂ, ContDiffAt ℝ ∞ w 0 ∧ ∀ᶠ s in 𝓝[>] 0, q s = Real.log s • t 0 + w s := by
  have hskew : ∀ X ∈ knotTorus G t, Xᴴ = -X := fun X hX =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (mem_knotTorus.1 hX).1)
  have ht0 : t 0 ∈ knotTorus G t := mem_knotTorus.2 ⟨Submodule.subset_span (ht.1 0), rfl⟩
  obtain ⟨N, U, x, hU, hU', hx, hmono⟩ := exists_diagonal_of_commute
    (X := fun X : knotTorus G t => Complex.I • X.1) (fun X => by
      rw [IsHermitian, conjTranspose_smul, hskew _ X.2]; simp) (fun X Y => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, commute_of_commute_first hG ht
        (mem_knotTorus.1 X.2).1 (mem_knotTorus.1 Y.2).1 (mem_knotTorus.1 X.2).2
        (mem_knotTorus.1 Y.2).2]) ⟨t 0, ht0⟩
  -- the eigenvalues as a linear map
  let L : Matrix n n ℂ →L[ℝ] (Fin N → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun X i => ((Uᴴ * (Complex.I • X) * U) i i).re
      map_add' := fun X Y => funext fun i => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X => funext fun i => by simp }
  have hLx : ∀ X (hX : X ∈ knotTorus G t), L X = x ⟨X, hX⟩ := fun X hX => funext fun i => by
    show ((Uᴴ * (Complex.I • X) * U) i i).re = _
    rw [hx ⟨X, hX⟩, diagonal_apply_eq, Complex.ofReal_re]
  have hL : ∀ X ∈ knotTorus G t, Uᴴ * (Complex.I • X) * U = diagonal fun i => (L X i : ℂ) :=
    fun X hX => by rw [hLx X hX]; exact hx ⟨X, hX⟩
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = Uᴴ * A * U * (Uᴴ * B * U) := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  -- the entries of the roots
  have hent : ∀ a, ∀ X ∈ knotTorus G t, ∀ i j, (Uᴴ * e a * U) i j ≠ 0 →
      Λ a X = L X j - L X i := by
    intro a X hX i j hne
    have h1 : Uᴴ * (Complex.I • X) * U * (Uᴴ * e a * U) -
        Uᴴ * e a * U * (Uᴴ * (Complex.I • X) * U) = -(Λ a X : ℂ) • (Uᴴ * e a * U) := by
      have h2 := D.eigen a X (mem_knotTorus.1 hX).1 (mem_knotTorus.1 hX).2
      have h3 : Complex.I • X * e a - e a * Complex.I • X = -(Λ a X : ℂ) • e a := by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h2, smul_smul]
        congr 1
        linear_combination (Λ a X : ℂ) * Complex.I_mul_I
      rw [← hmul, ← hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, h3, Matrix.mul_smul, Matrix.smul_mul]
    have h2 := congrFun (congrFun h1 i) j
    rw [hL X hX, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h2
    have h3 : ((Λ a X - (L X j - L X i) : ℝ) : ℂ) * (Uᴴ * e a * U) i j = 0 := by
      push_cast; linear_combination h2
    exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hne))
  have hsum : ∀ c : ι → ℂ, ∀ i j, (Uᴴ * (∑ a, c a • e a) * U) i j =
      ∑ a, c a * (Uᴴ * e a * U) i j := fun c i j => by
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  set E := Uᴴ * (∑ a, (1 : ℂ) • e a) * U with hEdef
  have hE : ∀ i j, j ≤ i → E i j = 0 := fun i j hij => by
    rw [hEdef, hsum]
    refine Finset.sum_eq_zero fun a _ => by_contra fun hne => ?_
    have h1 := hent a _ ht0 i j (right_ne_zero_of_mul hne)
    have h2 := hmono hij
    rw [← hLx _ ht0] at h2
    rw [D.degree] at h1
    linarith
  -- the equation in the basis
  have heq : ∀ X ∈ knotTorus G t, E * TodaFactorisation.lowering E (L X) -
      TodaFactorisation.lowering E (L X) * E =
        diagonal fun i => ((2 * L (rootForce e Λ h X) i : ℝ) : ℂ) := by
    intro X hX
    have hF : rootForce e Λ h X ∈ knotTorus G t :=
      neg_mem (sum_mem fun a _ => Submodule.smul_mem _ _ (D.vector_mem a))
    set W := ∑ a, (Real.exp (-Λ a X) : ℂ) • e a with hWdef
    set A := diagonal fun i => (Real.exp (L X i) : ℂ)
    set B := diagonal fun i => (Real.exp (-L X i) : ℂ)
    have hAB : A * B = 1 := by
      simp only [A, B, diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, Complex.ofReal_one, diagonal_one]
    have hBA : B * A = 1 := mul_eq_one_comm.1 hAB
    have hW : Uᴴ * W * U = A * E * B := by
      ext i j
      rw [hWdef, hsum, mul_diagonal, diagonal_mul, hEdef, hsum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hne : (Uᴴ * e a * U) i j = 0
      · simp [hne]
      · rw [hent a X hX i j hne, show -(L X j - L X i) = L X i + -L X j by ring, Real.exp_add,
          Complex.ofReal_mul]
        ring
    have hW' : Uᴴ * Wᴴ * U = B * Eᴴ * A := by
      have h1 := congrArg conjTranspose hW
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, A, B, diagonal_conjTranspose,
        Pi.star_def, Complex.star_def, Complex.conj_ofReal, ← Matrix.mul_assoc] at h1
      exact h1
    have hlow : TodaFactorisation.lowering E (L X) = B * (Uᴴ * Wᴴ * U) * A := by
      rw [hW', TodaFactorisation.lowering]
      have h1 : (diagonal fun i => (Real.exp (-2 * L X i) : ℂ)) = B * B := by
        simp only [B, diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add]
        ring_nf
      have h2 : (diagonal fun i => (Real.exp (2 * L X i) : ℂ)) = A * A := by
        simp only [A, diagonal_mul_diagonal, ← Complex.ofReal_mul, ← Real.exp_add]
        ring_nf
      rw [h1, h2]
      simp only [Matrix.mul_assoc]
    have hE' : E = B * (Uᴴ * W * U) * A := by
      rw [hW]
      simp only [← Matrix.mul_assoc, hBA, Matrix.one_mul]
      rw [Matrix.mul_assoc, hBA, Matrix.mul_one]
    have hcomm : Uᴴ * W * U * (Uᴴ * Wᴴ * U) - Uᴴ * Wᴴ * U * (Uᴴ * W * U) =
        diagonal fun i => ((2 * L (rootForce e Λ h X) i : ℝ) : ℂ) := by
      have h1 : W * Wᴴ - Wᴴ * W = (2 : ℂ) • Complex.I • rootForce e Λ h X := by
        rw [I_smul_rootForce hG ht D, smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
      rw [← hmul, ← hmul, ← Matrix.sub_mul, ← Matrix.mul_sub, h1, Matrix.mul_smul, Matrix.smul_mul,
        hL _ hF, ← diagonal_smul]
      exact congrArg diagonal (funext fun i => by simp)
    have key : ∀ Y Z : Matrix (Fin N) (Fin N) ℂ, B * Y * A * (B * Z * A) - B * Z * A * (B * Y * A) =
        B * (Y * Z - Z * Y) * A := fun Y Z => by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc A B, hAB, Matrix.one_mul, Matrix.mul_sub,
        Matrix.sub_mul]
    have h1 := key (Uᴴ * W * U) (Uᴴ * Wᴴ * U)
    rw [← hE', ← hlow, hcomm] at h1
    rw [h1, diagonal_mul_diagonal, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hder : ∀ s, 0 < s → deriv q s ∈ knotTorus G t := fun s hs => by
    refine (knotTorus G t).closed_of_finiteDimensional.mem_of_tendsto
      (hq s hs).2.1.hasDerivAt.tendsto_slope_zero ?_
    have h1 : ∀ᶠ r : ℝ in 𝓝[≠] 0, 0 < s + r :=
      (Continuous.tendsto' (by fun_prop : Continuous fun r : ℝ => s + r) 0 s
        (by simp)).eventually_mem (Ioi_mem_nhds hs) |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [h1] with r hr using
      Submodule.smul_mem _ _ (sub_mem (hq _ hr).1 (hq s hs).1)
  obtain ⟨w, hw, hwe⟩ := TodaFactorisation.exists_contDiffAt_remainder hE (θ := fun s => L (q s))
    (θ' := fun s => L (deriv q s)) (θ'' := fun s => L (rootForce e Λ h (q s)))
    (fun s hs => hasDerivAt_pi.1 (L.hasFDerivAt.comp_hasDerivAt s (hq s hs).2.1.hasDerivAt))
    (fun s hs => hasDerivAt_pi.1 (L.hasFDerivAt.comp_hasDerivAt s (hq s hs).2.2))
    (fun s hs => heq _ (hq s hs).1) (d := L (t 0)) fun i => by
      have h1 := tendsto_pi_nhds.1 ((L.continuous.tendsto _).comp h0) i
      rw [map_zero] at h1
      refine h1.congr fun s => ?_
      simp only [Function.comp_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  -- back to matrices
  let M : (Fin N → ℝ) →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun y => -Complex.I • (U * (diagonal fun i => (y i : ℂ)) * Uᴴ)
      map_add' := fun y z => by
        rw [← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
        simp
      map_smul' := fun r y => by
        have h1 : (diagonal fun i => (((r • y) i : ℝ) : ℂ)) = r • diagonal fun i => (y i : ℂ) := by
          rw [← diagonal_smul]
          exact congrArg diagonal (funext fun i => by simp)
        rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply] }
  have hM : ∀ X ∈ knotTorus G t, M (L X) = X := fun X hX => by
    show -Complex.I • (U * (diagonal fun i => (L X i : ℂ)) * Uᴴ) = X
    rw [← hL X hX]
    simp only [Matrix.mul_assoc, hU', Matrix.mul_one, ← Matrix.mul_assoc U Uᴴ, Matrix.one_mul]
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨fun s => M (w s), M.contDiff.contDiffAt.comp 0 hw, ?_⟩
  filter_upwards [hwe, self_mem_nhdsWithin] with s h1 hs
  rw [← hM _ (hq s hs).1, ← hM _ ht0, ← map_smul, ← map_add]
  congr 1
  funext i
  rw [h1 i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

end KapustinWitten

end
