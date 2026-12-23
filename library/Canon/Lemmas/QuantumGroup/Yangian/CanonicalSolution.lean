import Canon.Lemmas.FurtherNotions.AbelianQKZ.PairOperator
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepExpansion
import Canon.Lemmas.QuantumGroup.Yangian.CommutativeRMatrixProperties

/-!
# The commutative R-matrices of the Yangian as canonical solutions

The commutative R-matrix `R^{0,±}` on two finite-dimensional modules over the Yangian is the only
meromorphic solution of the difference equation `R(s + lħ) = A(s) R(s)` that is holomorphic and
invertible where `± Re (s / ħ)` is large and has an asymptotic expansion `1 + a₁ / s + a₂ / s² + …`
in every half-plane `± Re (s / ħ) > m`.

## Main results

* `QuantumGroup.Yangian.isCommutativeRMatrix_iff_canonicalSolution`
-/

noncomputable section

open Filter Topology Finset Asymptotics QuantumGroup.GTL FurtherNotions.AbelianQKZ
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.Yangian

universe u v w

section Coefficients

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  [FiniteDimensional ℂ R] {π : RepPair C ħ R} {M : Type*} [AddCommGroup M] [Module ℂ M]
  (τ : π.cartan →ₐ[ℂ] Module.End ℂ M) (φ : Module.Dual ℂ M) (t : M)

/-- The coefficients of the operators of the Cartan subalgebra are continuous. -/
theorem exists_clm_eq_coeff : ∃ L : π.cartan →L[ℂ] ℂ, ∀ a, L a = φ (τ a t) :=
  ⟨LinearMap.toContinuousLinearMap ((φ ∘ₗ LinearMap.applyₗ t) ∘ₗ τ.toLinearMap), fun _ => rfl⟩

/-- Limits in the Cartan subalgebra give limits of the coefficients. -/
theorem tendsto_coeff {α : Type*} {f : Filter α} {g : α → π.cartan} {a : π.cartan}
    (hg : Tendsto g f (𝓝 a)) : Tendsto (fun x => φ (τ (g x) t)) f (𝓝 (φ (τ a t))) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_coeff τ φ t
  simpa only [hL, Function.comp_def] using (L.continuous.tendsto a).comp hg

/-- Bounds in the Cartan subalgebra give bounds of the coefficients. -/
theorem isBigO_coeff {α : Type*} {f : Filter α} {g : α → π.cartan} {k : α → ℂ} (hg : g =O[f] k) :
    (fun x => φ (τ (g x) t)) =O[f] k := by
  obtain ⟨L, hL⟩ := exists_clm_eq_coeff τ φ t
  simpa only [hL] using (L.isBigO_comp g f).trans hg

/-- Analytic functions in the Cartan subalgebra have analytic coefficients. -/
theorem analyticAt_coeff {g : ℂ → π.cartan} {s : ℂ} (hg : AnalyticAt ℂ g s) :
    AnalyticAt ℂ (fun z => φ (τ (g z) t)) s := by
  obtain ⟨L, hL⟩ := exists_clm_eq_coeff τ φ t
  simpa only [hL] using (L.analyticAt _).fun_comp hg

end Coefficients

/-- The coefficients of operators and vectors determine the limits of the values. -/
theorem tendsto_apply_of_forall {M α : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {f : Filter α} {A : α → Module.End ℂ M} {A₀ : Module.End ℂ M} {x : α → M} {x₀ : M}
    (hA : ∀ (φ : Module.Dual ℂ M) (t : M), Tendsto (fun i => φ (A i t)) f (𝓝 (φ (A₀ t))))
    (hx : ∀ φ : Module.Dual ℂ M, Tendsto (fun i => φ (x i)) f (𝓝 (φ x₀))) (φ : Module.Dual ℂ M) :
    Tendsto (fun i => φ (A i (x i))) f (𝓝 (φ (A₀ x₀))) := by
  set b := Module.finBasis ℂ M
  have h : ∀ (B : Module.End ℂ M) (y : M), φ (B y) = ∑ j, b.coord j y * φ (B (b j)) := fun B y => by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [h]
  exact (tendsto_finsetSum _ fun j _ => (hx (b.coord j)).mul (hA φ (b j))).congr
    fun i => (h (A i) (x i)).symm

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {ε : Bool}

/-- A property that holds off a discrete set and everywhere far out in the direction of `ω` holds,
off a discrete set, at all translates by multiples of `ω`. -/
theorem eventually_forall_add_natCast_mul {ω : ℂ} (hω : ω ≠ 0) {P : ℂ → Prop} {M : ℝ}
    (h : ∀ᶠ s in codiscrete ℂ, P s) (hM : ∀ s : ℂ, M < (s / ω).re → P s) :
    ∀ᶠ s in codiscrete ℂ, ∀ n : ℕ, P (s + n * ω) := by
  refine mem_codiscrete.2 fun x => disjoint_principal_right.2 ?_
  rw [compl_compl]
  obtain ⟨N, hN⟩ := exists_nat_gt (M - (x / ω).re + 1)
  have h1 : ∀ᶠ y in 𝓝[≠] x, ∀ n ∈ range N, P (y + n * ω) :=
    (eventually_all_finset _).2 fun n _ => by
      have := disjoint_principal_right.1
        (mem_codiscrete.1 (Complex.eventually_codiscrete_add h (n * ω)) x)
      rwa [compl_compl] at this
  have h2 : ∀ᶠ y in 𝓝[≠] x, (x / ω).re - 1 < (y / ω).re := by
    have : ContinuousAt (fun y : ℂ => (y / ω).re) x := by fun_prop
    exact (this.tendsto.eventually (eventually_gt_nhds (sub_one_lt _))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [h1, h2] with y hy1 hy2 n
  by_cases hn : n < N
  · exact hy1 n (mem_range.2 hn)
  · refine hM _ ?_
    have h3 : (N : ℝ) ≤ n := by exact_mod_cast not_lt.1 hn
    rw [add_div, mul_div_cancel_right₀ _ hω, Complex.add_re, Complex.natCast_re]
    linarith

/-- The coefficient of the equation as an operator of the Cartan subalgebra. -/
theorem pairHom_ratExpVal (z : ℂ) :
    pairHom C ħ V W (ratExpVal ((RepPair.ofModules C ħ V W).stepLog l c) z) =
      stepOperator C ħ V W l c z := by
  refine (tensorMatrix V W).injective ?_
  rw [tensorMatrix_stepOperator]
  exact (tensorMatrix V W).apply_symm_apply _

/-- **The finite products** are those of the step, off a discrete set. -/
theorem eventually_solutionProduct_eq (hω : (l : ℂ) * ħ ≠ 0) : ∀ᶠ s in codiscrete ℂ, ∀ N,
    solutionProduct C ħ V W l c ε s N = pairHom C ħ V W (∏ n ∈ range N,
      (RepPair.ofModules C ħ V W).step l c ε (s + n * stepShift ħ l ε)) := by
  set π := RepPair.ofModules C ħ V W
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨G, hG⟩ := (RepPair.isRationalExp_stepLog h l c).exists_finset_ratExpVal_mul_neg
  filter_upwards [Complex.eventually_forall_add_intCast_mul_notMem hω G] with s hs N
  have key : ∀ (f : ℕ → Module.End ℂ (V ⊗[ℂ] W)) (g : ℕ → π.cartan),
      (∀ n, f n = pairHom C ħ V W (g n)) →
      ((List.range N).map f).prod = pairHom C ħ V W (∏ n ∈ range N, g n) := by
    intro f g hfg
    induction N with
    | zero => simp
    | succ N ih => simp [List.range_succ, prod_range_succ, ih, hfg]
  cases ε with
  | false =>
    simp only [solutionProduct, Bool.false_eq_true, if_false]
    refine key _ _ fun n => ?_
    rw [← pairHom_ratExpVal]
    simp only [RepPair.step, stepShift, sgn, Bool.false_eq_true, if_false]
    congr 2
    ring
  | true =>
    simp only [solutionProduct, if_true]
    refine key _ _ fun n => ?_
    have e : s + n * (l * ħ) = s + n * stepShift ħ l true := by simp [stepShift, sgn]
    have hu := (hG (s + n * (l * ħ)) (by simpa using hs n)).2
    rw [← pairHom_ratExpVal, ← e]
    simp only [RepPair.step, if_true]
    have h1 := congrArg (pairHom C ħ V W) hu
    have h2 := congrArg (pairHom C ħ V W) ((mul_comm _ _).trans hu)
    rw [map_mul, map_one] at h1 h2
    exact Ring.inverse_unit ⟨_, _, h1, h2⟩

variable [DecidableEq I]

/-- **The commutative R-matrices are the canonical solutions of the difference equation.**  A
function is the R-matrix `R^{0,±}` of the Yangian exactly if it is meromorphic and agrees off a
discrete set with a solution of `R(s + lħ) = A(s) R(s)` that is holomorphic and invertible where
`± Re (s / ħ)` is large and has an asymptotic expansion `1 + a₁ / s + a₂ / s² + …` in every
half-plane `± Re (s / ħ) > m`. -/
theorem isCommutativeRMatrix_iff_canonicalSolution (hc : C.IsTCartanInverse l c) (hħ : ħ ≠ 0)
    {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)} :
    IsCommutativeRMatrix C ħ l c ε R ↔
      (∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), ∀ t, MeromorphicOn (fun s => φ (R s t)) Set.univ) ∧
      ∃ R' : ℂ → Module.End ℂ (V ⊗[ℂ] W), (∀ᶠ s in codiscrete ℂ, R s = R' s) ∧
        (∀ᶠ s in codiscrete ℂ, R' (s + l * ħ) = stepOperator C ħ V W l c s * R' s) ∧
        (∃ M : ℝ, ∀ s : ℂ, M < (if ε then (s / ħ).re else -(s / ħ).re) → IsUnit (R' s) ∧
          ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), ∀ t, AnalyticAt ℂ (fun s => φ (R' s t)) s) ∧
        ∃ a : ℕ → Module.End ℂ (V ⊗[ℂ] W), a 0 = 1 ∧
          ∀ (m : ℝ) (N : ℕ) (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
            (fun s => φ (R' s t) - ∑ n ∈ range N, (s ^ n)⁻¹ * φ (a n t))
              =O[cocompact ℂ ⊓ 𝓟 {s | m < if ε then (s / ħ).re else -(s / ħ).re}]
                fun s => (s ^ N)⁻¹ := by
  set π := RepPair.ofModules C ħ V W
  obtain ⟨P, K, hP⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) hP ε
  have hl : (0 : ℝ) < l := by exact_mod_cast hc.1
  have hlħ : (l : ℂ) * ħ ≠ 0 := mul_ne_zero (by exact_mod_cast hc.1.ne') hħ
  set ω := stepShift ħ l ε with hωdef
  have hω : ω ≠ 0 := by
    rw [hωdef, stepShift]
    exact mul_ne_zero (by cases ε <;> simp [sgn]) hlħ
  have hre : ∀ s : ℂ, (s / ω).re = (if ε then (s / ħ).re else -(s / ħ).re) / l := fun s => by
    have h1 : s / ω = (if ε then s / ħ else -(s / ħ)) / (l : ℝ) := by
      rw [hωdef, stepShift]
      cases ε <;> simp [sgn] <;> field_simp
    rw [h1, Complex.div_ofReal_re]
    cases ε <;> simp
  -- the solution given by the products
  set S : ℂ → π.cartan := π.rMatrix l c ε
  have hS : ∀ᶠ s in codiscrete ℂ, s ∈ stepSet F ω :=
    (Complex.eventually_forall_add_intCast_mul_notMem hω F).mono fun s hs n => by
      simpa using hs n
  have hlim : ∀ᶠ s in codiscrete ℂ, ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
      Tendsto (fun N => φ (solutionProduct C ħ V W l c ε s N t)) atTop
        (𝓝 (φ (pairHom C ħ V W (S s) t))) := by
    filter_upwards [hS, eventually_solutionProduct_eq (C := C) (V := V) (W := W) (c := c) (ε := ε)
      hlħ] with s hs hs' φ t
    simp only [hs']
    exact tendsto_coeff _ φ t (hF.stepSolution_spec_of_ne_zero hω hs).1
  refine ⟨fun h => ?_, fun ⟨hmero, R', hRR', heq, ⟨M, hM⟩, a, ha0, ha⟩ => ?_⟩
  · have hR : ∀ᶠ s in codiscrete ℂ, R s = pairHom C ħ V W (S s) := by
      filter_upwards [h.tendsto_product, hlim] with s hs hs'
      exact LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ =>
        tendsto_nhds_unique (hs φ t) (hs' φ t)
    refine ⟨h.meromorphic, fun s => pairHom C ħ V W (S s), hR, ?_, ?_, ?_⟩
    · filter_upwards [h.eventually_add_step, hR, Complex.eventually_codiscrete_add hR (l * ħ)]
        with s h1 h2 h3
      rw [← h2, ← h3, h1]
    · obtain ⟨M, hM⟩ := hF.exists_forall_mem_stepSet hω
      refine ⟨M * l, fun s hs => ?_⟩
      have h1 := hF.stepSolution_spec_of_ne_zero hω (hM s (by rwa [hre, lt_div_iff₀ hl]))
      exact ⟨h1.2.2.map _, fun φ t => analyticAt_coeff _ φ t h1.2.1⟩
    · obtain ⟨a, ha0, ha⟩ := hF.exists_expansion hω
      refine ⟨fun n => pairHom C ħ V W (a n), (congrArg _ ha0).trans (map_one _), fun m N φ t => ?_⟩
      have h1 := isBigO_coeff (pairHom C ħ V W) φ t (ha (m / l) N)
      have h2 : {s : ℂ | m / l < (s / ω).re} =
          {s | m < if ε then (s / ħ).re else -(s / ħ).re} := by
        ext s
        simp only [Set.mem_ofPred_eq, hre]
        exact div_lt_div_iff_of_pos_right hl
      rw [h2] at h1
      refine h1.congr_left fun s => ?_
      simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rfl
  · -- the equation read along the step
    have hstep : ∀ᶠ s in codiscrete ℂ,
        R' s = pairHom C ħ V W (π.step l c ε s) * R' (s + ω) := by
      cases ε with
      | false =>
        filter_upwards [Complex.eventually_codiscrete_add heq (-(l * ħ))] with s hs
        rw [neg_add_cancel_right] at hs
        rw [hs, ← pairHom_ratExpVal, hωdef]
        simp [RepPair.step, stepShift, sgn, sub_eq_add_neg, π]
      | true =>
        obtain ⟨G, hG⟩ := (RepPair.isRationalExp_stepLog hP l c).exists_finset_ratExpVal_mul_neg
        filter_upwards [heq, Complex.eventually_forall_add_intCast_mul_notMem hω G] with s hs hsG
        have hu := congrArg (pairHom C ħ V W) ((mul_comm _ _).trans
          (hG s (by simpa using hsG 0)).2)
        rw [map_mul, map_one, pairHom_ratExpVal] at hu
        have e : s + ω = s + l * ħ := by simp [hωdef, stepShift, sgn]
        rw [e, hs, ← mul_assoc]
        simp only [RepPair.step, if_true]
        rw [hu, one_mul]
    obtain ⟨M₁, hM₁⟩ := hF.exists_forall_mem_stepSet hω
    have hfar : ∀ s : ℂ, max M₁ (M / l) < (s / ω).re →
        R' s = pairHom C ħ V W (π.step l c ε s) * R' (s + ω) := by
      intro s hs
      have hana : ∀ z : ℂ, M / l < (z / ω).re → ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) t,
          AnalyticAt ℂ (fun s => φ (R' s t)) z := fun z hz => (hM z (by
        rwa [hre, div_lt_div_iff_of_pos_right hl] at hz)).2
      have hs₁ : s ∉ F := by simpa using hM₁ s ((le_max_left _ _).trans_lt hs) 0
      have hs₂ := (le_max_right M₁ (M / l)).trans_lt hs
      refine LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => ?_
      have h1 : Tendsto (fun y => φ (R' y t)) (𝓝[≠] s) (𝓝 (φ (R' s t))) :=
        (hana s hs₂ φ t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun y => φ (pairHom C ħ V W (π.step l c ε y) (R' (y + ω) t))) (𝓝[≠] s)
          (𝓝 (φ (pairHom C ħ V W (π.step l c ε s) (R' (s + ω) t)))) := by
        refine tendsto_apply_of_forall (fun φ t => ?_) (fun φ => ?_) φ
        · exact tendsto_coeff _ φ t ((hF.analytic s hs₁).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds)
        · have h3 := (hana (s + ω) (by
            rw [add_div, div_self hω, Complex.add_re, Complex.one_re]
            linarith) φ t).continuousAt.tendsto
          exact (h3.comp ((continuous_add_const ω).tendsto s)).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      have h3 := disjoint_principal_right.1 (mem_codiscrete.1 hstep s)
      rw [compl_compl] at h3
      filter_upwards [h3] with y hy
      rw [hy]
      rfl
    have hall := eventually_forall_add_natCast_mul hω hstep hfar
    have hR' : ∀ᶠ s in codiscrete ℂ, R' s = pairHom C ħ V W (S s) := by
      filter_upwards [hall, hS] with s hs hsF
      have hprod : ∀ N : ℕ, R' s = pairHom C ħ V W (∏ n ∈ range N, π.step l c ε (s + n * ω)) *
          R' (s + N * ω) := fun N => by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [ih, prod_range_succ, map_mul, mul_assoc, hs N]
          congr 3
          push_cast
          ring
      have hseq : Tendsto (fun N : ℕ => s + N * ω) atTop (cocompact ℂ ⊓
          𝓟 {z | l * ((s / ω).re - 1) < if ε then (z / ħ).re else -(z / ħ).re}) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall fun N => ?_)⟩
        · rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          refine tendsto_atTop_mono (f := fun N : ℕ => N * ‖ω‖ - ‖s‖) (fun N => ?_)
            (tendsto_atTop_add_const_right _ _
              (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 hω)))
          have h1 := norm_sub_le (s + N * ω) s
          rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at h1
          linarith
        · have h1 := hre (s + N * ω)
          rw [add_div, mul_div_cancel_right₀ _ hω, Complex.add_re, Complex.natCast_re,
            eq_div_iff hl.ne'] at h1
          show (_ : ℝ) < _
          rw [← h1]
          nlinarith [N.cast_nonneg (α := ℝ)]
      refine LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => ?_
      have hone : ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W),
          Tendsto (fun N : ℕ => φ (R' (s + N * ω) t)) atTop (𝓝 (φ t)) := fun φ => by
        have h1 := (ha _ 1 φ t).comp_tendsto hseq
        simp only [Function.comp_def, range_one, sum_singleton, pow_zero, inv_one, one_mul, pow_one,
          ha0] at h1
        have h2 : Tendsto (fun N : ℕ => (s + N * ω)⁻¹) atTop (𝓝 0) :=
          tendsto_inv₀_cobounded.comp (hseq.mono_right
            (inf_le_left.trans_eq Metric.cobounded_eq_cocompact.symm))
        exact tendsto_sub_nhds_zero_iff.1 (h1.trans_tendsto h2)
      have h1 := tendsto_apply_of_forall (fun φ t => tendsto_coeff (pairHom C ħ V W) φ t
        (hF.stepSolution_spec_of_ne_zero hω hsF).1) hone φ
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => by rw [hprod N]; rfl) h1
    refine ⟨hc, ⟨inferInstance, inferInstance⟩, hħ, hmero, ?_⟩
    filter_upwards [hRR', hR', hlim] with s h1 h2 h3 φ t
    rw [h1, h2]
    exact h3 φ t

end QuantumGroup.Yangian
