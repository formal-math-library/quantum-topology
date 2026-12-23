import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrix
import Canon.Lemmas.QuantumGroup.Yangian.TCartanRefine

/-!
# Properties of the commutative R-matrices of the Yangian

The R-matrices are unique outside a discrete set, solve the difference equation, commute with one
another and do not depend on the pair `(l, c)` that inverts the `T`-Cartan matrix: for a multiple
`l k` the coefficient of the equation is the product of `k` translates of that for `l`, so the
products are regrouped.

## Main results

* `QuantumGroup.Yangian.IsCommutativeRMatrix.eventually_eq`
* `QuantumGroup.Yangian.IsCommutativeRMatrix.eventually_add_step`
* `QuantumGroup.Yangian.IsCommutativeRMatrix.eventually_commute`
* `QuantumGroup.Yangian.IsCommutativeRMatrix.of_multiple`
* `QuantumGroup.Yangian.IsCommutativeRMatrix.eventually_eq_of_two_inverses`
* `QuantumGroup.GTL.eventually_tendsto_one_rMatrixOp`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

/-- A property that holds outside a discrete set holds so after a translation. -/
theorem Complex.eventually_codiscrete_add {P : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, P s) (a : ℂ) :
    ∀ᶠ s in codiscrete ℂ, P (s + a) := by
  refine mem_codiscrete.2 fun x => disjoint_principal_right.2 ?_
  rw [compl_compl]
  have h' := disjoint_principal_right.1 (mem_codiscrete.1 h (x + a))
  rw [compl_compl] at h'
  have ht : Tendsto (· + a) (𝓝[≠] x) (𝓝[≠] (x + a)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const a).tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y (hy : y ≠ x) (e : y + a = x + a) =>
        hy (add_right_cancel e)⟩
  exact ht.eventually h'

/-- Outside a discrete set the integer translates by a nonzero step avoid a finite set. -/
theorem Complex.eventually_forall_add_intCast_mul_notMem {ω : ℂ} (hω : ω ≠ 0) (F : Finset ℂ) :
    ∀ᶠ s in codiscrete ℂ, ∀ n : ℤ, s + n * ω ∉ F := by
  classical
  refine mem_codiscrete.2 fun x => disjoint_principal_right.2 ?_
  rw [compl_compl]
  set M : ℤ := ⌈(∑ f ∈ F, ‖f‖ + ‖x‖ + 1) / ‖ω‖⌉
  have hfin : {y ∈ Metric.ball x 1 | ∃ n : ℤ, y + n * ω ∈ F}.Finite := by
    refine ((F ×ˢ Finset.Icc (-M) M).image fun p => p.1 - p.2 * ω).finite_toSet.subset ?_
    rintro y ⟨hy, n, hn⟩
    refine mem_image.2 ⟨(y + n * ω, n), mem_product.2 ⟨hn, ?_⟩, by ring⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h1 : ‖(n : ℂ) * ω‖ ≤ ∑ f ∈ F, ‖f‖ + ‖x‖ + 1 := by
      have := single_le_sum (fun f _ => norm_nonneg f) hn
      have h2 := norm_sub_le (y + n * ω) y
      rw [add_sub_cancel_left] at h2
      linarith [norm_le_norm_add_norm_sub' y x]
    rw [norm_mul, Complex.norm_intCast, ← le_div_iff₀ (norm_pos_iff.2 hω)] at h1
    have h3 : |n| ≤ M := by exact_mod_cast h1.trans (Int.le_ceil _)
    exact mem_Icc.2 (abs_le.1 h3)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos),
    mem_nhdsWithin_of_mem_nhds (((hfin.sdiff (t := {x})).isClosed).isOpen_compl.mem_nhds
      (show x ∈ ({y ∈ Metric.ball x 1 | ∃ n : ℤ, y + n * ω ∈ F} \ {x})ᶜ by simp)),
    self_mem_nhdsWithin] with y hy hy' hne
  intro n hn
  exact hy' ⟨⟨hy, n, hn⟩, hne⟩

namespace QuantumGroup

namespace GTL

universe u

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R]
  [NormedAlgebra ℂ R] {π : RepPair C ħ R} {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

/-- The logarithm for a multiple of `l` is the sum of translates of that for `l`. -/
theorem RepPair.stepSum_multiple (k : ℕ) (w : ℂ) :
    π.stepSum (l * k) (fun i j => c i j * CartanDatum.multipleFactor l k) w =
      ∑ t ∈ range k, π.stepSum l c (w + t * (l * ħ)) := by
  simp only [RepPair.stepSum, ← LaurentPolynomial.coeffSum_eq, CartanDatum.multipleFactor, mul_sum,
    LaurentPolynomial.coeffSum_sum, LaurentPolynomial.coeffSum_mul_T]
  rw [sum_comm (s := range k)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range k)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
  congr 1
  funext r
  congr 1
  push_cast
  ring

variable [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ} {K : ℕ}

/-- **The coefficient for a multiple of `l` is a product of translates.** -/
theorem RepPair.exists_finset_ratExpVal_multiple (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (k : ℕ) :
    ∃ F : Finset ℂ, ∀ z ∉ F,
      ratExpVal (π.stepLog (l * k) fun i j => c i j * CartanDatum.multipleFactor l k) z =
        ∏ t ∈ range k, ratExpVal (π.stepLog l c) (z + t * (l * ħ)) := by
  classical
  set d : I → I → LaurentPolynomial ℤ := fun i j => c i j * CartanDatum.multipleFactor l k
  have hr := RepPair.isRationalExp_stepLog h l c
  have hR := RepPair.isRationalExp_stepLog h (l * k) d
  obtain ⟨P₁, hP₁⟩ := hr.exists_finset_analyticAt
  obtain ⟨P₂, hP₂⟩ := hR.exists_finset_analyticAt
  obtain ⟨r₁, hr₁⟩ := hr.ratExpVal_eq_exp
  obtain ⟨r₂, hr₂⟩ := hR.ratExpVal_eq_exp
  obtain ⟨Y₁, _, hY₁⟩ := RepPair.exists_stepSum (l := l) (c := c) h
  obtain ⟨Y₂, _, hY₂⟩ := RepPair.exists_stepSum (l := l * k) (c := d) h
  let : NormedAlgebra ℚ π.cartan := NormedAlgebra.restrictScalars ℚ ℂ _
  set F : Finset ℂ := P₂ ∪ (range k).biUnion fun t => P₁.image (· - (t : ℂ) * (l * ħ)) with hF
  have hF₁ : ∀ {z}, z ∉ F → ∀ t ∈ range k, z + (t : ℂ) * (l * ħ) ∉ P₁ := fun {z} hz t ht hm =>
    hz (mem_union_right _ (mem_biUnion.2 ⟨t, ht, mem_image.2 ⟨_, hm, add_sub_cancel_right _ _⟩⟩))
  refine ⟨F, fun z hz => ?_⟩
  set U : Set ℂ := ((F : Finset ℂ) : Set ℂ)ᶜ
  have hU : IsPreconnected U :=
    (F.finite_toSet.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  set o : ℝ := ∑ t ∈ range k, ‖(t : ℂ) * (l * ħ)‖
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ,
      max (max (max r₁ r₂) (max Y₁ Y₂) + o) (o + ∑ p ∈ F, ‖p‖) < ‖z₀‖ :=
    NormedField.exists_lt_norm ℂ _
  simp only [max_lt_iff] at hz₀
  have ho : 0 ≤ o := sum_nonneg fun t _ => norm_nonneg _
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (f := ratExpVal (π.stepLog (l * k) d))
    (g := fun z => ∏ t ∈ range k, ratExpVal (π.stepLog l c) (z + t * (l * ħ)))
    (fun w (hw : w ∈ U) => hP₂ w fun hm => hw (mem_coe.2 (mem_union_left _ hm)))
    (fun w (hw : w ∈ U) => Finset.analyticAt_fun_prod _ fun t ht =>
      (hP₁ _ (hF₁ (fun hm => hw (mem_coe.2 hm)) t ht)).comp_of_eq (f := fun w => w + _)
        (by fun_prop) rfl) hU (z₀ := z₀) ?_ ?_) hz
  · exact fun hmem => absurd
      (single_le_sum (fun q _ => norm_nonneg q) (Finset.mem_coe.1 hmem)) (not_le.2 (by linarith))
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₀.1] with w hw
    have hb : ∀ t ∈ range k, max (max r₁ r₂) (max Y₁ Y₂) < ‖w + (t : ℂ) * (l * ħ)‖ := by
      intro t ht
      have h1 := single_le_sum (f := fun t : ℕ => ‖(t : ℂ) * (l * ħ)‖) (fun _ _ => norm_nonneg _) ht
      have h2 := norm_sub_norm_le w (-((t : ℂ) * (l * ħ)))
      rw [sub_neg_eq_add, norm_neg] at h2
      simp only [o] at hw
      linarith
    simp only [max_lt_iff] at hb
    have hw' : max (max r₁ r₂) (max Y₁ Y₂) < ‖w‖ := by linarith
    simp only [max_lt_iff] at hw'
    rw [hr₂ w hw'.1.2, (hY₂ w hw'.2.2).2.1.tsum_eq, RepPair.stepSum_multiple, NormedSpace.exp_sum]
    refine prod_congr rfl fun t ht => ?_
    rw [hr₁ _ (hb t ht).1.1, (hY₁ _ (hb t ht).2.1).2.1.tsum_eq]

end GTL

namespace Yangian

open GTL

universe u v w

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]
  {l l' : ℕ} {c c' : I → I → LaurentPolynomial ℤ} {ε ε' : Bool}
  {R R' : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- The coefficients of the equation commute with one another. -/
theorem commute_stepOperator [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (z z' : ℂ) :
    Commute (stepOperator C ħ V W l c z) (stepOperator C ħ V W l' c' z') := by
  refine (tensorMatrix V W).injective ?_
  rw [map_mul, map_mul, tensorMatrix_stepOperator, tensorMatrix_stepOperator]
  exact (RepPair.ofModules C ħ V W).cartan_commute _ _

/-- An operator that commutes with all coefficients of the equation commutes with the products. -/
theorem commute_solutionProduct {x : Module.End ℂ (V ⊗[ℂ] W)}
    (h : ∀ z, Commute x (stepOperator C ħ V W l c z)) (s : ℂ) (N : ℕ) :
    Commute x (solutionProduct C ħ V W l c ε s N) := by
  have h' : ∀ z, Commute x (Ring.inverse (stepOperator C ħ V W l c z)) := fun z => by
    by_cases hu : IsUnit (stepOperator C ħ V W l c z)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu, Ring.inverse_unit]
      exact Commute.units_inv_right (hu ▸ h z)
    · rw [Ring.inverse_non_unit _ hu]
      exact Commute.zero_right _
  unfold solutionProduct
  split_ifs <;> refine Commute.list_prod_right _ _ fun y hy => ?_
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
    exact h' _
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hy
    exact h _

/-- **The products for a multiple of `l` are products for `l`.** -/
theorem eventually_solutionProduct_multiple [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hħ : ħ ≠ 0) (hl : 0 < l) (k : ℕ) :
    ∀ᶠ s in codiscrete ℂ, ∀ N,
      solutionProduct C ħ V W (l * k) (fun i j => c i j * CartanDatum.multipleFactor l k) ε s N =
        solutionProduct C ħ V W l c ε s (N * k) := by
  classical
  set d : I → I → LaurentPolynomial ℤ := fun i j => c i j * CartanDatum.multipleFactor l k
  set π := RepPair.ofModules C ħ V W
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨G, hG⟩ := (RepPair.isRationalExp_stepLog h l c).exists_finset_ratExpVal_mul_neg
  obtain ⟨G', hG'⟩ := (RepPair.isRationalExp_stepLog h (l * k) d).exists_finset_ratExpVal_mul_neg
  obtain ⟨F, hF⟩ := RepPair.exists_finset_ratExpVal_multiple (l := l) (c := c) h k
  have hω : (l : ℂ) * ħ ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') hħ
  filter_upwards [Complex.eventually_forall_add_intCast_mul_notMem hω (G ∪ G' ∪ F)] with s hs N
  simp only [mem_union, not_or] at hs
  refine (tensorMatrix V W).injective ?_
  have hlist : ∀ (f : ℕ → Module.End ℂ (V ⊗[ℂ] W)) (g : ℕ → π.cartan) (N : ℕ),
      (∀ n, tensorMatrix V W (f n) = g n) →
      tensorMatrix V W ((List.range N).map f).prod = ((∏ n ∈ range N, g n : π.cartan) :
        Matrix _ _ ℂ) := by
    intro f g N hfg
    induction N with
    | zero => simp
    | succ N ih => simp [List.range_succ, prod_range_succ, ih, hfg]
  have hinv : ∀ (L : ℕ) (e : I → I → LaurentPolynomial ℤ) (z : ℂ),
      ratExpVal (π.stepLog L e) z * ratExpVal (-π.stepLog L e) z = 1 →
      tensorMatrix V W (Ring.inverse (stepOperator C ħ V W L e z)) =
        ((ratExpVal (-π.stepLog L e) z : π.cartan) : Matrix _ _ ℂ) := by
    intro L e z hu
    set A := stepOperator C ħ V W L e z
    set B := (tensorMatrix V W).symm ((ratExpVal (-π.stepLog L e) z : π.cartan) : Matrix _ _ ℂ)
    have h1 : A * B = 1 := (tensorMatrix V W).injective (by
      rw [map_mul, AlgEquiv.apply_symm_apply, tensorMatrix_stepOperator, ← Subalgebra.coe_mul, hu,
        Subalgebra.coe_one, map_one])
    have h2 : B * A = 1 := (tensorMatrix V W).injective (by
      rw [map_mul, AlgEquiv.apply_symm_apply, tensorMatrix_stepOperator, ← Subalgebra.coe_mul,
        mul_comm, hu, Subalgebra.coe_one, map_one])
    rw [show Ring.inverse A = B from Ring.inverse_unit ⟨A, B, h1, h2⟩, AlgEquiv.apply_symm_apply]
  have hgroup : ∀ (g : ℕ → π.cartan) (N : ℕ),
      ∏ n ∈ range N, ∏ t ∈ range k, g (n * k + t) = ∏ m ∈ range (N * k), g m := by
    intro g N
    induction N with
    | zero => simp
    | succ N ih => rw [prod_range_succ, ih, Nat.succ_mul, prod_range_add]
  cases ε with
  | true =>
    simp only [solutionProduct, if_true]
    have hp : ∀ n : ℕ, s + n * ((l * k : ℕ) * ħ) = s + ((n * k : ℕ) : ℤ) * ((l : ℂ) * ħ) :=
      fun n => by push_cast; ring
    have hq : ∀ n : ℕ, s + n * ((l : ℂ) * ħ) = s + ((n : ℤ) : ℂ) * ((l : ℂ) * ħ) :=
      fun n => by push_cast; ring
    rw [hlist _ (fun n => ratExpVal (-π.stepLog (l * k) d) (s + n * ((l * k : ℕ) * ħ))) N
        fun n => hinv _ _ _ (hG' _ (by rw [hp]; exact (hs _).1.2)).2,
      hlist _ (fun n => ratExpVal (-π.stepLog l c) (s + n * (l * ħ))) (N * k)
        fun n => hinv _ _ _ (hG _ (by rw [hq]; exact (hs _).1.1)).2, ← hgroup]
    congr 1
    refine prod_congr rfl fun n _ => ?_
    set z := s + n * ((l * k : ℕ) * ħ) with hz
    have hA := (hG' z (by rw [hz, hp]; exact (hs _).1.2)).2
    have e : ∀ t : ℕ, s + ((n * k + t : ℕ) : ℂ) * (l * ħ) = z + t * (l * ħ) := fun t => by
      simp only [hz]; push_cast; ring
    simp only [e]
    refine left_inv_eq_right_inv (a := ratExpVal (π.stepLog (l * k) d) z)
      ((mul_comm _ _).trans hA) ?_
    rw [hF z (by rw [hz, hp]; exact (hs _).2), ← prod_mul_distrib]
    exact prod_eq_one fun t _ => (hG _ (by rw [← e, hq]; exact (hs _).1.1)).2
  | false =>
    simp only [solutionProduct, Bool.false_eq_true, if_false]
    rw [hlist _ (fun n => ratExpVal (π.stepLog (l * k) d) (s - (n + 1) * ((l * k : ℕ) * ħ))) N
        fun n => tensorMatrix_stepOperator _ _ _ _ _ _ _,
      hlist _ (fun n => ratExpVal (π.stepLog l c) (s - (n + 1) * (l * ħ))) (N * k)
        fun n => tensorMatrix_stepOperator _ _ _ _ _ _ _, ← hgroup]
    congr 1
    refine prod_congr rfl fun n _ => ?_
    rw [hF _ (by
      rw [show s - (n + 1) * ((l * k : ℕ) * ħ) =
        s + ((-(((n + 1) * k : ℕ) : ℤ)) : ℤ) * ((l : ℂ) * ħ) by push_cast; ring]
      exact (hs _).2), ← prod_range_reflect]
    refine prod_congr rfl fun t ht => congrArg _ ?_
    rw [Nat.cast_sub (show t ≤ k - 1 by rw [mem_range] at ht; omega),
      Nat.cast_sub (show 1 ≤ k by rw [mem_range] at ht; omega)]
    push_cast
    ring

variable [DecidableEq I]

namespace IsCommutativeRMatrix

/-- **The R-matrices are unique outside a discrete set.** -/
theorem eventually_eq (h : IsCommutativeRMatrix C ħ l c ε R)
    (h' : IsCommutativeRMatrix C ħ l c ε R') : ∀ᶠ s in codiscrete ℂ, R s = R' s := by
  filter_upwards [h.tendsto_product, h'.tendsto_product] with s hs hs'
  exact LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ =>
    tendsto_nhds_unique (hs φ t) (hs' φ t)

/-- **The same R-matrix serves a multiple of `l`.** -/
theorem of_multiple (h : IsCommutativeRMatrix C ħ l c ε R) {k : ℕ} (hk : 0 < k) :
    IsCommutativeRMatrix C ħ (l * k) (fun i j => c i j * CartanDatum.multipleFactor l k) ε R := by
  have := h.finiteDimensional.1
  have := h.finiteDimensional.2
  refine ⟨h.isTCartanInverse.mul_multiple hk, h.finiteDimensional, h.parameter_ne_zero,
    h.meromorphic, ?_⟩
  filter_upwards [h.tendsto_product, eventually_solutionProduct_multiple (C := C) (V := V) (W := W)
    (c := c) (ε := ε) h.parameter_ne_zero h.isTCartanInverse.1 k] with s hs he φ t
  simp only [he]
  exact (hs φ t).comp (tendsto_id.atTop_mul_const' hk)

/-- **The pair `(l, c)` does not matter.** -/
theorem eventually_eq_of_two_inverses (h : IsCommutativeRMatrix C ħ l c ε R)
    (h' : IsCommutativeRMatrix C ħ l' c' ε R') : ∀ᶠ s in codiscrete ℂ, R s = R' s := by
  have h₁ := h.of_multiple h'.isTCartanInverse.1
  have h₂ := h'.of_multiple h.isTCartanInverse.1
  have hu := h₂.isTCartanInverse
  rw [mul_comm l' l] at h₂ hu
  rw [hu.numerator_unique h₁.isTCartanInverse] at h₂
  exact h₁.eventually_eq h₂

/-- **The difference equation** `R(s + lħ) = A(s) R(s)`. -/
theorem eventually_add_step (h : IsCommutativeRMatrix C ħ l c ε R) :
    ∀ᶠ s in codiscrete ℂ, R (s + l * ħ) = stepOperator C ħ V W l c s * R s := by
  have := h.finiteDimensional.1
  have := h.finiteDimensional.2
  set π := RepPair.ofModules C ħ V W
  obtain ⟨P, K, hP⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨G, hG⟩ := (RepPair.isRationalExp_stepLog hP l c).exists_finset_ratExpVal_mul_neg
  have hω : (l : ℂ) * ħ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h.isTCartanInverse.1.ne') h.parameter_ne_zero
  filter_upwards [h.tendsto_product, Complex.eventually_codiscrete_add h.tendsto_product (l * ħ),
    Complex.eventually_forall_add_intCast_mul_notMem hω G] with s hs hs' hG'
  set A := stepOperator C ħ V W l c s
  refine LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => ?_
  rw [Module.End.mul_apply]
  cases ε with
  | false =>
    refine tendsto_nhds_unique ((hs' φ t).comp (tendsto_add_atTop_nat 1))
      ((hs (φ ∘ₗ A) t).congr fun N => ?_)
    simp only [Function.comp_apply, LinearMap.comp_apply, solutionProduct, Bool.false_eq_true,
      if_false, List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
    rw [show s + l * ħ - (((0 : ℕ) : ℂ) + 1) * (l * ħ) = s by simp, Module.End.mul_apply]
    congr 4
    refine List.map_congr_left fun n _ => ?_
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  | true =>
    have hu : IsUnit A := by
      have e := (hG s (by simpa using hG' 0)).2
      have hunit : IsUnit (tensorMatrix V W A) := by
        rw [tensorMatrix_stepOperator]
        exact (IsUnit.of_mul_eq_one _ e).map π.cartan.val
      simpa using hunit.map (tensorMatrix V W).symm
    have key : ∀ ψ : Module.Dual ℂ (V ⊗[ℂ] W),
        ψ (R s t) = ψ (Ring.inverse A (R (s + l * ħ) t)) := by
      intro ψ
      refine tendsto_nhds_unique ((hs ψ t).comp (tendsto_add_atTop_nat 1))
        ((hs' (ψ ∘ₗ Ring.inverse A) t).congr fun N => ?_)
      simp only [Function.comp_apply, LinearMap.comp_apply, solutionProduct, if_true,
        List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons]
      rw [show s + ((0 : ℕ) : ℂ) * (l * ħ) = s by simp, Module.End.mul_apply]
      congr 4
      refine List.map_congr_left fun n _ => ?_
      simp only [Function.comp_apply]
      congr 2
      push_cast
      ring
    have e := key (φ ∘ₗ A)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Module.End.mul_apply A (Ring.inverse A),
      Ring.mul_inverse_cancel _ hu] at e
    exact e.symm

/-- **All the R-matrices commute with one another.** -/
theorem eventually_commute (h : IsCommutativeRMatrix C ħ l c ε R)
    (h' : IsCommutativeRMatrix C ħ l' c' ε' R') :
    ∀ᶠ s in codiscrete ℂ, ∀ᶠ s' in codiscrete ℂ, Commute (R s) (R' s') := by
  have := h.finiteDimensional.1
  have := h.finiteDimensional.2
  filter_upwards [h.tendsto_product] with s hs
  filter_upwards [h'.tendsto_product] with s' hs'
  have hP : ∀ N M, Commute (solutionProduct C ħ V W l c ε s N)
      (solutionProduct C ħ V W l' c' ε' s' M) := fun N M =>
    commute_solutionProduct (fun z =>
      (commute_solutionProduct (fun z' => commute_stepOperator z z') s N).symm) s' M
  have h1 : ∀ N, Commute (solutionProduct C ħ V W l c ε s N) (R' s') := fun N =>
    LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => by
      rw [Module.End.mul_apply, Module.End.mul_apply]
      refine tendsto_nhds_unique (hs' (φ ∘ₗ solutionProduct C ħ V W l c ε s N) t) ?_
      refine (hs' φ (solutionProduct C ħ V W l c ε s N t)).congr fun M => ?_
      rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, (hP N M).eq]
  refine LinearMap.ext fun t => Module.eval_apply_injective ℂ <| LinearMap.ext fun φ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply]
  refine tendsto_nhds_unique (hs φ (R' s' t)) ((hs (φ ∘ₗ R' s') t).congr fun N => ?_)
  rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, (h1 N).eq]

end IsCommutativeRMatrix

end Yangian

namespace GTL

open Yangian

universe u v w

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

/-- **The R-matrix tends to `1` along the orbits of its step.** -/
theorem eventually_tendsto_one_rMatrixOp {σ : Bool} (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ, ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
      Tendsto (fun N : ℕ => φ (rMatrixOp C ħ V W l c σ (s + N * stepShift ħ l σ) t)) atTop
        (𝓝 (φ t)) := by
  set π := RepPair.ofModules C ħ V W
  have : CompleteSpace π.cartan := FiniteDimensional.complete ℂ _
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  filter_upwards [stepSet_mem_codiscrete hω F] with s hs φ t
  set Φ := π.rMatrix l c σ with hΦ
  set p : ℕ → π.cartan := fun N => ∏ n ∈ range N, π.step l c σ (s + n * stepShift ħ l σ)
  have hu : IsUnit (Φ s) := hF.isUnit_stepSolution hω hs
  have hp : Tendsto p atTop (𝓝 (Φ s)) := hF.tendsto_stepSolution hω hs
  have hlim : Tendsto (fun N : ℕ => Φ (s + N * stepShift ħ l σ)) atTop (𝓝 1) := by
    obtain ⟨u, hu'⟩ := hu
    have hinv : Tendsto (fun N => Ring.inverse (p N) * Φ s) atTop (𝓝 1) := by
      have := (((NormedRing.inverse_continuousAt u).tendsto.comp (hu' ▸ hp)).mul
        (tendsto_const_nhds (x := Φ s)))
      rw [Ring.inverse_unit, ← hu', Units.inv_mul] at this
      exact hu' ▸ this
    refine hinv.congr' (Eventually.of_forall fun N => ?_)
    have hpu : IsUnit (p N) := IsUnit.prod_iff.2 fun n _ => hF.isUnit _ (hs n)
    have e : Φ s = p N * Φ (s + N * stepShift ħ l σ) := (hF.stepSolution_eq_prod_mul hω hs N).2
    rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ hpu, one_mul]
  have := RepPair.tendsto_linearMap (π := π)
    ((φ ∘ₗ LinearMap.applyₗ t) ∘ₗ (tensorMatrix V W).symm.toLinearMap) hlim
  simpa [rMatrixOp, hΦ, π] using this

end GTL

end QuantumGroup

end
