/-
The coefficient of the difference equation of the Yangian R-matrices by contour integrals.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.StepOperator
import Canon.Lemmas.QuantumGroup.Yangian.CanonicalSolution
import Canon.Lemmas.QuantumGroup.Yangian.ContourStep.Logarithm

/-!
# The operator `A(s)` as an exponential of contour integrals

Gautam and Toledano Laredo define the coefficient `A(s)` of the difference equation of the
commutative R-matrices by the integrals of `t_i'(v) ⊗ t_j(v + s + (l + r) ħ / 2)` along a contour
round the poles of the first module, `t_i` being the logarithm of `ξ_i` on the cut plane.  This is
the rational function `QuantumGroup.Yangian.stepOperator`.

## Main results

* `QuantumGroup.Yangian.ContourStep.eventually_toMatrix_stepOperator_eq_exp`: for large `s`.
* `QuantumGroup.Yangian.ContourStep.toMatrix_stepOperator_eq_exp`
-/

noncomputable section

open Filter Topology Finset Matrix LinearMap Bornology Checks.PathResidues
open QuantumGroup.GTL QuantumGroup.QuantumAffine.ContourStep FurtherNotions.AbelianQKZ
open scoped TensorProduct Kronecker Matrix.Norms.Operator

namespace QuantumGroup.Yangian.ContourStep

universe u v w

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W]
  {m : Type*} [Fintype m] [DecidableEq m] (bV : Module.Basis m ℂ V)
  {n : Type*} [Fintype n] [DecidableEq n] (bW : Module.Basis n ℂ W)

/-- Maps of algebras from the Cartan subalgebra of a pair respect exponentials. -/
private theorem map_exp_cartan {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [FiniteDimensional ℂ R] {π : RepPair C ħ R} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (φ : π.cartan →ₐ[ℂ] A) (x : π.cartan) : φ (NormedSpace.exp x) = NormedSpace.exp (φ x) := by
  let : NormedAlgebra ℚ π.cartan := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp φ (LinearMap.continuous_of_finiteDimensional φ.toLinearMap) x

section Pair

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The logarithms of the first module act on the first factor. -/
theorem pairHom_log_true (i : I) (p : ℕ) :
    pairHom C ħ V W ((RepPair.ofModules C ħ V W).log true i p) =
      TensorProduct.map (xiLogOp C ħ V i p) LinearMap.id := by
  refine (map_logCoeff (pairHom C ħ V W) _ _).trans ?_
  rw [xiLogOp_eq]
  refine Eq.trans ?_ (map_logCoeff (Module.End.rTensorAlgHom ℂ V W) _ _).symm
  simp only [map_unitSeries, pairHom_xi_true]
  rfl

/-- The logarithms of the second module act on the second factor. -/
theorem pairHom_log_false (i : I) (p : ℕ) :
    pairHom C ħ V W ((RepPair.ofModules C ħ V W).log false i p) =
      TensorProduct.map LinearMap.id (xiLogOp C ħ W i p) := by
  refine (map_logCoeff (pairHom C ħ V W) _ _).trans ?_
  rw [xiLogOp_eq]
  refine Eq.trans ?_ (map_logCoeff (Module.End.lTensorAlgHom ℂ W V) _ _).symm
  simp only [map_unitSeries, pairHom_xi_false]
  rfl

end Pair

/-- The translations of the plane move everything far out. -/
private theorem tendsto_add_cocompact (δ : ℂ) :
    Tendsto (fun s : ℂ => s + δ) (cocompact ℂ) (cocompact ℂ) :=
  (Homeomorph.addRight δ).isClosedEmbedding.tendsto_cocompact

variable [Fintype I]

variable (C ħ) in
/-- The pairing of the series of `log ξ_i(u)` and `log ξ_j(u)`, entry by entry. -/
def pairMatrix (i j : I) (y : ℂ) : Matrix (m × n) (m × n) ℂ :=
  .of fun s t => pairValue (fun p => toMatrix bV bV (xiLogOp C ħ V i p) s.1 t.1)
    (fun q => toMatrix bW bW (xiLogOp C ħ W j q) s.2 t.2) y

/-- The pairing of two logarithms in the Cartan subalgebra, entry by entry. -/
theorem eventually_toMatrix_pairValue [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (i j : I) :
    ∀ᶠ y in cocompact ℂ,
      toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (pairHom C ħ V W (pairValue
        ((RepPair.ofModules C ħ V W).log true i) ((RepPair.ofModules C ħ V W).log false j) y)) =
          pairMatrix C ħ bV bW i j y := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨r, D, hr, ht⟩ := RepPair.exists_log_bound h
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (4 * r)] with y hy
  ext s t
  obtain ⟨L, hL⟩ := exists_clm_eq_coeff (pairHom C ħ V W)
    ((bV.tensorProduct bW).coord s) (bV.tensorProduct bW t)
  have hL' (a) : toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW)
      (pairHom C ħ V W a) s t = L a := (toMatrix_apply ..).trans (hL a).symm
  rw [hL']
  refine ((hasSum_pairValue hr.le (ht true i) (ht false j) hy).mapL L).tsum_eq.symm.trans
    (tsum_congr fun x => ?_)
  rw [map_smul, map_smul, ← hL', map_mul, pairHom_log_true, pairHom_log_false,
    Module.End.mul_eq_comp, ← TensorProduct.map_comp, TensorProduct.toMatrix_map]
  rfl

/-- **The operator `A(s)` for large `s`** is the exponential of the sum of the pairings. -/
theorem eventually_toMatrix_stepOperator (l : ℕ) (c : I → I → LaurentPolynomial ℤ) :
    ∀ᶠ s in cocompact ℂ,
      toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (stepOperator C ħ V W l c s) =
        NormedSpace.exp (∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
          pairMatrix C ħ bV bW i j (s + ((l : ℂ) + r) * ħ / 2)) := by
  have : FiniteDimensional ℂ V := bV.finiteDimensional_of_finite
  have : FiniteDimensional ℂ W := bW.finiteDimensional_of_finite
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨Y, B, hY⟩ := RepPair.exists_stepSum (l := l) (c := c) h
  obtain ⟨r, hr⟩ := (RepPair.isRationalExp_stepLog h l c).ratExpVal_eq_exp
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (max Y r),
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_all_finset (c i j).coeff.support).2 fun r _ =>
        (tendsto_add_cocompact (((l : ℂ) + r) * ħ / 2)).eventually
          (eventually_toMatrix_pairValue (C := C) (ħ := ħ) bV bW i j)] with s hs hs'
  rw [← pairHom_ratExpVal, hr s ((le_max_right Y r).trans_lt hs),
    (hY s ((le_max_left Y r).trans_lt hs)).2.1.tsum_eq]
  refine (map_exp_cartan ((toMatrixAlgEquiv (bV.tensorProduct bW)).toAlgHom.comp
    (pairHom C ħ V W)) _).trans (congrArg _ ?_)
  simp only [RepPair.stepSum, map_sum, map_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r hr =>
    congrArg _ (hs' i j r hr)

variable {ι : Type*} [Fintype ι] {a : ι → ℂ} {γ : ∀ k, Path (a k) (a k)} {B : Set ℂ}

/-- **A summand of the exponent for large `y`.** -/
theorem eventually_contourIntegral (hħ : ħ ≠ 0) (hγ : Encloses γ (poleSet C ħ V) B)
    {T : ℂ → Matrix n n ℂ} (i j : I) (hT0 : Tendsto T (cocompact ℂ) (𝓝 0))
    (hT : ∀ᶠ u in cocompact ℂ, NormedSpace.exp (T u) = toMatrix bW bW (xiField C ħ W j u)) :
    ∀ᶠ y in cocompact ℂ, contourIntegral γ
      (fun v => matrixLogDeriv (fun v => toMatrix bV bV (xiField C ħ V i v)) v ⊗ₖ T (v + y)) =
        -pairMatrix C ħ bV bW i j y := by
  have : FiniteDimensional ℂ V := bV.finiteDimensional_of_finite
  obtain ⟨r₁, D₁, hr₁, ht₁, h₁⟩ := exists_exp_xiLogValue (C := C) (ħ := ħ) bV
  obtain ⟨r₂, D₂, hr₂, ht₂, h₂⟩ := exists_exp_xiLogValue (C := C) (ħ := ħ) bW
  have hle {r r' D D' : ℝ} (hr : 0 < r) {x : ℝ} {q : ℕ} (hD : 0 ≤ D) (hrr : r ≤ r') (hDD : D ≤ D')
      (h : x ≤ D * r ^ q) : x ≤ D' * r' ^ q :=
    h.trans (mul_le_mul hDD (pow_le_pow_left₀ hr.le hrr q) (pow_nonneg hr.le q) (hD.trans hDD))
  have hTe := eventuallyEq_of_exp hT0 (tendsto_xiLogValue (C := C) (ħ := ħ) bW j) (by
    filter_upwards [hT, tendsto_norm_cocompact_atTop.eventually_gt_atTop r₂] with u hu hu'
    exact hu.trans (h₂ j u hu').1.symm)
  have hsum (s t : m × n) := eventually_sum_curveIntegral_mul_logVal hγ finite_poleSet subset_rfl
    (fun z hz => (analyticAt_logDeriv bV hħ i hz s.1 t.1).differentiableAt)
    (fun z _ => meromorphicAt_logDeriv bV i z s.1 t.1) (R := r₁)
    (t := fun p => toMatrix bV bV (xiLogOp C ħ V i p) s.1 t.1)
    (t' := fun q => toMatrix bW bW (xiLogOp C ħ W j q) s.2 t.2)
    (fun z hz => ⟨hasDerivAt_entry (h₁ i z hz).2 s.1 t.1, hasSum_logVal hr₁.le (ht₁ i s.1 t.1) hz⟩)
    (lt_max_of_lt_left hr₁)
    (fun q => hle hr₁ (nonneg_of_norm_le_mul_pow (ht₁ i s.1 t.1)) (le_max_left r₁ r₂)
      (le_max_left D₁ D₂) (ht₁ i s.1 t.1 q))
    (fun q => hle hr₂ (nonneg_of_norm_le_mul_pow (ht₂ j s.2 t.2)) (le_max_right r₁ r₂)
      (le_max_right D₁ D₂) (ht₂ j s.2 t.2 q))
  filter_upwards [eventually_forall_path (γ := γ) hTe,
    eventually_all.2 fun s => eventually_all.2 fun t => hsum s t] with y hy hy'
  ext s t
  rw [Matrix.neg_apply, pairMatrix, of_apply, ← hy' s t, contourIntegral, of_apply]
  refine congrArg _ (sum_congr rfl fun k _ => curveIntegral_congr fun u => ?_)
  rw [kroneckerMap_apply, hy k u]
  rfl

/-- **The operator `A(s)` of Gautam and Toledano Laredo for large `s`**: the exponential of the
integrals of `t_i'(v) ⊗ t_j(v + s + (l + r) ħ / 2)`, where `t_j` is the logarithm of `ξ_j` near
infinity that vanishes there, along any closed curves that enclose the poles of the first module. -/
theorem eventually_toMatrix_stepOperator_eq_exp (hħ : ħ ≠ 0) (l : ℕ)
    (c : I → I → LaurentPolynomial ℤ) (hγ : Encloses γ (poleSet C ħ V) B)
    {T : I → ℂ → Matrix n n ℂ} (hT0 : ∀ j, Tendsto (T j) (cocompact ℂ) (𝓝 0))
    (hT : ∀ j, ∀ᶠ u in cocompact ℂ,
      NormedSpace.exp (T j u) = toMatrix bW bW (xiField C ħ W j u)) :
    ∀ᶠ s in cocompact ℂ,
      toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (stepOperator C ħ V W l c s) =
        NormedSpace.exp (-∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
          contourIntegral γ fun v =>
            matrixLogDeriv (fun v => toMatrix bV bV (xiField C ħ V i v)) v ⊗ₖ
              T j (v + s + ((l : ℂ) + r) * ħ / 2)) := by
  filter_upwards [eventually_toMatrix_stepOperator (C := C) (ħ := ħ) bV bW l c,
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_all_finset (c i j).coeff.support).2 fun r _ =>
        (tendsto_add_cocompact (((l : ℂ) + r) * ħ / 2)).eventually
          (eventually_contourIntegral bV bW hħ hγ i j (hT0 j) (hT j))] with s hs hs'
  rw [hs]
  congr 1
  simp only [← sum_neg_distrib, add_assoc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r hr => ?_
  rw [hs' i j r hr, smul_neg, neg_neg]

/-- The operator as one plus the value of a rational series of matrices. -/
theorem exists_toMatrix_stepOperator_eq (l : ℕ) (c : I → I → LaurentPolynomial ℤ) :
    ∃ S : ℕ → Matrix (m × n) (m × n) ℂ,
      (∃ g : Polynomial ℂ, g ≠ 0 ∧ LinearRecurrence.IsGeneratingPoly g S) ∧ ∀ s,
        toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (stepOperator C ħ V W l c s) =
          1 + RationalSeries.value S s := by
  have : FiniteDimensional ℂ V := bV.finiteDimensional_of_finite
  have : FiniteDimensional ℂ W := bW.finiteDimensional_of_finite
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  obtain ⟨g, hg, hgS⟩ := RepPair.isRationalExp_stepLog h l c
  set φ := (toMatrixAlgEquiv (bV.tensorProduct bW)).toAlgHom.comp (pairHom C ħ V W)
  have hφ : Function.Injective φ.toLinearMap :=
    (toMatrixAlgEquiv (bV.tensorProduct bW)).injective.comp
      ((tensorMatrix V W).symm.injective.comp Subtype.val_injective)
  refine ⟨_, ⟨g, hg, (isGeneratingPoly_map_iff hφ g _).2 hgS⟩, fun s => ?_⟩
  rw [← pairHom_ratExpVal, value_map_of_injective φ.toLinearMap hφ]
  exact (map_add φ 1 _).trans (congrArg (· + _) (map_one φ))

omit [Fintype I] in
/-- A summand of the exponent is analytic in `s` if the logarithm is analytic along the curves. -/
theorem analyticAt_contourIntegral (hħ : ħ ≠ 0) (hγ : Encloses γ (poleSet C ħ V) B) (i : I)
    {T : ℂ → Matrix n n ℂ} {δ s : ℂ}
    (hT : ∀ k u s' t', AnalyticAt ℂ (fun u => T u s' t') (γ k u + s + δ)) :
    AnalyticAt ℂ (fun s => contourIntegral γ fun v =>
      matrixLogDeriv (fun v => toMatrix bV bV (xiField C ħ V i v)) v ⊗ₖ T (v + s + δ)) s := by
  refine analyticAt_of_entries fun s' t' => ?_
  simp only [contourIntegral, of_apply, kroneckerMap_apply]
  refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun k _ => ?_)
  refine analyticAt_curveIntegral_prod (hγ.isContour k)
    (f := fun v => matrixLogDeriv (fun v => toMatrix bV bV (xiField C ħ V i v)) v s'.1 t'.1)
    (G := fun p => T (p.2 + p.1 + δ) s'.2 t'.2) (fun u => (analyticAt_logDeriv bV hħ i
      (fun h => hγ.notMem k u (.inl h)) s'.1 t'.1).continuousAt) fun u => ?_
  exact (hT k u s'.2 t'.2).comp_of_eq (f := fun p : ℂ × ℂ => p.2 + p.1 + δ)
    ((analyticAt_snd.fun_add analyticAt_fst).fun_add analyticAt_const) rfl

/-- **The operator `A(s)` of Gautam and Toledano Laredo**: the exponential of the integrals of
`t_i'(v) ⊗ t_j(v + s + (l + r) ħ / 2)`, where `t_j` is the logarithm of `ξ_j` on the cut plane. -/
theorem toMatrix_stepOperator_eq_exp (hħ : ħ ≠ 0) (l : ℕ) (c : I → I → LaurentPolynomial ℤ)
    (hγ : Encloses γ (poleSet C ħ V) B) {T : I → ℂ → Matrix n n ℂ}
    (hT : ∀ j, IsCutLogarithm (unitPoles C ħ W j)
      (fun u => toMatrix bW bW (xiField C ħ W j u)) (T j))
    {U : Set ℂ} (hU : IsPreconnected U) (hU' : ¬ IsBounded U)
    (hUT : ∀ s ∈ U, ∀ i j, ∀ r ∈ (c i j).coeff.support, ∀ k u,
      γ k u + s + ((l : ℂ) + r) * ħ / 2 ∉ cutSet (unitPoles C ħ W j)) {s : ℂ} (hs : s ∈ U) :
    toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (stepOperator C ħ V W l c s) =
      NormedSpace.exp (-∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
        contourIntegral γ fun v =>
          matrixLogDeriv (fun v => toMatrix bV bV (xiField C ħ V i v)) v ⊗ₖ
            T j (v + s + ((l : ℂ) + r) * ħ / 2)) := by
  have : FiniteDimensional ℂ W := bW.finiteDimensional_of_finite
  obtain ⟨S, hS, hSs⟩ := exists_toMatrix_stepOperator_eq (C := C) (ħ := ħ) bV bW l c
  have h0 := eventually_toMatrix_stepOperator_eq_exp bV bW hħ l c hγ
    (fun j => (hT j).tendsto_zero) fun j =>
      (eventually_notMem_cutSet (finite_poleSet.subset (unitPoles_subset j))).mono (hT j).exp_eq
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_mem_eventually_nhds hU' h0
  have key := notMem_poles_and_value_eq_of_isPreconnected hS hU (f := fun s =>
    NormedSpace.exp (-∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
      contourIntegral γ fun v => matrixLogDeriv (fun v => toMatrix bV bV (xiField C ħ V i v)) v ⊗ₖ
        T j (v + s + ((l : ℂ) + r) * ħ / 2)) - 1) (fun z hz => ?_) hz₀
    (nhdsWithin_le_nhds (hz₀'.mono fun z hz => ?_)) hs
  · rw [hSs, key.2, add_sub_cancel]
  · refine AnalyticAt.fun_sub ((NormedSpace.exp_analytic _).comp ?_) analyticAt_const
    exact (Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun r hr => AnalyticAt.fun_const_smul
        (analyticAt_contourIntegral bV hħ hγ i fun k u => (hT j).analyticAt _
          (hUT z hz i j r hr k u))).fun_neg
  · exact eq_sub_of_add_eq' ((hSs z).symm.trans hz)

end QuantumGroup.Yangian.ContourStep
