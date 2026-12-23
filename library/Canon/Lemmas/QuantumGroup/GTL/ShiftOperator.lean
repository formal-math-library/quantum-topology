/-
The action of the quantum loop algebra through logarithms and shift operators.
-/
import Canon.Lemmas.Analysis.RationalSeriesResolvent
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopLog
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent

/-!
# The action through logarithms and shift operators

On a finite-dimensional module over the Yangian let `σ^±_i` be the operator that moves `x^±_{i,r}`
to `x^±_{i,r+1}`, on the span of the `x^±_{i,r}`, and let `log ξ_i(u) = ∑ p, t_{i,p} u^(-p-1)`.
The action of the quantum loop algebra given by monodromies and contour integrals is
`K_i = exp(πiħ ξ_{i,0})`, `(q_i - q_i⁻¹) H_{i,n} = 2πi ∑ p, t_{i,p} (2πin)^p / p!` and
`X^±_{i,k} = c^±_i ħ exp(2πik σ^±_i) g^±_i(σ^±_i) x^±_{i,0}`, the last in the holomorphic functional
calculus.

## Main results

* `QuantumGroup.Yangian.isGTLAction_iff_shiftOp`
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.Yangian

open GTL RationalSeries

universe u v w

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)
  (V : Type v) [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]

/-- There is an operator `x^±_{i,r} ↦ x^±_{i,r+1}`. -/
theorem exists_shiftOp (s : Bool) (i : I) :
    ∃ σ : Module.End ℂ (Submodule.span ℂ (Set.range (xOp C ħ V s i))),
      ∀ r, σ (spanTerm (xOp C ħ V s i) r) = spanTerm (xOp C ħ V s i) (r + 1) := by
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  set a : ℂ := sgn s * (2 * C.d i)
  have ha : a ≠ 0 := mul_ne_zero (by cases s <;> simp [sgn])
    (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne'))
  set D : Module.End ℂ (Module.End ℂ V) :=
    a⁻¹ • (LinearMap.mulLeft ℂ (shiftElt ρ i) - LinearMap.mulRight ℂ (shiftElt ρ i))
  have hD : ∀ r, D (xOp C ħ V s i r) = xOp C ħ V s i (r + 1) := fun r => by
    have := shiftElt_commutator ρ s i r
    change a⁻¹ • (shiftElt ρ i * xSeq ρ s i r - xSeq ρ s i r * shiftElt ρ i) = _
    rw [this, inv_smul_smul₀ ha]
    rfl
  refine ⟨D.restrict fun x hx => ?_, fun r => Subtype.ext (hD r)⟩
  refine Submodule.span_induction (p := fun x _ => D x ∈ _) ?_ (by simp) (fun x y _ _ hx hy => ?_)
    (fun b x _ hx => ?_) hx
  · rintro _ ⟨r, rfl⟩
    rw [hD]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [map_add]
    exact Submodule.add_mem _ hx hy
  · rw [map_smul]
    exact Submodule.smul_mem _ _ hx

/-- The shift operator `σ^±_i`, on the span of the operators `x^±_{i,r}`: it sends `x^±_{i,r}` to
`x^±_{i,r+1}`. -/
def shiftOp (s : Bool) (i : I) : Module.End ℂ (Submodule.span ℂ (Set.range (xOp C ħ V s i))) :=
  (exists_shiftOp C ħ V s i).choose

/-- The values of the shift operator. -/
@[simp]
theorem shiftOp_spanTerm (s : Bool) (i : I) (r : ℕ) :
    shiftOp C ħ V s i (spanTerm (xOp C ħ V s i) r) = spanTerm (xOp C ħ V s i) (r + 1) :=
  (exists_shiftOp C ħ V s i).choose_spec r

/-- The operators `g u` are `g^±_i(u)`, the product of the `ξ_i(u ± n)`, `n ≥ 1`, regularised by the
factors `exp(∓ ħ ξ_{i,0} / n)` and `exp(± γ ħ ξ_{i,0})`, where no `ξ_i(u ± n)` has a pole. -/
def IsRegularizedProduct (s : Bool) (i : I) (g : ℂ → Module.End ℂ V) : Prop :=
  ∀ u : ℂ, (∀ n : ℕ, u + sgn s * (n + 1) ∉ xiPoles C ħ V i) →
    ∀ (m : ℂ) (v : V), xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v → ∀ φ : Module.Dual ℂ V,
      Tendsto (fun N : ℕ => Complex.exp (sgn s * (ħ * C.d i * m) *
          ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) *
        φ (shiftedProduct C ħ V i u (sgn s) N v)) atTop (𝓝 (φ (g u v)))

variable {V} in
/-- The operator `T` is `F(σ) x` in the **holomorphic functional calculus** of an operator `σ` on a
space of operators: the sum over the spectrum of `σ` of the integrals of `F(z) (z - σ)⁻¹ x / (2πi)`
over small circles. -/
def IsCalculusValue {E : Submodule ℂ (Module.End ℂ V)} (σ : Module.End ℂ E)
    (F : ℂ → Module.End ℂ V) (x : E) (T : Module.End ℂ V) : Prop :=
  ∀ (v : V) (φ : Module.Dual ℂ V), ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (T v) =
    ∑ᶠ p ∈ spectrum ℂ σ, (2 * π * Complex.I)⁻¹ *
      ∮ z in C(p, ε), φ (F z ((_root_.resolvent σ z x : Module.End ℂ V) v))

variable {C ħ V} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ} {π' : A →ₐ[ℂ] Module.End ℂ V}

/-- The regularised products, through a representation above the module. -/
theorem tendsto_shiftedProduct [CompleteSpace A] (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (s : Bool) (i : I) {m : ℂ} {v : V}
    (hv : xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v) (φ : Module.Dual ℂ V) {u : ℂ}
    (hu : u ∈ regSet (sgn s) (P i)) :
    Tendsto (fun N : ℕ => Complex.exp (sgn s * (ħ * C.d i * m) *
        ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) *
      φ (shiftedProduct C ħ V i u (sgn s) N v)) atTop
        (𝓝 (φ (π' (gCartan ρ P K (sgn s) i u : A) v))) := by
  set η := sgn s
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  refine Tendsto.congr (fun N => ?_) ((Λ.continuous.tendsto _).comp
    (((incl ρ).continuous.tendsto _).comp
      ((h.isRegular_xiCartan i).tendsto_regProd (sgn_eq_one_or s) hu)))
  set a := η * ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))
  set Q : cartan ρ := ∏ n ∈ range N, xiCartan ρ P K i (u + η * (n + 1))
  have hQ : shiftedProduct C ħ V i u η N = π' (Q : A) := by
    rw [shiftedProduct, show Q = ((List.range N).map fun n : ℕ =>
        xiCartan ρ P K i (u + η * (n + 1))).prod by
          simp only [Q]
          rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range],
      SubmonoidClass.coe_list_prod, map_list_prod, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun n _ => ?_)
    simp only [Function.comp_apply, coe_xiCartan]
    exact h.xiField_eq hπ i (hu n)
  have hexp : ((NormedSpace.exp (a • xiResidue ρ i) : cartan ρ) : A) =
      NormedSpace.exp (a • ħ • xiSeq ρ i 0) := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
    let := NormedAlgebra.restrictScalars ℚ ℂ A
    exact NormedSpace.map_exp (cartan ρ).val continuous_subtype_val (a • xiResidue ρ i)
  have hw : π' (a • ħ • xiSeq ρ i 0) v = (a * ħ * (C.d i * m)) • v := by
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, xiSeq, hπ]
    change a • ħ • xi C ħ i 0 • v = _
    rw [hv, smul_smul, smul_smul, mul_assoc]
  have key := apply_exp_of_eigen (π' := π') _ hw (φ ∘ₗ π' (Q : A))
  simp only [Function.comp_apply, Λ, incl_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_comp, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]
  rw [regPartial_of_sign (sgn_eq_one_or s), mul_comm (NormedSpace.exp _), MulMemClass.coe_mul,
    map_mul, Module.End.mul_apply, hexp, hQ]
  refine key.trans ?_
  rw [LinearMap.comp_apply]
  congr 2
  simp only [a]
  ring

/-- Operators that agree on the weight vectors are equal. -/
theorem eq_of_weight [FiniteDimensional ℂ V] (i : I) {S T : Module.End ℂ V}
    (h : ∀ (m : ℂ) (v : V), xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v → S v = T v) : S = T := by
  refine LinearMap.ext fun v => ?_
  have hle : ⨆ μ : I → ℤ, weightSpace C ħ V (fun i => (μ i : ℂ)) ≤ LinearMap.eqLocus S T :=
    iSup_le fun μ v hv => h _ v ((mem_weightSpace_iff C ħ).1 hv i)
  exact hle (iSup_weightSpace_eq_top C ħ V ▸ Submodule.mem_top)

/-- **The loop currents in the functional calculus of the shift operator.** -/
theorem isCalculusValue_loopX [CompleteSpace A] [FiniteDimensional ℂ V] (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (c : Bool → I → ℂ) (s : Bool) (k : ℤ)
    {g : ℂ → Module.End ℂ V} (hg : IsRegularizedProduct C ħ V s i g) :
    IsCalculusValue (shiftOp C ħ V s i)
      (fun z => (c s i * ħ * Complex.exp (2 * π * Complex.I * k * z)) • g z)
      (spanTerm (xOp C ħ V s i) 0) (π' (loopX ρ P K c s i k)) := by
  classical
  intro v φ
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  have had : IsAdapted (xOp C ħ V s i) (P i) K := by
    rw [show xOp C ħ V s i = fun r => π'.toLinearMap (xSeq ρ s i r) from
      funext fun r => (hπ _).symm]
    exact (h s i).map _
  have hξ : xiPoles C ħ V i ⊆ P i := by
    rw [xiPoles, show (fun r => ħ • xiOp C ħ V i r) =
      fun r => (ħ • π'.toLinearMap) (xiSeq ρ i r) from funext fun r => congrArg _ (hπ _).symm]
    exact ((h.xiSeq_adapted i).map _).poles_subset
  have hpart : ∀ p l, part (xOp C ħ V s i) (P i) K p l = π' (xPart ρ P K s i p l) := fun p l => by
    rw [show xOp C ħ V s i = fun r => π'.toLinearMap (xSeq ρ s i r) from
      funext fun r => (hπ _).symm]
    exact (map_part π'.toLinearMap p l).symm
  set S := (P i).filter fun p => p ∈ poles (xOp C ħ V s i)
  have hS : spectrum ℂ (shiftOp C ħ V s i) = (S : Set ℂ) := by
    rw [← poles_eq_spectrum (shiftOp_spanTerm C ħ V s i)]
    ext p
    simpa [S] using fun hp => had.poles_subset hp
  set F : ℂ → ℕ → ℂ → ℂ := fun q l z =>
    (c s i * ħ) * Λ ((current ρ P K s i k z : A) * xPart ρ P K s i q l)
  have hF : ∀ p ∈ P i, ∀ q ∈ P i, ∀ l, AnalyticAt ℂ (F q l) p := fun p hp q _ l =>
    analyticAt_const.mul ((Λ.analyticAt _).comp
      ((analyticAt_incl (h.analyticAt_current hP s (k : ℂ) hp)).mul analyticAt_const))
  have hev : ∀ p ∈ S, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * π * Complex.I)⁻¹ * (∮ z in C(p, ε),
      φ (((c s i * ħ * Complex.exp (2 * π * Complex.I * k * z)) • g z)
        ((_root_.resolvent (shiftOp C ħ V s i) z (spanTerm (xOp C ħ V s i) 0) :
          Module.End ℂ V) v))) = ∑ l ∈ range K, jet (F p l) p l := by
    intro p hpS
    have hp := (mem_filter.1 hpS).1
    have hgood : ∀ᶠ z in 𝓝[≠] p, z ∉ P i ∧ z ∈ regSet (sgn s) (P i) := by
      refine Filter.Eventually.and ?_ (nhdsWithin_le_nhds
        ((isOpen_regSet (sgn_eq_one_or s) _).mem_nhds
          (mem_regSet_of_mem hP (sgn_eq_one_or s) hp)))
      filter_upwards [eventually_mem_perSet (P i) p] with z hz hmem
      exact hz z hmem 0 (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgood)
    filter_upwards [eventually_circleIntegral_partialFractions (P i) hp K (hF p hp),
      Ioo_mem_nhdsGT hr] with ε hint hε
    rw [← hint, smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hε.1.le fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hball (by rw [Metric.mem_sphere.1 hz]; exact hε.2)
      (Metric.ne_of_mem_sphere hz hε.1.ne')
    have hgz : g z = π' (gCartan ρ P K (sgn s) i z : A) := eq_of_weight i fun m w hw => by
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_)
      rw [map_sub, sub_eq_zero]
      exact tendsto_nhds_unique (hg z (fun n hn => hz2 n (hξ hn)) m w hw ψ)
        (tendsto_shiftedProduct h hπ s i hw ψ hz2)
    have hzσ : z ∉ spectrum ℂ (shiftOp C ħ V s i) := fun hmem =>
      hz1 (mem_filter.1 (mem_coe.1 (hS ▸ hmem))).1
    rw [← value_eq_resolvent (shiftOp_spanTerm C ħ V s i) hzσ, had.value_eq hz1,
      evalSeq_resolvent, hgz]
    simp only [F, hpart, current, cycExp, Λ, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, SetLike.val_smul, smul_mul_assoc, map_smul, map_mul,
      Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, smul_eq_mul]
    refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
    rw [mul_assoc (2 * (π : ℂ) * Complex.I) (k : ℂ) z]
    ring
  have hS' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ S, (2 * π * Complex.I)⁻¹ * (∮ z in C(p, ε),
      φ (((c s i * ħ * Complex.exp (2 * π * Complex.I * k * z)) • g z)
        ((_root_.resolvent (shiftOp C ħ V s i) z (spanTerm (xOp C ħ V s i) 0) :
          Module.End ℂ V) v))) = ∑ l ∈ range K, jet (F p l) p l :=
    (Filter.eventually_all_finset S).2 hev
  filter_upwards [hS'] with ε hε
  rw [hS, finsum_mem_coe_finset, sum_congr rfl hε]
  have hterm : ∀ p ∈ P i, ∀ l, jet (F p l) p l = (c s i * ħ) *
      Λ (jet (fun u => (current ρ P K s i k u : A)) p l * xPart ρ P K s i p l) := by
    intro p hp l
    have hcur := analyticAt_incl (h.analyticAt_current hP s (k : ℂ) hp)
    exact jet_clm ((c s i * ħ) • Λ.comp ((ContinuousLinearMap.mul ℂ A).flip
      (xPart ρ P K s i p l))) hcur l
  rw [show φ (π' (loopX ρ P K c s i k) v) = Λ (loopX ρ P K c s i k) from rfl, loopX, map_smul,
    smul_eq_mul, applyFun, map_sum, mul_sum, ← sum_subset (filter_subset _ _ : S ⊆ P i)]
  · refine sum_congr rfl fun p hp => ?_
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun l _ => (hterm p (mem_filter.1 hp).1 l).symm
  · intro p hp hpS
    rw [map_sum, sum_eq_zero fun l _ => ?_, mul_zero]
    simp [Λ, map_mul, ← hpart,
      had.part_eq_zero_of_notMem (fun hmem => hpS (mem_filter.2 ⟨hp, hmem⟩)) l]

/-- The constant loop Cartan element is an exponential. -/
theorem hasSum_loopPsi_zero (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (P : I → Finset ℂ)
    (K : ℕ) (i : I) (v : V) (φ : Module.Dual ℂ V) :
    HasSum (fun n : ℕ => (π * Complex.I * ħ) ^ n / n.factorial * φ ((xiOp C ħ V i 0 ^ n) v))
      (φ (π' (loopPsi ρ P K true i 0 : A) v)) := by
  have := FiniteDimensional.complete ℂ A
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  have e : (loopPsi ρ P K true i 0 : A) = NormedSpace.exp ((π * Complex.I * ħ) • xiSeq ρ i 0) := by
    rw [loopPsi, if_pos rfl]
    let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
    let := NormedAlgebra.restrictScalars ℚ ℂ A
    refine (NormedSpace.map_exp (cartan ρ).val continuous_subtype_val _).trans ?_
    simp [sgn, xiResidue, xiElt, smul_smul]
  have h := Λ.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((π * Complex.I * ħ) • xiSeq ρ i 0))
  rw [← e] at h
  refine h.congr_fun fun n => ?_
  have hξ : π' (xiSeq ρ i 0) = xiOp C ħ V i 0 := hπ _
  simp only [Λ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply, map_smul, smul_pow, map_pow, hξ,
    smul_eq_mul]
  ring

variable {q : ℂˣ}

/-- The loop Cartan elements by the logarithm of `ξ_i(u)` on the module. -/
theorem hasSum_loopH [FiniteDimensional ℂ V] (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
    (hħ : ∀ r : ℚ, ħ ≠ r) {n : ℤ} (hn : n ≠ 0) (v : V) (φ : Module.Dual ℂ V) :
    HasSum (fun p : ℕ => (2 * π * Complex.I) ^ (p + 1) * (n : ℂ) ^ p / p.factorial *
        φ (xiLogOp C ħ V i p v))
      (((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ)) *
        φ (π' (loopH q ρ P K i n : A) v)) := by
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  have h1 := Λ.hasSum (h.hasSum_loopH hP hq hħ hn)
  have hlog : ∀ p, π' (logCoeff (unitSeries ħ (xiSeq ρ i)) (p + 1)) = xiLogOp C ħ V i p := by
    intro p
    rw [xiLogOp_eq, map_logCoeff]
    refine congrArg (logCoeff · (p + 1)) (funext fun m => ?_)
    rw [map_unitSeries]
    exact congrArg (unitSeries ħ · m) (funext fun r => hπ _)
  simpa [Λ, Function.comp_def, hlog] using h1

open scoped Matrix.Norms.Operator in
variable (C ħ V) in
/-- The regularised products exist. -/
theorem exists_isRegularizedProduct [Fintype I] [FiniteDimensional ℂ V] (hħ : ħ ≠ 0) :
    ∃ g : Bool → I → ℂ → Module.End ℂ V, ∀ s i, IsRegularizedProduct C ħ V s i (g s i) := by
  obtain ⟨P, K, hP, hPS⟩ := hasBoundIn_xiPoles (C := C) hħ V
  have := FiniteDimensional.complete ℂ
    (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
  exact ⟨fun s i u => Matrix.toLinAlgEquiv (Module.finBasis ℂ V)
      (gCartan (moduleRep C ħ V) P K (sgn s) i u),
    fun s i u hu m v hv φ => tendsto_shiftedProduct (isPoleBound_moduleRep hP)
      (π' := (Matrix.toLinAlgEquiv (Module.finBasis ℂ V)).toAlgHom)
      (fun y => Matrix.toLinAlgEquiv_toMatrixAlgEquiv _ _) s i hv φ fun n hn => hu n (hPS i hn)⟩

variable {c : Bool → I → ℂ} {W : Type w} [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]

open scoped Matrix.Norms.Operator in
/-- **The action through logarithms and shift operators.**  On a non-congruent module the quantum
loop algebra acts by the formulas with monodromies and contour integrals exactly if `c^{1/2}` acts
as `1`, `K_i` as `exp(πiħ ξ_{i,0})`, `(q_i - q_i⁻¹) H_{i,n}` as `2πi` times the value at `2πin` of
the Borel transform of `log ξ_i(u)`, and `X^±_{i,k}` as
`c^±_i ħ exp(2πik σ^±_i) g^±_i(σ^±_i) x^±_{i,0}`. -/
theorem isGTLAction_iff_shiftOp [Fintype I] (hV : IsNonCongruentModule C ħ V)
    (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    {g : Bool → I → ℂ → Module.End ℂ V} (hg : ∀ s i, IsRegularizedProduct C ħ V s i (g s i))
    (e : V ≃ₗ[ℂ] W) :
    @IsGTLAction I C ħ V _ _ _ _ W _ _ q _ c e ↔
      (∀ w : W, QuantumAffine.cHalf C q 1 • w = w) ∧
      (∀ (i : I) (v : V) (φ : Module.Dual ℂ V),
        HasSum (fun n : ℕ => (π * Complex.I * ħ) ^ n / n.factorial * φ ((xiOp C ħ V i 0 ^ n) v))
          (φ (e.symm (QuantumAffine.k C q 1 i • e v)))) ∧
      (∀ (i : I) (n : {n : ℤ // n ≠ 0}) (v : V) (φ : Module.Dual ℂ V),
        HasSum (fun p : ℕ => (2 * π * Complex.I) ^ (p + 1) * (n : ℂ) ^ p / p.factorial *
            φ (xiLogOp C ħ V i p v))
          (((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ)) *
            φ (e.symm (QuantumAffine.h C q i n • e v)))) ∧
      ∀ (s : Bool) (i : I) (k : ℤ), IsCalculusValue (shiftOp C ħ V s i)
        (fun z => (c s i * ħ * Complex.exp (2 * π * Complex.I * k * z)) • g s i z)
        (spanTerm (xOp C ħ V s i) 0)
        (e.symm.conj (Algebra.lsmul ℂ ℂ W (QuantumAffine.x C q (if s then 1 else -1) i k))) := by
  have := hV.1
  have hħ0 : ħ ≠ 0 := by simpa using hħ 0
  obtain ⟨P, K, hP, hPS⟩ := hasBoundIn_xiPoles (C := C) hħ0 V
  set b := Module.finBasis ℂ V
  set π' := (Matrix.toLinAlgEquiv b).toAlgHom
  set ρ : Yangian C ħ →ₐ[ℂ] Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul ℂ ℂ V)
  have hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y := fun y =>
    Matrix.toLinAlgEquiv_toMatrixAlgEquiv b _
  have h : IsPoleBound ρ P K := fun s i =>
    (hP s i).map (LinearMap.toMatrixAlgEquiv b).toAlgHom.toLinearMap
  have := FiniteDimensional.complete ℂ
    (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)
  have hnc := fun i => isNonCongruent_mono (isNonCongruent_xiPoles hħ0 hV i) (hPS i)
  have hx : ∀ s i k, π' (loopHom h hnc hq hħ hc (QuantumAffine.x C q (if s then 1 else -1) i k)) =
      π' (loopX ρ P K c s i k) := fun s i k => by
    rw [loopHom_x]
    cases s <;> simp [signBool]
  have hh : ∀ i n, loopHom h hnc hq hħ hc (QuantumAffine.h C q i n) = loopH q ρ P K i n :=
    fun i n => by simp [loopHom, QuantumAffine.h, QuantumAffine.freeH, loopGen]
  have hk : ∀ i, loopHom h hnc hq hħ hc (QuantumAffine.k C q 1 i) = loopPsi ρ P K true i 0 :=
    fun i => by simp [loopHom, QuantumAffine.k, QuantumAffine.freeK, loopGen, signBool]
  constructor
  · intro he
    have key := eq_loopHom_of_isGTLAction h hnc hq hħ hc hπ he
    refine ⟨he.cHalf_smul, fun i v φ => ?_, fun i n v φ => ?_, fun s i k => ?_⟩
    · rw [key, hk]
      exact hasSum_loopPsi_zero hπ P K i v φ
    · rw [key, hh]
      exact hasSum_loopH h hπ (hnc i) hq hħ n.2 v φ
    · rw [show e.symm.conj (Algebra.lsmul ℂ ℂ W
          (QuantumAffine.x C q (if s then 1 else -1) i k)) = π' (loopX ρ P K c s i k) from
        (LinearMap.ext fun v => key _ v).trans (hx s i k)]
      exact isCalculusValue_loopX h hπ (hnc i) c s k (hg s i)
  · rintro ⟨h1, h2, h3, h4⟩
    set f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V :=
      (e.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ W)
    have hf : ∀ a v, f a v = e.symm (a • e v) := fun a v => rfl
    clear_value f
    suffices hfg : f = π'.comp (loopHom h hnc hq hħ hc) from
      isGTLAction_of_loopHom h hnc hq hħ hc hπ fun a v => by rw [← hf, hfg]; rfl
    have hext : ∀ {S T : Module.End ℂ V}, (∀ v (φ : Module.Dual ℂ V), φ (S v) = φ (T v)) → S = T :=
      fun hST => LinearMap.ext fun v => sub_eq_zero.1
        ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by rw [map_sub, hST, sub_self])
    have hinv : ∀ {x y : QuantumAffine C q}, x * y = 1 → y * x = 1 →
        f x = π'.comp (loopHom h hnc hq hħ hc) x → f y = π'.comp (loopHom h hnc hq hħ hc) y :=
      fun {x y} hxy hyx hfx => left_inv_eq_right_inv (a := f x)
        (by rw [← map_mul, hyx, map_one]) (by rw [hfx, ← map_mul, hxy, map_one])
    have hk1 : ∀ i, f (QuantumAffine.k C q 1 i) =
        π'.comp (loopHom h hnc hq hħ hc) (QuantumAffine.k C q 1 i) := fun i =>
      hext fun v φ => by
        rw [AlgHom.comp_apply, hk, hf]
        exact (h2 i v φ).unique (hasSum_loopPsi_zero hπ P K i v φ)
    have hc1 : f (QuantumAffine.cHalf C q 1) =
        π'.comp (loopHom h hnc hq hħ hc) (QuantumAffine.cHalf C q 1) :=
      LinearMap.ext fun v => by
        rw [AlgHom.comp_apply, loopHom_cHalf, map_one, hf, h1, e.symm_apply_apply,
          Module.End.one_apply]
    refine QuantumAffine.algHom_ext fun a => ?_
    rcases a with ⟨s, i, k⟩ | ⟨i, n⟩ | ⟨s, i⟩ | s
    · obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then 1 else -1 : ℤˣ) = s :=
        ⟨signBool s, by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signBool]⟩
      refine hext fun v φ => ?_
      obtain ⟨ε, e1, e2⟩ := ((h4 b i k v φ).and
        (isCalculusValue_loopX h hπ (hnc i) c b k (hg b i) v φ)).exists
      exact (congrArg φ (hf _ v)).trans (e1.trans (e2.symm.trans (by rw [← hx]; rfl)))
    · refine hext fun v φ => mul_left_cancel₀ (qPow_sub_inv_ne_zero (C := C) hq hħ i) ?_
      rw [hf]
      refine (h3 i n v φ).unique ?_
      have := hasSum_loopH h hπ (hnc i) hq hħ n.2 v φ
      rw [← hh] at this
      exact this
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact hk1 i
      · exact hinv (QuantumAffine.k_mul_k_neg 1 i) (QuantumAffine.k_mul_k_neg (-1) i) (hk1 i)
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact hc1
      · have hcc : ∀ s : ℤˣ, QuantumAffine.cHalf C q s * QuantumAffine.cHalf C q (-s) = 1 :=
          fun s => (map_mul _ _ _).symm.trans
            ((QuantumAffine.mk_eq_of_rel (.inl ⟨s, rfl, rfl⟩)).trans (map_one _))
        exact hinv (hcc 1) (hcc (-1)) hc1

end QuantumGroup.Yangian
