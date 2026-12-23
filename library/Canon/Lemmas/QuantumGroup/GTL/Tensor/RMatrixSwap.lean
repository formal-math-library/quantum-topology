/-
The twist of the exchanged pair and the limit of the windows of the R-matrix.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrix
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TwistTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.WindowIdentity
import Canon.Lemmas.QuantumGroup.TCartanInverse

/-!
# The exchanged pair

As `c` is symmetric and invariant under `T ↦ T⁻¹`, the step of the opposite sign of the exchanged
pair is the inverse of the step at the negated point.  So `WindowIdentity` applies:
`rMatrix s * twistElt s` is the twist of the exchanged pair at `-s` times `windowLim s`, which has
period one and is an exponential high up.

## Main results

* `QuantumGroup.GTL.RepPair.eventually_windowLim_add_one`
* `QuantumGroup.GTL.RepPair.exists_windowLim_eq_exp`
* `QuantumGroup.GTL.eventually_comm_rMatrixOp_twistOp`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v w

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

/-- The steps of the two signs are opposite. -/
theorem stepShift_not (ħ : ℂ) (l : ℕ) (σ : Bool) :
    stepShift ħ l (!σ) = -stepShift ħ l σ := by
  cases σ <;> simp [stepShift, sgn]

section Pair

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (π : RepPair C ħ R)

/-- The pair with the two representations exchanged. -/
def RepPair.swap : RepPair C ħ R where
  rep b := π.rep (!b)
  commute y z := (π.commute z y).symm

/-- The Cartan subalgebra of the exchanged pair is that of the pair. -/
theorem RepPair.swap_cartan_le : π.swap.cartan ≤ π.cartan :=
  Algebra.adjoin_le (by
    rintro _ ⟨⟨b, i, r⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨(!b, i, r), rfl⟩)

/-- The Cartan subalgebra of the exchanged pair inside that of the pair. -/
def RepPair.swapHom : π.swap.cartan →ₐ[ℂ] π.cartan :=
  Subalgebra.inclusion π.swap_cartan_le

/-- Its value in the algebra. -/
@[simp]
theorem RepPair.coe_swapHom (x : π.swap.cartan) : (π.swapHom x : R) = x := by
  rw [RepPair.swapHom, Subalgebra.coe_inclusion]

/-- It exchanges the logarithms. -/
theorem RepPair.swapHom_log (b : Bool) (i : I) (p : ℕ) :
    π.swapHom (π.swap.log b i p) = π.log (!b) i p :=
  Subtype.ext (by rw [RepPair.coe_swapHom, π.swap.coe_log, π.coe_log]; rfl)

variable [Fintype I] (l : ℕ) (c : I → I → LaurentPolynomial ℤ)

/-- The limit of the symmetric windows of the R-matrix: the twist times the R-matrix, divided by
the twist of the exchanged pair at the negated point. -/
def RepPair.windowLim (σ : Bool) (s : ℂ) : π.cartan :=
  π.twistElt l c σ s * π.rMatrix l c σ s *
    Ring.inverse (π.swapHom (π.swap.twistElt l c (!σ) (-s)))

variable {π l c} [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ} {K : ℕ} [DecidableEq I]

/-- The sum of pairings of the exchanged pair. -/
theorem RepPair.exists_swapHom_stepSum (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) : ∃ Y : ℝ, ∀ w : ℂ, Y < ‖w‖ →
      π.swapHom (π.swap.stepSum l c w) = π.stepSum l c (-w - l * ħ) := by
  obtain ⟨D₀, r₀, -, -, hS⟩ := RepPair.exists_map_stepSum (l := l) (c := c) π.swapHom
    (P := fun b => P (!b)) fun b => h (!b)
  obtain ⟨Y, hY⟩ := exists_far_bound c ħ l (4 * r₀)
  refine ⟨Y, fun w hw => ?_⟩
  rw [(hS D₀ r₀ le_rfl le_rfl).2 w fun i j n hn => hY w hw i j n hn, sum_comm]
  simp only [RepPair.stepSum, RepPair.swapHom_log, Bool.not_true, Bool.not_false]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hc.symm j i]
  refine sum_nbij' Neg.neg Neg.neg ?_ ?_ (fun r _ => neg_neg r) (fun r _ => neg_neg r)
    fun r _ => ?_
  · exact fun r hr => by simpa [hc.coeff_neg] using hr
  · exact fun r hr => by simpa [hc.coeff_neg] using hr
  · rw [hc.coeff_neg, ← pairValue_neg]
    congr 2
    push_cast
    ring

omit [FiniteDimensional ℂ R] in
/-- The leading coefficient of the exchanged pair. -/
theorem RepPair.swapHom_stepLog_two (hc : C.IsTCartanInverse l c) :
    π.swapHom (π.swap.stepLog l c 2) = π.stepLog l c 2 := by
  have := RepPair.map_stepLog_two (l := l) (c := c) (AlgHom.id ℂ π.cartan)
  simp only [AlgHom.coe_id, id] at this
  rw [RepPair.map_stepLog_two, this, sum_comm]
  simp only [RepPair.swapHom_log, Bool.not_true, Bool.not_false]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hc.symm j i]
  exact sum_congr rfl fun r _ => by rw [mul_comm (π.log false j 0)]

omit [FiniteDimensional ℂ R] in
/-- The residue of the exchanged pair. -/
theorem RepPair.swapHom_stepResidue (hc : C.IsTCartanInverse l c) :
    π.swapHom (π.swap.stepResidue l c) = π.stepResidue l c := by
  rw [RepPair.stepResidue, map_neg, map_smul, RepPair.swapHom_stepLog_two hc, RepPair.stepResidue]

/-- **The step of the opposite sign of the exchanged pair inverts the step at the negated
point.** -/
theorem RepPair.exists_isStep_swap (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (σ : Bool) :
    ∃ F₁ F G : Finset ℂ, IsStep (π.step l c σ) (π.stepVal l c σ) (sgn σ • π.stepLog l c 2) F ∧
      IsStep (π.swap.step l c (!σ)) (π.swap.stepVal l c (!σ))
        (sgn (!σ) • π.swap.stepLog l c 2) F₁ ∧
      IsStep (fun z => π.swapHom (π.swap.step l c (!σ) z))
        (fun z => π.swapHom (π.swap.stepVal l c (!σ) z)) (-(sgn σ • π.stepLog l c 2)) F₁ ∧
      ∀ z ∉ G, π.swapHom (π.swap.step l c (!σ) z) * π.step l c σ (-z) = 1 := by
  classical
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  obtain ⟨F₁, hF₁⟩ := RepPair.exists_isStep (π := π.swap) (l := l) (c := c)
    (P := fun b => P (!b)) (fun b => h (!b)) (!σ)
  have hF₁' := hF₁.map π.swapHom (RepPair.continuous_algHom (π := π.swap) π.swapHom)
  have ha : π.swapHom (sgn (!σ) • π.swap.stepLog l c 2) = -(sgn σ • π.stepLog l c 2) := by
    rw [map_smul, RepPair.swapHom_stepLog_two hc]
    cases σ <;> simp [sgn]
  rw [ha] at hF₁'
  refine ⟨F₁, F, F₁ ∪ F.image Neg.neg, hF, hF₁, hF₁', fun z hz => ?_⟩
  set E : Finset ℂ := F₁ ∪ F.image Neg.neg
  obtain ⟨Y, hY⟩ := RepPair.exists_swapHom_stepSum h hc
  obtain ⟨r, C₀, hr⟩ := hF.atInfty
  obtain ⟨r₁, C₁, hr₁⟩ := hF₁'.atInfty
  have han : AnalyticOnNhd ℂ
      (fun v => π.swapHom (π.swap.step l c (!σ) v) * π.step l c σ (-v)) ((E : Set ℂ)ᶜ) :=
    fun v hv => (hF₁'.analytic v fun hm => hv (mem_union_left _ hm)).mul
      ((hF.analytic _ fun hm => hv (mem_union_right _ (mem_image.2 ⟨_, hm, neg_neg v⟩))).comp_of_eq
        (f := fun v : ℂ => -v) (by fun_prop) rfl)
  have hU : IsPreconnected ((E : Set ℂ)ᶜ) :=
    (E.finite_toSet.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ,
      max (max r r₁) (max (|Y| + ‖(l : ℂ) * ħ‖) (∑ p ∈ E, ‖p‖)) < ‖z₀‖ :=
    NormedField.exists_lt_norm ℂ _
  refine han.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 1) (fun _ _ => analyticAt_const)
    hU (z₀ := z₀) ?_ ?_ (by simpa using hz)
  · simp only [max_lt_iff] at hz₀
    exact fun hm => absurd (single_le_sum (fun q _ => norm_nonneg q) (mem_coe.1 hm))
      (not_le.2 hz₀.2.2)
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz₀] with v hv
  simp only [max_lt_iff] at hv
  obtain ⟨⟨hvr, hvr₁⟩, hvY, -⟩ := hv
  rw [(hr₁ v hvr₁).2.2.1, (hr (-v) (by rwa [norm_neg])).2.2.1, ← cexp_add, ← neg_add]
  suffices π.swapHom (π.swap.stepVal l c (!σ) v) + π.stepVal l c σ (-v) = 0 by simp [this]
  have h1 := hY v (by linarith [le_abs_self Y, norm_nonneg ((l : ℂ) * ħ)])
  have h2 := hY (v - l * ħ) (by
    linarith [le_abs_self Y, norm_sub_norm_le v ((l : ℂ) * ħ)])
  cases σ with
  | true =>
    simp only [RepPair.stepVal, Bool.not_true, Bool.false_eq_true, if_false, if_true, map_neg, h2]
    rw [show -(v - (l : ℂ) * ħ) - l * ħ = -v by ring, neg_add_cancel]
  | false =>
    simp only [RepPair.stepVal, Bool.not_false, Bool.false_eq_true, if_false, if_true, h1]
    exact add_neg_cancel _

variable {σ : Bool}

/-- On its regular set the regularised product of the inverted step is the twist of the exchanged
pair. -/
theorem RepPair.regStepSolution_swap (hc : C.IsTCartanInverse l c)
    (hω : ∀ t : ℝ, t ≤ 0 → -stepShift ħ l σ ≠ t) {F₁ : Finset ℂ}
    (hF₁ : IsStep (π.swap.step l c (!σ)) (π.swap.stepVal l c (!σ))
      (sgn (!σ) • π.swap.stepLog l c 2) F₁) {s : ℂ}
    (hs : s ∈ regStepSet F₁ (-stepShift ħ l σ)) :
    regStepSolution (fun z => π.swapHom (π.swap.step l c (!σ) z)) (-stepShift ħ l σ)
      (π.stepResidue l c) s = π.swapHom (π.swap.twistElt l c (!σ) s) := by
  have e := hF₁.regStepSolution_map hω π.swapHom
    (RepPair.continuous_algHom (π := π.swap) π.swapHom)
    (B' := fun z => π.swapHom (π.swap.step l c (!σ) z)) (fun _ _ => rfl) hs hs
  rw [← stepShift_not, RepPair.neg_inv_smul_stepLog, RepPair.swapHom_stepResidue hc] at e
  rw [RepPair.twistElt, ← stepShift_not]
  exact e

/-- **The limit of the windows has period one.** -/
theorem RepPair.eventually_windowLim_add_one (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hω : (stepShift ħ l σ).im ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, π.windowLim l c σ (s + 1) = π.windowLim l c σ s := by
  obtain ⟨F₁, F, G, hF, hF₁, hF₁', hinv⟩ := RepPair.exists_isStep_swap h hc σ
  have hω' := ne_ofReal_of_im_ne_zero (ω := -stepShift ħ l σ) (by simpa using hω)
  have hper := hF.windowLimit_add_one (ne_ofReal_of_im_ne_zero hω) hF₁' hω' hinv
  rw [RepPair.neg_inv_smul_stepLog] at hper
  have h1 := tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω' F₁)
  filter_upwards [hper, h1, tendsto_add_codiscrete 1 h1] with s hs hs0 hs1
  simp only [RepPair.regStepSolution_swap hc hω' hF₁ hs0,
    RepPair.regStepSolution_swap hc hω' hF₁ hs1] at hs
  exact hs

/-- **High up the limit of the windows is analytic and an exponential.** -/
theorem RepPair.exists_windowLim_eq_exp (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hω : 0 < (stepShift ħ l σ).im) :
    ∃ T : ℝ, ∀ s : ℂ, T < s.im → AnalyticAt ℂ (π.windowLim l c σ) s ∧
      π.windowLim l c σ s = NormedSpace.exp (-((Real.pi * Complex.I) • π.stepResidue l c)) *
        NormedSpace.exp (-∑' n : ℕ, periodSum (π.stepVal l c σ) (s + n * stepShift ħ l σ)) := by
  obtain ⟨F₁, F, G, hF, hF₁, hF₁', hinv⟩ := RepPair.exists_isStep_swap h hc σ
  have hω₀ := ne_ofReal_of_im_ne_zero hω.ne'
  have hω' := ne_ofReal_of_im_ne_zero (ω := -stepShift ħ l σ) (by simpa using hω.ne')
  obtain ⟨T₁, hT₁⟩ := hF.windowLimit_eq_exp hω hF₁' hinv
  obtain ⟨T₂, hT₂⟩ := exists_forall_im_mem_windowSet hω F F₁ G
  refine ⟨max T₁ T₂, fun s hs => ?_⟩
  have e := hT₁ s ((le_max_left _ _).trans_lt hs)
  obtain ⟨hs0, hs1, hs2⟩ := hT₂ s ((le_max_right _ _).trans_lt hs)
  have hs' : -s ∈ regStepSet F₁ (-stepShift ħ l σ) := fun n m hn =>
    hs2 n m (mem_union_left _ (mem_union_left _ hn))
  rw [RepPair.neg_inv_smul_stepLog, RepPair.regStepSolution_swap hc hω' hF₁ hs'] at e
  refine ⟨?_, e⟩
  rw [← stepShift_not] at hω' hs'
  have ha := hF.analyticAt_regStepSolution hω₀ hs1
  have ha₁ := hF₁.analyticAt_regStepSolution hω' hs'
  have hu := hF₁.isUnit_regStepSolution hω' hs'
  rw [RepPair.neg_inv_smul_stepLog] at ha ha₁ hu
  have hι : AnalyticAt ℂ π.swapHom (π.swap.twistElt l c (!σ) (-s)) :=
    ((⟨π.swapHom.toLinearMap, RepPair.continuous_algHom (π := π.swap) π.swapHom⟩ :
      π.swap.cartan →L[ℂ] π.cartan)).analyticAt _
  obtain ⟨u, hu⟩ := hu.map π.swapHom
  exact (ha.fun_mul (hF.analyticAt_stepSolution hω₀ hs0)).fun_mul
    ((analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq
      (hι.comp_of_eq (ha₁.comp_of_eq (f := fun v : ℂ => -v) (by fun_prop) rfl) rfl) hu.symm)

/-- **The limit of the windows is meromorphic.** -/
theorem RepPair.meromorphicAt_windowLim (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hω : (stepShift ħ l σ).im ≠ 0) (x : ℂ) :
    MeromorphicAt (π.windowLim l c σ) x := by
  classical
  obtain ⟨F₁, F, G, hF, hF₁, hF₁', hinv⟩ := RepPair.exists_isStep_swap h hc σ
  set ω := stepShift ħ l σ
  have hω₀ := ne_ofReal_of_im_ne_zero (ω := ω) hω
  have hω' := ne_ofReal_of_im_ne_zero (ω := -ω) (by simpa using hω)
  -- the step at the negated point
  obtain ⟨r, C₀, hr⟩ := hF.atInfty
  have hB : IsStep (fun z => π.step l c σ (-z)) (fun z => π.stepVal l c σ (-z))
      (sgn σ • π.stepLog l c 2) (F.image Neg.neg) := by
    refine ⟨fun z => (hF.meromorphic (-z)).comp_analyticAt (g := fun v : ℂ => -v) (by fun_prop),
      fun z hz => (hF.analytic _ fun hm => hz (mem_image.2 ⟨_, hm, neg_neg z⟩)).comp_of_eq
        (f := fun v : ℂ => -v) (by fun_prop) rfl,
      fun z hz => hF.isUnit _ fun hm => hz (mem_image.2 ⟨_, hm, neg_neg z⟩), r, C₀,
      fun z hz => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hr (-z) (by rwa [norm_neg])
    refine ⟨fun hm => h1 ?_, h2.comp_of_eq (f := fun v : ℂ => -v) (by fun_prop) rfl, h3, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hm
      rwa [neg_neg]
    · simpa [norm_neg] using h4
  set Ψ := regStepSolution (fun z => π.step l c σ (-z)) (-ω)
    (-((-ω)⁻¹ • sgn σ • π.stepLog l c 2))
  have hmero : MeromorphicAt (fun s => π.twistElt l c σ s • π.rMatrix l c σ s • Ψ (-s)) x := by
    have h0 := hF.meromorphicAt_regStepSolution hω₀ x
    rw [RepPair.neg_inv_smul_stepLog] at h0
    exact h0.fun_smul ((hF.meromorphicAt_stepSolution hω₀ x).fun_smul
      ((hB.meromorphicAt_regStepSolution hω' (-x)).comp_analyticAt (g := fun v : ℂ => -v)
        (by fun_prop)))
  refine hmero.congr ((eventually_codiscrete_iff.1 ?_) x)
  filter_upwards [tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω' (F.image Neg.neg)),
    tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω' F₁),
    tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω' G)] with s hs hs₁ hsG
  have key := hB.regStepSolution_mul (c := 0) hF₁' hω' (B := fun _ => 1) (G := G)
    (fun z hz => by rw [add_zero, mul_comm, hinv z hz])
    (by simpa using hs) hs₁ hsG
  rw [show -((-ω)⁻¹ • (sgn σ • π.stepLog l c 2 + -(sgn σ • π.stepLog l c 2))) = 0 by simp,
    show regStepSolution (fun _ => (1 : π.cartan)) (-ω) 0 (-s) = 1 by
      have : ∀ w : ℂ, stepSolution (fun _ => (1 : π.cartan)) (-ω) w = 1 := fun w => by
        simpa [stepSolution] using
          (tendsto_const_nhds (x := (1 : π.cartan)) (f := (atTop : Filter ℕ))).limUnder_eq
      simpa [regStepSolution, this] using
        (tendsto_const_nhds (x := (1 : π.cartan)) (f := (atTop : Filter ℕ))).limUnder_eq,
    add_zero, show -((-ω)⁻¹ • -(sgn σ • π.stepLog l c 2)) = π.stepResidue l c by
      rw [inv_neg, neg_smul_neg, RepPair.neg_inv_smul_stepLog],
    RepPair.regStepSolution_swap hc hω' hF₁ hs₁] at key
  change (1 : π.cartan) = Ψ (-s) * π.swapHom _ at key
  simp only [smul_eq_mul, RepPair.windowLim, mul_assoc]
  have hu := IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans key.symm)
  rw [← left_inv_eq_right_inv key.symm (Ring.mul_inverse_cancel _ hu)]

omit [DecidableEq I] in
/-- **The R-matrix times the twist is the twist of the exchanged pair times the limit of the
windows.** -/
theorem RepPair.eventually_rMatrix_mul_twistElt (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hω : (stepShift ħ l σ).im ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, π.rMatrix l c σ s * π.twistElt l c σ s =
      π.swapHom (π.swap.twistElt l c (!σ) (-s)) * π.windowLim l c σ s := by
  have hω' := ne_ofReal_of_im_ne_zero (ω := stepShift ħ l (!σ))
    (by simpa [stepShift_not] using hω)
  obtain ⟨F₁, hF₁⟩ := RepPair.exists_isStep (π := π.swap) (l := l) (c := c)
    (P := fun b => P (!b)) (fun b => h (!b)) (!σ)
  filter_upwards [tendsto_neg_codiscrete (regStepSet_mem_codiscrete hω' F₁)] with s hs
  have hu := hF₁.isUnit_regStepSolution hω' hs
  rw [RepPair.neg_inv_smul_stepLog] at hu
  replace hu : IsUnit (π.swap.twistElt l c (!σ) (-s)) := hu
  rw [RepPair.windowLim, mul_left_comm, Ring.mul_inverse_cancel _ (hu.map π.swapHom), mul_one,
    mul_comm]

end Pair

section Modules

variable [Fintype I] {V : Type v} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

variable (C ħ V W l c) in
/-- The operator of the limit of the windows. -/
def windowOp (σ : Bool) (s : ℂ) : Module.End ℂ (V ⊗[ℂ] W) :=
  (tensorMatrix V W).symm ((RepPair.ofModules C ħ V W).windowLim l c σ s : Matrix _ _ ℂ)

/-- The twist of the exchanged modules is that of the exchanged pair. -/
theorem eventually_twistOp_comm (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) :
    ∀ᶠ s in codiscrete ℂ,
      (tensorMatrix V W).symm ((RepPair.ofModules C ħ V W).swap.twistElt l c σ s : Matrix _ _ ℂ) =
        (TensorProduct.comm ℂ W V).conjAlgEquiv ℂ (twistOp C ħ W V l c σ s) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ W V
  obtain ⟨F, hF⟩ := RepPair.exists_isStep (l := l) (c := c) h σ
  set φ := ((tensorMatrix W V).symm.trans
    (((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).trans (tensorMatrix V W))).toAlgHom
  have hφ : ∀ b, φ.comp ((RepPair.ofModules C ħ W V).rep b) =
      (RepPair.ofModules C ħ V W).swap.rep b := fun b => AlgHom.ext fun y => by
    refine (tensorMatrix V W).symm.injective (TensorProduct.ext' fun x z => ?_)
    cases b <;> simp [φ, RepPair.swap, RepPair.ofModules, TensorProduct.liftAux_tmul]
  filter_upwards [regStepSet_mem_codiscrete hω F] with s hs
  rw [RepPair.twistElt_map (π' := (RepPair.ofModules C ħ V W).swap) h φ hφ hω hF hs]
  simp [φ, twistOp]

/-- **The R-matrix times the twist is the exchanged twist at the negated point times the operator
of the limit of the windows.** -/
theorem eventually_comm_rMatrixOp_twistOp (hω : (stepShift ħ l σ).im ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, ∀ x : V ⊗[ℂ] W,
      TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s (twistOp C ħ V W l c σ s x)) =
        twistOp C ħ W V l c (!σ) (-s) (TensorProduct.comm ℂ V W (windowOp C ħ V W l c σ s x)) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  have hω' := ne_ofReal_of_im_ne_zero (ω := stepShift ħ l (!σ))
    (by simpa [stepShift_not] using hω)
  refine ((RepPair.eventually_rMatrix_mul_twistElt (π := RepPair.ofModules C ħ V W) (l := l)
    (c := c) h hω).and (tendsto_neg_codiscrete.eventually
      (eventually_twistOp_comm (C := C) (V := V) (W := W) (c := c) hω'))).mono fun s hs x => ?_
  obtain ⟨hs, hs'⟩ := hs
  have e := congrArg (fun a : (RepPair.ofModules C ħ V W).cartan =>
    (tensorMatrix V W).symm (a : Matrix _ _ ℂ)) hs
  simp only [Subalgebra.coe_mul, map_mul, RepPair.coe_swapHom] at e
  rw [hs'] at e
  rw [← Module.End.mul_apply, rMatrixOp, twistOp, e]
  simp [windowOp, twistOp]

end Modules

end QuantumGroup.GTL
