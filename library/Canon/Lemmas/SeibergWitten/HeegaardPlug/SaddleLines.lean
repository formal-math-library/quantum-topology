/-
The lines near a saddle and their one-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveLines

/-!
# The lines near a saddle

The sum of a one-form of the surface and of the differential of a function has a differential that
is constant along the lines.  For the bent lines the sum is standard near the saddles.

## Main definitions

* `SeibergWitten.HeegaardPlug.lineForm`: the one-form.

## Main results

* `SeibergWitten.HeegaardPlug.LowerSide.lineForm_eq_saddleForm`: the form near a saddle.
* `SeibergWitten.HeegaardPlug.LowerSide.saddle_notMem_target`: no line meets the axis of a saddle.
* `SeibergWitten.HeegaardPlug.LowerSide.tendsto_line`: the lines of a circle begin at its saddle.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The line of a point near a saddle depends smoothly on the point. -/
theorem contDiffAt_lineOf {q : ℂ × ℝ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ lineOf q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) q := contDiffAt_fst.norm ℝ hq
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => q.1 / (‖q.1‖ : ℂ)) q := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul ((ofRealCLM.contDiff.contDiffAt.comp q h1).inv (by simpa using hq))
  exact ((h1.mul contDiffAt_snd).exp.smul h2).prodMk
    ((contDiffAt_const.add (h1.pow 2)).sub (contDiffAt_snd.pow 2))

/-- A point that is always a positive multiple of `q.1` turns as fast as `q.1`. -/
theorem im_fderiv_div {φ : ℂ × ℝ → ℂ} {q : ℂ × ℝ} (hφ : DifferentiableAt ℝ φ q) (hq : q.1 ≠ 0)
    (h : ∀ᶠ q' in 𝓝 q, ∃ r : ℝ, 0 < r ∧ φ q' = r • q'.1) (v : ℂ × ℝ) :
    (fderiv ℝ φ q v / φ q).im = (v.1 / q.1).im := by
  obtain ⟨r, hr, h0⟩ := h.self_of_nhds
  have h1 : HasFDerivAt (fun q' : ℂ × ℝ => q'.1⁻¹) _ q :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hq).comp q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q' : ℂ × ℝ => (φ q' * q'.1⁻¹).im) _ q :=
    imCLM.hasFDerivAt.comp q (hφ.hasFDerivAt.mul h1)
  have h3 := h2.unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq (by
    filter_upwards [h, continuous_fst.continuousAt.eventually_ne hq] with q' hq' h3
    obtain ⟨s, -, h4⟩ := hq'
    rw [h4, real_smul, mul_inv_cancel_right₀ h3, ofReal_im]))
  have h4 := congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) h3
  have h5 : (φ q * -(q.1⁻¹ * v.1 * q.1⁻¹) + q.1⁻¹ * fderiv ℝ φ q v).im = 0 := by
    simpa [mul_comm] using h4
  have h6 : φ q * -(q.1⁻¹ * v.1 * q.1⁻¹) = ((-r : ℝ) : ℂ) * (v.1 / q.1) := by
    rw [h0, real_smul]
    push_cast
    field_simp
  have h7 : fderiv ℝ φ q v / φ q = ((r⁻¹ : ℝ) : ℂ) * (q.1⁻¹ * fderiv ℝ φ q v) := by
    rw [h0, real_smul]
    push_cast
    field_simp
  rw [h6, add_im, im_ofReal_mul] at h5
  rw [h7, im_ofReal_mul, show (q.1⁻¹ * fderiv ℝ φ q v).im = r * (v.1 / q.1).im by linarith,
    inv_mul_cancel_left₀ hr.ne']

/-- The cylinder of a saddle is open. -/
theorem isOpen_saddleDomain : IsOpen saddleDomain :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt (continuous_snd.pow 2) continuous_const)

/-- Points near a circle stay near it. -/
theorem abs_log_lt {e e' : ℂ × ℝ → ℂ × ℝ} (he : IsShift e) (he' : IsShift e') {q : ℂ × ℝ}
    (hq : q ∈ bandDomain) (h : e (e' q) = q) (h1 : |Real.log ‖q.1‖| < 1 / 8) :
    |Real.log ‖(e' q).1‖| < 1 / 8 := by
  by_contra! h2
  rw [he.eq_self _ (he'.mapsTo hq) (Or.inl (by linarith))] at h
  rw [h] at h2
  linarith

section Form

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The sum of a one-form of the surface and the differential of a function. -/
def lineForm (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ) (h : S × ℝ → ℝ) :
    (q : S × ℝ) → TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) q [⋀^Fin 1]→L[ℝ] ℝ :=
  pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst μ + differential (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) h

variable {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {h : S × ℝ → ℝ}

/-- The form is smooth. -/
theorem isSmoothForm_lineForm (hμ : IsSmoothForm 𝓘(ℝ, ℂ) μ)
    (hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h) :
    IsSmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (lineForm μ h) :=
  (hμ.pullback contMDiff_fst).add (isSmoothForm_differential hh)

/-- The differential of the form is that of the surface. -/
theorem extDeriv_lineForm (hμ : IsSmoothForm 𝓘(ℝ, ℂ) μ)
    (hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h) :
    extDeriv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (lineForm μ h) =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst (extDeriv 𝓘(ℝ, ℂ) μ) := by
  rw [lineForm, extDeriv_add (hμ.pullback contMDiff_fst) (isSmoothForm_differential hh),
    differential, extDeriv_extDeriv (isSmoothForm_functionForm hh), add_zero,
    extDeriv_pullback hμ contMDiff_fst]

/-- The form on the coordinates of a circle. -/
theorem lineForm_apply {α : OpenPartialHomeomorph ℂ S}
    (hα : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α) (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ)
    (hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    {φ : ℂ × ℝ → ℂ} {T : ℂ × ℝ → ℝ} {q : ℂ × ℝ} (hφ : DifferentiableAt ℝ φ q)
    (hT : DifferentiableAt ℝ T q) (hs : φ q ∈ α.source) {f : ℂ → ℝ}
    (hf : DifferentiableAt ℝ f (φ q)) (hhf : ∀ᶠ q' in 𝓝 q, h (α (φ q'), T q') = f (φ q'))
    (v : ℂ × ℝ) : lineForm μ h (α (φ q), T q) (fun _ =>
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun q => (α (φ q), T q)) q v) =
      μ (α (φ q)) (fun _ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α (φ q) (fderiv ℝ φ q v)) +
        fderiv ℝ f (φ q) (fderiv ℝ φ q v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α (φ q) :=
    (hα.contMDiffOn.contMDiffAt (α.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun q => (α (φ q), T q)) q :=
    (h1.comp q hφ.mdifferentiableAt).prodMk hT.mdifferentiableAt
  have h3 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℂ)) q (mdifferentiableAt_fst (I := 𝓘(ℝ, ℂ))
    (I' := 𝓘(ℝ, ℝ)) (x := (α (φ q), T q))) h2 v
  have h5 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) q (hh.mdifferentiable (by simp) (α (φ q), T q))
    h2 v
  have h6 : HasFDerivAt (fun q' => h (α (φ q'), T q')) (fderiv ℝ f (φ q) ∘L fderiv ℝ φ q) q :=
    (hf.hasFDerivAt.comp q hφ.hasFDerivAt).congr_of_eventuallyEq hhf
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · refine (pullback_apply Prod.fst μ (α (φ q), T q) _).trans (congrArg (μ (α (φ q)))
      (funext fun _ => h3.symm.trans ?_))
    exact (mfderiv_comp_apply (I'' := 𝓘(ℝ, ℂ)) q h1 hφ.mdifferentiableAt v).trans
      (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α (φ q)) (congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ => L v)
        mfderiv_eq_fderiv))
  · have h7 := differential_apply (hh.mdifferentiable (by simp) (α (φ q), T q))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun q => (α (φ q), T q)) q v)
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (h7.trans (h5.symm.trans ?_))
    · fin_cases i
      rfl
    · exact (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) (mfderiv_eq_fderiv.trans h6.fderiv))

/-- Where the function vanishes the form is that of the surface. -/
theorem lineForm_of_eventually_eq_zero
    (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ) {h : S × ℝ → ℝ} {q : S × ℝ}
    (hh : ∀ᶠ q' in 𝓝 q, h q' = 0) :
    lineForm μ h q = pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst μ q := by
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) h q 0 :=
    (hasMFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hh
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ : ∃ u, ![u] = v := ⟨v 0, funext fun j => by fin_cases j; rfl⟩
  have h2 := (differential_apply h1.mdifferentiableAt u).trans
    (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L u) h1.mfderiv)
  exact (congrArg (fun x : ℝ => _ + x) h2).trans (add_zero _)

end Form

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {time : M → ℝ} {line : OpenPartialHomeomorph (S × ℝ) M} {a b : Fin g → Circle → S}

namespace LowerSide

variable (L : LowerSide time line a) (hs : line.source = pageDomain a b ∅ (-1) 4)
  (ht : ∀ q ∈ line.source, time (line q) = q.2)

include hs in
/-- The line of a point near a saddle. -/
theorem lineOf_mem_source {i : Fin g} {q : ℂ × ℝ} (hq : q ∈ saddleDomain) (h0 : q.1 ≠ 0) :
    (L.annulus i (lineOf q).1, (lineOf q).2) ∈ line.source := by
  have h1 := lineOf_mem_bandDomain hq h0
  refine (L.annulus_mem_source hs h1.1 h1.2.1 ?_).2 h1
  simp only [lineOf]
  nlinarith [hq.1, norm_nonneg q.1, sq_nonneg q.2]

include hs ht in
/-- The axis of a saddle is on none of the lines. -/
theorem saddle_notMem_target [T2Space S] {i : Fin g} {y : ℝ} (hy : y ^ 2 < 1 / 2) :
    L.saddle i (0, y) ∉ line.target := by
  intro h
  have h0 : ((0, y) : ℂ × ℝ) ∈ (L.saddle i).source := by
    rw [L.saddle_source]
    exact ⟨by simp, hy⟩
  have h1 : Tendsto (fun x : ℝ => ((x : ℂ), y)) (𝓝[>] 0) (𝓝 (0, y)) := by
    have h2 : Continuous fun x : ℝ => ((x : ℂ), y) := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := ((line.continuousAt_symm h).tendsto.comp
    ((L.saddle i).continuousAt h0).tendsto).comp h1
  have h3 : ∀ᶠ x : ℝ in 𝓝[>] 0, ((x : ℂ), y) ∈ saddleDomain ∧ (x : ℂ) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    exact ⟨⟨by simpa [abs_of_pos hx.1] using hx.2, hy⟩, by exact_mod_cast hx.1.ne'⟩
  have h4 : Tendsto (fun x : ℝ => L.annulus i (lineOf ((x : ℂ), y)).1) (𝓝[>] 0)
      (𝓝 (L.annulus i 1)) := by
    have h5 : (1 : ℂ) ∈ (L.annulus i).source := by
      rw [L.annulus_source]
      exact ⟨one_ne_zero, by simp⟩
    refine ((L.annulus i).continuousAt h5).tendsto.comp ?_
    have h6 : Continuous fun x : ℝ => (Real.exp (x * y) : ℂ) := by fun_prop
    have h7 : Tendsto (fun x : ℝ => (Real.exp (x * y) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (h6.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h7.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have h8 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp [lineOf, abs_of_pos hx, h8]
  have h5 := tendsto_nhds_unique (((continuous_fst.tendsto _).comp h2).congr' (by
    filter_upwards [h3] with x hx
    simp only [Function.comp_apply]
    rw [L.saddle_eq i _ hx.1 hx.2]
    exact congrArg Prod.fst (line.left_inv (L.lineOf_mem_source hs hx.1 hx.2)))) h4
  have h6 := line.map_target h
  have h7 := ht _ h6
  rw [line.right_inv h, L.time_saddle i _ (L.saddle_source i ▸ h0)] at h7
  rw [hs] at h6
  refine h6.2.2.1 (by rw [← h7]; simp [sq_nonneg]) i ?_
  rw [show (line.symm (L.saddle i (0, y))).1 = L.annulus i 1 from h5]
  exact (L.annulus_mem_range ⟨one_ne_zero, by simp⟩).2 ⟨rfl, by simp⟩

include hs ht in
/-- The neighbourhoods of the saddles are disjoint. -/
theorem disjoint_saddle [T2Space S] {i j : Fin g} (hij : i ≠ j) :
    Disjoint (L.saddle i).target (L.saddle j).target := by
  rw [disjoint_left]
  intro x hx hx'
  have key : ∀ i, ∀ q ∈ (L.saddle i).source, q.1 ≠ 0 → ∃ ζ ∈ circleDomain, ∃ t : ℝ,
      (L.annulus i ζ, t) ∈ line.source ∧ L.saddle i q = line (L.annulus i ζ, t) := by
    intro i q hq h0
    rw [L.saddle_source] at hq
    exact ⟨_, (lineOf_mem_bandDomain hq h0).1, _, L.lineOf_mem_source hs hq h0,
      L.saddle_eq i q hq h0⟩
  obtain ⟨q, ⟨hq, hq'⟩, h0⟩ : ∃ q, (q ∈ (L.saddle i).source ∧
      L.saddle i q ∈ (L.saddle j).target) ∧ q.1 ≠ 0 := by
    have h1 : Dense {q : ℂ × ℝ | q.1 ≠ 0} := by
      have h2 : {q : ℂ × ℝ | q.1 ≠ 0} = ({0}ᶜ : Set ℂ) ×ˢ univ := by
        ext q
        simp
      rw [h2]
      exact (dense_compl_singleton 0).prod dense_univ
    exact h1.inter_open_nonempty _ ((L.saddle i).isOpen_inter_preimage (L.saddle j).open_target)
      ⟨(L.saddle i).symm x, (L.saddle i).map_target hx, by
        rwa [(L.saddle i).right_inv hx]⟩
  obtain ⟨ζ, hζ, t, h1, h2⟩ := key i q hq h0
  set q' := (L.saddle j).symm (L.saddle i q)
  have h3 : L.saddle j q' = L.saddle i q := (L.saddle j).right_inv hq'
  have h4 : q' ∈ (L.saddle j).source := (L.saddle j).map_target hq'
  by_cases h5 : q'.1 = 0
  · rw [L.saddle_source] at h4
    refine L.saddle_notMem_target hs ht (i := j) h4.2 ?_
    rw [show ((0, q'.2) : ℂ × ℝ) = q' from Prod.ext h5.symm rfl, h3, h2]
    exact line.map_source h1
  · obtain ⟨ζ', hζ', t', h6, h7⟩ := key j q' h4 h5
    have h8 := congrArg Prod.fst (line.injOn h1 h6 (by rw [← h2, ← h3, h7]))
    exact disjoint_left.1 (L.disjoint_annulus hij) ((L.annulus i).map_source
      ((L.annulus_source i).symm ▸ hζ)) (by
        rw [show L.annulus i ζ = L.annulus j ζ' from h8]
        exact (L.annulus j).map_source ((L.annulus_source j).symm ▸ hζ'))

/-- The lines of a circle begin at the saddle. -/
theorem tendsto_line {i : Fin g} {p : S} (hp : p ∈ range (a i)) :
    Tendsto (fun t => line (p, t)) (𝓝[>] 1) (𝓝 (L.saddle i 0)) := by
  rw [← L.image_annulus i] at hp
  obtain ⟨θ, hθ, rfl⟩ := hp
  have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.1 hθ
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    simp at hθ1
  have h0 : (0 : ℂ × ℝ) ∈ (L.saddle i).source := by
    rw [L.saddle_source]
    exact ⟨by simp, by norm_num⟩
  have h1 : Tendsto (fun t : ℝ => ((√(t - 1) • θ, 0) : ℂ × ℝ)) (𝓝[>] 1) (𝓝 0) := by
    have h2 : Continuous fun t : ℝ => ((√(t - 1) • θ, 0) : ℂ × ℝ) := by fun_prop
    have h3 := (h2.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    simp only [sub_self, Real.sqrt_zero, zero_smul] at h3
    exact h3
  refine (((L.saddle i).continuousAt h0).tendsto.comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + (1 / 4) ^ 2 by norm_num)] with t ht
  have h2 : 0 < √(t - 1) := Real.sqrt_pos.2 (by linarith [ht.1])
  have h3 : √(t - 1) < 1 / 4 :=
    (Real.sqrt_lt_sqrt (by linarith [ht.1]) (show t - 1 < (1 / 4) ^ 2 by linarith [ht.2])).trans_eq
      (Real.sqrt_sq (by norm_num))
  have h4 : ‖√(t - 1) • θ‖ = √(t - 1) := by
    rw [norm_smul, hθ1, mul_one, Real.norm_eq_abs, abs_of_pos h2]
  rw [Function.comp_apply, L.saddle_eq i _ ⟨by rwa [h4], by norm_num⟩ (smul_ne_zero h2.ne' hθ0), h4]
  have h5 : (√(t - 1) • θ) / (√(t - 1) : ℂ) = θ := by
    rw [real_smul, mul_div_cancel_left₀ _ (by exact_mod_cast h2.ne')]
  rw [h5, mul_zero, Real.exp_zero, one_smul, Real.sq_sqrt (by linarith [ht.1])]
  congr 2
  ring

/-- **The one-form of the bent lines near a saddle.** -/
theorem lineForm_eq_saddleForm [IsManifold 𝓘(ℝ, ℂ) ∞ S] {i : Fin g} {e' : ℂ × ℝ → ℂ × ℝ}
    (he' : IsShift e')
    (hr : ∀ q ∈ bandDomain, ∃ r : ℝ, 0 < r ∧ (e' q).1 = r • q.1) {f k : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f circleDomain) {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
    (hfk : ∀ ζ ∈ circleDomain, ∀ v : ℂ, μ (L.annulus i ζ) (fun _ =>
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (L.annulus i) ζ v) + fderiv ℝ f ζ v = -(k ζ * (v / ζ).im))
    {h : S × ℝ → ℝ} (hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h) {q : ℂ × ℝ}
    (hq : q ∈ saddleDomain) (h0 : q.1 ≠ 0) (hk : k (e' (lineOf q)).1 = ‖q.1‖ ^ 2 * q.2)
    (hhf : ∀ᶠ q' in 𝓝 q, h (L.annulus i (e' (lineOf q')).1, (lineOf q').2) = f (e' (lineOf q')).1)
    (v : ℂ × ℝ) : lineForm μ h (L.annulus i (e' (lineOf q)).1, (lineOf q).2) (fun _ =>
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
        (fun q => (L.annulus i (e' (lineOf q)).1, (lineOf q).2)) q v) =
      saddleForm q fun _ => v := by
  have h1 := lineOf_mem_bandDomain hq h0
  have h2 : DifferentiableAt ℝ lineOf q := (contDiffAt_lineOf h0).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun q => (e' (lineOf q)).1) q :=
    (((he'.contDiffOn.contDiffAt (isOpen_bandDomain.mem_nhds h1)).differentiableAt
      (by simp)).comp q h2).fst
  have h4 := (he'.mapsTo h1).1
  refine (lineForm_apply (L.isSmoothChart_annulus i) μ hh h3 h2.snd
    ((L.annulus_source i).symm ▸ h4) ((hf.contDiffAt
      (isOpen_circleDomain.mem_nhds h4)).differentiableAt (by simp)) hhf v).trans ?_
  rw [hfk _ h4, hk, saddleForm_apply q v _ rfl, im_fderiv_div h3 h0]
  · have h5 : ‖q.1‖ ^ 2 ≠ 0 := by positivity
    have h6 : (v.1 / q.1).im = (conj q.1 * v.1).im / ‖q.1‖ ^ 2 := by
      rw [div_eq_mul_inv, inv_def, ← Complex.normSq_eq_norm_sq, ← mul_assoc, im_mul_ofReal,
        mul_comm v.1, div_eq_mul_inv]
    rw [h6]
    field_simp
  · filter_upwards [isOpen_saddleDomain.mem_nhds hq, continuous_fst.continuousAt.eventually_ne h0]
      with q' hq' h0'
    obtain ⟨r, hr0, h5⟩ := hr _ (lineOf_mem_bandDomain hq' h0')
    refine ⟨r * (Real.exp (‖q'.1‖ * q'.2) * ‖q'.1‖⁻¹), by positivity, ?_⟩
    rw [h5, mul_smul, mul_smul]
    refine congrArg (fun z : ℂ => r • Real.exp (‖q'.1‖ * q'.2) • z) ?_
    rw [real_smul, div_eq_mul_inv, mul_comm, ofReal_inv]

end LowerSide

end SeibergWitten.HeegaardPlug
