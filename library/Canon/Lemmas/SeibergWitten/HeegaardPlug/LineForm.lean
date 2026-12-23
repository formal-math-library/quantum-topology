/-
The one-form of a Heegaard plug on the lines of the plug.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Core

/-!
# The one-form on the lines of the plug

* `SeibergWitten.HeegaardPlug.Plug.exists_abs_form_le`: on the lines of the plug the one-form is
  bounded by the differential of the time.
-/

open Filter Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- On the kernel of a two-form in dimension three any two one-forms are proportional. -/
theorem apply_mul_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Basis (Fin 3) ℝ E) (η τ : E [⋀^Fin 1]→L[ℝ] ℝ) (θ : E [⋀^Fin 2]→L[ℝ] ℝ) {v : E}
    (hv : ∀ w, θ ![v, w] = 0) : η ![v] * ∑ k, τ ![e k] * θ ![e (k + 1), e (k + 2)] =
      τ ![v] * ∑ k, η ![e k] * θ ![e (k + 1), e (k + 2)] := by
  have h1 (ζ : E [⋀^Fin 1]→L[ℝ] ℝ) : ζ ![v] = ∑ k, e.repr v k * ζ ![e k] := by
    conv_lhs => rw [← e.sum_repr v]
    change ζ.curryLeft (∑ k, e.repr v k • e k) ![] = _
    rw [map_sum, ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  have h2 (w : E) : ∑ k, e.repr v k * θ ![e k, w] = 0 := by
    rw [← hv w]
    conv_rhs => rw [← e.sum_repr v]
    change _ = θ.curryLeft (∑ k, e.repr v k • e k) ![w]
    rw [map_sum, ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul]; rfl
  have h3 (x : E) : θ ![x, x] = 0 :=
    θ.map_eq_zero_of_eq ![x, x] (show ![x, x] 0 = ![x, x] 1 from rfl) zero_ne_one
  have h4 (j k : Fin 3) : θ ![e j, e k] = -θ ![e k, e j] := by
    refine Eq.trans (congrArg θ (funext fun i => ?_))
      (θ.toAlternatingMap.map_swap ![e k, e j] (zero_ne_one (α := Fin 2)))
    fin_cases i <;> rfl
  have h5 := h2 (e 0)
  have h6 := h2 (e 1)
  have h7 := h2 (e 2)
  have h8 (ζ : E [⋀^Fin 1]→L[ℝ] ℝ) : ∑ k, ζ ![e k] * θ ![e (k + 1), e (k + 2)] =
      ζ ![e 0] * θ ![e 1, e 2] + ζ ![e 1] * θ ![e 2, e 0] + ζ ![e 2] * θ ![e 0, e 1] :=
    Fin.sum_univ_three _
  rw [h1 η, h1 τ, h8, h8]
  simp only [Fin.sum_univ_three, h3, mul_zero, zero_add, add_zero] at h5 h6 h7 ⊢
  rw [h4 1 0] at h5
  rw [h4 2 1] at h6
  rw [h4 0 2] at h7
  linear_combination (τ ![e 1] * η ![e 2] - τ ![e 2] * η ![e 1]) * h5 +
    (τ ![e 2] * η ![e 0] - τ ![e 0] * η ![e 2]) * h6 +
    (τ ![e 0] * η ![e 1] - τ ![e 1] * η ![e 0]) * h7

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X} {η τ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Near a point at which a one-form `τ` does not vanish on the kernel of a two-form, any other
one-form is bounded by `τ` on this kernel. -/
theorem exists_eventually_abs_le {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) (hτ : IsSmoothForm (𝓡 3) τ) (hθ : IsSmoothForm (𝓡 3) θ) {x₀ : M}
    (e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (h : ∑ k, τ x₀ ![e k] * θ x₀ ![e (k + 1), e (k + 2)] ≠ 0) : ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀,
      ∀ v : EuclideanSpace ℝ (Fin 3), (∀ w, θ x ![v, w] = 0) → |η x ![v]| ≤ C * |τ x ![v]| := by
  set φ := extChartAt (𝓡 3) x₀
  have h0 {k : ℕ} {ζ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
      (hζ : IsSmoothForm (𝓡 3) ζ) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
      ContinuousAt (fun z => formInChartB (𝓡 3) x₀ ζ z v) (φ x₀) :=
    ((hζ.contDiffWithinAt x₀).continuousWithinAt.continuousAt (by simp)).eval_const v
  set D : ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun ζ z => ∑ k, formInChartB (𝓡 3) x₀ ζ z ![e k] *
      formInChartB (𝓡 3) x₀ θ z ![e (k + 1), e (k + 2)]
  have h1 {ζ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
      (hζ : IsSmoothForm (𝓡 3) ζ) : ContinuousAt (D ζ) (φ x₀) :=
    tendsto_finsetSum _ fun k _ => (h0 hζ _).mul (h0 hθ _)
  have h2 : D τ (φ x₀) ≠ 0 := by
    refine ne_of_eq_of_ne (Finset.sum_congr rfl fun k _ => ?_) h
    rw [formInChart_self, formInChart_self]
    rfl
  refine ⟨|D η (φ x₀) / D τ (φ x₀)| + 1, ?_⟩
  have h3 : ∀ᶠ z in 𝓝 (φ x₀), ∀ v : EuclideanSpace ℝ (Fin 3), (∀ w, θ (φ.symm z) ![v, w] = 0) →
      |η (φ.symm z) ![v]| ≤ (|D η (φ x₀) / D τ (φ x₀)| + 1) * |τ (φ.symm z) ![v]| := by
    filter_upwards [(h1 hτ).eventually_ne h2, ((h1 hη).div (h1 hτ) h2).abs.eventually_lt_const
      (lt_add_one _), extChartAt_target_mem_nhds x₀] with z hz hz' hzt v hv
    have hx : φ.symm z ∈ φ.source := φ.map_target hzt
    obtain ⟨u, rfl⟩ : ∃ u, tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z) u = v :=
      ⟨tangentCoordChange (𝓡 3) (φ.symm z) x₀ (φ.symm z) v, (tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source _))⟩
    have h4 (ζ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
        ζ (φ.symm z) ![tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z) u] =
          formInChartB (𝓡 3) x₀ ζ z ![u] := by
      rw [formInChart_apply]
      refine congrArg (ζ (φ.symm z)) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      rfl
    have h5 := apply_mul_sum_eq e (formInChartB (𝓡 3) x₀ η z) (formInChartB (𝓡 3) x₀ τ z)
      (formInChartB (𝓡 3) x₀ θ z) (v := u) fun w => by
        rw [formInChart_apply, ← hv (tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z) w)]
        refine congrArg (θ (φ.symm z)) (funext fun i => ?_)
        fin_cases i <;> rfl
    have h6 : formInChartB (𝓡 3) x₀ η z ![u] =
        D η z / D τ z * formInChartB (𝓡 3) x₀ τ z ![u] := by
      rw [div_mul_eq_mul_div, eq_div_iff hz, mul_comm (D η z)]
      exact h5
    rw [h4 η, h4 τ, h6, abs_mul]
    exact mul_le_mul_of_nonneg_right hz'.le (abs_nonneg _)
  filter_upwards [(continuousAt_extChartAt x₀).eventually h3,
    extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx hxs
  rwa [φ.left_inv hxs] at hx

/-- The exterior derivative of a multiple of `y` times the angle form of `w` in the coordinates
`(w, y)`. -/
theorem extDeriv_apply_angle {ξ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ} {p : ℂ × ℝ} {σ : ℝ}
    (h : DifferentiableAt ℝ ξ p) (h' : ∀ v : ℂ × ℝ,
      (fun q => ξ q ![v]) =ᶠ[𝓝 p] fun q => σ * (q.2 * (conj q.1 * v.1).im)) (u : ℂ × ℝ) :
    extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) ξ p ![u, (0, 1)] = -(σ * (conj p.1 * u.1).im) := by
  have h1 : fderiv ℝ (fun q => ξ q ![((0, 1) : ℂ × ℝ)]) p u = 0 := by
    rw [(h' _).fderiv_eq]
    simp
  have h2 : fderiv ℝ (fun q => ξ q ![u]) p (0, 1) = σ * (conj p.1 * u.1).im := by
    rw [(h' u).fderiv_eq]
    set L : ℂ →L[ℝ] ℝ := Complex.imCLM ∘L
      ((ContinuousLinearMap.mul ℝ ℂ).flip u.1 ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    have h3 : HasFDerivAt (fun q : ℂ × ℝ => σ * (q.2 * (conj q.1 * u.1).im))
        (σ • (p.2 • (L ∘L .fst ℝ ℂ ℝ) + L p.1 • .snd ℝ ℂ ℝ)) p :=
      (hasFDerivAt_snd.fun_mul (L.hasFDerivAt.comp p hasFDerivAt_fst)).const_mul σ
    rw [h3.fderiv]
    change σ * (p.2 * L 0 + L p.1 * 1) = σ * L p.1
    rw [map_zero, mul_zero, zero_add, mul_one]
  exact (extDeriv_oneForm_apply h u (0, 1)).trans (by rw [h1, h2, zero_sub])

/-- A one-form that is a multiple of `y` times the angle form of `w` in the coordinates `(w, y)`
vanishes on the kernel of its exterior derivative. -/
theorem apply_eq_zero_of_extDeriv {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hη : IsSmoothForm (𝓡 3) η) {σ : ℝ}
    (h : ∀ p ∈ f.source, ∀ v : ℂ × ℝ, η (f p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v) =
      σ * (p.2 * (conj p.1 * v.1).im)) {x : M} (hx : x ∈ f.target) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ w, extDeriv (𝓡 3) η x ![v, w] = 0) : η x (fun _ => v) = 0 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ f.source, f p = x := ⟨f.symm x, f.map_target hx, f.right_inv hx⟩
  obtain ⟨u, rfl⟩ := ((hf.isLocalDiffeomorphAt hp).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  set ξ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f η
  have h1 (v : ℂ × ℝ) : (fun q => ξ q ![v]) =ᶠ[𝓝 p] fun q => σ * (q.2 * (conj q.1 * v.1).im) := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq
    refine Eq.trans (congrArg (η (f q)) (funext fun i => ?_)) (h q hq v)
    rw [Subsingleton.elim i 0]
    rfl
  have h2 : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f q := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq using
      hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hq)
  have h3 : DifferentiableAt ℝ ξ p := by
    have h := contDiffWithinAt_formInChart_pullback h2 (hη.contDiffWithinAt (f p))
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at h
    exact h.differentiableAt (by simp)
  have h4 : extDeriv 𝓘(ℝ, ℂ × ℝ) (M := ℂ × ℝ) ξ p ![u, (0, 1)] = 0 := by
    refine (congrArg (fun ζ : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, (0, 1)])
      (extDeriv_pullback_apply h2 (hη.differentiableWithinAt (f p)))).trans ?_
    refine Eq.trans (congrArg (extDeriv (𝓡 3) η (f p)) (funext fun i => ?_))
      (hv (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (0, 1)))
    fin_cases i <;> rfl
  have h5 : σ * (conj p.1 * u.1).im = 0 :=
    neg_eq_zero.1 ((extDeriv_apply_angle h3 h1 u).symm.trans h4)
  refine (h p hp u).trans ?_
  rw [mul_left_comm, h5, mul_zero]

/-- On the lines of the plug the one-form is bounded by the differential of the time. -/
theorem Plug.exists_abs_form_le [CompactSpace M] [T2Space X] (hβ : cylinder 1 0 3 ⊆ β.source)
    (P : Plug o ι a b c μ β) :
    ∃ C : ℝ, ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) → |P.form x fun _ => v| ≤
        C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)| := by
  refine (P.isClosed_core hβ).isCompact.induction_on (p := fun s => ∃ C : ℝ, ∀ x ∈ s,
    ∀ v : EuclideanSpace ℝ (Fin 3), (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
      |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    ⟨0, fun x hx => hx.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hst hx)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx v hv => ?_⟩) fun x hx => ?_
  · rcases hx with hx | hx
    exacts [(hC x hx v hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
      (hC' x hx v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))]
  by_cases hl : ∃ i, x = P.lower i 0
  · obtain ⟨i, rfl⟩ := hl
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((P.lower i).open_target.mem_nhds
      ((P.lower i).map_source (P.lower_source i))), 0, fun x hx v hv => ?_⟩
    rw [apply_eq_zero_of_extDeriv (P.isSmoothChart_lower i) P.isSmoothForm (σ := -1)
      (fun p hp v => by rw [neg_one_mul, P.form_lower i p hp v]) hx hv, abs_zero, zero_mul]
  by_cases hu : ∃ i, x = P.upper i 0
  · obtain ⟨i, rfl⟩ := hu
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((P.upper i).open_target.mem_nhds
      ((P.upper i).map_source (P.upper_source i))), 0, fun x hx v hv => ?_⟩
    rw [apply_eq_zero_of_extDeriv (P.isSmoothChart_upper i) P.isSmoothForm (σ := 1)
      (fun p hp v => by rw [one_mul, P.form_upper i p hp v]) hx hv, abs_zero, zero_mul]
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  set e : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := ((finBasis ℝ
    (EuclideanSpace ℝ (Fin 3))).adjustToOrientation (o.toFun x)).reindex
      (finCongr finrank_euclideanSpace_fin)
  have h1 := P.pos x hx (not_exists.1 hl) (not_exists.1 hu) e
    (Basis.orientation_adjustToOrientation _ _)
  have h2 (y : M) (v : EuclideanSpace ℝ (Fin 3)) : differential (𝓡 3) P.time y ![v] =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time y v :=
    differential_apply (P.contMDiff_time.mdifferentiable (by simp) y) v
  obtain ⟨C, hC⟩ := exists_eventually_abs_le P.isSmoothForm
    (isSmoothForm_differential P.contMDiff_time) P.isSmoothForm.extDeriv e (x₀ := x)
    (ne_of_eq_of_ne (Finset.sum_congr rfl fun k _ => congrArg (· * _) (h2 x (e k))) h1.ne')
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun y hy v hv => ?_⟩
  refine le_of_eq_of_le ?_ ((hy v hv).trans_eq (congrArg (C * |·|) (h2 y v)))
  exact congrArg (fun w => |P.form y w|) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

end SeibergWitten.HeegaardPlug
