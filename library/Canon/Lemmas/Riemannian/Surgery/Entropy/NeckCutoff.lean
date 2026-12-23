/-
Layers of cutoffs from a coordinate along a neck, and the loss of entropy.
-/
import Canon.Lemmas.Riemannian.Surgery.Entropy.Layers
import Canon.Lemmas.Riemannian.Surgery.Entropy.Transfer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cutoffs along a neck

A smooth function `s`, thought of as a coordinate along a neck that grows towards the cap, gives
the pairs `cos θ(s - 2j)`, `sin θ(s - 2j)`, where `θ` climbs from `0` to `π/2` on `[0, 1]`. With
`|ds|² ≤ G_j` on the band `2j < s < 2j + 1`, entropy at least `μ + B_j` beyond the level `2j` and
an isometry of `{s ≤ 2N + 1}` into a manifold of entropy at least `μ`, the entropy is at least
`μ` less `A_N ∏_{j<N} A_j / (A_j + B_j)`, `A_j = 4τ K G_j + 2`.

* `Riemannian.Surgery.exists_angle`: the angle.
* `Riemannian.Surgery.exists_cutoffs_of_neckCoordinate`: the cutoffs.
* `Riemannian.Surgery.le_entropy_of_neckCoordinate`: the bound, `K = angleSpeed` a universal constant.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Filter Set

namespace Riemannian.Surgery

/-- A smooth angle that vanishes exactly up to `0`, is `π/2` from `1` on and has bounded speed. -/
theorem exists_angle : ∃ θ : ℝ → ℝ, ∃ K : ℝ, 0 < K ∧ ContDiff ℝ ∞ θ ∧
    (∀ x, θ x ∈ Icc 0 (Real.pi / 2)) ∧ (∀ x, θ x = 0 ↔ x ≤ 0) ∧
    (∀ x, 1 ≤ x → θ x = Real.pi / 2) ∧ ∀ x, deriv θ x ^ 2 ≤ K := by
  set θ : ℝ → ℝ := fun x => Real.pi / 2 * Real.smoothTransition x with hθ
  have hs : ContDiff ℝ ∞ θ := contDiff_const.mul Real.smoothTransition.contDiff
  have hc : Continuous fun x => deriv θ x ^ 2 :=
    ((hs.continuous_deriv (by simp)).pow 2)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hc.continuousOn
  refine ⟨θ, max K 1, lt_max_of_lt_right one_pos, hs, fun x => ⟨?_, ?_⟩, fun x => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg x)
  · exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one x)
  · simp [hθ, Real.smoothTransition.zero_iff_nonpos, Real.pi_ne_zero]
  · simp [hθ, Real.smoothTransition.one_of_one_le hx]
  · by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (le_abs_self _).trans ((hK x hx).trans (le_max_left _ _))
    · have h0 : deriv θ x = 0 := by
        rcases not_and_or.1 hx with h | h <;> rw [not_le] at h
        · have : θ =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds h] with z hz
            simp [hθ, Real.smoothTransition.zero_of_nonpos (le_of_lt hz)]
          rw [this.deriv_eq, deriv_const]
        · have : θ =ᶠ[𝓝 x] fun _ => Real.pi / 2 := by
            filter_upwards [Ioi_mem_nhds h] with z hz
            simp [hθ, Real.smoothTransition.one_of_one_le (le_of_lt hz)]
          rw [this.deriv_eq, deriv_const]
      rw [h0]
      norm_num

/-- The bound of the speed of the angle. -/
noncomputable def angleSpeed : ℝ := exists_angle.choose_spec.choose

/-- The bound of the speed is positive. -/
theorem angleSpeed_pos : 0 < angleSpeed := exists_angle.choose_spec.choose_spec.1

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The squared gradient of a function of a function. -/
theorem gradInner_comp {F : ℝ → ℝ} (hF : Differentiable ℝ F) {s : M → ℝ}
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s) (x : M) :
    Global.gradInner g (fun z => F (s z)) (fun z => F (s z)) x =
      deriv F (s x) ^ 2 * Global.gradInner g s s x := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : Global.chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (Global.chartPt x) = x := c.left_inv (mem_chart_source _ x)
  refine Coord.gradInner_of_pd_eq fun i => ?_
  show Coord.pd i (fun z => F ((s ∘ c.symm) z)) (Global.chartPt x) = _
  rw [Coord.pd_comp (Coord.differentiableAt_of_contDiffOn c.open_target
    (Global.contDiffOn_comp_symm (chart_mem_atlas _ x) hs) hy) (hF _) i, Function.comp_apply, hl]

/-- **The cutoffs along a neck coordinate.** -/
theorem exists_cutoffs_of_neckCoordinate {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} {s : M → ℝ} {G : ℕ → ℝ}
    (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    (hgrad : ∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
      Global.gradInner g s s x ≤ G j) :
    ∃ φ ψ : ℕ → M → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ j)) ∧
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ j)) ∧ (∀ (j : ℕ) x, φ j x ^ 2 + ψ j x ^ 2 = 1) ∧
      (∀ (j : ℕ) x, 0 ≤ φ j x) ∧ (∀ (j : ℕ) x, 0 ≤ ψ j x) ∧ (∀ (j : ℕ) x, ψ (j + 1) x ≠ 0 → ψ j x = 1) ∧
      (∀ (j : ℕ) x, 2 * (j : ℝ) + 1 ≤ s x → φ j x = 0) ∧
      (∀ (j : ℕ) x, s x ≤ 2 * (j : ℝ) → ψ j x = 0) ∧
      ∀ j ≤ N, ∀ x, φ j x ≠ 0 → ψ j x ≠ 0 →
        4 * τ * (Global.gradInner g (φ j) (φ j) x + Global.gradInner g (ψ j) (ψ j) x) +
          (Real.negMulLog (φ j x ^ 2) + Real.negMulLog (ψ j x ^ 2)) ≤
            4 * τ * angleSpeed * G j + 2 := by
  obtain ⟨hK, hθs, hθI, hθ0, hθ1, hθd⟩ := exists_angle.choose_spec.choose_spec
  set θ := exists_angle.choose
  set K := angleSpeed
  replace hK : 0 < K := hK
  replace hθd : ∀ x, deriv θ x ^ 2 ≤ K := hθd
  set φ : ℕ → M → ℝ := fun j x => Real.cos (θ (s x - 2 * j)) with hφdef
  set ψ : ℕ → M → ℝ := fun j x => Real.sin (θ (s x - 2 * j)) with hψdef
  have hshift : ∀ j : ℕ, ContDiff ℝ ∞ fun r : ℝ => θ (r - 2 * j) := fun j =>
    hθs.comp (contDiff_id.sub contDiff_const)
  have hφs : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ j) := fun j =>
    (Real.contDiff_cos.comp (hshift j)).contMDiff.comp hs
  have hψs : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ j) := fun j =>
    (Real.contDiff_sin.comp (hshift j)).contMDiff.comp hs
  have hcos : ∀ (j : ℕ) x, 2 * (j : ℝ) + 1 ≤ s x → φ j x = 0 := fun j x hx => by
    show Real.cos (θ (s x - 2 * j)) = 0
    rw [hθ1 _ (by linarith), Real.cos_pi_div_two]
  have hsin : ∀ (j : ℕ) x, s x ≤ 2 * (j : ℝ) → ψ j x = 0 := fun j x hx => by
    show Real.sin (θ (s x - 2 * j)) = 0
    rw [(hθ0 _).2 (by linarith), Real.sin_zero]
  refine ⟨φ, ψ, hφs, hψs, fun j x => Real.cos_sq_add_sin_sq _, fun j x =>
    Real.cos_nonneg_of_mem_Icc ⟨le_trans (neg_nonpos.2 (by positivity)) (hθI _).1, (hθI _).2⟩,
    fun j x => Real.sin_nonneg_of_nonneg_of_le_pi (hθI _).1
      ((hθI _).2.trans (by linarith [Real.pi_pos])),
    fun j x hx => ?_, hcos, hsin, fun j hj x hxφ hxψ => ?_⟩
  · show Real.sin (θ (s x - 2 * j)) = 1
    have : 2 * ((j + 1 : ℕ) : ℝ) < s x := not_le.1 fun h' => hx (hsin (j + 1) x h')
    push_cast at this
    rw [hθ1 _ (by linarith), Real.sin_pi_div_two]
  · have h1 : 2 * (j : ℝ) < s x := not_le.1 fun h' => hxψ (hsin j x h')
    have h2 : s x < 2 * j + 1 := not_le.1 fun h' => hxφ (hcos j x h')
    have hd : DifferentiableAt ℝ (fun r : ℝ => θ (r - 2 * j)) (s x) :=
      ((hshift j).differentiable (by simp)).differentiableAt
    have hdd : deriv (fun r : ℝ => θ (r - 2 * j)) (s x) = deriv θ (s x - 2 * j) :=
      deriv_comp_sub_const θ (2 * (j : ℝ)) (s x)
    have ec : deriv (fun r : ℝ => Real.cos (θ (r - 2 * j))) (s x) =
        -Real.sin (θ (s x - 2 * j)) * deriv θ (s x - 2 * j) := by
      rw [deriv_cos hd, hdd]
    have es : deriv (fun r : ℝ => Real.sin (θ (r - 2 * j))) (s x) =
        Real.cos (θ (s x - 2 * j)) * deriv θ (s x - 2 * j) := by
      rw [deriv_sin hd, hdd]
    have hgsum : Global.gradInner g (φ j) (φ j) x + Global.gradInner g (ψ j) (ψ j) x =
        deriv θ (s x - 2 * j) ^ 2 * Global.gradInner g s s x := by
      simp only [hφdef, hψdef]
      rw [gradInner_comp g (F := fun r => Real.cos (θ (r - 2 * j)))
          ((Real.contDiff_cos.comp (hshift j)).differentiable (by simp)) hs,
        gradInner_comp g (F := fun r => Real.sin (θ (r - 2 * j)))
          ((Real.contDiff_sin.comp (hshift j)).differentiable (by simp)) hs, ec, es]
      linear_combination (deriv θ (s x - 2 * j) ^ 2 * Global.gradInner g s s x) *
        Real.sin_sq_add_cos_sq (θ (s x - 2 * j))
    have hle : deriv θ (s x - 2 * j) ^ 2 * Global.gradInner g s s x ≤ K * G j :=
      mul_le_mul (hθd _) (hgrad j hj x h1 h2) (Global.gradInner_self_nonneg g s x) hK.le
    rw [hgsum]
    have e1 := Real.negMulLog_le_one_sub_self (sq_nonneg (φ j x))
    have e2 := Real.negMulLog_le_one_sub_self (sq_nonneg (ψ j x))
    have e3 := mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ)
    linarith [sq_nonneg (φ j x), sq_nonneg (ψ j x)]

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
  [IsManifold (𝓡 n) ∞ N'] [CompactSpace N'] [T2Space N'] [MeasurableSpace N'] [BorelSpace N']
  (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N' => TangentSpace (𝓡 n) x))

/-- **The loss of entropy along a neck coordinate.** -/
theorem le_entropy_of_neckCoordinate {τ μ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} {s : M → ℝ} {G B : ℕ → ℝ}
    {Φ : OpenPartialHomeomorph M N'} (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ s)
    (hG : ∀ j ≤ N, 0 ≤ G j) (hB : ∀ j ≤ N, 0 ≤ B j)
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hΦ' : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    (hU : {x | s x ≤ 2 * N + 1} ⊆ Φ.source)
    (hμ : ∀ u : N' → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure h) = 1 → μ ≤ Global.entropy h τ u)
    (hgrad : ∀ j ≤ N, ∀ x, 2 * (j : ℝ) < s x → s x < 2 * j + 1 →
      Global.gradInner g s s x ≤ G j)
    (hin : ∀ j ≤ N, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      (∀ x, s x ≤ 2 * (j : ℝ) → v x = 0) →
      (μ + B j) * (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) +
        Real.negMulLog (∫ x, v x ^ 2 ∂(Riemannian.volumeMeasure g)) ≤ Global.entropySq g τ v)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hone : ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1) :
    μ - (4 * τ * angleSpeed * G N + 2) * ∏ j ∈ Finset.range N,
      (4 * τ * angleSpeed * G j + 2) / (4 * τ * angleSpeed * G j + 2 + B j) ≤
        Global.entropy g τ u := by
  obtain ⟨φ, ψ, hφs, hψs, h1, hφ0, hψ0, hnest, hcos, hsin, hA⟩ :=
    exists_cutoffs_of_neckCoordinate g hτ hs hgrad
  refine le_entropy_of_layers g (A := fun j => 4 * τ * angleSpeed * G j + 2) (fun j _ => hφs j)
    (fun j _ => hψs j) (fun j _ => h1 j) (fun j _ => hφ0 j) (fun j _ => hψ0 j)
    (fun j _ => hnest j) (fun j hj => ?_) hB hA (fun j hj v hv hvφ => ?_)
    (fun j hj v hv hvψ => hin j hj v hv fun x hx => hvψ x (hsin j x hx)) hu hpos hone
  · have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ) angleSpeed_pos.le)
      (hG j hj)
    linarith
  · refine le_entropySq_of_localIsometry hΦ hΦ' hiso hτ hμ hv (subset_trans ?_ hU)
    refine closure_minimal (fun x hx => ?_) (isClosed_le hs.continuous continuous_const)
    show s x ≤ 2 * (N : ℝ) + 1
    refine le_of_not_gt fun h' => hx (hvφ x (hcos j x ?_))
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    linarith

end Riemannian.Surgery
