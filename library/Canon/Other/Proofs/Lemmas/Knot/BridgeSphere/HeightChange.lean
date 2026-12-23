import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Position
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changes of height that keep or remove critical points

When near every point the new height of a position is an increasing function of the old one or is
visibly not critical, no critical point appears on the sphere or on the knot, so a position stays
one up to perturbation and neither count rises.

## Main definitions

* `Canon.BridgeSphere.IsScaled`, `Canon.BridgeSphere.IsRegularAt`.

## Main statements

* `Canon.BridgeSphere.IsPrePosition.of_change`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Near `x` the function `g'` is an increasing function of `g` with positive derivative. -/
def IsScaled {X : Type*} [TopologicalSpace X] (g g' : X → ℝ) (x : X) : Prop :=
  ∃ F : ℝ → ℝ, ContDiffAt ℝ ∞ F (g x) ∧ 0 < deriv F (g x) ∧ g' =ᶠ[𝓝 x] F ∘ g

/-- A curve on the unit sphere through `x` along which `g` has non-zero derivative. -/
def IsRegularAt (g : E → ℝ) (x : E) : Prop :=
  ∃ (γ : ℝ → E) (t : ℝ), γ t = x ∧ DifferentiableAt ℝ γ t ∧ (∀ᶠ u in 𝓝 t, ‖γ u‖ = 1) ∧
    deriv (g ∘ γ) t ≠ 0

/-- The inverse of a stereographic chart off its pole. -/
def sphereChartInv (south : Bool) (x : E) : ℝ × ℝ :=
  ((1 + (if south then -1 else 1) * x 2)⁻¹ * x 0, (1 + (if south then -1 else 1) * x 2)⁻¹ * x 1)

lemma sphereChart_den (south : Bool) (y : ℝ × ℝ) :
    1 + (if south then -1 else 1) * sphereChart south y 2 = 2 / (1 + y.1 ^ 2 + y.2 ^ 2) := by
  have : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
  cases south <;> simp [sphereChart] <;> field_simp <;> ring

lemma sphereChartInv_sphereChart (south : Bool) (y : ℝ × ℝ) :
    sphereChartInv south (sphereChart south y) = y := by
  have : 0 < 1 + y.1 ^ 2 + y.2 ^ 2 := by positivity
  simp only [sphereChartInv, sphereChart_den]
  ext <;> simp [sphereChart] <;> field_simp

lemma differentiableAt_sphereChartInv (south : Bool) (y : ℝ × ℝ) :
    DifferentiableAt ℝ (sphereChartInv south) (sphereChart south y) := by
  have hp : ∀ j : Fin 3, DifferentiableAt ℝ (fun x : E => x j) (sphereChart south y) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  have hd : DifferentiableAt ℝ (fun x : E => (1 + (if south then -1 else 1) * x 2)⁻¹)
      (sphereChart south y) :=
    ((hp 2).const_mul _ |>.const_add 1).inv (by rw [sphereChart_den]; positivity)
  exact (hd.mul (hp 0)).prodMk (hd.mul (hp 1))

lemma sphereChart_sphereChartInv (south : Bool) {x : E} (hx : ‖x‖ = 1)
    (h : 1 + (if south then -1 else 1) * x 2 ≠ 0) :
    sphereChart south (sphereChartInv south x) = x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← Tie.norm_sq_coords, hx, one_pow]
  cases south
  · simp only [Bool.false_eq_true, if_false, one_mul] at h
    have hd : 1 + ((1 + x 2)⁻¹ * x 0) ^ 2 + ((1 + x 2)⁻¹ * x 1) ^ 2 = 2 / (1 + x 2) := by
      field_simp; linear_combination hsq
    ext i
    fin_cases i <;> simp [sphereChart, sphereChartInv, hd] <;> field_simp
    linear_combination -hsq
  · simp only [if_true, neg_one_mul, ← sub_eq_add_neg] at h
    have hd : 1 + ((1 - x 2)⁻¹ * x 0) ^ 2 + ((1 - x 2)⁻¹ * x 1) ^ 2 = 2 / (1 - x 2) := by
      field_simp; linear_combination hsq
    ext i
    fin_cases i <;> simp [sphereChart, sphereChartInv, ← sub_eq_add_neg, hd] <;> field_simp
    linear_combination hsq

/-- A regular point is not critical. -/
theorem IsRegularAt.notMem_sphereCritical {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {x : E}
    (h : IsRegularAt g x) : x ∉ sphereCritical g := by
  intro hx
  obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨γ, t, hγt, hγ, hn, hd⟩ := h
  have hi : DifferentiableAt ℝ (fun u => sphereChartInv s (γ u)) t :=
    DifferentiableAt.comp (g := sphereChartInv s) t (hγt.symm ▸ differentiableAt_sphereChartInv s y) hγ
  have hev : g ∘ γ =ᶠ[𝓝 t] (g ∘ sphereChart s) ∘ fun u => sphereChartInv s (γ u) := by
    have hcont : ContinuousAt (fun u => 1 + (if s then -1 else 1) * γ u 2) t :=
      continuousAt_const.add (continuousAt_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt).comp
          hγ.continuousAt))
    have hc : ∀ᶠ u in 𝓝 t, 1 + (if s then -1 else 1) * γ u 2 ≠ 0 :=
      hcont.eventually_ne (by rw [hγt, sphereChart_den]; positivity)
    filter_upwards [hc, hn] with u h1 h2
    simp [comp_apply, sphereChart_sphereChartInv s h2 h1]
  refine hd ?_
  have hz : fderiv ℝ (g ∘ sphereChart s) y = 0 := hy
  rw [hev.deriv_eq, fderiv_comp_deriv t
    ((hg.comp (contDiff_sphereChart s)).differentiable (by simp) _) hi, hγt,
    sphereChartInv_sphereChart, hz]
  rfl

lemma IsScaled.fderiv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g g' : F → ℝ}
    {y : F} (hg : ContDiff ℝ ∞ g) (h : IsScaled g g' y) :
    ∃ c > (0 : ℝ), fderiv ℝ g' y = c • fderiv ℝ g y ∧
      (fderiv ℝ g y = 0 → fderiv ℝ (fderiv ℝ g') y = c • fderiv ℝ (fderiv ℝ g) y) := by
  obtain ⟨φ, hφ, hpos, hev⟩ := h
  replace hφ : ContDiffAt ℝ ∞ (φ : ℝ → ℝ) (g y) := hφ
  have hgd := hg.differentiable (by simp)
  have hφ2 : ContDiffAt ℝ 2 φ (g y) := hφ.of_le (by norm_cast)
  have hnear : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 φ (g z) :=
    hgd.continuous.continuousAt.eventually (hφ2.eventually (by simp))
  have hfd : fderiv ℝ g' =ᶠ[𝓝 y] fun z => deriv φ (g z) • fderiv ℝ g z := by
    filter_upwards [hnear, hev.eventuallyEq_nhds] with z hz he
    rw [he.fderiv_eq]
    exact ((hz.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z (hgd z).hasFDerivAt).fderiv
  refine ⟨deriv φ (g y), hpos, hfd.eq_of_nhds, fun h0 => ?_⟩
  have hdφ : DifferentiableAt ℝ (deriv φ) (g y) :=
    (((hφ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by simp))
  have hc : DifferentiableAt ℝ (fun z => deriv φ (g z)) y := hdφ.comp y (hgd y)
  have hs : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) y
  rw [hfd.fderiv_eq, fderiv_fun_smul hc hs, h0]
  simp

lemma IsScaled.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g g' : X → ℝ}
    {c : Y → X} {y : Y} (h : IsScaled g g' (c y)) (hc : ContinuousAt c y) :
    IsScaled (g ∘ c) (g' ∘ c) y :=
  let ⟨F, hF, hp, hev⟩ := h
  ⟨F, hF, hp, hc.eventually hev⟩

/-- A scaled function has a local maximum only where the function has one. -/
lemma IsScaled.isLocalMax {f f' : ℝ → ℝ} {t : ℝ} (hf : Continuous f) (h : IsScaled f f' t)
    (hm : IsLocalMax f' t) : IsLocalMax f t := by
  obtain ⟨F, hF, hpos, hev⟩ := h
  have hF1 : ∀ᶠ z in 𝓝 (f t), ContDiffAt ℝ 1 F z :=
    (hF.of_le (by simp)).eventually (by simp)
  have hp : ∀ᶠ z in 𝓝 (f t), 0 < deriv F z :=
    ((((hF.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).clm_apply
      contDiffAt_const).continuousAt.eventually_mem (Ioi_mem_nhds hpos))
  obtain ⟨ε, hε, hI⟩ := Metric.eventually_nhds_iff_ball.1 (hF1.and hp)
  have hmono : StrictMonoOn F (Ioo (f t - ε) (f t + ε)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz => ?_) fun z hz => ?_
    · exact (hI z (by rwa [Real.ball_eq_Ioo])).1.continuousAt.continuousWithinAt
    · exact (hI z (by rw [interior_Ioo] at hz; rwa [Real.ball_eq_Ioo])).2
  have hin : ∀ᶠ u in 𝓝 t, f u ∈ Ioo (f t - ε) (f t + ε) :=
    hf.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hin, hev, hm] with u hu hue hum
  have := hev.eq_of_nhds
  simp only [comp_apply] at hue this
  rw [hue, this] at hum
  exact (hmono.le_iff_le hu ⟨by linarith, by linarith⟩).1 hum

/-- If at every point of the sphere and at every parameter of the knot the new height is scaled or
regular, a position up to perturbation gives another, with no new critical point on the sphere
and no more maxima. -/
theorem IsPrePosition.of_change {M : Knot} {φ φ' : AmbientIsotopy} (h : IsPrePosition M φ)
    (hne : ∀ x, ‖x‖ = 1 → φ'.toFun 1 x ≠ 0) (hneK : ∀ t, φ'.toFun 1 (M.curve t) ≠ 0)
    (hS : ∀ x, ‖x‖ = 1 →
      IsScaled (radialHeight φ) (radialHeight φ') x ∨ IsRegularAt (radialHeight φ') x)
    (hK : ∀ t, IsScaled (fun u => radialHeight φ (M.curve u))
        (fun u => radialHeight φ' (M.curve u)) t ∨
      deriv (fun u => radialHeight φ' (M.curve u)) t ≠ 0) :
    IsPrePosition M φ' ∧ sphereCritical (radialHeight φ') ⊆ sphereCritical (radialHeight φ) ∧
      maxima φ' M ≤ maxima φ M := by
  have hg := contDiff_radialHeight φ
  have hg' := contDiff_radialHeight φ'
  have hf : ContDiff ℝ ∞ fun u => radialHeight φ (M.curve u) := hg.comp M.contDiff_curve
  have hsimple : HasSimpleCriticalPoints fun u => radialHeight φ (M.curve u) := by
    rw [radialHeight_curve]; exact h.knot.simple
  have hchart : ∀ s y, fderiv ℝ (radialHeight φ' ∘ sphereChart s) y = 0 →
      IsScaled (radialHeight φ ∘ sphereChart s) (radialHeight φ' ∘ sphereChart s) y := by
    intro s y hy
    rcases hS _ (norm_sphereChart s y) with hsc | hreg
    · exact hsc.comp (contDiff_sphereChart s).continuous.continuousAt
    · exact absurd (mem_iUnion.2 ⟨s, y, hy, rfl⟩ : sphereChart s y ∈ sphereCritical _)
        (hreg.notMem_sphereCritical hg')
  have hderiv : ∀ {f f' : ℝ → ℝ} {t}, ContDiff ℝ ∞ f → IsScaled f f' t →
      ∃ c > (0 : ℝ), deriv f' t = c * deriv f t ∧
        (deriv f t = 0 → deriv (deriv f') t = c * deriv (deriv f) t) := by
    intro f f' t hf hsc
    obtain ⟨F, hF, hpos, hev⟩ := hsc
    have hd := contDiff_infty_iff_deriv.1 hf
    have hF2 : ContDiffAt ℝ 2 F (f t) := hF.of_le (by norm_cast)
    have hnear : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ 2 F (f u) :=
      hd.1.continuous.continuousAt.eventually (hF2.eventually (by simp))
    have hfd : deriv f' =ᶠ[𝓝 t] fun u => deriv F (f u) * deriv f u := by
      filter_upwards [hnear, hev.eventuallyEq_nhds] with u hu he
      rw [he.deriv_eq]
      exact deriv_comp u (hu.differentiableAt (by simp)) (hd.1 u)
    refine ⟨deriv F (f t), hpos, hfd.eq_of_nhds, fun h0 => ?_⟩
    have hdF : DifferentiableAt ℝ (deriv F) (f t) :=
      ((hF2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by simp)
    have e : HasDerivAt (fun u => deriv F (f u) * deriv f u) _ t :=
      (hdF.hasDerivAt.comp t (hd.1 t).hasDerivAt).mul (hd.2.differentiable (by simp) t).hasDerivAt
    rw [hfd.deriv_eq, e.deriv, h0]
    simp
  refine ⟨⟨⟨fun t => by rw [Knot.move_curve_apply]; exact hneK t, ?_⟩, hne, fun s y hy u hu => ?_,
    fun t ht => ?_⟩, fun x hx => ?_, ?_⟩
  · rw [← radialHeight_curve]
    intro t ht
    rcases hK t with hsc | hreg
    · obtain ⟨c, hc, h1, h2⟩ := hderiv hf hsc
      rw [h1] at ht
      have h0 := (mul_eq_zero.1 ht).resolve_left hc.ne'
      rw [h2 h0]
      exact mul_ne_zero hc.ne' (hsimple t h0)
    · exact absurd ht hreg
  · obtain ⟨c, hc, h1, h2⟩ := (hchart s y hy).fderiv_eq (hg.comp (contDiff_sphereChart s))
    rw [h1, smul_eq_zero] at hy
    have h0 := hy.resolve_left hc.ne'
    refine h.morse s y h0 u fun v => ?_
    simpa [h2 h0, hc.ne'] using hu v
  · rcases hK t with hsc | hreg
    · obtain ⟨c, hc, h1, -⟩ := hderiv hf hsc
      rw [h1]
      exact mul_ne_zero hc.ne' (h.deriv_ne_zero t ht)
    · exact hreg
  · obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨c, hc, h1, -⟩ := (hchart s y hy).fderiv_eq (hg.comp (contDiff_sphereChart s))
    have hy' : fderiv ℝ (radialHeight φ' ∘ sphereChart s) y = 0 := hy
    rw [h1, smul_eq_zero] at hy'
    exact mem_iUnion.2 ⟨s, y, hy'.resolve_left hc.ne', rfl⟩
  · refine ncard_le_ncard ?_ (hsimple.finite_peaks hf fun t => by simp [M.periodic_curve t])
    rintro - ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rcases hK t with hsc | hreg
    · exact hsc.isLocalMax hf.continuous ht
    · exact absurd ht.deriv_eq_zero hreg

end Canon.BridgeSphere
