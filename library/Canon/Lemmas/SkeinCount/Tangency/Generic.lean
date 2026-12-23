/-
Generic tangencies to the third axis, in any coordinates of the plane.
-/
import Canon.Lemmas.SkeinCount.Tangency.Unfolding

/-!
# Generic tangencies

Let the arcs `x ↦ (κ t x, z t x)` of `ℝ³` be tangent to the third axis at `x₀` at the time `t₀`, and
let the projections `κ t` to the plane unfold a semi-cubical cusp versally.  After a rotation of the
plane the cusp has the direction of the first axis, and the arcs have the normal form.

## Main results

* `SkeinsOnBranes.exists_axialFamily`: the coordinates in which the arcs are the model.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {t₀ x₀ : ℝ}

/-- The iterated derivatives of a linear function of a curve. -/
theorem iterate_deriv_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →L[ℝ] F) (k : ℕ) :
    ∀ {c : ℝ → E}, ContDiff ℝ ∞ c → deriv^[k] (fun x => l (c x)) = fun x => l (deriv^[k] c x) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro c hc
    have h1 : deriv (fun x => l (c x)) = fun x => l (deriv c x) := funext fun x =>
      (l.hasFDerivAt.comp_hasDerivAt x (hc.differentiable (by simp) x).hasDerivAt).deriv
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1]
    exact ih (contDiff_infty_iff_deriv.1 hc).2

/-- The rotation of the first two coordinates, with a dilation, which carries `(a, b)` to the first
axis. -/
def planeTurn (a b : ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.pi ![a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1,
    a • ContinuousLinearMap.proj 1 - b • ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 2]

theorem det_planeTurn (a b : ℝ) : (planeTurn a b).det = a ^ 2 + b ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, planeTurn]
  ring

theorem isAxialFamily_planeTurn {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) {T : Set ℝ}
    {V : ℝ → Set (Fin 3 → ℝ)} (hV : IsOpen {q : ℝ × (Fin 3 → ℝ) | q.1 ∈ T ∧ q.2 ∈ V q.1}) :
    IsAxialFamily T (fun t => planeTurn a b ⁻¹' V t) V fun _ => planeTurn a b where
  isOpen := hV.preimage (continuous_fst.prodMk ((planeTurn a b).continuous.comp continuous_snd))
  contDiffOn := ((planeTurn a b).contDiff.comp contDiff_snd).contDiffOn
  bijOn t _ := by
    have h1 := (LinearMap.equivOfDetNeZero _ ((det_planeTurn a b).trans_ne h.ne')).bijective
    refine ⟨fun v hv => hv, h1.injective.injOn, fun w hw => ?_⟩
    obtain ⟨v, rfl⟩ := h1.surjective w
    exact ⟨v, hw, rfl⟩
  det_pos t _ v _ := by rwa [(planeTurn a b).fderiv, det_planeTurn]
  axial t _ v _ := ⟨1, by
    rw [(planeTurn a b).fderiv]
    funext i
    fin_cases i <;> simp [planeTurn]⟩

/-- The determinant of two independent vectors of the plane. -/
theorem det_ne_zero_of_linearIndependent {v w : ℝ × ℝ} (h : LinearIndependent ℝ ![v, w]) :
    v.1 * w.2 - v.2 * w.1 ≠ 0 := by
  intro h0
  rw [LinearIndependent.pair_iff] at h
  have e1 := (h w.2 (-v.2) (Prod.ext (by simp; linarith) (by simp; ring))).2
  have e2 := (h w.1 (-v.1) (Prod.ext (by simp; ring) (by simp; linarith))).2
  have e3 := (h 1 0 (Prod.ext (by simpa using e2) (by simpa using e1))).1
  exact one_ne_zero e3

/-- **Generic tangencies to the third axis are the model.** -/
theorem exists_axialFamily {κ : ℝ → ℝ → ℝ × ℝ} {z : ℝ → ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ fun q : ℝ × ℝ => κ q.1 q.2) (hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => z q.1 q.2)
    (h1 : deriv (κ t₀) x₀ = 0)
    (h2 : LinearIndependent ℝ ![deriv^[2] (κ t₀) x₀, deriv^[3] (κ t₀) x₀])
    (h3 : LinearIndependent ℝ ![deriv^[2] (κ t₀) x₀, deriv (fun t => deriv (κ t) x₀) t₀])
    (h4 : deriv (z t₀) x₀ ≠ 0) {f : ℝ → ℝ → Fin 3 → ℝ}
    (hf : ∀ t x, f t x = ![(κ t x).1, (κ t x).2, z t x])
    (hsep : ∀ O ∈ 𝓝 x₀, ∀ᶠ q : ℝ × (Fin 3 → ℝ) in 𝓝 (t₀, f t₀ x₀), ∀ x, f q.1 x = q.2 → x ∈ O)
    {T₀ : Set ℝ} (hT₀ : T₀ ∈ 𝓝 t₀) :
    ∃ (e : ℝ) (T : Set ℝ) (g : ℝ → ℝ) (V : ℝ → Set (Fin 3 → ℝ))
      (ψ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (θ : ℝ → ℝ → ℝ), (e = 1 ∨ e = -1) ∧ T ⊆ T₀ ∧
      IsTimeChange g T t₀ ∧ IsAxialFamily T V (fun _ => univ) ψ ∧ f t₀ x₀ ∈ V t₀ ∧
      ∀ t ∈ T, ContDiff ℝ ∞ (θ t) ∧ (∀ y, 0 < deriv (θ t) y) ∧
        BijOn (θ t) univ {x | f t x ∈ V t} ∧ ∀ y, ψ t (f t (θ t y)) = tangencyArc e (g t) y := by
  set v := deriv^[2] (κ t₀) x₀ with hv
  have hv0 : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have h5 := det_ne_zero_of_linearIndependent h2
    by_contra h6
    have h7 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h8 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    simp [h7, h8] at h5
  let R := planeTurn v.1 v.2
  let l : ℝ × ℝ →L[ℝ] ℝ := v.1 • .fst ℝ ℝ ℝ + v.2 • .snd ℝ ℝ ℝ
  let l' : ℝ × ℝ →L[ℝ] ℝ := v.1 • .snd ℝ ℝ ℝ - v.2 • .fst ℝ ℝ ℝ
  have e0 (t : ℝ) : (fun x => R (f t x) 0) = fun x => l (κ t x) := by
    funext x
    simp [R, planeTurn, hf, l]
  have e1 (t : ℝ) : (fun x => R (f t x) 1) = fun x => l' (κ t x) := by
    funext x
    simp [R, planeTurn, hf, l']
  have e2 (t : ℝ) : (fun x => R (f t x) 2) = z t := by
    funext x
    simp [R, planeTurn, hf]
  have hκt (t : ℝ) : ContDiff ℝ ∞ (κ t) := hκ.comp (contDiff_const.prodMk contDiff_id)
  have hfs : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2 := by
    simp only [hf]
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    exacts [contDiff_fst.comp hκ, contDiff_snd.comp hκ, hz]
  have hRs : ContDiff ℝ ∞ fun q : ℝ × ℝ => R (f q.1 q.2) := R.contDiff.comp hfs
  have hd (m : ℝ × ℝ →L[ℝ] ℝ) (k : ℕ) (t x : ℝ) :
      deriv^[k] (fun x => m (κ t x)) x = m (deriv^[k] (κ t) x) :=
    congrFun (iterate_deriv_clm m k (hκt t)) x
  have hsep' : ∀ O ∈ 𝓝 x₀, ∀ᶠ q : ℝ × (Fin 3 → ℝ) in 𝓝 (t₀, R (f t₀ x₀)),
      ∀ x, R (f q.1 x) = q.2 → x ∈ O := by
    intro O hO
    let S := (LinearMap.equivOfDetNeZero _ ((det_planeTurn v.1 v.2).trans_ne hv0.ne')).symm
    have hS (w : Fin 3 → ℝ) : S (R w) = w := LinearEquiv.symm_apply_apply _ w
    have h5 : Tendsto (fun q : ℝ × (Fin 3 → ℝ) => (q.1, S q.2)) (𝓝 (t₀, R (f t₀ x₀)))
        (𝓝 (t₀, f t₀ x₀)) := by
      have h6 := (continuous_fst.prodMk (S.toLinearMap.continuous_of_finiteDimensional.comp
        continuous_snd)).tendsto (t₀, R (f t₀ x₀))
      simp only [Function.comp_apply, LinearEquiv.coe_coe, hS] at h6
      exact h6
    filter_upwards [h5.eventually (hsep O hO)] with q hq x hx
    exact hq x (by rw [← hx, hS])
  have hl (w : ℝ × ℝ) : l' w = v.1 * w.2 - v.2 * w.1 := by simp [l']
  obtain ⟨e, T, g, V, ψ, θ, he, hT, hg, hψ, h0, hall⟩ := exists_axialFamily_of_versal_cusp
    (t₀ := t₀) (x₀ := x₀) hRs (by simp only [e0]; exact (hd l 1 t₀ x₀).trans (by simp [h1]))
    (by
      simp only [e0]
      refine ne_of_eq_of_ne (hd l 2 t₀ x₀) (ne_of_eq_of_ne ?_ hv0.ne')
      simp [l, ← hv, sq])
    (by simp only [e1]; exact (hd l' 1 t₀ x₀).trans (by simp [h1]))
    (by
      simp only [e1]
      exact (hd l' 2 t₀ x₀).trans ((hl v).trans (by ring)))
    (by
      simp only [e1]
      exact ne_of_eq_of_ne ((hd l' 3 t₀ x₀).trans (hl _)) (det_ne_zero_of_linearIndependent h2))
    (by
      simp only [e1]
      have h5 (t : ℝ) : deriv (fun x => l' (κ t x)) x₀ = l' (deriv (κ t) x₀) := hd l' 1 t x₀
      have h6 := (differentiableAt_of_deriv_ne_zero (h3.ne_zero 1)).hasDerivAt
      rw [funext h5]
      exact ne_of_eq_of_ne ((l'.hasFDerivAt.comp_hasDerivAt t₀ h6).deriv.trans (hl _))
        (det_ne_zero_of_linearIndependent h3))
    (by simpa only [e2]) hsep' hT₀
  exact ⟨e, T, g, _, _, θ, he, hT, hg, (isAxialFamily_planeTurn hv0 hψ.isOpen).comp hψ, h0, hall⟩

end SkeinsOnBranes
