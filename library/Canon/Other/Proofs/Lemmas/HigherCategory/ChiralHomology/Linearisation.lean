import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UnitInterval

/-!
# Linearisation of families of maps smooth along fibres

The difference quotients `x ↦ (f (τ • x) - f 0) / τ` of a family of maps of the unit ball, with
the derivative at the centre at `τ = 0`, form a family smooth along fibres over the parameter and
`τ`, with derivative `fibreDeriv f (τ • x)`.

## Main results

* `Canon.Bordism.IsSmoothAlongFibres.linearisation`
-/

open Set Metric Filter
open scoped ContDiff Topology unitInterval

namespace Canon.Bordism

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]

open scoped Classical in
/-- The difference quotient at the centre with step `τ`, and the derivative there for `τ = 0`. -/
noncomputable def linearisation (f : E × P → F) (q : E × (I × P)) : F :=
  if (q.2.1 : ℝ) = 0 then fibreDeriv f (0, q.2.2) q.1
  else (q.2.1 : ℝ)⁻¹ • (f ((q.2.1 : ℝ) • q.1, q.2.2) - f (0, q.2.2))

variable (f : E × P → F)

omit [TopologicalSpace P] in
@[simp] theorem linearisation_zero (e : E) (p : P) :
    linearisation f (e, 0, p) = fibreDeriv f (0, p) e :=
  if_pos rfl

omit [TopologicalSpace P] in
@[simp] theorem linearisation_one (e : E) (p : P) :
    linearisation f (e, 1, p) = f (e, p) - f (0, p) := by
  simp [linearisation]

omit [TopologicalSpace P] in
theorem linearisation_of_ne_zero {τ : I} (hτ : (τ : ℝ) ≠ 0) (e : E) (p : P) :
    linearisation f (e, τ, p) = (τ : ℝ)⁻¹ • (f ((τ : ℝ) • e, p) - f (0, p)) :=
  if_neg hτ

variable {f}

theorem smul_mem_unitBall {e : E} (he : e ∈ ball (0 : E) 1) (τ : I) :
    (τ : ℝ) • e ∈ ball (0 : E) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg τ.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg e) τ.2.2).trans_lt (mem_ball_zero_iff.1 he)

/-- The linearisation is differentiable along the ball, with the derivative at the scaled point. -/
theorem IsSmoothAlongFibres.hasFDerivAt_linearisation
    (h : IsSmoothAlongFibres f (ball 0 1 ×ˢ univ)) {e : E} (he : e ∈ ball (0 : E) 1) (τ : I)
    (p : P) : HasFDerivAt (fun x ↦ Bordism.linearisation f (x, τ, p))
      (Bordism.fibreDeriv f ((τ : ℝ) • e, p)) e := by
  by_cases hτ : (τ : ℝ) = 0
  · simp only [Bordism.linearisation, hτ, if_pos, zero_smul]
    exact (Bordism.fibreDeriv f (0, p)).hasFDerivAt
  · simp only [Bordism.linearisation, hτ, if_false]
    have h₁ : HasFDerivAt (fun x : E ↦ f ((τ : ℝ) • x, p))
        ((Bordism.fibreDeriv f ((τ : ℝ) • e, p)).comp ((τ : ℝ) • ContinuousLinearMap.id ℝ E)) e :=
      (h.hasFDerivAt (q := ((τ : ℝ) • e, p)) ⟨smul_mem_unitBall he τ, mem_univ _⟩).comp e
        ((hasFDerivAt_id e).const_smul (τ : ℝ))
    refine ((h₁.sub_const (f (0, p))).const_smul (τ : ℝ)⁻¹).congr_fderiv ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul,
      inv_mul_cancel₀ hτ, one_smul]

/-- The linearisation is continuous, also at `τ = 0`. -/
theorem IsSmoothAlongFibres.continuousOn_linearisation
    (h : IsSmoothAlongFibres f (ball 0 1 ×ˢ univ)) :
    ContinuousOn (Bordism.linearisation f) (ball 0 1 ×ˢ univ) := by
  have hopen : IsOpen (ball (0 : E) 1 ×ˢ (univ : Set P)) := isOpen_ball.prod isOpen_univ
  intro q hq
  obtain ⟨e₀, τ₀, p₀⟩ := q
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hτ : (τ₀ : ℝ) = 0
  · show Tendsto _ _ (𝓝 (Bordism.linearisation f (e₀, τ₀, p₀)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    set A := Bordism.fibreDeriv f (0, p₀) with hA
    have hval : Bordism.linearisation f (e₀, τ₀, p₀) = A e₀ := if_pos hτ
    have hD : ContinuousAt (Bordism.fibreDeriv f) (0, p₀) :=
      (h.fibreDeriv hopen).continuousOn.continuousAt
        (hopen.mem_nhds ⟨mem_ball_self one_pos, mem_univ _⟩)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hD (ball_mem_nhds _ (half_pos hε)))
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    have h₁ : ∀ᶠ x : E in 𝓝 e₀, x ∈ ball (0 : E) 1 ∧ dist (A x) (A e₀) < ε / 2 :=
      (isOpen_ball.eventually_mem hq.1).and
        (A.continuous.continuousAt.eventually (ball_mem_nhds _ (half_pos hε)))
    have h₂ : ∀ᶠ τ : I in 𝓝 τ₀, (τ : ℝ) < δ :=
      continuous_subtype_val.continuousAt.eventually (gt_mem_nhds (by rwa [hτ]))
    filter_upwards [h₁.prod_nhds (h₂.prod_nhds hV)]
    rintro ⟨x, τ, p⟩ ⟨⟨hx, hxA⟩, hτδ, hp⟩
    have hclose : ∀ y ∈ ball (0 : E) (min δ 1), ‖Bordism.fibreDeriv f (y, p) - A‖ ≤ ε / 2 :=
      fun y hy ↦ (mem_ball_iff_norm.1
        (hUV (mk_mem_prod (hδU (ball_subset_ball (min_le_left _ _) hy)) (show p ∈ V from hp)))).le
    have hx' : (τ : ℝ) • x ∈ ball (0 : E) (min δ 1) := by
      refine mem_ball_zero_iff.2 (lt_min ?_ (mem_ball_zero_iff.1 (smul_mem_unitBall hx τ)))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg τ.2.1]
      exact (mul_le_of_le_one_right τ.2.1 (mem_ball_zero_iff.1 hx).le).trans_lt hτδ
    have hle : ‖Bordism.linearisation f (x, τ, p) - A x‖ ≤ ε / 2 := by
      have hlin : ∀ y ∈ ball (0 : E) (min δ 1), HasFDerivWithinAt (fun z ↦ f (z, p))
          (Bordism.fibreDeriv f (y, p)) (ball 0 (min δ 1)) y := fun y hy ↦
        (h.hasFDerivAt (q := (y, p))
          ⟨ball_subset_ball (min_le_right _ _) hy, mem_univ _⟩).hasFDerivWithinAt
      by_cases h0 : (τ : ℝ) = 0
      · rw [show Bordism.linearisation f (x, τ, p) = Bordism.fibreDeriv f (0, p) x from if_pos h0,
          ← sub_apply]
        exact (((Bordism.fibreDeriv f (0, p) - A).le_opNorm x).trans
          (mul_le_mul (hclose 0 (mem_ball_self (lt_min hδ one_pos)))
            (mem_ball_zero_iff.1 hx).le (norm_nonneg _) (half_pos hε).le)).trans
          (mul_one _).le
      · have hmv := (convex_ball (0 : E) (min δ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          hlin hclose (mem_ball_self (lt_min hδ one_pos)) hx'
        rw [linearisation_of_ne_zero f h0]
        have e : (τ : ℝ)⁻¹ • (f ((τ : ℝ) • x, p) - f (0, p)) - A x =
            (τ : ℝ)⁻¹ • (f ((τ : ℝ) • x, p) - f (0, p) - A ((τ : ℝ) • x - 0)) := by
          rw [sub_zero, map_smul, smul_sub _ _ (A x |> fun v ↦ (τ : ℝ) • v), smul_smul,
            inv_mul_cancel₀ h0, one_smul]
        rw [e, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg τ.2.1,
          inv_mul_le_iff₀ (lt_of_le_of_ne τ.2.1 (Ne.symm h0))]
        refine hmv.trans ?_
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg τ.2.1]
        rw [mul_comm (τ : ℝ) (ε / 2)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right τ.2.1 (mem_ball_zero_iff.1 hx).le) (half_pos hε).le
    rw [hval]
    refine (dist_triangle _ (A x) _).trans_lt ?_
    rw [dist_eq_norm]
    linarith
  · have hev : Bordism.linearisation f =ᶠ[𝓝 (e₀, τ₀, p₀)] fun q ↦
        (q.2.1 : ℝ)⁻¹ • (f ((q.2.1 : ℝ) • q.1, q.2.2) - f (0, q.2.2)) :=
      ((by fun_prop : Continuous fun q : E × (I × P) ↦ (q.2.1 : ℝ)).continuousAt.eventually
        (isOpen_ne.mem_nhds (show ((e₀, τ₀, p₀) : E × (I × P)).2.1.1 ≠ 0 from hτ))).mono fun
        q hq ↦ if_neg hq
    refine ContinuousAt.congr ?_ hev.symm
    have hc : ∀ {g : E × (I × P) → E}, Continuous g → g (e₀, τ₀, p₀) ∈ ball (0 : E) 1 →
        ContinuousAt (fun q ↦ f (g q, q.2.2)) (e₀, τ₀, p₀) := fun {g} hg hmem ↦
      (h.continuousOn.continuousAt (hopen.mem_nhds ⟨hmem, mem_univ _⟩)).comp
        (f := fun q ↦ (g q, q.2.2)) (hg.prodMk (by fun_prop)).continuousAt
    exact ((by fun_prop : Continuous fun q : E × (I × P) ↦ (q.2.1 : ℝ)).continuousAt.inv₀ hτ).smul
      ((hc (g := fun q ↦ (q.2.1 : ℝ) • q.1) (by fun_prop) (smul_mem_unitBall hq.1 τ₀)).sub
        (hc (g := fun _ ↦ 0) continuous_const (mem_ball_self one_pos)))

/-- The linearisation of a family smooth along fibres is smooth along fibres. -/
theorem IsSmoothAlongFibres.linearisation (h : IsSmoothAlongFibres f (ball 0 1 ×ˢ univ)) :
    IsSmoothAlongFibres (Bordism.linearisation f) (ball 0 1 ×ˢ univ) := by
  have hU : IsOpen (ball (0 : E) 1 ×ˢ (univ : Set (I × P))) := isOpen_ball.prod isOpen_univ
  have hf' : IsSmoothAlongFibres
      (fun q : E × (I × P) ↦ Bordism.fibreDeriv f ((q.2.1 : ℝ) • q.1, q.2.2))
      (ball 0 1 ×ˢ univ) := by
    have hs : IsSmoothAlongFibres (fun q : E × (I × P) ↦ (q.2.1 : ℝ) • q.1) (ball 0 1 ×ˢ univ) := by
      refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_
      cases k with
      | zero => exact (IsContDiffAlongFibres.zero_iff hU).2 (by fun_prop)
      | succ k =>
        refine (IsContDiffAlongFibres.succ_iff hU).2 ⟨by fun_prop, fun q _ ↦
          differentiableAt_id.const_smul (q.2.1 : ℝ), ?_⟩
        have he : ∀ q : E × (I × P), Bordism.fibreDeriv
            (fun q : E × (I × P) ↦ (q.2.1 : ℝ) • q.1) q =
              (q.2.1 : ℝ) • ContinuousLinearMap.id ℝ E := fun q ↦
          ((hasFDerivAt_id q.1).const_smul (q.2.1 : ℝ)).fderiv
        refine ⟨fun q _ ↦ ?_, fun i _ ↦ ?_⟩
        · simp only [he]
          exact contDiffAt_const
        · simp only [he]
          cases i with
          | zero =>
            simp only [iteratedFDeriv_zero_eq_comp]
            exact (continuousMultilinearCurryFin0 ℝ E _).symm.continuous.comp_continuousOn
              (by fun_prop)
          | succ i => simp only [iteratedFDeriv_succ_const]; exact continuousOn_const
    exact (((h.fibreDeriv (isOpen_ball.prod isOpen_univ)).pullback
      (g := fun a : I × P ↦ a.2) continuous_snd).mono
        fun q hq ↦ (⟨hq.1, mem_univ _⟩ : _ ∈ _ ×ˢ univ)).comp hs hU hU
          fun q hq ↦ ⟨smul_mem_unitBall hq.1 q.2.1, mem_univ _⟩
  have hd : ∀ q ∈ ball (0 : E) 1 ×ˢ (univ : Set (I × P)), HasFDerivAt
      (fun x ↦ Bordism.linearisation f (x, q.2))
      (Bordism.fibreDeriv f ((q.2.1 : ℝ) • q.1, q.2.2)) q.1 := fun q hq ↦
    h.hasFDerivAt_linearisation hq.1 q.2.1 q.2.2
  refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_
  cases k with
  | zero => exact (IsContDiffAlongFibres.zero_iff hU).2 h.continuousOn_linearisation
  | succ k =>
    exact (IsContDiffAlongFibres.succ_iff hU).2 ⟨h.continuousOn_linearisation,
      fun q hq ↦ (hd q hq).differentiableAt,
      (hf'.contDiffAlongFibres k).congr hU fun q hq ↦ (hd q hq).fderiv⟩

omit [TopologicalSpace P] in
/-- The linearisation of a family injective on the ball and immersive at the centre is injective
on the ball. -/
theorem injOn_linearisation {p : P} (hf : InjOn (fun e ↦ f (e, p)) (ball (0 : E) 1))
    (hD : Function.Injective (fibreDeriv f (0, p))) (τ : I) :
    InjOn (fun e ↦ linearisation f (e, τ, p)) (ball (0 : E) 1) := by
  intro x hx y hy hxy
  by_cases hτ : (τ : ℝ) = 0
  · simp only [linearisation, hτ, if_pos] at hxy
    exact hD hxy
  · simp only [linearisation_of_ne_zero f hτ] at hxy
    exact smul_right_injective E hτ (hf (smul_mem_unitBall hx τ) (smul_mem_unitBall hy τ)
      (sub_left_inj.1 (smul_right_injective F (inv_ne_zero hτ) hxy)))

end Canon.Bordism
