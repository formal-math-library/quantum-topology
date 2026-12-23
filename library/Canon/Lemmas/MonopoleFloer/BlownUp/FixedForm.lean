/-
Obstructions along trajectories in the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.BlownUp.TestPaths
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian

/-!
# Obstructions along reducible trajectories

Along a trajectory in the boundary of the blow-up the obstructions within the boundary solve the
adjoint of the linearised equation.  If the one-form of the trajectory does not move, the trajectory
is the gradient flow of a quadratic form on the sphere of spinors, and there are none.

## Main results

* `MonopoleFloer.IsObstructionWithin.hasDerivAt_fieldInner`: the adjoint equation.
* `MonopoleFloer.IsObstructionWithin.eq_zero_of_spinor_eq_zero`: obstructions without spinors.
* `MonopoleFloer.IsObstructionWithin.eq_zero_of_form_const`: trajectories with a fixed one-form.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {γ : ℝ → BlownUp Y} {κ : ℝ → Tangent Y}

omit [T2Space Y] in
/-- Scalar products of smooth spinors are integrable. -/
private theorem integrable_inner (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {φ η : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    Integrable (fun y => ⟪φ y, η y⟫) (frameVolume e) :=
  integrable_frameVolume he (hφ.continuous.inner hη.continuous)

omit [T2Space Y] [CompactSpace Y] in
/-- The velocity of the spinor of a trajectory in the boundary. -/
private theorem hasDerivAt_spinor (hγ : IsSmoothTangentPath (coordinates γ))
    (hr : ∀ t, (γ t).radius = 0)
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) (t : ℝ) (y : Y) :
    HasDerivAt (fun s => (γ s).spinor y) (-(reducibleDirac he u q (γ t).form (γ t).spinor y -
      rate he u q (γ t) • (γ t).spinor y)) t := by
  have h1 : spinorGradient he u q (γ t) = reducibleDirac he u q (γ t).form (γ t).spinor := by
    rw [← spinorGradient_reducible]
    exact congrArg _ (BlownUp.ext rfl (hr t) rfl)
  rw [← h1]
  exact ((contDiff_of_isSmoothFamily hγ.1 y).2.differentiable (by simp) t).hasDerivAt.congr_deriv
    (congrFun (congrArg (fun v : Tangent Y => v.2.2) (hf t)) y)

omit [T2Space Y] in
/-- Obstructions within the boundary decay. -/
private theorem IsObstructionWithin.tendsto_fieldNorm
    (hκ : IsObstructionWithin he u q boundaryVariations γ κ) :
    Tendsto (fun t => fieldNorm e 0 ((κ t).1, (κ t).2.2)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, δ, hδ, h⟩ := hκ.exists_tangentInner_le
  have h1 : Tendsto (fun t : ℝ => 4 * (C * Real.exp (-δ * |t|))) (cocompact ℝ) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => -δ * |t|) (cocompact ℝ) atBot :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
    simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul C).const_mul 4
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  refine squeeze_zero (fun t => Real.sqrt_nonneg _) (fun t => Real.le_sqrt_of_sq_le ?_) h2
  refine (fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hκ.isTangentAlong.1.1 t)).trans
    (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h t)) (by norm_num))
  rw [tangentInner, hκ.mem t, mul_zero, add_zero]

include hu hu0 hq

/-- The scalar product of the values at `t + s` and `t - s` of a solution of the linear equation
`k' = ± (D k - Λ k)`. -/
theorem hasDerivAt_reflected {x : Field Y} (hx : IsSmoothField x) {k : ℝ → Field Y}
    (hk : IsSmoothFamily k) {Λ : ℝ → ℝ} {σ : ℝ} (h : ∀ t h, IsSmoothField h →
      fieldInner e (timeDeriv 1 k t) h = σ * (fieldInner e (k t)
        (fieldDerivative (gradient he u q) ![h] x) - Λ t * fieldInner e (k t) h)) (t s : ℝ) :
    HasDerivAt (fun s => fieldInner e (k (s + t)) (k (t - s)))
      (σ * (Λ (t - s) - Λ (s + t)) * fieldInner e (k (s + t)) (k (t - s))) s := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y => (t - p.1, p.2) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have h1 := isSmoothFamily_shift hk t
  have h2 : IsSmoothFamily fun s => k (t - s) := ⟨hk.1.comp hs, hk.2.comp hs⟩
  have h3 : timeDeriv 1 (fun s => k (t - s)) s = -timeDeriv 1 k (t - s) := by
    simp only [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_comp_const_sub (fun s => (k s).1 y) t s)
      (funext fun y => deriv_comp_const_sub (fun s => (k s).2 y) t s)
  have hk' (t : ℝ) := isSmoothField_slice hk t
  refine (hasDerivAt_fieldInner_path he h1 h2 s).congr_deriv ?_
  rw [timeDeriv_shift, h3, fieldInner_neg_right, h _ _ (hk' _),
    fieldInner_comm _ (timeDeriv 1 k (t - s)), h _ _ (hk' _),
    ← fieldInner_fieldDerivative_gradient hu hu0 hq hx (hk' (t - s)) (hk' (s + t)),
    fieldInner_comm (fieldDerivative _ _ _), fieldInner_comm (k (t - s)) (k (s + t))]
  ring

/-- A solution which decays vanishes at the time `t`, if a bounded function moves against it. -/
private theorem eq_zero_of_reflected {x : Field Y} (hx : IsSmoothField x) {k : ℝ → Field Y}
    (hk : IsSmoothFamily k) {Λ : ℝ → ℝ} (h : ∀ t h, IsSmoothField h →
      fieldInner e (timeDeriv 1 k t) h = 1 * (fieldInner e (k t)
        (fieldDerivative (gradient he u q) ![h] x) - Λ t * fieldInner e (k t) h))
    (h0 : Tendsto (fun t => fieldNorm e 0 (k t)) (cocompact ℝ) (𝓝 0)) {t C : ℝ} {P : ℝ → ℝ}
    (hP : ∀ s, HasDerivAt P (-1 * (Λ (t - s) - Λ (s + t)) * P s) s) (hC : ∀ s, |P s| ≤ C)
    (hP0 : P 0 ≠ 0) : k t = 0 := by
  have h1 (s : ℝ) : HasDerivAt (fun s => P s * fieldInner e (k (s + t)) (k (t - s))) 0 s :=
    ((hP s).mul (hasDerivAt_reflected hu hu0 hq hx hk h t s)).congr_deriv (by ring)
  have h2 : Tendsto (fun s => P s * fieldInner e (k (s + t)) (k (t - s))) (cocompact ℝ) (𝓝 0) := by
    have h3 := ((h0.comp (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact).mul
      (h0.comp (Homeomorph.subLeft t).isClosedEmbedding.tendsto_cocompact)).const_mul C
    rw [mul_zero, mul_zero] at h3
    refine squeeze_zero_norm (fun s => ?_) h3
    rw [norm_mul]
    exact mul_le_mul (hC s) (abs_fieldInner_le he (isSmoothField_slice hk _)
      (isSmoothField_slice hk _)) (norm_nonneg _) ((abs_nonneg _).trans (hC s))
  have h3 (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) s 0
  simp only [h3, zero_add, sub_zero] at h2
  exact eq_zero_of_fieldInner_self he (isSmoothField_slice hk t) ((mul_eq_zero.1
    (tendsto_nhds_unique tendsto_const_nhds h2)).resolve_left hP0)

/-- **Obstructions within the boundary** solve the adjoint of the linearised equation. -/
theorem IsObstructionWithin.hasDerivAt_fieldInner (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e (γ t)) (hr : ∀ t, (γ t).radius = 0)
    (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
    (hκ : IsObstructionWithin he u q boundaryVariations γ κ) {b : Y → Fin 3 → ℝ} {ψ : Y → ℍ[ℝ]}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (t : ℝ) :
    HasDerivAt (fun t => fieldInner e ((κ t).1, (κ t).2.2) (b, ψ))
      (fieldInner e ((κ t).1, (κ t).2.2)
        ((fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] ((γ t).form, 0)).1,
          fun y => diracVariation he u q (γ t).form b (γ t).spinor y +
            reducibleDirac he u q (γ t).form ψ y - rate he u q (γ t) • ψ y)) t := by
  have hs (t : ℝ) : γ t = ⟨(γ t).form, 0, (γ t).spinor⟩ := BlownUp.ext rfl (hr t) rfl
  set c : ℝ → ℝ := fun t => ∫ y, ⟪(γ t).spinor y, ψ y⟫ ∂frameVolume e with hcd
  have hc' : ContDiff ℝ ∞ c := by
    have h := contDiff_fieldInner he (z := fun t => ((0, (γ t).spinor) : Field Y))
      (w := fun _ => (0, ψ)) ⟨contMDiff_const, hγ.1.2⟩ (isSmoothFamily_const ⟨contMDiff_const, hψ⟩)
    simpa [fieldInner, hcd] using h
  set v : ℝ → Tangent Y := fun t => (b, 0, ψ - c t • (γ t).spinor)
  have hv : IsSmoothTangentPath v := ⟨⟨hb.comp contMDiff_snd, (hψ.comp contMDiff_snd).sub
    ((hc'.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩, contDiff_const⟩
  have hφ (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (γ t).spinor := (hc t).1.2
  have hv' : IsTangentAlong e γ v := ⟨hv, fun t => ⟨isSmoothField_slice hv.1 t, by
    simp only [v, Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [integral_sub (integrable_inner he (hφ t) hψ) (by simpa only
        [real_inner_self_eq_norm_sq] using (integrable_inner he (hφ t) (hφ t)).const_mul (c t)),
      integral_const_mul, (hc t).2.2, mul_one, sub_self]⟩⟩
  have hL := isSmoothTangentPath_linearisedFlow hu hu0 hq hγ hv
  have h1 := hκ.hasDerivAt_tangentInner hv' (fun χ _ t => mul_zero (χ t)) hL t
  -- scalar products with multiples of the spinor vanish
  have h2 (t r : ℝ) {x : Y → Fin 3 → ℝ} {ρ : Y → ℍ[ℝ]} (hx : IsSmoothField (x, ρ)) :
      tangentInner e (κ t) (x, 0, ρ - r • (γ t).spinor) =
        fieldInner e ((κ t).1, (κ t).2.2) (x, ρ) := by
    have hκt := hκ.isTangentAlong.2 t
    have h3 := integral_sub (integrable_frameVolume he (continuous_fieldInner hκt.1 hx))
      ((integrable_inner he (hφ t) hκt.1.2).const_mul r)
    rw [integral_const_mul, hκt.2, mul_zero, sub_zero] at h3
    rw [tangentInner, mul_zero, add_zero]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h3
    simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right,
      real_inner_comm ((γ t).spinor y)]
    ring
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (γ t).form := (hc t).1.1
  set Φ : Y → ℍ[ℝ] := fun y => diracVariation he u q (γ t).form b (γ t).spinor y +
    reducibleDirac he u q (γ t).form ψ y - rate he u q (γ t) • ψ y
  have hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ Φ :=
    ((contMDiff_diracVariation hu hu0 hq ha hb (hφ t)).add
      (contMDiff_reducibleDirac hu hu0 hq ha hψ)).sub
        ((rate he u q (γ t) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ)
  obtain ⟨r, h3⟩ : ∃ r : ℝ, linearisedFlow he u q γ v t =
      ((fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] ((γ t).form, 0)).1, 0,
        Φ - r • (γ t).spinor) := by
    have hφc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (-c t • (γ t).spinor) :=
      (-c t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hφ t)
    have h4 := hessian_boundary hu hu0 hq ha hb (hφ t) (hψ.add hφc) 0
    rw [← hs, reducibleDirac_add hu hu0 hq ha hψ hφc, reducibleDirac_smul hu hu0 hq ha (hφ t),
      add_comm ψ, neg_smul, neg_add_eq_sub] at h4
    generalize (_ + 2 * _ : ℝ) = r at h4
    refine ⟨r + deriv c t, Prod.ext (funext fun y => funext fun k => ?_)
      (Prod.ext ?_ (funext fun y => ?_))⟩
    · exact (congrArg₂ (· + ·) (deriv_const t (b y k)) (congrFun (congrFun (congrArg Prod.fst h4) y)
        k)).trans (zero_add _)
    · exact (congrArg₂ (· + ·) (deriv_const t (0 : ℝ)) (congrArg (fun v : Tangent Y => v.2.1)
        h4)).trans (by simp)
    · have h5 := ((hc'.differentiable (by simp) t).hasDerivAt.smul
        (hasDerivAt_spinor hγ hr hf t y)).const_sub (ψ y)
      refine (congrArg₂ (· + ·) h5.deriv
        (congrFun (congrArg (fun v : Tangent Y => v.2.2) h4) y)).trans ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Φ]
      module
  have h4 : IsSmoothField ((fieldDerivative (gradient he u q) ![((b, 0) : Field Y)]
      ((γ t).form, 0)).1, Φ) := ⟨(isSmoothField_fieldDerivative (isSmoothMap_gradient
    (contMDiff_direction he u hu hu0) hq.smooth) (x := ((γ t).form, 0)) (h := (b, 0))
      ⟨ha, contMDiff_const⟩ ⟨hb, contMDiff_const⟩).1, hΦ⟩
  rw [h3, h2 t r h4] at h1
  exact h1.congr_of_eventuallyEq (.of_forall fun t => (h2 t (c t) ⟨hb, hψ⟩).symm)

/-- **Obstructions without spinors** are zero if the linearised equation for their one-forms does
not depend on time. -/
theorem IsObstructionWithin.eq_zero_of_spinor_eq_zero {a b : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hκ : IsObstructionWithin he u q boundaryVariations γ κ) (hs : ∀ t, (κ t).2.2 = 0)
    {A : Y → Fin 3 → ℝ} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A)
    (hD : ∀ t b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → fieldInner e ((κ t).1, 0)
      (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] ((γ t).form, 0)) =
        fieldInner e ((κ t).1, 0)
          (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (A, 0))) : κ = 0 := by
  have hκ' := hκ.isTangentAlong.1.1
  have h2 (t : ℝ) : (((κ t).1, (κ t).2.2) : Field Y) = 0 := by
    refine eq_zero_of_reflected hu hu0 hq (x := (A, 0)) ⟨hA, contMDiff_const⟩ hκ' (Λ := 0)
      (fun t h hh => ?_) hκ.tendsto_fieldNorm (P := fun _ => 1) (C := 1) (fun s => ?_)
        (fun s => ?_) one_ne_zero
    · have h3 := (hasDerivAt_fieldInner_left he hκ' hh t).unique
        (hκ.hasDerivAt_fieldInner hu hu0 hq hγ.1 hγ.2.1 hr hγ.2.2.1 hh.1 hh.2 t)
      rw [h3, show fieldDerivative (gradient he u q) ![h] (A, 0) = _ from
        fieldDerivative_reducible hu hu0 hq hA hh.1 hh.2]
      simpa [fieldInner, hs] using hD t h.1 hh.1
    · simpa using hasDerivAt_const s (1 : ℝ)
    · simp
  funext t
  exact Prod.ext (congrArg Prod.fst (h2 t) :) (Prod.ext (hκ.mem t) (hs t))

/-- **Trajectories with a fixed one-form have no obstructions** within the boundary. -/
theorem IsObstructionWithin.eq_zero_of_form_const {a b : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hf : ∀ t, (γ t).form = (γ 0).form)
    (hκ : IsObstructionWithin he u q boundaryVariations γ κ) : κ = 0 := by
  set x : Field Y := ((γ 0).form, 0)
  have ha := (hγ.2.1 0).1.1
  have hx : IsSmoothField x := ⟨ha, contMDiff_const⟩
  set Λ : ℝ → ℝ := fun t => rate he u q (γ t)
  have hκ' := hκ.isTangentAlong.1.1
  have hks (t : ℝ) := isSmoothField_slice hκ' t
  have hD {h : Field Y} (hh : IsSmoothField h) : fieldDerivative (gradient he u q) ![h] x =
      ((fieldDerivative (gradient he u q) ![((h.1, 0) : Field Y)] x).1,
        reducibleDirac he u q (γ 0).form h.2) :=
    fieldDerivative_reducible hu hu0 hq ha hh.1 hh.2
  have key {h : Field Y} (hh : IsSmoothField h) (t : ℝ) := hκ.hasDerivAt_fieldInner hu hu0 hq hγ.1
    hγ.2.1 hr hγ.2.2.1 hh.1 hh.2 t
  simp only [hf] at key
  -- the spinor: the scalar product of two values of `φ` moves against that of two values of `κ`
  have h1 (t : ℝ) : (κ t).2.2 = 0 := by
    set k' : ℝ → Field Y := fun t => (0, (κ t).2.2)
    set p : ℝ → Field Y := fun t => (0, (γ t).spinor)
    have hk' : IsSmoothFamily k' := ⟨contMDiff_const, hκ'.2⟩
    have hp : IsSmoothFamily p := ⟨contMDiff_const, hγ.1.1.2⟩
    have hps (t : ℝ) := isSmoothField_slice hp t
    have hp1 (t : ℝ) : fieldNorm e 0 (p t) = 1 := by
      have h3 : fieldNorm e 0 (p t) ^ 2 = 1 := by
        simpa [fieldNorm_zero_sq, p] using (hγ.2.1 t).2.2
      exact (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 h3
    have h2 : k' t = 0 := by
      refine eq_zero_of_reflected hu hu0 hq hx hk' (Λ := Λ) (fun t h hh => ?_) ?_
        (hasDerivAt_reflected hu hu0 hq hx hp (Λ := Λ) (fun t h hh => ?_) t)
        (C := 1) (fun s => ?_) ?_
      · have h3 := ((hasDerivAt_fieldInner_left he hk' hh t).congr_of_eventuallyEq (.of_forall
          fun s => by simp [fieldInner, k'])).unique (key (h := (0, h.2)) ⟨contMDiff_const, hh.2⟩ t)
        have h4 := integral_sub (integrable_inner he (hks t).2
          (contMDiff_reducibleDirac hu hu0 hq ha hh.2))
            ((integrable_inner he (hks t).2 hh.2).const_mul (Λ t))
        rw [integral_const_mul] at h4
        rw [h3, hD hh, one_mul]
        refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (h4.trans ?_)
        · have h5 (y : Y) (i : Fin 3) : (fieldDerivative (gradient he u q) ![((0, 0) : Field Y)]
              ((γ 0).form, 0)).1 y i = 0 := by
            simp [fieldDerivative]
          simp [h5, diracVariation, inner_sub_right, real_inner_smul_right, Λ]
        · simp [fieldInner, k']
      · refine squeeze_zero (fun t => Real.sqrt_nonneg _) (fun t => ?_) hκ.tendsto_fieldNorm
        refine (Real.le_sqrt_of_sq_le ?_).trans (sqrt_integral_spinor_le he (hks t))
        simp [fieldNorm_zero_sq, k']
      · have h3 := integral_sub (integrable_inner he (contMDiff_reducibleDirac hu hu0 hq ha
          (hps t).2) hh.2) ((integrable_inner he (hps t).2 hh.2).const_mul (Λ t))
        rw [integral_const_mul, integral_inner_reducibleDirac hu hu0 hq ha (hps t).2 hh.2] at h3
        have h4 (y : Y) := (hasDerivAt_spinor hγ.1 hr hγ.2.2.1 t y).deriv
        simp only [hf] at h4
        rw [hD hh, timeDeriv_one, neg_one_mul]
        refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) ((integral_neg _).trans
          (congrArg Neg.neg (h3.trans ?_)))
        · simp [p, h4, Λ, inner_sub_left, real_inner_smul_left]
        · simp [fieldInner, p]
      · refine (abs_fieldInner_le he (hps _) (hps _)).trans_eq ?_
        rw [hp1, hp1, one_mul]
      · simp [fieldInner, p, (hγ.2.1 t).2.2]
    exact congrArg Prod.snd h2
  exact hκ.eq_zero_of_spinor_eq_zero hu hu0 hq hγ hr h1 ha fun t b _ => by rw [hf]

end MonopoleFloer
