/-
The derivative of the gradient on the blow-up at its boundary.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient

/-!
# The Hessian at reducible points

At a reducible point `(a, 0, φ)` the derivative of the gradient on the blow-up along `(b, t, η)`
consists of the derivative of the gradient along the one-form `b`, of `t` times the rate at `φ`, and
of the derivative of the Dirac operator and its value at `η`, made tangent to the blow-up. It does
not mix `t` with the others.

## Main definition

* `MonopoleFloer.diracVariation he u q a b φ`: the derivative of the Dirac operator along `b`.

## Main results

* `MonopoleFloer.diracVariation_add_reducibleDirac`: the derivative along a gauge orbit.
* `MonopoleFloer.hessian_boundary`: the Hessian.
* `MonopoleFloer.hessian_reducible`: the Hessian at a critical point.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- The derivative of the Dirac operator at `(a, 0)` along the one-form `b`, applied to `φ`. -/
def diracVariation {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a b : Y → Fin 3 → ℝ)
    (φ : Y → ℍ[ℝ]) : Y → ℍ[ℝ] := fun y =>
  deriv (fun s : ℝ => reducibleDirac he u q (a + s • b) φ y) 0

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : Y → Fin 3 → ℝ} {φ η : Y → ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)

include hu hu0 hq ha hb hφ

/-- The Dirac operators along a line of one-forms. -/
private theorem contMDiff_reducibleDirac_line :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      reducibleDirac he u q (a + p.1 • b) φ p.2 := by
  have h := contMDiff_spinorGradient_family hu hu0 hq
    (isSmoothFamily_add_smul (x := ((a, φ) : Field Y)) (h := ((b, 0) : Field Y)) ⟨ha, hφ⟩
      ⟨hb, contMDiff_const⟩) (r := fun _ => 0) contDiff_const
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, spinorGradient_reducible] using h

/-- The derivative of the Dirac operator applied to a smooth spinor is smooth. -/
theorem contMDiff_diracVariation :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (diracVariation he u q a b φ) := by
  have hi : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h := (contMDiff_deriv_family (F := fun s y => reducibleDirac he u q (a + s • b) φ y)
    (contMDiff_reducibleDirac_line hu hu0 hq ha hb hφ)).comp hi
  refine h.congr fun y => ?_
  rfl

/-- The derivative of the Dirac operator preserves the phase. -/
theorem integral_inner_diracVariation : ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y),
    diracVariation he u q a b φ y⟫ ∂frameVolume e = 0 := by
  have hI := contMDiff_spinorSMul (contMDiff_direction he u hu hu0)
    (contMDiff_const (c := Complex.I)) hφ
  have hK := contMDiff_reducibleDirac_line hu hu0 hq ha hb hφ
  have h1 (n : Fin 3 → ℝ) (ψ ρ : ℍ[ℝ]) :
      ⟪spinorSMul n Complex.I ψ, ρ⟫ = -⟪ψ, spinorSMul n Complex.I ρ⟫ := by
    simp [spinorSMul, Quaternion.inner_def, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
      SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
    ring
  have h2 (s : ℝ) : ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ y),
      reducibleDirac he u q (a + s • b) φ y⟫ ∂frameVolume e = 0 := by
    have has : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a + s • b) :=
      ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)
    have h3 := integral_inner_reducibleDirac hu hu0 hq has hI hφ
    rw [reducibleDirac_spinorSMul hu hu0 hq has hφ] at h3
    simp only [h1 _ (reducibleDirac _ _ _ _ _ _), real_inner_comm _ (reducibleDirac _ _ _ _ _ _),
      integral_neg] at h3
    exact self_eq_neg.1 h3.symm
  have h3 := hasDerivAt_integral he (f := fun p : ℝ × Y => ⟪spinorSMul (direction he u p.2)
    Complex.I (φ p.2), reducibleDirac he u q (a + p.1 • b) φ p.2⟫)
      ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
        ((hI.comp contMDiff_snd).prodMk_space hK)) 0
  simp only [h2] at h3
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) (h3.unique (hasDerivAt_const _ _))
  have h4 : DifferentiableAt ℝ (fun s : ℝ => reducibleDirac he u q (a + s • b) φ y) 0 :=
    (hK.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) 0
  exact (((hasDerivAt_const (0 : ℝ) (spinorSMul (direction he u y) Complex.I (φ y))).inner ℝ
    h4.hasDerivAt).deriv.trans (by simp [diracVariation])).symm

include hη

/-- **The derivative of the Dirac operator** along a line of pairs. -/
theorem hasDerivAt_reducibleDirac (y : Y) :
    HasDerivAt (fun s : ℝ => reducibleDirac he u q (a + s • b) (φ + s • η) y)
      (diracVariation he u q a b φ y + reducibleDirac he u q a η y) 0 := by
  have h0 {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      Differentiable ℝ fun s : ℝ => reducibleDirac he u q (a + s • b) ψ y :=
    ((contMDiff_reducibleDirac_line hu hu0 hq ha hb hψ).comp
      (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
  have h1 := (h0 hφ 0).hasDerivAt.add ((hasDerivAt_id (0 : ℝ)).smul (h0 hη 0).hasDerivAt)
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · simp [diracVariation]
  · have has : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a + s • b) :=
      ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)
    have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s • η) :=
      (s • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη
    beta_reduce
    rw [reducibleDirac_add hu hu0 hq has hφ hηs, reducibleDirac_smul hu hu0 hq has hη]
    rfl

omit hb hη in
/-- **The derivative of the Dirac operator along a gauge orbit.** -/
theorem diracVariation_add_reducibleDirac {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (y : Y) :
    diracVariation he u q a (fun y k => -2 * frameDeriv e k f y) φ y +
      reducibleDirac he u q a (fun y => f y • spinorSMul (direction he u y) Complex.I (φ y)) y =
        f y • spinorSMul (direction he u y) Complex.I (reducibleDirac he u q a φ y) := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, φ) : Field Y) := ⟨ha, hφ⟩
  have hM : IsSmoothMap fun x : Field Y => ((0, reducibleDirac he u q x.1 x.2) : Field Y) :=
    fun n z hz => ⟨contMDiff_const, by
      simpa only [spinorGradient_reducible] using
        contMDiff_spinorGradient_family hu hu0 hq hz (r := fun _ => 0) contDiff_const⟩
  have key := (hM.hasDerivAt_comp (isSmoothFamily_orbitPath hf hn hx) 0 y).2
  have hd := isSmoothField_orbitDirection hf hn hx
  have h0 : orbitPath he u (a, φ) f 0 = (a, φ) := by simp [orbitPath]
  have h1 (s : ℝ) : reducibleDirac he u q (orbitPath he u (a, φ) f s).1
      (orbitPath he u (a, φ) f s).2 y = Real.cos (s * f y) • reducibleDirac he u q a φ y +
        Real.sin (s * f y) • spinorSMul (direction he u y) Complex.I
          (reducibleDirac he u q a φ y) := by
    rw [← gaugeField_exp hf]
    exact (congrFun (reducibleDirac_gaugeField hu hu0 hq ha hφ (exp_mem_gaugeGroup hf s)) y).trans
      (spinorSMul_exp _ _ _)
  simp only [timeDeriv_orbitPath, h0, h1] at key
  have h2 : HasDerivAt (fun s : ℝ => s * f y) (f y) 0 := hasDerivAt_mul_const (f y)
  refine (hasDerivAt_reducibleDirac hu hu0 hq ha hd.1 hφ hd.2 y).deriv.symm.trans
    (key.unique (((h2.cos.smul_const _).add (h2.sin.smul_const _)).congr_deriv ?_))
  simp

/-- **The derivative of the spinor part of the gradient** along a line through the boundary. -/
theorem hasDerivAt_spinorGradient (t : ℝ) (y : Y) :
    HasDerivAt (fun s : ℝ => spinorGradient he u q (BlownUp.move ⟨a, 0, φ⟩ s (b, t, η)) y)
      (diracVariation he u q a b φ y + reducibleDirac he u q a η y) 0 := by
  have h0 := contMDiff_spinorGradient_family hu hu0 hq (isSmoothFamily_comp
    (isSmoothFamily_add_smul (x := ((a, φ) : Field Y)) (h := ((b, η) : Field Y)) ⟨ha, hφ⟩ ⟨hb, hη⟩)
      (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))) (r := fun p : ℝ × ℝ => p.2 * t)
        (contDiff_snd.mul contDiff_const)
  set f : ℝ × ℝ → ℍ[ℝ] := fun p => spinorGradient he u q ⟨a + p.1 • b, p.2 * t, φ + p.1 • η⟩ y
  have hf : ContDiff ℝ ∞ f := (h0.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hd (v : ℝ × ℝ) : HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f 0 v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt f (fderiv ℝ f 0) ((fun s : ℝ => s • v) 0) := by
      simpa using (hf.differentiable (by simp) 0).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h1 := hd (1, 1)
  have h2 := hd (1, 0)
  have h3 := hd (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h1 h2 h3
  have h4 : fderiv ℝ f 0 (0, 1) = 0 := by
    have h5 (s : ℝ) : f (0, -s) = f (0, s) := by
      have h6 := spinorGradient_neg hu hu0 hq (a := a) (φ := φ) ⟨ha, hφ⟩ (s * t)
      simpa [f] using congrFun h6 y
    have h6 := deriv_comp_neg (fun s : ℝ => f (0, s)) 0
    simp only [h5, neg_zero] at h6
    rw [← h3.deriv]
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h6
    exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
  have h5 : fderiv ℝ f 0 (1, 0) = diracVariation he u q a b φ y + reducibleDirac he u q a η y := by
    refine h2.unique ((hasDerivAt_reducibleDirac hu hu0 hq ha hb hφ hη y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
    simp [f, spinorGradient_reducible]
  rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by simp, map_add, h4, h5, add_zero] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp [f, BlownUp.move]

/-- **The Hessian at a reducible point.** -/
theorem hessian_boundary (t : ℝ) : hessian he u q ⟨a, 0, φ⟩ (b, t, η) =
    ((fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1,
      rate he u q ⟨a, 0, φ⟩ * t, fun y => diracVariation he u q a b φ y +
        reducibleDirac he u q a η y - rate he u q ⟨a, 0, φ⟩ • η y -
          (∫ y, ⟪φ y, diracVariation he u q a b φ y⟫ ∂frameVolume e +
            2 * ∫ y, ⟪reducibleDirac he u q a φ y, η y⟫ ∂frameVolume e) • φ y) := by
  set c : BlownUp Y := ⟨a, 0, φ⟩
  set v : Tangent Y := (b, t, η)
  have hS := hasDerivAt_spinorGradient hu hu0 hq ha hb hφ hη t
  have hφs (y : Y) : HasDerivAt (fun s : ℝ => (c.move s v).spinor y) (η y) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (η y)).const_add (φ y)).congr_deriv (one_smul ℝ _)
  have hB := (contMDiff_diracVariation hu hu0 hq ha hb hφ).continuous
  have hφ' := (contMDiff_reducibleDirac hu hu0 hq ha hφ).continuous
  have hη' := (contMDiff_reducibleDirac hu hu0 hq ha hη).continuous
  have hφ' := (contMDiff_reducibleDirac hu hu0 hq ha hφ).continuous
  have hR : HasDerivAt (fun s : ℝ => rate he u q (c.move s v))
      (∫ y, ⟪φ y, diracVariation he u q a b φ y⟫ ∂frameVolume e +
        2 * ∫ y, ⟪reducibleDirac he u q a φ y, η y⟫ ∂frameVolume e) 0 := by
    have hz := isSmoothFamily_add_smul (x := ((a, φ) : Field Y)) (h := ((b, η) : Field Y))
      ⟨ha, hφ⟩ ⟨hb, hη⟩
    refine (hasDerivAt_integral he ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
      (hz.2.prodMk_space (contMDiff_spinorGradient_family hu hu0 hq hz (r := fun s => 0 + s * t)
        (contDiff_const.add (contDiff_id.mul contDiff_const))))) 0).congr_deriv ?_
    have i1 := integrable_frameVolume he (hφ.continuous.inner hB)
    have i2 := integrable_frameVolume he (hφ.continuous.inner hη')
    have i3 := integrable_frameVolume he (hφ'.inner hη.continuous)
    have i4 : Integrable (fun y => ⟪φ y, diracVariation he u q a b φ y⟫ +
      ⟪φ y, reducibleDirac he u q a η y⟫) (frameVolume e) := i1.add i2
    rw [two_mul, ← add_assoc]
    nth_rw 1 [integral_inner_reducibleDirac hu hu0 hq ha hφ hη]
    rw [← integral_add i1 i2, ← integral_add i4 i3]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    refine ((hφs y).inner ℝ (hS y)).deriv.trans ?_
    rw [move_zero, spinorGradient_reducible, inner_add_right, real_inner_comm _ (η y)]
  have hR0 := hR.mul (((hasDerivAt_id (0 : ℝ)).mul_const t).const_add (0 : ℝ))
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · have h1 := (hasDerivAt_apply_curve (isSmoothMap_gradient (contMDiff_direction he u hu hu0)
      hq.smooth) (x := c.blowDown) (h := pushTangent c v) (k := (0, v.2.1 • v.2.2))
      ⟨ha, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ⟩
      (isSmoothField_pushTangent ⟨ha, hφ⟩ ⟨hb, hη⟩)
      ⟨contMDiff_const, (t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hη⟩ y).1
    have h2 : c.blowDown = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
    have h3 : pushTangent c v = (b, t • φ) := Prod.ext rfl (by simp [pushTangent, c, v])
    simp only [← blowDown_move] at h1
    rw [h2, h3, fieldDerivative_reducible hu hu0 hq ha hb (φ := t • φ)
      ((t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ)] at h1
    exact (hasDerivAt_pi.1 h1 k).deriv
  · refine hR0.deriv.trans ?_
    simp
  · refine ((hS y).sub (hR.smul (hφs y))).deriv.trans ?_
    rw [move_zero, sub_add_eq_sub_sub]

/-- **The Hessian at a reducible critical point** along a tangent vector. -/
theorem hessian_reducible (hK : reducibleDirac he u q a φ = rate he u q ⟨a, 0, φ⟩ • φ)
    (h0 : ∫ y, ⟪φ y, η y⟫ ∂frameVolume e = 0) (t : ℝ) : hessian he u q ⟨a, 0, φ⟩ (b, t, η) =
      ((fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1,
        rate he u q ⟨a, 0, φ⟩ * t, fun y => diracVariation he u q a b φ y +
          reducibleDirac he u q a η y - rate he u q ⟨a, 0, φ⟩ • η y -
            (∫ y, ⟪φ y, diracVariation he u q a b φ y⟫ ∂frameVolume e) • φ y) := by
  rw [hessian_boundary hu hu0 hq ha hb hφ hη, hK]
  simp only [Pi.smul_apply, real_inner_smul_left]
  rw [integral_const_mul, h0, mul_zero, mul_zero, add_zero]

end MonopoleFloer
