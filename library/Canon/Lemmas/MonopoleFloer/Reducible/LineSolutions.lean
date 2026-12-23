/-
The linearised equation along the trajectories between neighbouring eigenvectors.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.BlownUp.FixedForm
import Canon.Lemmas.MonopoleFloer.Reducible.DiracFlow
import Canon.Lemmas.MonopoleFloer.Reducible.LineVariation

/-!
# The linearised equation between neighbouring eigenvectors

Along the paths in the directions of `φ + exp (δ t) z ψ`, the solutions of the linearised equation
in the boundary of the blow-up that decay modulo gauge are, up to infinitesimal gauge
transformations, the derivatives with respect to `z`.

## Main result

* `MonopoleFloer.exists_eq_lineVariation`: the solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ComplexConjugate
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- Combinations of `(1, z)` and `(0, v)` that are orthogonal to `(1, z)` over the reals. -/
private theorem eq_unitDeriv_add {z v α : ℂ} {y : ℂ × ℂ}
    (hy : y = (√(1 + ‖z‖ ^ 2))⁻¹ • (α, α * z + v))
    (h : (conj (unitPair z).1 * y.1 + conj (unitPair z).2 * y.2).re = 0) :
    y = unitDeriv z v + α.im • (Complex.I * (unitPair z).1, Complex.I * (unitPair z).2) := by
  have h1 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hU : unitPair z = (√(1 + ‖z‖ ^ 2))⁻¹ • (1, z) := rfl
  have hm : (√(1 + ‖z‖ ^ 2))⁻¹ ≠ 0 := by positivity
  rw [unitDeriv, hy]
  rw [hU, hy] at h
  rw [hU]
  generalize (√(1 + ‖z‖ ^ 2))⁻¹ = m at *
  have h2 : m * m * (α.re * (1 + ‖z‖ ^ 2) + ⟪z, v⟫) = 0 := by
    rw [← h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.inner]
    simp
    ring
  have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hm hm)
  have h4 : ⟪z, v⟫ / (1 + ‖z‖ ^ 2) = -α.re := by
    rw [div_eq_iff h1.ne']
    linarith
  rw [h4]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp <;> ring

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {φ ψ : Y → ℍ[ℝ]} [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [T2Space Y] {q : Field Y → Field Y} {A : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

include hu hu0 hq

/-- **The one-forms of solutions do not move** along trajectories over one connection. -/
theorem exists_form_eq (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hf : ∀ t, (γ t).form = A) (hA : gradient he u q (A, 0) = 0) {w : ℝ → Tangent Y}
    (hw : w ∈ boundaryVariations) (hd : IsDecaying he u γ w) (h0 : linearisedFlow he u q γ w = 0) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ t, (w t).1 = fun y k => -2 * frameDeriv e k f y := by
  have hn := contMDiff_direction he u hu hu0
  have hc (t : ℝ) := (hγ.2.1 t).1
  have hAs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A := hf 0 ▸ (hc 0).1
  have hx : IsSmoothField ((A, 0) : Field Y) := ⟨hAs, contMDiff_const⟩
  obtain ⟨⟨hws, -⟩, ⟨c, -, -, ⟨f, hf1, rfl⟩, h1⟩, c', -, -, ⟨f', hf2, rfl⟩, h2⟩ := hd
  refine ⟨f, hf1, ?_⟩
  have hB {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      IsSmoothField ((fun y k => -2 * frameDeriv e k f y, 0) : Field Y) :=
    ⟨(isSmoothField_gaugeDirection he hn (hc 0) hf).1, contMDiff_const⟩
  set B : Field Y := (fun y k => -2 * frameDeriv e k f y, 0)
  set z : ℝ → Field Y := fun t => ((w t).1, 0)
  have hz : IsSmoothFamily z := ⟨hws.1.1, contMDiff_const⟩
  have hzt (t : ℝ) := isSmoothField_slice hz t
  set k : ℝ → Field Y := fun t => z t - B
  have hk : IsSmoothFamily k :=
    ⟨hws.1.1.sub ((hB hf1).1.comp contMDiff_snd), contMDiff_const.sub contMDiff_const⟩
  -- the equation of the one-forms
  have h3 (t : ℝ) : timeDeriv 1 k t = -fieldDerivative (gradient he u q) ![z t] (A, 0) := by
    have h4 := congrFun h0 t
    have h5 := hessian_boundary hu hu0 hq hAs (hzt t).1 (hc t).2 (isSmoothField_slice hws.1 t).2 0
    rw [linearisedFlow, show γ t = ⟨A, 0, (γ t).spinor⟩ from BlownUp.ext (hf t) (hr t) rfl,
      show w t = ((z t).1, 0, (w t).2.2) from Prod.ext rfl (Prod.ext (hw t) rfl), h5] at h4
    have h6 := fieldDerivative_reducible hu hu0 hq hAs (hzt t).1 (φ := 0) contMDiff_const
    have h7 := reducibleDirac_smul hu hu0 hq hAs (φ := 0) contMDiff_const 0
    rw [zero_smul, zero_smul] at h7
    rw [timeDeriv_one, h6, h7]
    refine Prod.ext (funext fun y => (deriv_sub_const _).trans (funext fun k => ?_))
      (funext fun y => (deriv_const t ((0 : ℍ[ℝ]) - 0)).trans neg_zero.symm)
    refine (congrFun (deriv_pi fun k => (contDiff_pi.1
      (contDiff_of_isSmoothFamily hz y).1 k).differentiable (by simp) t) k).trans ?_
    exact eq_neg_of_add_eq_zero_left (congrFun (congrFun (congrArg Prod.fst h4) y) k)
  have h4 (t : ℝ) (h : Field Y) (hh : IsSmoothField h) : fieldInner e (timeDeriv 1 k t) h =
      -1 * (fieldInner e (k t) (fieldDerivative (gradient he u q) ![h] (A, 0)) -
        0 * fieldInner e (k t) h) := by
    have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hx hh
    have h5 : fieldDerivative (gradient he u q) ![B] (A, 0) = 0 := by
      have h6 := fieldDerivative_gradient_orbitDirection hf1 hu hu0 hq hx
      rw [hA] at h6
      have h7 : orbitDirection he u (A, 0) f = B :=
        Prod.ext rfl (funext fun y => by simp [orbitDirection, spinorSMul, B])
      rw [h7] at h6
      exact h6.trans (Prod.ext rfl (funext fun y => by simp [spinorSMul]))
    have h6 := fieldInner_fieldDerivative_gradient hu hu0 hq hx (hB hf1) hh
    rw [h5] at h6
    rw [h3, fieldInner_comm, fieldInner_neg_right, fieldInner_comm,
      fieldInner_fieldDerivative_gradient hu hu0 hq hx (hzt t) hh, fieldInner_sub_left he (hzt t)
        (hB hf1) hD, ← h6]
    simp [fieldInner]
  -- the scalar product of two values does not depend on their distance
  intro t
  have h5 (s : ℝ) := hasDerivAt_reflected hu hu0 hq hx hk h4 t s
  simp only [sub_self, mul_zero, zero_mul] at h5
  have h6 (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (h5 s).differentiableAt)
    (fun s => (h5 s).deriv) s 0
  simp only [zero_add, sub_zero] at h6
  have hl {l : Filter ℝ} {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
      (h : TendsSmoothly e l (fun t => (w t).1) fun y k => -2 * frameDeriv e k f y) :=
    (tendsToField_iff he hzt (hB hf)).1
      ⟨h, fun w ε hε => .of_forall fun t y => by simpa [z] using hε⟩ 0
  set C := fieldNorm e 0 ((fun y k => -2 * frameDeriv e k f' y, 0) - B)
  have h7 : Tendsto (fun s => fieldInner e (k (s + t)) (k (t - s))) atTop (𝓝 0) := by
    have h8 := (((hl hf2 h2.1).comp (tendsto_atTop_add_const_right _ t tendsto_id)).add_const
      C).mul ((hl hf1 h1.1).comp (tendsto_atBot_add_const_left _ t tendsto_neg_atTop_atBot))
    rw [mul_zero] at h8
    refine squeeze_zero_norm (fun s => (abs_fieldInner_le he (isSmoothField_slice hk _)
      (isSmoothField_slice hk _)).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))) h8
    have h9 := fieldNorm_add_le he 0 (isSmoothField_sub (hzt (s + t)) (hB hf2))
      (isSmoothField_sub (hB hf2) (hB hf1))
    rwa [sub_add_sub_cancel] at h9
  simp only [h6] at h7
  have h8 := eq_zero_of_fieldInner_self he (isSmoothField_slice hk t)
    (tendsto_nhds_unique tendsto_const_nhds h7)
  exact sub_eq_zero.1 (congrArg Prod.fst h8)

/-- Solutions without a one-form are, up to multiples of the spinors of the trajectory, solutions of
the linear equation of the Dirac operator. -/
private theorem exists_isDiracFlow_sub (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hf : ∀ t, (γ t).form = A) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (h0 : linearisedFlow he u q γ (fun t => (0, 0, η t)) = 0) : ∃ R : ℝ → ℝ,
      IsDiracFlow he u q A (fun t => rate he u q (γ t)) fun t => η t - R t • (γ t).spinor := by
  have hc (t : ℝ) := (hγ.2.1 t).1
  have hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A := hf 0 ▸ (hc 0).1
  have hS := hγ.isDiracFlow hr hf
  have hηt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (η t) :=
    hη.comp (contMDiff_const.prodMk contMDiff_id)
  have hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      reducibleDirac he u q A (γ p.1).spinor p.2 := by
    have h := contMDiff_spinorGradient_family hu hu0 hq (z := fun t => (A, (γ t).spinor))
      ⟨hA.comp contMDiff_snd, hS.smooth⟩ (r := fun _ => 0) contDiff_const
    simpa only [spinorGradient_reducible] using h
  set r : ℝ → ℝ := fun t => 2 * ∫ y, ⟪reducibleDirac he u q A (γ t).spinor y, η t y⟫ ∂frameVolume e
  have hr' : ContDiff ℝ ∞ r := by
    have h := contDiff_fieldInner he (z := fun t => (0, reducibleDirac he u q A (γ t).spinor))
      (w := fun t => (0, η t)) ⟨contMDiff_const, hD⟩ ⟨contMDiff_const, hη⟩
    exact contDiff_const.mul (by simpa [fieldInner] using h)
  set R : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, r s
  have hR (t : ℝ) : HasDerivAt R (r t) t :=
    (hr'.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hR' : ContDiff ℝ ∞ R := contDiff_infty_iff_deriv.2
    ⟨fun t => (hR t).differentiableAt, by rwa [show deriv R = r from funext fun t => (hR t).deriv]⟩
  refine ⟨R, hη.sub ((hR'.contMDiff.comp contMDiff_fst).smul hS.smooth), fun t y => ?_⟩
  have h1 := hessian_boundary hu hu0 hq hA (b := 0) contMDiff_const (hc t).2 (hηt t) 0
  have h2 : diracVariation he u q A 0 (γ t).spinor = 0 := funext fun y => by simp [diracVariation]
  rw [h2, show (⟨A, 0, (γ t).spinor⟩ : BlownUp Y) = γ t from
    BlownUp.ext (hf t).symm (hr t).symm rfl] at h1
  have h3 := congrFun (congrArg (fun v : Tangent Y => v.2.2) ((congrArg (_ + ·) h1.symm).trans
    (congrFun h0 t))) y
  have h4 : HasDerivAt (fun t => η t y) (rate he u q (γ t) • η t y -
      reducibleDirac he u q A (η t) y + r t • (γ t).spinor y) t := by
    refine ((hη.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
      t).hasDerivAt.congr_deriv ((eq_neg_of_add_eq_zero_left h3).trans ?_)
    simp only [Pi.zero_apply, inner_zero_right, integral_zero, zero_add, r]
    module
  refine (h4.sub ((hR t).smul (hS.flow t y))).congr_deriv ?_
  have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (-R t • (γ t).spinor) :=
    (-R t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hc t).2
  rw [sub_eq_add_neg (η t), ← neg_smul, reducibleDirac_add hu hu0 hq hA (hηt t) h5,
    reducibleDirac_smul hu hu0 hq hA (hc t).2]
  simp only [Pi.add_apply, Pi.smul_apply]
  module

/-- **Solutions in the boundary** along a trajectory over one connection: up to infinitesimal gauge
transformations they have no one-form, and up to multiples of the spinors of the trajectory their
spinors solve the linear equation of the Dirac operator. -/
theorem exists_isDiracFlow (hγ : IsTrajectory he u q a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hf : ∀ t, (γ t).form = A) (hA : gradient he u q (A, 0) = 0) {w : ℝ → Tangent Y}
    (hw : w ∈ boundaryVariations) (hd : IsDecaying he u γ w) (h0 : linearisedFlow he u q γ w = 0) :
    ∃ (f : Y → ℝ) (x : ℝ → Y → ℍ[ℝ]) (R : ℝ → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      IsDiracFlow he u q A (fun t => rate he u q (γ t)) x ∧
      (∀ t, w t = (0, 0, x t + R t • (γ t).spinor) + gaugeDirection (e := e) he u (γ t) f) ∧
      (∀ t, ∫ y, ⟪(γ t).spinor y, (x t + R t • (γ t).spinor) y⟫ ∂frameVolume e = 0) ∧
      ∀ χ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ →
        (∀ t, ∫ y, ⟪χ y, (γ t).spinor y⟫ ∂frameVolume e = 0) →
          (∃ d, Tendsto (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) atBot (𝓝 d)) ∧
            ∃ d, Tendsto (fun t => ∫ y, ⟪χ y, x t y⟫ ∂frameVolume e) atTop (𝓝 d) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨f, hf1, h1⟩ := exists_form_eq hu hu0 hq hγ hr hf hA hw hd h0
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (-f) := hf1.neg
  have hg := hγ.isDecaying_gaugeDirection hn hf'
  set η : ℝ → Y → ℍ[ℝ] := fun t => (w t).2.2 + (gaugeDirection (e := e) he u (γ t) (-f)).2.2
  have hff (t : ℝ) : gaugeDirection (e := e) he u (γ t) f +
      gaugeDirection (e := e) he u (γ t) (-f) = 0 := by
    rw [← gaugeDirection_add _ hf1 hf', add_neg_cancel]
    exact Prod.ext (funext fun y => funext fun k =>
      (congrArg (-2 * ·) (FrameHodge.frameDeriv_constant _ _ _)).trans (mul_zero _)) (Prod.ext rfl
        (funext fun y => zero_smul _ _))
  have h2 : (fun t => w t + gaugeDirection (e := e) he u (γ t) (-f)) = fun t => (0, 0, η t) :=
    funext fun t => Prod.ext ((congrArg (· + _) (h1 t)).trans (congrArg Prod.fst (hff t)))
      (Prod.ext ((add_zero _).trans (hw t)) rfl)
  have h3 := hd.add hn hγ hg
  have h4 : linearisedFlow he u q γ (fun t => (0, 0, η t)) = 0 := by
    rw [← h2, linearisedFlow_add hu hu0 hq (fun t => (hγ.2.1 t).1) hd.1.1 hg.1.1, h0,
      linearisedFlow_gaugeDirection hu hu0 hq hγ.1 hγ.2.2.1 hf', add_zero]
  rw [h2] at h3
  obtain ⟨R, hR⟩ := exists_isDiracFlow_sub hu hu0 hq hγ hr hf h3.1.1.1.2 h4
  refine ⟨f, _, R, hf1, hR, fun t => ?_, fun t => ?_, fun χ hχ h5 => ?_⟩
  · rw [sub_add_cancel, ← congrFun h2 t, add_assoc, add_comm (gaugeDirection _ _ _ (-f)), hff,
      add_zero]
  · rw [sub_add_cancel]
    exact (h3.1.2 t).2
  have hi {ξ : Y → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) :
      Integrable (fun y => ⟪χ y, ξ y⟫) (frameVolume e) :=
    integrable_frameVolume he (hχ.continuous.inner hξ.continuous)
  have hηt (t : ℝ) := (h3.1.2 t).1.2
  have h6 (t : ℝ) : ∫ y, ⟪χ y, (η t - R t • (γ t).spinor) y⟫ ∂frameVolume e =
      ∫ y, ⟪χ y, η t y⟫ ∂frameVolume e := by
    simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right]
    rw [integral_sub (hi (hηt t)) ((hi (hγ.2.1 t).1.2).const_mul _), integral_const_mul, h5,
      mul_zero, sub_zero]
  have key {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {p : BlownUp Y}
      (hp : IsConfiguration e p) (h₀ : TendsToPoint e l γ p)
      (h : ∃ c w, TendsToPoint e l γ c ∧ IsOrbitTangent he u c w ∧
        TendsToTangent e l (fun t => (0, 0, η t)) w) :
      ∃ d, Tendsto (fun t => ∫ y, ⟪χ y, η t y⟫ ∂frameVolume e) l (𝓝 d) := by
    obtain ⟨c, -, h6, ⟨f, hf, rfl⟩, h7⟩ := h
    obtain rfl := h6.unique h₀
    exact ⟨_, tendsto_integral_inner he (fun _ => hχ.continuous) (fun t => (hηt t).continuous)
      hχ.continuous (isSmoothField_gaugeDirection he hn hp.1 hf).2.continuous
        (fun w ε hε => .of_forall fun t y => by simpa using hε) h7.2.2⟩
  simp only [h6]
  obtain ⟨c₀, hc₀, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c₁, hc₁, h₁⟩ := hγ.2.2.2.2
  exact ⟨key hc₀.1.1 h₀ h3.2.1, key hc₁.1.1 h₁ h3.2.2⟩

variable [ConnectedSpace Y] (ha : IsAdmissiblePerturbation he u q)
  (hac : a.IsRepresentedBy he u q ⟨A, 0, φ⟩) (hbc : b.IsRepresentedBy he u q ⟨A, 0, ψ⟩)
  (hlt : rate he u q ⟨A, 0, ψ⟩ < rate he u q ⟨A, 0, φ⟩)
  (hgap : ∀ c, IsCriticalPoint he u q c → c.radius = 0 → c.form = A →
    rate he u q c ≤ rate he u q ⟨A, 0, ψ⟩ ∨ rate he u q ⟨A, 0, φ⟩ ≤ rate he u q c)

include ha hac hbc hlt hgap

/-- **The linearised equation** in the boundary along the trajectories between two neighbouring
eigenvectors: up to infinitesimal gauge transformations, the solutions that decay are the
derivatives with respect to the parameter. -/
theorem exists_eq_lineVariation {z : ℂ} (hz : z ≠ 0) {w : ℝ → Tangent Y}
    (hw : w ∈ boundaryVariations) (hd : IsDecaying he u
      (linePath he u A φ ψ (rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) z) w)
    (h0 : linearisedFlow he u q
      (linePath he u A φ ψ (rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) z) w = 0) :
    ∃ (v : ℂ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ t,
      w t = lineVariation he u φ ψ (rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) z v t +
        gaugeDirection (e := e) he u
          (linePath he u A φ ψ (rate he u q ⟨A, 0, φ⟩ - rate he u q ⟨A, 0, ψ⟩) z t) f := by
  have hc := hac.1
  have hc' := hbc.1
  have hγ := isTrajectory_linePath hu hu0 hq hc hc' hlt hac hbc hz
  set κ := rate he u q ⟨A, 0, φ⟩
  set μ := rate he u q ⟨A, 0, ψ⟩
  set γ := linePath he u A φ ψ (κ - μ) z
  obtain ⟨f, η, R, hf, hR, h1, h2, h3⟩ := exists_isDiracFlow hu hu0 hq hγ (fun _ => rfl)
    (fun _ => rfl) (hc.gradient_eq_zero hu hu0 hq) hw hd h0
  obtain ⟨x, hx⟩ := hR.exists_eq_spinorSum hu hu0 hq (ha.1 _ hc) (ha.1 _ hc') hlt hac hbc
    (fun χ hχ => hgap _ hχ rfl rfl) hγ (fun _ => rfl) (fun _ => rfl) fun χ hχ n0 n1 =>
      h3 χ hχ.1.1.2 fun t => integral_inner_spinorSum_eq_zero hu hu0 hq hc hc' hχ n0 n1 _
  set m : ℝ → ℝ := fun t => (√(1 + ‖Real.exp ((κ - μ) * t) • z‖ ^ 2))⁻¹
  set E : ℝ → ℝ := fun t => Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - κ * t)
  have hm (t : ℝ) : m t = E t * m 0 := by
    have h5 := eq_exp_smul (contDiff_rate hu hu0 hq hγ.1).continuous
      ((hγ.isDiracFlow (fun _ => rfl) fun _ => rfl).hasDerivAt_integral_inner hu hu0 hq hc) t
    have h6 (t : ℝ) : ∫ y, ⟪φ y, (γ t).spinor y⟫ ∂frameVolume e = m t := by
      have h7 := integral_inner_spinorSum hu hu0 hq hc hc' hlt (1, 0)
        (unitPair (Real.exp ((κ - μ) * t) • z))
      rw [show spinorSum he u φ ψ (1, 0) = φ from
        funext fun y => by simp [spinorSum_apply, spinorSMul]] at h7
      exact h7.trans (by simp [unitPair, m])
    rwa [h6, h6] at h5
  set β : ℂ := (m 0)⁻¹ • x.1
  set v : ℂ := (m 0)⁻¹ • x.2 - β * z
  refine ⟨v, f + fun _ => β.im, hf.add contMDiff_const, fun t => ?_⟩
  set r := Real.exp ((κ - μ) * t)
  have hE : Real.exp ((∫ s in (0 : ℝ)..t, rate he u q (γ s)) - μ * t) = E t * r := by
    rw [← Real.exp_add]
    ring_nf
  have h5 : η t + R t • (γ t).spinor =
      spinorSum he u φ ψ ((E t • x.1, (E t * r) • x.2) + R t • unitPair (r • z)) := by
    rw [← hE, map_add, ← hx, map_smul]
    rfl
  have h6 := eq_unitDeriv_add (z := r • z) (v := r • v) (α := β + R t)
    (y := (E t • x.1, (E t * r) • x.2) + R t • unitPair (r • z)) (by
      have h6 : (m 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      change _ + R t • m t • _ = m t • _
      rw [hm]
      refine Prod.ext ?_ ?_ <;> simp [β, v] <;> field_simp
      ring) (by
      rw [← integral_inner_spinorSum hu hu0 hq hc hc' hlt, ← h5]
      exact h2 t)
  have h7 : gaugeDirection (e := e) he u (γ t) (fun _ => β.im) = (0, 0, spinorSum he u φ ψ
      ((β + R t).im • (Complex.I * (unitPair (r • z)).1, Complex.I * (unitPair (r • z)).2))) := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext rfl (funext fun y => ?_))
    · exact (congrArg (-2 * ·) (FrameHodge.frameDeriv_constant _ _ _)).trans (mul_zero _)
    · have hd := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
      change β.im • spinorSMul _ Complex.I (spinorSum he u φ ψ (unitPair (r • z)) y) = _
      rw [spinorSum_apply, SeibergWitten.spinorSMul_add, SeibergWitten.spinorSMul_spinorSMul hd,
        SeibergWitten.spinorSMul_spinorSMul hd, map_smul, mul_comm _ Complex.I,
        mul_comm _ Complex.I]
      simp [spinorSum_apply]
  rw [h1, gaugeDirection_add _ hf contMDiff_const, h7, h5, h6, map_add,
    add_comm (gaugeDirection _ _ _ f), ← add_assoc]
  exact congrArg (· + _) (Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl))

end MonopoleFloer
