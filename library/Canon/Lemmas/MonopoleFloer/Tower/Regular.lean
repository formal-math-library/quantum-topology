/-
The trajectories over a reducible zero of monopole Floer theory are regular.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Regular
import Canon.Lemmas.MonopoleFloer.Tower.TangentSolution
import Canon.Lemmas.MonopoleFloer.Tower.Trajectories
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Regular trajectories over a flat connection

The eigenvalues fall along a trajectory over a flat connection.  So the linearised equation along it
is solvable, except for the normal to the boundary between a positive and a negative eigenvalue.

## Main results

* `MonopoleFloer.DiracBasis.isRegularWithin_path`: regularity inside the boundary.
* `MonopoleFloer.HasOneZero.isRegularAt_path`: regularity.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs FurtherProofs.MonopoleKnot
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- **The linearised flow** of the part orthogonal to the path of a solution up to multiples of the
path. -/
theorem HasOneZero.linearisedFlow_sub_smul (h : HasOneZero he u q a) {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : IsSmoothFunctionFamily φ) {b : ℝ → Y → Fin 3 → ℝ} {η : ℝ → Y → ℍ[ℝ]}
    (hs : IsSmoothFamily fun t => (b t, η t)) {t x : ℝ} {B : Y → Fin 3 → ℝ} {S : Y → ℍ[ℝ]}
    (hφ1 : ∫ y, ‖φ t y‖ ^ 2 ∂frameVolume e = 1)
    (hφ' : ∀ y, HasDerivAt (fun s => φ s y)
      (-(reducibleDirac he u q a (φ t) y - rate he u q ⟨a, 0, φ t⟩ • φ t y)) t)
    (hb' : ∀ y, HasDerivAt (fun s => b s y)
      (fun k => B y k - frameCurl he (fun i z => b t z i) k y) t)
    (hη' : ∀ y, HasDerivAt (fun s => η s y) (S y - diracVariation he u q a (b t) (φ t) y +
      x • φ t y - reducibleDirac he u q a (η t) y + rate he u q ⟨a, 0, φ t⟩ • η t y) t)
    (hS : Continuous S) (hS0 : ∫ y, ⟪φ t y, S y⟫ ∂frameVolume e = 0) :
    linearisedFlow he u q (fun t => ⟨a, 0, φ t⟩) (fun t => (b t, 0, fun y =>
      η t y - (∫ y, ⟪φ t y, η t y⟫ ∂frameVolume e) • φ t y)) t = (B, 0, S) := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hφt := hφ.contMDiff t
  have hηs : IsSmoothFunctionFamily η := hs.2
  have hηt := hηs.contMDiff t
  have hbt : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (b t) := (isSmoothField_slice hs t).1
  have hV := contMDiff_diracVariation hu hu0 h.isTame h.contMDiff hbt hφt
  have hD {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :=
    contMDiff_reducibleDirac hu hu0 h.isTame h.contMDiff hψ
  have hi {ψ ρ : Y → ℍ[ℝ]} (hψ : Continuous ψ) (hρ : Continuous ρ) :
      Integrable (fun y => ⟪ψ y, ρ y⟫) (frameVolume e) := integrable_frameVolume he (hψ.inner hρ)
  have h1 := hasDerivAt_integral_inner he hφ hηs hφ' hη'
  have h2 := integral_inner_reducibleDirac hu hu0 h.isTame h.contMDiff hφt hηt
  have h3 : rate he u q ⟨a, 0, φ t⟩ =
      ∫ y, ⟪φ t y, reducibleDirac he u q a (φ t) y⟫ ∂frameVolume e :=
    congrArg (fun ψ : Y → ℍ[ℝ] => ∫ y, ⟪φ t y, ψ y⟫ ∂frameVolume e) spinorGradient_reducible
  have i1 := hi hφt.continuous hS
  have i2 := hi hφt.continuous hV.continuous
  have i3 := hi hφt.continuous hφt.continuous
  have i4 := hi hφt.continuous (hD hηt).continuous
  have i5 := hi hφt.continuous hηt.continuous
  have i6 := hi (hD hφt).continuous hηt.continuous
  set D := reducibleDirac he u q a with hDe
  set V := diracVariation he u q a (b t) (φ t) with hVe
  set Λ := rate he u q ⟨a, 0, φ t⟩ with hΛ
  have i7 := (i1.sub' i2).fun_add (i3.const_mul x)
  have e1 : ∫ y, ⟪φ t y, S y - V y + x • φ t y - D (η t) y + Λ • η t y⟫ ∂frameVolume e =
      -(∫ y, ⟪φ t y, V y⟫ ∂frameVolume e) + x - ∫ y, ⟪D (φ t) y, η t y⟫ ∂frameVolume e +
        Λ * ∫ y, ⟪φ t y, η t y⟫ ∂frameVolume e := by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    rw [integral_add (i7.sub' i4) (i5.const_mul _), integral_sub i7 i4,
      integral_add (i1.sub' i2) (i3.const_mul _), integral_sub i1 i2, integral_const_mul,
      integral_const_mul, hS0, ← h2]
    simp only [real_inner_self_eq_norm_sq, hφ1]
    ring
  have e2 : ∫ y, ⟪-(D (φ t) y - Λ • φ t y), η t y⟫ ∂frameVolume e =
      -(∫ y, ⟪D (φ t) y, η t y⟫ ∂frameVolume e) + Λ * ∫ y, ⟪φ t y, η t y⟫ ∂frameVolume e := by
    simp only [inner_neg_left, inner_sub_left, real_inner_smul_left, integral_neg]
    rw [integral_sub i6 (i5.const_mul _), integral_const_mul]
    ring
  rw [e1, e2] at h1
  set m : ℝ → ℝ := fun t => ∫ y, ⟪φ t y, η t y⟫ ∂frameVolume e with hm
  have hms : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((-m t) • φ t) :=
    ((-m t) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφt
  have e3 : (fun y => η t y - m t • φ t y) = η t + (-m t) • φ t := by
    funext y
    simp [sub_eq_add_neg]
  have e4 : D (η t + (-m t) • φ t) = D (η t) + (-m t) • D (φ t) := by
    rw [hDe, reducibleDirac_add hu hu0 h.isTame h.contMDiff hηt hms,
      reducibleDirac_smul hu hu0 h.isTame h.contMDiff hφt]
  have e5 : ∫ y, ⟪D (φ t) y, (η t + (-m t) • φ t) y⟫ ∂frameVolume e =
      ∫ y, ⟪D (φ t) y, η t y⟫ ∂frameVolume e - m t * Λ := by
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right]
    rw [integral_add i6 ((hi (hD hφt).continuous hφt.continuous).const_mul _), integral_const_mul,
      h3]
    simp only [real_inner_comm (φ t _)]
    ring
  refine (congrArg (tangentTimeDeriv _ t + ·) (h.hessian_eq hφt (v := (b t, 0, fun y =>
    η t y - m t • φ t y)) ⟨hbt, e3 ▸ hηt.add hms⟩)).trans ?_
  rw [e3, ← hDe, ← hVe, ← hΛ, e4, e5]
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · exact (congrArg (· + _) (hasDerivAt_pi.1 (hb' y) k).deriv).trans (sub_add_cancel _ _)
  · simp [tangentTimeDeriv]
  · refine (congrArg (· + _) ((hη' y).sub (h1.smul (hφ' y))).deriv).trans ?_
    simp only [Pi.add_apply, Pi.smul_apply]
    module

section Ends

variable {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {l : Filter ℝ} [l.IsCountablyGenerated]

omit [T2Space Y] in
/-- **The ends** of variations that decay up to gauge transformations and multiples of the path. -/
theorem tendsToTangent_sub_smul_add
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    {γ : ℝ → BlownUp Y} {c : BlownUp Y} (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hc : IsSmoothField (c.form, c.spinor)) (hγc : TendsToPoint e.toFun l γ c)
    {b : ℝ → Y → Fin 3 → ℝ} {η : ℝ → Y → ℍ[ℝ]} (hs : ∀ t, IsSmoothField (b t, η t))
    (h0 : TendsToField e.toFun l (fun t => (b t, η t)) 0) {f : ℝ → Y → ℝ} {g : Y → ℝ}
    (hf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f t)) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hfg : TendsSmoothly e.toFun l f g) :
    TendsToTangent e.toFun l (fun t => (b t, 0, fun y =>
      η t y - (∫ y, ⟪(γ t).spinor y, η t y⟫ ∂frameVolume e.toFun) • (γ t).spinor y) +
        gaugeDirection (e := e.toFun) e.isFrame u (γ t) (f t))
      (gaugeDirection (e := e.toFun) e.isFrame u c g) := by
  have h1 := tendsToField_orbitDirection hn hγ hc ⟨hγc.1, hγc.2.2⟩ hf hg hfg
  have hz : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h2 : Tendsto (fun t => ∫ y, ⟪(γ t).spinor y, η t y⟫ ∂frameVolume e.toFun) l (𝓝 0) := by
    simpa using tendsto_integral_inner e.isFrame (fun t => (hγ t).2.continuous)
      (fun t => (hs t).2.continuous) hc.2.continuous hz.2.continuous hγc.2.2 h0.2
  have h3 (t : ℝ) := isSmoothField_orbitDirection (he := e.isFrame) (hf t) hn (hγ t)
  have h4 := isSmoothField_orbitDirection (he := e.isFrame) hg hn hc
  have hsm (r : ℝ) {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • ψ) := (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hψ
  refine ⟨?_, tendsto_const_nhds.congr fun t => (add_zero (0 : ℝ)).symm, ?_⟩
  · have h5 := tendsSmoothly_add e.isFrame (fun t => (hs t).1) (fun t => (h3 t).1) hz.1 h4.1 h0.1
      h1.1
    rwa [Prod.fst_zero, zero_add] at h5
  · have h5 := tendsSmoothly_add e.isFrame (fun t => (hs t).2.add (hsm _ (hγ t).2))
      (fun t => (h3 t).2) (hz.2.add (hsm _ hc.2)) h4.2 (tendsSmoothly_add e.isFrame
        (fun t => (hs t).2) (fun t => hsm _ (hγ t).2) hz.2 (hsm _ hc.2) h0.2
          (tendsSmoothly_smul e.isFrame (fun t => (hγ t).2) hc.2 h2.neg hγc.2.2)) h1.2
    rw [neg_zero, zero_smul, add_zero, Prod.snd_zero, zero_add] at h5
    have h6 (t : ℝ) : (fun y => η t y - (∫ y, ⟪(γ t).spinor y, η t y⟫ ∂frameVolume e.toFun) •
        (γ t).spinor y) = η t + (-∫ y, ⟪(γ t).spinor y, η t y⟫ ∂frameVolume e.toFun) •
          (γ t).spinor := funext fun y => by simp [sub_eq_add_neg]
    simp only [h6]
    exact h5

end Ends

/-- **The path over a flat connection is regular** inside the boundary. -/
theorem DiracBasis.isRegularWithin_path [ConnectedSpace Y] (F : DiracBasis he u q a)
    (h : HasOneZero he u q a) {z : ℤ →₀ ℂ} (hz : z.support.Nonempty) :
    IsRegularWithin he u q boundaryVariations (F.path z) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  rintro w hw0 hw ⟨R, hR⟩
  have hz0 : z ≠ 0 := Finsupp.support_nonempty_iff.1 hz
  have hn := contMDiff_direction e.isFrame u h.contMDiff_field h.field_ne_zero
  have hcf := F.isConfiguration_path h hz0
  have hφ : IsSmoothFunctionFamily fun t => (F.path z t).spinor :=
    (F.isSmoothTangentPath_path h hz0).1.2
  obtain ⟨b, η, f, x, hs, hf, hb', hη', hl⟩ := F.exists_tangentSolution h hz
    (β := fun t => (w t).1) (σ := fun t => (w t).2.2) hw.1.1.1 hw.1.1.2 (R := R) fun t ht => by
      simp [hR t ht]
  set v : ℝ → Tangent Y := fun t => (b t, 0, fun y => η t y -
    (∫ y, ⟪(F.path z t).spinor y, η t y⟫ ∂frameVolume e.toFun) • (F.path z t).spinor y) with hv
  set g : ℝ → Tangent Y := fun t => gaugeDirection (e := e.toFun) e.isFrame u (F.path z t) (f t)
    with hg
  have hη : IsSmoothFunctionFamily η := hs.2
  have hm : ContDiff ℝ ∞ fun t => ∫ y, ⟪(F.path z t).spinor y, η t y⟫ ∂frameVolume e.toFun :=
    IsSmoothFunctionFamily.contDiff_integral e.isFrame
      ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp (hφ.prodMk_space hη))
  have hvs : IsSmoothTangentPath v :=
    ⟨⟨hs.1, ContMDiff.sub hη ((hm.contMDiff.comp contMDiff_fst).smul hφ)⟩, contDiff_const⟩
  have hgs : IsSmoothTangentPath g := ⟨isSmoothFamily_orbitDirection hn
    (F.isSmoothTangentPath_path h hz0).1 hf, contDiff_const⟩
  have hvg : IsSmoothTangentPath fun t => v t + g t :=
    ⟨⟨hvs.1.1.add hgs.1.1, hvs.1.2.add hgs.1.2⟩, hvs.2.add hgs.2⟩
  have hl' {l : Filter ℝ} [l.IsCountablyGenerated] {c : BlownUp Y}
      (hc : IsSmoothField (c.form, c.spinor)) (hlc : TendsToPoint e.toFun l (F.path z) c)
      (hl : TendsToField e.toFun l (fun t => (b t, η t)) 0 ∧
        ∃ g, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ TendsSmoothly e.toFun l f g) :
      ∃ c w, TendsToPoint e.toFun l (F.path z) c ∧ IsOrbitTangent e.isFrame u c w ∧
        TendsToTangent e.toFun l (fun t => v t + g t) w := by
    obtain ⟨h0, k, hk, hfk⟩ := hl
    exact ⟨c, _, hlc, ⟨k, hk, rfl⟩, tendsToTangent_sub_smul_add hn (fun t => (hcf t).1) hc hlc
      (fun t => isSmoothField_slice hs t) h0 hf.contMDiff hk hfk⟩
  refine ⟨fun t => v t + g t, fun t => add_zero _, ⟨⟨hvg, fun t =>
    ⟨isSmoothField_slice hvg.1 t, ?_⟩⟩,
    hl' ⟨h.contMDiff, F.contMDiff_line h _ _⟩ (F.tendsToPoint_path_atBot h hz) (hl _ (.inl rfl)),
    hl' ⟨h.contMDiff, F.contMDiff_line h _ _⟩ (F.tendsToPoint_path_atTop h hz) (hl _ (.inr rfl))⟩,
    funext fun t => ?_⟩
  · have h1 (y : Y) : ⟪(F.path z t).spinor y, (v t + g t).2.2 y⟫ =
        ⟪(F.path z t).spinor y, η t y⟫ -
          (∫ y, ⟪(F.path z t).spinor y, η t y⟫ ∂frameVolume e.toFun) *
            ‖(F.path z t).spinor y‖ ^ 2 := by
      simp [hv, hg, gaugeDirection, inner_add_right, inner_sub_right, real_inner_smul_right,
        inner_spinorSMul_I]
    simp only [h1]
    rw [integral_sub (integrable_frameVolume e.isFrame ((hφ.contMDiff t).continuous.inner
      (hη.contMDiff t).continuous)) ((integrable_frameVolume e.isFrame
        ((hφ.contMDiff t).continuous.norm.fun_pow 2)).const_mul _), integral_const_mul,
      (hcf t).2.2, mul_one, sub_self]
  · have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => deriv (fun s => f s y) t :=
      IsSmoothFunctionFamily.contMDiff (IsSmoothFunctionFamily.deriv hf) t
    have hI := (isSmoothField_orbitDirection (he := e.isFrame) hd hn (hcf t).1).2
    have h1 := h.linearisedFlow_sub_smul hφ hs (x := x t) (hcf t).2.2 (F.hasDerivAt_path h hz0 t)
      (B := fun y k => (w t).1 y k + 2 * frameDeriv e.toFun k (fun y => deriv (fun s => f s y) t) y)
      (S := fun y => (w t).2.2 y - deriv (fun s => f s y) t •
        spinorSMul (direction e.isFrame u y) Complex.I ((F.path z t).spinor y))
      (fun y => (hb' t y).congr_deriv (funext fun k => add_sub_right_comm _ _ _ |>.symm))
      (fun y => (hη' t y).congr_deriv (by abel)) ((hw.2 t).1.2.sub hI).continuous (by
        simp only [inner_sub_right, real_inner_smul_right, inner_spinorSMul_I, mul_zero, sub_zero]
        exact (hw.2 t).2)
    have h2 := h.linearisedFlow_gaugeDirection (φ := fun t => (F.path z t).spinor) hφ
        (fun t y => (F.hasDerivAt_path h hz0 t y).deriv) hf t
    refine (h.linearisedFlow_add hφ.contMDiff hvs hgs t).trans ((congrArg₂ (· + ·) h1 h2).trans ?_)
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · simp [gaugeDirection]
    · simp [gaugeDirection, hw0 t]
    · simp [gaugeDirection]

omit [T2Space Y] [CompactSpace Y] in
/-- The rates of the eigenvectors are the eigenvalues. -/
theorem DiracBasis.rate_vector (F : DiracBasis he u q a) (n : ℤ) :
    rate he u q ⟨a, 0, F.vector n⟩ = F.value n := by
  have h1 (y : Y) : ⟪F.vector n y, (F.value n • F.vector n) y⟫ = F.value n * ‖F.vector n y‖ ^ 2 :=
    (real_inner_smul_right _ _ _).trans (by rw [real_inner_self_eq_norm_sq])
  simp only [rate, spinorGradient_reducible, F.reducibleDirac_vector, h1, integral_const_mul,
    F.integral_norm_sq, mul_one]

/-- **The trajectories over a flat connection are regular.** -/
theorem HasOneZero.isRegularAt_path [ConnectedSpace Y] (h : HasOneZero he u q a)
    (F : DiracBasis he u q a) {A B : CriticalClass he u q} {z : ℤ →₀ ℂ}
    (hγ : IsTrajectory he u q A B (F.path z)) : IsRegularAt he u q A B (F.path z) := by
  obtain ⟨z', hz, h1, hA, hB⟩ := (h.isTrajectory_iff F fun _ => ⟨rfl, rfl⟩).1 hγ
  have key {A : CriticalClass he u q} {n : ℤ} (hA : A.IsRepresentedBy he u q ⟨a, 0, F.vector n⟩) :
      A ∈ stableClasses he u q ∨ A ∈ unstableClasses he u q := (le_or_gt 0 n).imp
    (fun hn => ⟨_, hA, rfl, (F.value_pos n hn).trans_eq (F.rate_vector n).symm⟩)
    fun hn => ⟨_, hA, rfl, (F.rate_vector n).trans_lt (F.value_neg n hn)⟩
  exact isRegularAt_of_isRegularWithin h.contMDiff_field h.field_ne_zero h.isTame hγ (fun _ => rfl)
    (key hA) (key hB) (h1 ▸ F.isRegularWithin_path h hz)

end MonopoleFloer
