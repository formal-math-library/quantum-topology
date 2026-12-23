import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A defining function carried across a surgery

A function on the complement of a knot whose sign in a tube is that of a function `k` of the
normal point, constant on rays, gives a function on the surgered manifold with the same regular
zero set: near the new core it is read in `k` at the point of the new core.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_levelExtension`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- A combination with weight in the unit interval of two numbers of one sign has that sign. -/
theorem sign_convexCombination {χ a b : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) (hp : 0 < a ↔ 0 < b)
    (hz : a = 0 ↔ b = 0) :
    (0 < χ * a + (1 - χ) * b ↔ 0 < b) ∧ (χ * a + (1 - χ) * b = 0 ↔ b = 0) := by
  obtain ⟨h0, h1⟩ := hχ
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have ha : a < 0 := by
      rcases lt_trichotomy a 0 with h | h | h
      exacts [h, absurd (hz.1 h) hb.ne, absurd (hp.1 h) hb.not_gt]
    have : χ * a + (1 - χ) * b < 0 := by
      rcases h0.eq_or_lt with rfl | hχ0
      · simpa using hb
      · nlinarith
    exact ⟨⟨fun h => absurd h this.not_gt, fun h => absurd h hb.not_gt⟩,
      ⟨fun h => absurd h this.ne, fun h => absurd h hb.ne⟩⟩
  · subst hb
    simp [hz.2 rfl]
  · have ha := hp.2 hb
    have : 0 < χ * a + (1 - χ) * b := by
      rcases h0.eq_or_lt with rfl | hχ0
      · simpa using hb
      · nlinarith
    exact ⟨⟨fun _ => hb, fun _ => this⟩, ⟨fun h => absurd h this.ne', fun h => absurd h hb.ne'⟩⟩

variable {k : ℂ → ℝ}

/-- A function constant on rays that moves somewhere at a point moves across the ray there. -/
theorem fderiv_I_mul_ne_zero (hk : ∀ w ≠ 0, ContDiffAt ℝ ∞ k w)
    (hray : ∀ t : ℝ, 0 < t → ∀ w : ℂ, k ((t : ℂ) * w) = k w) {w v : ℂ} (hw : w ≠ 0)
    (hv : fderiv ℝ k w v ≠ 0) : fderiv ℝ k w (Complex.I * w) ≠ 0 := by
  have h0 : fderiv ℝ k w w = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => k ((t : ℂ) * w)) (fderiv ℝ k w w) 1 := by
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).ofReal_comp).mul_const w
      exact ((hk w hw).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 1 hc (by simp)
    have h2 : HasDerivAt (fun t : ℝ => k ((t : ℂ) * w)) 0 1 :=
      (hasDerivAt_const (1 : ℝ) (k w)).congr_of_eventuallyEq
        ((eventually_gt_nhds one_pos).mono fun t ht => hray t ht w)
    exact h1.unique h2
  intro hI
  refine hv ?_
  have e : v = (v / w).re • w + (v / w).im • (Complex.I * w) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hw]
  rw [e, map_add, map_smul, map_smul, h0, hI, smul_zero, smul_zero, add_zero]

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {T : Circle × ℂ → M} {ν : Circle × ℂ → N} {ψ : M → N}

/-- **A defining function across a surgery.** -/
theorem IsFramedSurgeryGluing.exists_levelExtension
    (G : IsFramedSurgeryGluing o o' (fun _ : Unit => T) (fun _ => ν) ψ) {f : M → ℝ}
    (hf : ∀ x ∉ coreCircle T, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hk : ∀ w ≠ 0, ContDiffAt ℝ ∞ k w)
    (hray : ∀ t : ℝ, 0 < t → ∀ w : ℂ, k ((t : ℂ) * w) = k w)
    (hsign : ∀ θ, ∀ w ≠ 0, (0 < f (T (θ, w)) ↔ 0 < k w) ∧ (f (T (θ, w)) = 0 ↔ k w = 0))
    (hd : ∀ θ, ∀ w ≠ 0, k w = 0 →
      ∃ v, 0 < fderiv ℝ k w v ∧ 0 < fderiv ℝ (fun z => f (T (θ, z))) w v)
    (hreg : ∀ x ∉ coreCircle T, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ y, g y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0) ∧
      (∀ x ∉ coreCircle T, (0 < g (ψ x) ↔ 0 < f x) ∧ (g (ψ x) = 0 ↔ f x = 0)) ∧
      ∀ (u : Circle) w, (0 < g (ν (u, w)) ↔ 0 < k u) ∧ (g (ν (u, w)) = 0 ↔ k u = 0) := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨fun _ => 0, contMDiff_const, fun y => isEmptyElim y, fun x _ => isEmptyElim (ψ x),
      fun u w => isEmptyElim (ν (u, w))⟩
  have : Nonempty M := ⟨T (1, 0)⟩
  have hT := (G.link.tube ()).isOpenEmbedding
  have hTd := (G.link.tube ()).isLocalDiffeomorph
  have hν := G.newTube_isOpenEmbedding ()
  have hνd := G.newTube_isLocalDiffeomorph ()
  have hU : IsOpen (coreCircle T)ᶜ :=
    (isCompact_range (hT.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have hinj : InjOn ψ (coreCircle T)ᶜ := by simpa only [iUnion_const] using G.injOn
  have himg : ψ '' (coreCircle T)ᶜ = (coreCircle ν)ᶜ := by
    simpa only [iUnion_const] using G.image_compl
  have hψ : ∀ x ∉ coreCircle T, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    G.isLocalDiffeomorphAt fun h => hx (by simpa only [iUnion_const] using h)
  have hTcore : ∀ θ, ∀ x : ℂ, x ≠ 0 → T (θ, x) ∉ coreCircle T := fun θ x hx ⟨z, hz⟩ =>
    hx (congrArg Prod.snd (hT.injective hz)).symm
  -- the weight
  set τ : ℂ → ℝ := fun x => Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  have hτs : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hτI : ∀ x, τ x ∈ Icc (0 : ℝ) 1 :=
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set χ : N → ℝ := extend ν (fun p => τ p.2) 1
  set F₁ : N → ℝ := fun y => f (invFunOn ψ (coreCircle T)ᶜ y)
  set F₂ : N → ℝ := extend ν (fun p => k p.1) 0
  set g : N → ℝ := fun y => χ y * F₁ y + (1 - χ y) * F₂ y
  have hχν : ∀ u w, χ (ν (u, w)) = τ w := fun u w => hν.injective.extend_apply _ _ _
  have hF₂ν : ∀ u w, F₂ (ν (u, w)) = k u := fun u w => hν.injective.extend_apply _ _ _
  have hF₁ψ : ∀ x ∉ coreCircle T, F₁ (ψ x) = f x := fun x hx =>
    congrArg f (hinj.leftInvOn_invFunOn hx)
  have hclosed : IsClosed (ν '' (univ ×ˢ closedBall (0 : ℂ) 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hν.continuous).isClosed
  have hχout : ∀ y ∉ range ν, g =ᶠ[𝓝 y] F₁ := fun y hy => by
    filter_upwards [hclosed.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
    have : χ z = 1 := by
      by_cases h : z ∈ range ν
      · obtain ⟨⟨u, w⟩, rfl⟩ := h
        rw [hχν]
        refine Real.smoothTransition.one_of_one_le ?_
        have : 1 < ‖w‖ := by
          by_contra h'
          exact hz ⟨(u, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 h')⟩, rfl⟩
        nlinarith
      · exact extend_apply' _ _ _ h
    simp [g, this]
  have hnotcore : ∀ y ∉ range ν, y ∉ coreCircle ν := fun y hy ⟨z, hz⟩ => hy ⟨(z, 0), hz⟩
  have hF₁s : ∀ y ∉ coreCircle ν, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ F₁ y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := himg.symm.subset hy
    refine ContMDiffAt.comp (ψ x) ?_ (contMDiffAt_invFunOn_of_injOn hU hinj hx (hψ x hx)).1
    rw [hinj.leftInvOn_invFunOn hx]
    exact hf x hx
  have hνs : ∀ {φ : Circle × ℂ → ℝ} {e : N → ℝ} {p : Circle × ℂ},
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ φ p → (∀ q, e (ν q) = φ q) →
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ e (ν p) := by
    intro φ e p hφ he
    have q := hνd p
    refine (ContMDiffAt.comp (g := φ) (ν p) ?_ q.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    · rwa [q.localInverse_left_inv q.localInverse_mem_target]
    · filter_upwards [q.localInverse.open_source.mem_nhds q.localInverse_mem_source] with z hz
      conv_lhs => rw [← q.localInverse_right_inv hz]
      exact he _
  have hkc : ∀ u : Circle, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun u : Circle => k u) u := fun u =>
    ((hk _ (Circle.coe_ne_zero u)).contMDiffAt).comp u (contMDiff_coe_sphere (n := 1) u)
  have hF₂s : ∀ u w, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ F₂ (ν (u, w)) := fun u w =>
    hνs (φ := fun p : Circle × ℂ => k p.1)
      (ContMDiffAt.comp (g := fun u : Circle => k u) (u, w) (hkc u) contMDiffAt_fst)
      fun q => hF₂ν q.1 q.2
  have hχs : ∀ u w, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ (ν (u, w)) := fun u w =>
    hνs (hτs.contMDiff.contMDiffAt.comp _ contMDiffAt_snd) fun q => hχν q.1 q.2
  have hcore : ∀ u, g =ᶠ[𝓝 (ν (u, 0))] F₂ := fun u => by
    filter_upwards [(hν.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
      ⟨(u, (0 : ℂ)), ⟨mem_univ _, mem_ball_self (show (0 : ℝ) < 1 / 2 by norm_num)⟩, rfl⟩]
      with z hz
    obtain ⟨⟨u', w'⟩, ⟨-, hw'⟩, rfl⟩ := hz
    rw [mem_ball_zero_iff] at hw'
    have : τ w' = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w'])
    simp [g, hχν, this]
  -- the old tube read in the new one
  have hold : ∀ u w, w ≠ 0 → ∃ θ x, x ≠ 0 ∧ ν (u, w) = ψ (T (θ, x)) ∧
      exchangeCircles (θ, x) = (u, w) ∧ k x = k u := by
    intro u w hw
    refine ⟨(exchangeCircles (u, w)).1, (exchangeCircles (u, w)).2,
      exchangeCircles_snd_ne_zero (p := (u, w)) hw, ?_,
      exchangeCircles_exchangeCircles (p := (u, w)) hw, hray _ (norm_pos_iff.2 hw) _⟩
    rw [G.gluing () _ _ (exchangeCircles_snd_ne_zero (p := (u, w)) hw), Prod.mk.eta,
      exchangeCircles_exchangeCircles (p := (u, w)) hw]
  have hnew : ∀ θ x, x ≠ 0 → χ (ψ (T (θ, x))) = τ x ∧ F₂ (ψ (T (θ, x))) = k x := by
    intro θ x hx
    rw [G.gluing () θ x hx]
    refine ⟨?_, ?_⟩
    · rw [show exchangeCircles (θ, x) = ((exchangeCircles (θ, x)).1, (exchangeCircles (θ, x)).2)
        from rfl, hχν]
      simp only [τ, norm_exchangeCircles_snd]
    · rw [show exchangeCircles (θ, x) = ((exchangeCircles (θ, x)).1, (exchangeCircles (θ, x)).2)
        from rfl, hF₂ν]
      calc k (Circle.exp x.arg) = k ((‖x‖ : ℂ) * Circle.exp x.arg) :=
            (hray _ (norm_pos_iff.2 hx) _).symm
        _ = k x := by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hsign₂ : ∀ u w, (0 < g (ν (u, w)) ↔ 0 < k u) ∧ (g (ν (u, w)) = 0 ↔ k u = 0) := by
    intro u w
    rcases eq_or_ne w 0 with rfl | hw
    · rw [(hcore u).self_of_nhds, hF₂ν]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · obtain ⟨θ, x, hx, e, -, hkx⟩ := hold u w hw
      have he : g (ν (u, w)) = τ w * f (T (θ, x)) + (1 - τ w) * k u := by
        simp only [g, hχν, hF₂ν]
        rw [e, hF₁ψ _ (hTcore θ x hx)]
      rw [he]
      exact sign_convexCombination (hτI w) (hkx ▸ (hsign θ x hx).1) (hkx ▸ (hsign θ x hx).2)
  have hrange : ∀ x ∉ coreCircle T, ψ x ∈ range ν → x ∈ range T := by
    rintro x hx ⟨⟨u, w⟩, e⟩
    have hw : w ≠ 0 := by
      rintro rfl
      exact himg.subset (mem_image_of_mem ψ hx) (e ▸ ⟨u, rfl⟩)
    obtain ⟨θ, x', hx', e', -⟩ := hold u w hw
    exact ⟨_, hinj (hTcore θ x' hx') hx (e'.symm.trans e)⟩
  have hsign₁ : ∀ x ∉ coreCircle T,
      (0 < g (ψ x) ↔ 0 < f x) ∧ (g (ψ x) = 0 ↔ f x = 0) := by
    intro x hx
    by_cases h : x ∈ range T
    · obtain ⟨⟨θ, z⟩, rfl⟩ := h
      have hz : z ≠ 0 := fun e => hx ⟨θ, e ▸ rfl⟩
      obtain ⟨h1, h2⟩ := hnew θ z hz
      obtain ⟨h3, h4⟩ := sign_convexCombination (hτI z) (hsign θ z hz).1 (hsign θ z hz).2
      simp only [g, h1, h2, hF₁ψ _ hx]
      exact ⟨h3.trans (hsign θ z hz).1.symm, h4.trans (hsign θ z hz).2.symm⟩
    · have e := (hχout _ fun h' => h (hrange x hx h')).self_of_nhds
      rw [e, hF₁ψ x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun y => by
    by_cases hy : y ∈ range ν
    · obtain ⟨⟨u, w⟩, rfl⟩ := hy
      rcases eq_or_ne w 0 with rfl | hw
      · exact (hF₂s u 0).congr_of_eventuallyEq (hcore u)
      · have h : ν (u, w) ∉ coreCircle ν := fun ⟨z, hz⟩ =>
          hw (congrArg Prod.snd (hν.injective hz)).symm
        exact ((hχs u w).smul (hF₁s _ h)).add ((contMDiffAt_const.sub (hχs u w)).smul (hF₂s u w))
    · exact (hF₁s y (hnotcore y hy)).congr_of_eventuallyEq (hχout y hy)
  refine ⟨g, hgs, fun y hy h0 => ?_, hsign₁, hsign₂⟩
  -- a curve through a zero along which the function is not stationary
  have hcurve : ∀ {c : ℝ → N} {s d : ℝ}, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c s → c s = y →
      HasDerivAt (fun t => g (c t)) d s → d = 0 := by
    intro c s d hc he hcd
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ c) s = 0 := by
      rw [mfderiv_comp s ((hgs (c s)).mdifferentiableAt (by simp)) hc, he, h0]
      exact ContinuousLinearMap.zero_comp _
    rw [mfderiv_eq_fderiv] at h1
    rw [← hcd.deriv]
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1 :)
  by_cases hyν : y ∈ range ν
  · obtain ⟨⟨u, w⟩, rfl⟩ := hyν
    rcases eq_or_ne w 0 with rfl | hw
    · obtain ⟨a, rfl⟩ := Circle.exp_surjective u
      have hku : k (Circle.exp a) = 0 := (hsign₂ _ _).2.1 hy
      obtain ⟨v, hv, -⟩ := hd 1 _ (Circle.coe_ne_zero _) hku
      refine fderiv_I_mul_ne_zero hk hray (Circle.coe_ne_zero _) hv.ne'
        (hcurve (c := fun t => ν (Circle.exp t, 0)) ?_ rfl ?_)
      · exact ((hνd _).mdifferentiableAt (by simp)).comp a
          (((contMDiff_circleExp (m := ∞)) a).prodMk contMDiffAt_const
            |>.mdifferentiableAt (by simp))
      · have he : (fun t => g (ν (Circle.exp t, 0))) =ᶠ[𝓝 a] fun t => k (Circle.exp t) := by
          have hc : Continuous fun t => ν (Circle.exp t, (0 : ℂ)) :=
            hν.continuous.comp (Circle.exp.continuous.prodMk continuous_const)
          filter_upwards [hc.continuousAt.eventually (hcore (Circle.exp a))] with t ht
          rw [ht, hF₂ν]
        refine HasDerivAt.congr_of_eventuallyEq ?_ he
        refine ((hk _ (Circle.coe_ne_zero _)).differentiableAt (by simp)).hasFDerivAt
          |>.comp_hasDerivAt
          (f := fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) a ?_
        simpa [Circle.coe_exp, mul_comm] using
          ((hasDerivAt_id a).ofReal_comp.mul_const Complex.I).cexp
    · obtain ⟨θ, x, hx, e, -, hkx⟩ := hold u w hw
      have hk0 : k x = 0 := hkx.trans ((hsign₂ u w).2.1 hy)
      have hf0 : f (T (θ, x)) = 0 := (hsign θ x hx).2.2 hk0
      obtain ⟨v, hv1, hv2⟩ := hd θ x hx hk0
      set c : ℝ → ℂ := fun t => x + (t : ℂ) * v
      have hc : HasDerivAt c v 0 := by
        simpa [c] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add x
      have hc0 : c 0 = x := by simp [c]
      have hfd : DifferentiableAt ℝ (fun z => f (T (θ, z))) x :=
        ((hf _ (hTcore θ x hx)).comp x ((hTd _).contMDiffAt.comp x
          (contMDiffAt_const.prodMk contMDiffAt_id))).contDiffAt.differentiableAt (by simp)
      have hdf := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc hc0.symm
      have hdk := ((hk x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hc hc0.symm
      have hdτ := (hτs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hc hc0.symm
      have hne : ∀ᶠ t in 𝓝 (0 : ℝ), c t ≠ 0 :=
        hc.continuousAt.eventually_ne (by rw [hc0]; exact hx)
      have he : (fun t => g (ψ (T (θ, c t)))) =ᶠ[𝓝 0]
          fun t => τ (c t) * f (T (θ, c t)) + (1 - τ (c t)) * k (c t) := by
        filter_upwards [hne] with t ht
        obtain ⟨h1, h2⟩ := hnew θ _ ht
        simp only [g, h1, h2, hF₁ψ _ (hTcore θ _ ht)]
      have hsum := ((hdτ.fun_mul hdf).fun_add
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hdτ).fun_mul hdk)).congr_of_eventuallyEq he
      have hd0 := hcurve (c := fun t => ψ (T (θ, c t))) ?_ (by rw [hc0, ← e]) hsum
      · simp only [comp_apply, hc0, hf0, hk0, mul_zero, zero_add] at hd0
        obtain ⟨hτ0, hτ1⟩ := hτI x
        rcases hτ0.eq_or_lt with h | h
        · rw [← h] at hd0
          linarith
        · nlinarith [mul_pos h hv2, mul_nonneg (sub_nonneg.2 hτ1) hv1.le]
      · refine ((hψ _ (hTcore θ x hx)).mdifferentiableAt (by simp)).comp_of_eq (0 : ℝ) ?_
          (by rw [hc0])
        refine ((hTd (θ, x)).mdifferentiableAt (by simp)).comp_of_eq (0 : ℝ) ?_ (by rw [hc0])
        exact mdifferentiableAt_const.prodMk hc.differentiableAt.mdifferentiableAt
  · obtain ⟨x, hx, rfl⟩ := himg.symm.subset (hnotcore y hyν)
    refine hreg x hx ((hsign₁ x hx).2.1 hy) ?_
    have he : g ∘ ψ =ᶠ[𝓝 x] f := by
      filter_upwards [(hψ x hx).contMDiffAt.continuousAt.eventually (hχout _ hyν),
        hU.mem_nhds hx] with z hz hz'
      rw [comp_apply, hz, hF₁ψ z hz']
    rw [← he.mfderiv_eq, mfderiv_comp x ((hgs _).mdifferentiableAt (by simp))
      ((hψ x hx).mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.zero_comp _

end Canon

end
