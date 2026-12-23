/-
Ball families and isomorphisms lift into the model family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Lift
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.FibreOpen
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SliceData

/-!
# Lifts into the model family

A ball family of smooth curves lifts through every curve of the model family isomorphic to its
centre.  An isomorphism of two smooth curves of the model family extends holomorphically to the
nearby curves, and the extensions send test points into open sets into which it sends them: the
lift of the family of model curves through the first curve is continuous on the total spaces.

## Main definitions

* `CoverDiscs.Normalises.HasExpectedDimension`.

## Main results

* `CoverDiscs.Normalises.exists_lift_curveFamily`,
  `CoverDiscs.Normalises.exists_extend_curveFamily`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n d : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- The space of functions with simple poles at the poles of the model has at most the expected
dimension. -/
def Normalises.HasExpectedDimension (hF : F.Normalises f P r) (w₁ : Param F.crit C.nodes n)
    (hw₁ : ‖w₁‖ < 1 / 8) : Prop :=
  letI := F.riemannSurface_carrier w₁ hw₁
  Module.finrank ℂ (polarFunctions (F.node w₁ hw₁)
    fun p : P => F.ofCore w₁ hw₁ ⟨p, hF.mem_core p.2⟩) + g ≤ P.card + 1

/-- A point of the ball of radius `ρ` is `ρ` times one of the unit ball. -/
theorem exists_mem_unitBall_smul {ρ : ℝ} (hρ : 0 < ρ) {v : Fin d → ℂ} (hv : ‖v‖ < ρ) :
    (ρ : ℂ)⁻¹ • v ∈ unitBall d ∧ (ρ : ℂ) • ((ρ : ℂ)⁻¹ • v) = v := by
  refine ⟨mem_ball_zero_iff.2 ?_, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hρ.ne') v⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ,
    mul_one]
  exact hv

/-- **Ball families lift through the model family.** -/
theorem Normalises.exists_lift_curveFamily (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    {B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n} (hB : StableNodalCurve.IsBallFamily d B)
    {a : Fin F.paramDim → ℂ} (ha : ‖F.paramEquiv a‖ < 1 / 8)
    (hdim : hF.HasExpectedDimension (F.familyParam a) (F.norm_familyParam_lt a))
    (hiso : Isomorphic (F.curveFamily ⟨f, P, r, hF⟩ a) (B ⟨0, mem_ball_self one_pos⟩)) :
    ∃ ρ > (0 : ℝ), ∃ ψ : (Fin d → ℂ) → Fin F.paramDim → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧
      ψ 0 = a ∧ ∀ b (hb : b ∈ ball (0 : Fin d → ℂ) 1), b ∈ ball (0 : Fin d → ℂ) ρ →
        StableNodalCurve.Moduli.mk (F.curveFamily ⟨f, P, r, hF⟩ (ψ b)) =
          StableNodalCurve.Moduli.mk (B ⟨b, hb⟩) := by
  obtain ⟨hB₀, E, _, _, _, _, π, σ, i, -, hπ, hsurj, hK, hσ, hi⟩ := hB
  obtain ⟨e₀, he₀⟩ := hiso
  obtain ⟨ρ, hρ, δ, hδ, w, hs, L, hwd, hw0, -, -, hfib⟩ :=
    hF.exists_lift hf0 (F.norm_familyParam_lt a) hdim B hB₀ hπ hsurj hK hσ hi he₀
  refine ⟨δ, hδ.1, fun b => F.paramEquiv.symm (w b),
    F.paramEquiv.symm.differentiable.comp_differentiableOn
      (hwd.mono (ball_subset_ball hδ.2)), ?_, fun b hb hbδ => ?_⟩
  · simp only [hw0, F.familyParam_eq ha, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨hmem, hsmul⟩ :=
    exists_mem_unitBall_smul hρ.1 ((mem_ball_zero_iff.1 hbδ).trans_le hδ.2)
  obtain ⟨e, he, -⟩ := hfib ⟨_, hmem⟩ ⟨b, hb⟩ hsmul hbδ
  refine mk_eq_mk_iff.2 ?_
  have key : ∀ u (hu : ‖u‖ < 1 / 8), u = w ((ρ : ℂ) • ((ρ : ℂ)⁻¹ • b)) →
      ∃ e, IsNodalIso (F.curve u ⟨f, P, r, hF⟩ hu) (B ⟨b, hb⟩) e := by
    rintro u hu rfl
    exact ⟨e, he⟩
  refine key (F.familyParam _) _ ?_
  rw [hsmul, F.familyParam_eq, ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have := hs.norm_lt _ hmem
  rwa [hsmul] at this

/-- **Isomorphisms extend along a smoothing family.** -/
theorem Normalises.exists_extend (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    {wφ : (Fin d → ℂ) → Param F.crit C.nodes n} (hwφ : F.IsSmoothingFamily wφ)
    {u₀ u₁ : Param F.crit C.nodes n} {hu₀ : ‖u₀‖ < 1 / 8} {hu₁ : ‖u₁‖ < 1 / 8}
    (h₀ : u₀ = wφ 0) (hdim : hF.HasExpectedDimension u₁ hu₁)
    {e : RiemannSurface.Biholomorph (F.curve u₀ ⟨f, P, r, hF⟩ hu₀).carrier
      (F.curve u₁ ⟨f, P, r, hF⟩ hu₁).carrier}
    (he : IsNodalIso (F.curve u₀ ⟨f, P, r, hF⟩ hu₀) (F.curve u₁ ⟨f, P, r, hF⟩ hu₁) e) :
    ∃ δ > (0 : ℝ), ∃ w : (Fin d → ℂ) → Param F.crit C.nodes n,
      DifferentiableOn ℂ w (ball 0 δ) ∧ w 0 = u₁ ∧ (∀ v ∈ ball 0 δ, ‖w v‖ < 1 / 8) ∧
      ∀ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, IsOpen t.2 ∧ ∃ x y : F.core,
          (x : C.carrier) = t.1 ∧ (y : C.carrier) ∈ t.2 ∧
            e.toEquiv (F.ofCore u₀ hu₀ x) = F.ofCore u₁ hu₁ y) →
        ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), ∀ u u' (hu : ‖u‖ < 1 / 8) (hu' : ‖u'‖ < 1 / 8),
          u = wφ v → u' = w v →
          ∃ e' : RiemannSurface.Biholomorph (F.curve u ⟨f, P, r, hF⟩ hu).carrier
              (F.curve u' ⟨f, P, r, hF⟩ hu').carrier,
            IsNodalIso (F.curve u ⟨f, P, r, hF⟩ hu) (F.curve u' ⟨f, P, r, hF⟩ hu') e' ∧
            ∀ t ∈ T, ∀ x : F.core, (x : C.carrier) = t.1 → ∃ y : F.core,
              (y : C.carrier) ∈ t.2 ∧ e'.toEquiv (F.ofCore u hu x) = F.ofCore u' hu' y := by
  subst h₀
  have hnodes : ∀ b : unitBall d,
      (F.curve (wφ b) ⟨f, P, r, hF⟩ (hwφ.norm_lt _ b.2)).nodes = 0 := fun b =>
    @Fintype.card_eq_zero _ _ ⟨fun k : F.keptNode (wφ b) => hwφ.smoothed _ b.2 k.1 k.2⟩
  have := F.t2Space_family hwφ
  have : T2Space (F.TotalSpace hwφ) := inferInstance
  have := F.isManifold_totalSpace hwφ
  have he₁ : IsNodalIso (F.curve u₁ ⟨f, P, r, hF⟩ hu₁)
      (F.curve (wφ (0 : Fin d → ℂ)) ⟨f, P, r, hF⟩ hu₀) (biholSymm e) := he.symm
  have H := hF.exists_lift hf0 hu₁ hdim
      (fun b : ball (0 : Fin d → ℂ) 1 => F.curve (wφ b) ⟨f, P, r, hF⟩ (hwφ.norm_lt _ b.2)) hnodes
      (E := F.TotalSpace hwφ) (π := F.totalProj hwφ) (σ := F.markSection hwφ)
      (i := fun b => F.totalIncl hwφ b) (e₀ := biholSymm e)
      ((F.contMDiff_totalProj hwφ).mdifferentiable (by simp)) (F.surjective_mfderiv_totalProj hwφ)
      (fun K hK hKb => F.isCompact_totalProj_preimage hwφ hK hKb)
      (fun j => ⟨((F.contMDiffOn_sections hwφ).2 j).mdifferentiableOn (by simp),
        fun b hb => (congrArg (F.totalProj hwφ) (F.markSection_eq hwφ j ⟨b, hb⟩)).trans
          ((F.range_totalIncl hwφ ⟨b, hb⟩).subset (mem_range_self _))⟩)
      (fun b => ⟨(F.contMDiff_totalIncl hwφ b).mdifferentiable (by simp),
        F.injective_totalIncl hwφ b, F.injective_mfderiv_totalIncl hwφ b,
        F.range_totalIncl hwφ b, fun j => (F.markSection_eq hwφ j b).symm⟩)
      he₁
  obtain ⟨ρ, hρ, δ, hδ, w, hs, L, hwd, hw0, hLc, hL0, hfib⟩ := H
  refine ⟨δ, hδ.1, w, hwd.mono (ball_subset_ball hδ.2), hw0, fun v hv => ?_, fun T hT => ?_⟩
  · obtain ⟨hmem, hsmul⟩ :=
      exists_mem_unitBall_smul hρ.1 ((mem_ball_zero_iff.1 hv).trans_le hδ.2)
    have := hs.norm_lt _ hmem
    rwa [hsmul] at this
  -- closed balls on which the map of total spaces is continuous
  have hq : 0 < δ / (2 * ρ) := div_pos hδ.1 (by linarith [hρ.1])
  have hq1 : δ / (2 * ρ) < 1 := by
    rw [div_lt_one (by linarith [hρ.1])]
    linarith [hδ.2, hρ.1]
  have hcont : ContinuousOn L (F.totalProj hs ⁻¹' closedBall 0 (δ / (2 * ρ))) := by
    refine hLc.mono fun z hz => mem_ball_zero_iff.2 ?_
    have := mem_closedBall_zero_iff.1 (mem_preimage.1 hz)
    rw [le_div_iff₀ (by linarith [hρ.1])] at this
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    nlinarith [hδ.1]
  have hev : ∀ t ∈ T, ∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ (x : F.core), (x : C.carrier) = t.1 →
      ∀ hb : b ∈ ball (0 : Fin d → ℂ) 1, ∀ y, L (F.totalIncl hs ⟨b, hb⟩ y) =
        F.coreSection hwφ x ((ρ : ℂ) • b) →
      ∃ v : F.core, (v : C.carrier) ∈ t.2 ∧ y = F.ofCore _ _ v := by
    intro t ht
    obtain ⟨hopen, x, v₀, hx, hv₀, hev₀⟩ := hT t ht
    have hsc : ContinuousAt (fun b : Fin d → ℂ => F.coreSection hwφ x ((ρ : ℂ) • b)) 0 := by
      refine ContinuousAt.comp (g := F.coreSection hwφ x) ?_ (continuous_const_smul _).continuousAt
      rw [smul_zero]
      exact ((F.contMDiffOn_sections hwφ).1 x).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    refine (F.eventually_mem_ofCore_image hs hq hq1 hcont hsc hopen fun y hy => ⟨v₀, hv₀, ?_⟩).mono
      fun b hb x' hx' => ?_
    · obtain ⟨e', -, he'⟩ := hfib ⟨0, mem_ball_self one_pos⟩ ⟨0, mem_ball_self one_pos⟩
        (smul_zero _) (mem_ball_self hδ.1)
      refine e'.toEquiv.injective (F.injective_totalIncl hwφ _
        ((he' y).trans (hy.trans (Eq.trans ?_ (he' _).symm))))
      have h1 := (congrArg L (F.coreSection_eq hs v₀ ⟨0, mem_ball_self one_pos⟩)).symm.trans
        (hL0 v₀)
      refine Eq.trans ?_ h1.symm
      refine ((congrArg (F.coreSection hwφ x) (smul_zero _)).trans
        (F.coreSection_eq hwφ x ⟨0, mem_ball_self one_pos⟩)).trans ?_
      exact congrArg _ ((e.toEquiv.eq_symm_apply).2 hev₀)
    · obtain rfl : x' = x := Subtype.ext (hx'.trans hx.symm)
      exact hb
  have hscale : Tendsto (fun v : Fin d → ℂ => (ρ : ℂ)⁻¹ • v) (𝓝 0) (𝓝 0) :=
    (continuous_const_smul _).tendsto' 0 0 (smul_zero _)
  filter_upwards [ball_mem_nhds (0 : Fin d → ℂ) hδ.1,
    hscale.eventually ((Filter.eventually_all_finset T).2 hev)] with v hvδ hv u u' hu hu' hue hu'e
  obtain ⟨hmem, hsmul⟩ :=
    exists_mem_unitBall_smul hρ.1 ((mem_ball_zero_iff.1 hvδ).trans_le hδ.2)
  have hv1 : v ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball (hδ.2.trans hρ.2) hvδ
  obtain ⟨e', he', heq⟩ := hfib ⟨_, hmem⟩ ⟨v, hv1⟩ hsmul hvδ
  replace hu'e : u' = w ((ρ : ℂ) • ((ρ : ℂ)⁻¹ • v)) := hu'e.trans (congrArg w hsmul).symm
  subst hue hu'e
  refine ⟨biholSymm e', he'.symm, fun t ht x hx => ?_⟩
  have hLy : L (F.totalIncl hs ⟨_, hmem⟩
      ((biholSymm e').toEquiv (F.ofCore _ (hwφ.norm_lt _ hv1) x))) =
      F.coreSection hwφ x ((ρ : ℂ) • ((ρ : ℂ)⁻¹ • v)) := by
    refine (heq _).symm.trans (Eq.trans ?_ (congrArg (F.coreSection hwφ x) hsmul).symm)
    refine Eq.trans ?_ (F.coreSection_eq hwφ x ⟨v, hv1⟩).symm
    exact congrArg _ (e'.toEquiv.apply_symm_apply _)
  exact hv t ht x hx hmem _ hLy

/-- **Isomorphisms between smooth curves of the model family extend holomorphically.** -/
theorem Normalises.exists_extend_curveFamily (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    {h₀ : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
    {U : Set (Fin F.paramDim → ℂ)} (hUo : IsOpen U) (hU : ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8)
    (hh₀ : ∀ a ∈ U, ∀ x (hx : x ∈ F.testSet (3 / 2)),
      h₀ (F.familyParam a) (F.norm_familyParam_lt a) x = F.ofCore (F.familyParam a)
        (F.norm_familyParam_lt a) ⟨x, F.testSet_subset_core (by norm_num) hx⟩)
    (hdim : ∀ a ∈ U, hF.HasExpectedDimension (F.familyParam a) (F.norm_familyParam_lt a))
    {a : Fin F.paramDim → ℂ} (ha : a ∈ U) (hl : ∀ k, F.smoothing k a ≠ 0)
    {b : Fin F.paramDim → ℂ} (hb : b ∈ U)
    {e : RiemannSurface.Biholomorph (F.curveFamily ⟨f, P, r, hF⟩ a).carrier
      (F.curveFamily ⟨f, P, r, hF⟩ b).carrier}
    (he : IsNodalIso (F.curveFamily ⟨f, P, r, hF⟩ a) (F.curveFamily ⟨f, P, r, hF⟩ b) e) :
    ∃ ψ : (Fin F.paramDim → ℂ) → Fin F.paramDim → ℂ,
      (∃ W ∈ 𝓝 a, DifferentiableOn ℂ ψ W) ∧ ψ a = b ∧
      ∀ T : Finset (C.carrier × Set C.carrier), (∀ t ∈ T, t.1 ∈ F.testSet (3 / 2) ∧ IsOpen t.2 ∧
        t.2 ⊆ F.testSet (3 / 2) ∧ Carries (D := F.curveFamily ⟨f, P, r, hF⟩)
          (fun v => h₀ (F.familyParam v) (F.norm_familyParam_lt v)) e t.1 t.2) →
        ∀ᶠ w in 𝓝 a, ∃ e', IsNodalIso (F.curveFamily ⟨f, P, r, hF⟩ w)
          (F.curveFamily ⟨f, P, r, hF⟩ (ψ w)) e' ∧ ∀ t ∈ T,
            Carries (D := F.curveFamily ⟨f, P, r, hF⟩)
              (fun v => h₀ (F.familyParam v) (F.norm_familyParam_lt v)) e' t.1 t.2 := by
  classical
  -- a smoothing family through `a`
  obtain ⟨q, hq, hball⟩ : ∃ q > (0 : ℝ), ball a q ⊆
      U ∩ ⋂ k, {v | F.smoothing k v ≠ 0} :=
    Metric.isOpen_iff.1 (hUo.inter (isOpen_iInter_of_finite fun k =>
      isOpen_ne_fun (F.smoothing k).continuous continuous_const)) a ⟨ha, mem_iInter.2 hl⟩
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have hmem : ∀ v ∈ ball (0 : Fin F.paramDim → ℂ) 1, a + (q : ℂ) • v ∈ ball a q := fun v hv => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
    nlinarith [mem_ball_zero_iff.1 hv]
  set wφ : (Fin F.paramDim → ℂ) → Param F.crit C.nodes n :=
    fun v => F.paramEquiv (a + (q : ℂ) • v) with hwφdef
  have hwφ : F.IsSmoothingFamily wφ :=
    ⟨fun v hv => analyticOnNhd_of_differentiableOn isOpen_ball
        (F.paramEquiv.differentiable.comp
          ((differentiable_const a).add (differentiable_id.const_smul (q : ℂ)))).differentiableOn
        v hv,
      fun v hv => hU _ (hball (hmem v hv)).1,
      fun v hv k => mem_iInter.1 (hball (hmem v hv)).2 k⟩
  obtain ⟨δ, hδ, w, hwd, hw0, hwn, hext⟩ := hF.exists_extend hf0 hwφ
    (by simp [hwφdef, F.familyParam_eq (hU a ha)]) (hdim b hb) he
  obtain ⟨S, hS⟩ : ∃ S : (Fin F.paramDim → ℂ) → Fin F.paramDim → ℂ,
      S = fun v => (q : ℂ)⁻¹ • (v - a) := ⟨_, rfl⟩
  have hSd : Differentiable ℂ S :=
    hS ▸ (differentiable_id.sub_const a).const_smul ((q : ℂ)⁻¹)
  have hSlim : Tendsto S (𝓝 a) (𝓝 0) := hSd.continuous.tendsto' _ _ (by simp [hS])
  have hψc : ContinuousAt (fun v => F.paramEquiv.symm (w (S v))) a := by
    refine F.paramEquiv.symm.continuous.continuousAt.comp ?_
    refine ContinuousAt.comp (g := w) ?_ hSd.continuous.continuousAt
    rw [show S a = 0 by simp [hS]]
    exact hwd.continuousOn.continuousAt (ball_mem_nhds _ hδ)
  have hψa : F.paramEquiv.symm (w (S a)) = b := by
    rw [show S a = 0 by simp [hS], hw0, F.familyParam_eq (hU b hb),
      ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨fun v => F.paramEquiv.symm (w (S v)),
    ⟨S ⁻¹' ball 0 δ, hSlim (ball_mem_nhds _ hδ),
      F.paramEquiv.symm.differentiable.comp_differentiableOn
        (hwd.comp hSd.differentiableOn fun v hv => hv)⟩, hψa, fun T hT => ?_⟩
  have hcond : ∀ t ∈ T, IsOpen t.2 ∧ ∃ x y : F.core, (x : C.carrier) = t.1 ∧
      (y : C.carrier) ∈ t.2 ∧ e.toEquiv (F.ofCore _ (F.norm_familyParam_lt a) x) =
        F.ofCore _ (F.norm_familyParam_lt b) y := by
    intro t ht
    obtain ⟨hx, ho, hsub, y, hy, hye⟩ := hT t ht
    simp only [hh₀ a ha _ hx, hh₀ b hb y (hsub hy)] at hye
    exact ⟨ho, _, _, rfl, hy, hye.symm⟩
  filter_upwards [hSlim.eventually (hext T hcond), hSlim (ball_mem_nhds _ hδ),
    hUo.eventually_mem ha, hψc.preimage_mem_nhds (hψa.symm ▸ hUo.mem_nhds hb)] with v hv hvδ hvU hvψ
  have h1 : F.familyParam v = wφ (S v) := by
    rw [F.familyParam_eq (hU v hvU)]
    simp only [hwφdef, hS]
    rw [smul_inv_smul₀ hq0, add_sub_cancel]
  have h2 : F.familyParam (F.paramEquiv.symm (w (S v))) = w (S v) := by
    rw [F.familyParam_eq (hU _ hvψ), ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨e', he', htest⟩ :=
    hv _ _ (F.norm_familyParam_lt v) (F.norm_familyParam_lt _) h1 h2
  refine ⟨e', he', fun t ht => ?_⟩
  obtain ⟨hx, -, hsub, -⟩ := hT t ht
  obtain ⟨y, hy, hye⟩ := htest t ht ⟨t.1, F.testSet_subset_core (by norm_num) hx⟩ rfl
  refine ⟨y, hy, ?_⟩
  simp only [hh₀ v hvU _ hx, hh₀ _ hvψ _ (hsub hy)]
  exact hye.symm

end StableMappingClass.Moduli.CoverDiscs
