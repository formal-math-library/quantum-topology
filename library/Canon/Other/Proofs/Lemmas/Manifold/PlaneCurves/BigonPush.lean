import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LensGraphs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LensPush

/-!
# Pushing a bigon of plane curves away

Two curve systems that bound a bigon are moved off each other there by a motion with compact support
near the bigon that keeps a third system, transversal to both, which bounds in the bigon no disc and
makes no bigon with either of the two. In lens coordinates the third system is straightened to
graphs, the half disc is pushed below the axis along them, and the straightening is undone.

## Main results

* `Canon.PlaneCurves.exists_motion_planeBigon`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- A function which vanishes along the tangent line of a crossed curve may replace its defining
function in the transversality. -/
private lemma surjective_prod_of_kernel {φ ψ θ : ℂ →L[ℝ] ℝ} (h : Surjective (φ.prod ψ)) {v : ℂ}
    (hv : v ≠ 0) (hψv : ψ v = 0) (hθv : θ v = 0) (hθ : θ ≠ 0) : Surjective (φ.prod θ) := by
  have hinj : Injective (φ.prod ψ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (φ.prod ψ : ℂ →ₗ[ℝ] ℝ × ℝ)) (by simp [Complex.finrank_real_complex])).2 h
  have hφv : φ v ≠ 0 := fun e => hv (hinj (by simp [e, hψv]))
  obtain ⟨w, hw⟩ := h (0, 1)
  obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 hw
  have hdec : ∀ u, u = (φ u / φ v) • v + ψ u • w := fun u => hinj (by
    simp [-real_smul, hψv, div_mul_cancel₀ _ hφv, show φ w = 0 from hw1, show ψ w = 1 from hw2])
  have hθw : θ w ≠ 0 := fun e => hθ (ContinuousLinearMap.ext fun u => by
    rw [hdec u]; simp [-real_smul, hθv, e])
  rintro ⟨a, b⟩
  refine ⟨(a / φ v) • v + (b / θ w) • w, ?_⟩
  simp [-real_smul, hθv, div_mul_cancel₀ _ hφv, div_mul_cancel₀ _ hθw, show φ w = 0 from hw1]

/-- Where a curve crosses one through which a path runs it is transversal to the path. -/
private lemma exists_transversal {C B : Set ℂ} {x v : ℂ} {h : ℂ → ℝ} (hx : CrossesAt C B x)
    (hh : DifferentiableAt ℝ h x) {γ : ℝ → ℂ} (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = x)
    (hγB : ∀ᶠ t in 𝓝 0, γ t ∈ B) (hv : v ≠ 0) (hhv : fderiv ℝ h x v = 0)
    (hh0 : fderiv ℝ h x ≠ 0) :
    ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U ∧
      C ∩ U = U ∩ q ⁻¹' {0} ∧ Surjective (fderiv ℝ (fun z => (q z, h z)) x) := by
  obtain ⟨q, p, U, hU, hxU, hq, hp, hC, hB, hd⟩ := hx
  have hqd := (hq.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hpd := (hp.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  rw [hqd.fderiv_prodMk hpd] at hd
  refine ⟨q, U, hU, hxU, hq, hC, ?_⟩
  rw [hqd.fderiv_prodMk hh]
  refine surjective_prod_of_kernel hd hv ?_ hhv hh0
  have hcomp : HasDerivAt (fun t => p (γ t)) (fderiv ℝ p x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hγ0]; exact hpd.hasFDerivAt) hγ
  refine hcomp.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hγB, hγ.continuousAt.eventually_mem (hU.mem_nhds (hγ0 ▸ hxU))] with t ht ht'
  exact (hB.subset ⟨ht, ht'⟩).2

variable {A B C W : Set ℂ} {g : ℂ → ℂ}

/-- **The push of a bigon**: a motion with compact support near a bigon that can be pushed keeps a
transversal curve system without discs and bigons there and removes the corners from the
intersection without adding to it. -/
theorem exists_motion_planeBigon (h : IsPushBigon A B g) (hC : IsClosed C)
    (hCreg : ∀ x ∈ C, IsRegularCurveAt C x) (hAC : ∀ x ∈ A ∩ C, CrossesAt A C x)
    (hCB : ∀ x ∈ C ∩ B, CrossesAt C B x) (hABC : A ∩ B ∩ C = ∅)
    (hC₀ : Sutured.NoTrivialCircle (g '' closedBall 0 1) C)
    (hnoCB : ¬ Sutured.HasBigon (g '' closedBall 0 1) C B)
    (hnoAC : ¬ Sutured.HasBigon (g '' closedBall 0 1) A C) (hW : IsOpen W)
    (hgW : g '' closedBall 0 1 ⊆ W) :
    ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ,
      (∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ s, ∀ x ∉ K, T.toFun s x = x) ∧
      T.toFun 1 '' C = C ∧ T.toFun 1 '' A ∩ B ⊆ (A ∩ B) \ {g 1, g (-1)} ∧
      ∀ x ∈ T.toFun 1 '' A ∩ B, T.toFun 1 =ᶠ[𝓝 x] id := by
  obtain ⟨e, he, he', heW, hHe, heH, heseg, hesemi, hecor, heB, -, heA⟩ :=
    h.exists_lensChart hW hgW
  have hed : ∀ x ∈ e.source, Surjective (fderiv ℝ e x) := fun x hx => by
    have h1 := ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := ((he'.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt
      (by simp)).hasFDerivAt
    have h1' : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by rwa [e.left_inv hx]
    have hid := (h1'.comp (e x) h2).unique ((hasFDerivAt_id (e x)).congr_of_eventuallyEq
      (eventually_of_mem (e.open_target.mem_nhds (e.map_source hx)) fun p hp => e.right_inv hp))
    exact fun v => ⟨_, DFunLike.congr_fun hid v⟩
  set C' : Set ℂ := e ⁻¹' C
  have hsegH : unitSegment ⊆ upperHalfBall := fun z hz => by
    obtain ⟨hi, hr⟩ := mem_unitSegment.1 hz
    exact ⟨by rw [mem_closedBall_zero_iff, ← abs_re_eq_norm.2 hi]; exact abs_le.2 hr, hi.ge⟩
  have hsemiH : upperSemicircle ⊆ upperHalfBall := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 hz.1.le, hz.2⟩
  have hsegB : ∀ z ∈ unitSegment, e z ∈ B := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := heseg.subset (mem_image_of_mem e hz)
    exact hwz ▸ h.isBigon.lower hw
  have hsemiA : ∀ z ∈ upperSemicircle, e z ∈ A := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hesemi.subset (mem_image_of_mem e hz)
    exact hwz ▸ h.isBigon.upper hw
  have hone : ∀ z : ℂ, z = 1 ∨ z = -1 → z ∉ C' := fun z hz hzC => by
    have hAB : ∀ w : ℂ, w = 1 ∨ w = -1 → g w ∈ A ∩ B := fun w hw => by
      rcases hw with rfl | rfl <;>
        exact ⟨h.isBigon.upper (by simp), h.isBigon.lower (by simp)⟩
    refine (eq_empty_iff_forall_notMem.1 hABC (e z)) ⟨?_, hzC⟩
    rcases hecor z hz with he1 | he1 <;> rw [he1]
    exacts [hAB 1 (.inl rfl), hAB (-1) (.inr rfl)]
  have hC' : ∀ x ∈ upperHalfBall, x ∉ C' → ∀ᶠ z in 𝓝 x, z ∉ C' := fun x hx hxC =>
    (e.continuousAt (hHe hx)).eventually_mem (hC.isOpen_compl.mem_nhds hxC)
  have hreg : ∀ x ∈ C' ∩ upperHalfBall, IsRegularCurveAt C' x := fun x hx =>
    (hCreg _ hx.1).preimage e.open_source he (hHe hx.2) (hed x (hHe hx.2))
  have hax : ∀ x ∈ C' ∩ unitSegment, ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ q U ∧ C' ∩ U = U ∩ q ⁻¹' {0} ∧
      Surjective (fderiv ℝ (fun z => (q z, z.im)) x) := by
    rintro x ⟨hxC, hx⟩
    obtain ⟨hxi, hxr⟩ := mem_unitSegment.1 hx
    have hxre : x.re ∈ Ioo (-1 : ℝ) 1 :=
      ⟨hxr.1.lt_of_ne fun h' => hone x (.inr (Complex.ext (by simp [← h']) (by simp [hxi]))) hxC,
        hxr.2.lt_of_ne fun h' => hone x (.inl (Complex.ext (by simp [h']) (by simp [hxi]))) hxC⟩
    refine exists_transversal ((hCB _ ⟨hxC, hsegB x hx⟩).preimage e.open_source he
        (hHe (hsegH hx)) (hed x (hHe (hsegH hx)))) imCLM.differentiableAt
      (γ := fun t : ℝ => ((x.re + t : ℝ) : ℂ)) (((hasDerivAt_id 0).const_add x.re).ofReal_comp)
      (Complex.ext (by simp) (by simp [hxi])) ?_ (by simp)
      (by rw [show fderiv ℝ (fun z : ℂ => z.im) x = imCLM from imCLM.hasFDerivAt.fderiv]; simp)
      (by
        rw [show fderiv ℝ (fun z : ℂ => z.im) x = imCLM from imCLM.hasFDerivAt.fderiv]
        exact fun h0 => by simpa using DFunLike.congr_fun h0 I)
    filter_upwards [(continuous_const_add x.re).continuousAt.eventually_mem
      (x := (0 : ℝ)) (Icc_mem_nhds (a := (-1 : ℝ)) (b := 1) (by simpa using hxre.1)
        (by simpa using hxre.2))] with t ht
    exact hsegB _ ⟨_, ht, rfl⟩
  have hsemi : ∀ x ∈ C' ∩ upperSemicircle, ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ q U ∧ C' ∩ U = U ∩ q ⁻¹' {0} ∧
      Surjective (fderiv ℝ (fun z => (q z, 1 - normSq z)) x) := by
    rintro x ⟨hxC, hx⟩
    have hxpos : 0 < x.im := by
      refine hx.2.lt_of_ne fun h' => ?_
      have hn := hx.1
      rw [← abs_re_eq_norm.2 h'.symm] at hn
      rcases eq_or_eq_neg_of_abs_eq hn with h1 | h1
      · exact hone x (.inl (Complex.ext (by simp [h1]) (by simp [← h']))) hxC
      · exact hone x (.inr (Complex.ext (by simp [h1]) (by simp [← h']))) hxC
    have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hxpos
    set γ : ℝ → ℂ := fun t => x * exp ((t : ℂ) * I)
    have hγd : HasDerivAt γ (x * I) 0 := by
      simpa [γ] using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp).const_mul x
    have hγ0 : γ 0 = x := by simp [γ]
    have hN : HasFDerivAt (fun z : ℂ => 1 - normSq z)
        (fderiv ℝ (fun z : ℂ => 1 - normSq z) x) x :=
      ((contDiff_const.sub ((reCLM.contDiff.mul reCLM.contDiff).add
        (imCLM.contDiff.mul imCLM.contDiff)) : ContDiff ℝ ∞ fun z : ℂ => 1 - normSq z)
          |>.differentiable (by simp) x).hasFDerivAt
    refine exists_transversal ((hAC _ ⟨hsemiA x hx, hxC⟩).symm.preimage e.open_source he
      (hHe (hsemiH hx)) (hed x (hHe (hsemiH hx)))) hN.differentiableAt hγd hγ0 ?_
      (mul_ne_zero hx0 I_ne_zero) ?_ fun h0 => ?_
    · filter_upwards [(continuous_im.continuousAt.comp hγd.continuousAt).eventually_const_lt
        (show 0 < (Complex.im ∘ γ) 0 by simpa [hγ0] using hxpos)] with t ht
      exact hsemiA _ ⟨by simp [γ, hx.1], ht.le⟩
    · refine (hN.comp_hasDerivAt_of_eq 0 hγd hγ0.symm).unique
        ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun t => ?_))
      simp [γ, normSq_eq_norm_sq, hx.1]
    · have hd := hN.comp_hasDerivAt_of_eq 1 ((hasDerivAt_id (1 : ℝ)).smul_const x)
        (one_smul ℝ x).symm
      rw [h0, zero_apply] at hd
      have hd' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).const_sub 1
      have := hd.unique (hd'.congr_of_eventuallyEq (.of_forall fun t => by
        simp [normSq_eq_norm_sq, hx.1]))
      norm_num at this
  have hdisc : ∀ {F : ℂ → ℂ}, IsDiscMap F → MapsTo F (closedBall 0 1) upperHalfBall →
      IsDiscMap (e ∘ F) ∧ MapsTo (e ∘ F) (closedBall 0 1) (g '' closedBall 0 1) := fun hF hFm =>
    ⟨⟨e.continuousOn.comp hF.continuousOn fun z hz => hHe (hFm hz),
      e.injOn.comp hF.injOn fun z hz => hHe (hFm hz)⟩,
      fun z hz => heH ▸ mem_image_of_mem e (hFm hz)⟩
  obtain ⟨T₁, K₁, n, f, δ, hK₁, hK₁L, hfix₁, hδ, hf, hfb, hfne, hgraph⟩ :=
    exists_motion_lensGraphs hC' hreg hax hsemi (hone 1 (.inl rfl)) (hone (-1) (.inr rfl))
      (fun F hF hFm hFC => hC₀ _ (hdisc hF hFm).1 (hdisc hF hFm).2 fun z hz => hFC hz)
      (fun ⟨F, hF, hFm⟩ => hnoCB ⟨e ∘ F, ⟨(hdisc hF.isDiscMap hFm).1,
        fun z hz => hF.upper hz, fun z hz => hsegB _ (hF.lower hz)⟩,
        (hdisc hF.isDiscMap hFm).2⟩)
      (fun ⟨F, hF, hFm⟩ => hnoAC ⟨e ∘ F, ⟨(hdisc hF.isDiscMap hFm).1,
        fun z hz => hsemiA _ (hF.upper hz), fun z hz => hF.lower hz⟩,
        (hdisc hF.isDiscMap hFm).2⟩)
  obtain ⟨T₂, K₂, hK₂, hK₂e, hfix₂, hC₂, hdown, hbelow⟩ :=
    exists_motion_lensPush hδ hf hfb hfne e.open_source hHe hgraph
  have hfix₁' : ∀ τ, ∀ x ∉ K₁, T₁.invFun τ x = x := fun τ x hx => by
    conv_lhs => rw [← hfix₁ τ x hx]
    exact T₁.left_inv τ x
  set S := (T₁.trans T₂).trans T₁.symm
  have hSapp : ∀ τ x, S.toFun τ x = T₁.invFun τ (T₂.toFun τ (T₁.toFun τ x)) := fun _ _ => rfl
  have hK : IsCompact (K₁ ∪ K₂) := hK₁.union hK₂
  have hKe : K₁ ∪ K₂ ⊆ e.source :=
    union_subset ((hK₁L.trans openLens_subset).trans hHe) hK₂e
  have hfix : ∀ τ, ∀ x ∉ K₁ ∪ K₂, S.toFun τ x = x := fun τ x hx => by
    rw [hSapp, hfix₁ τ x fun h' => hx (.inl h'), hfix₂ τ x fun h' => hx (.inr h'),
      hfix₁' τ x fun h' => hx (.inl h')]
  obtain ⟨T, hfixT, hT⟩ := exists_motion_conj e.open_source e.open_target he he' e.mapsTo
    e.symm.mapsTo (fun x hx => e.left_inv hx) (fun y hy => e.right_inv hy) S hK hKe hfix
  set K := e '' (K₁ ∪ K₂)
  have hKc : IsCompact K := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have hKt : K ⊆ e.target := image_subset_iff.2 fun x hx => e.map_source (hKe hx)
  have hSC : S.toFun 1 '' C' = C' := by
    rw [show S.toFun 1 = T₁.invFun 1 ∘ (T₂.toFun 1 ∘ T₁.toFun 1) from rfl, image_comp, image_comp,
      hC₂, image_image]
    simp [T₁.left_inv]
  have hSs : ∀ z ∈ e.source, S.toFun 1 z ∈ e.source := fun z hz => by
    by_contra hn
    have := (LeftInverse.injective (S.left_inv 1)) (hfix 1 _ fun h' => hn (hKe h'))
    exact hn (this.symm ▸ hz)
  -- what was in the first set is not in the second afterwards
  have hoff : ∀ z ∈ e.source, e z ∈ A → e (S.toFun 1 z) ∉ B := by
    intro z hz hzA hzB
    have hnn := heB _ (hSs z hz) hzB
    have hlow : (T₂.toFun 1 (T₁.toFun 1 z)).im < 0 := by
      rcases lt_or_ge z.im 0 with hzi | hzi
      · rw [hfix₁ 1 z fun h' => hzi.not_gt (hK₁L h').1]
        exact hbelow z hzi
      · refine hdown _ ?_
        by_cases hzK : T₁.toFun 1 z ∈ K₁
        · exact openLens_subset (hK₁L hzK)
        · rw [(LeftInverse.injective (T₁.left_inv 1)) (hfix₁ 1 _ hzK)]
          exact heA z hz hzA hzi
    rw [hSapp, hfix₁' 1 _ fun h' => hlow.not_gt (hK₁L h').1] at hnn
    exact hlow.not_ge hnn
  have hstay : ∀ y ∈ T.toFun 1 '' A ∩ B, y ∉ e.target ∧ y ∈ A := by
    rintro y ⟨⟨x, hxA, rfl⟩, hyB⟩
    by_cases hx : x ∈ e.target
    · exfalso
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = x := ⟨e.symm x, e.map_target hx, e.right_inv hx⟩
      rw [hT 1 z hz] at hyB
      exact hoff z hz hxA hyB
    · rw [hfixT 1 x fun h' => hx (hKt h')]
      exact ⟨hx, hxA⟩
  refine ⟨T, ⟨K, hKc, hKt.trans heW, hfixT⟩, subset_antisymm ?_ ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hxt : x ∈ e.target
    · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = x :=
        ⟨e.symm x, e.map_target hxt, e.right_inv hxt⟩
      rw [hT 1 z hz]
      exact hSC.subset (mem_image_of_mem (S.toFun 1) hx)
    · rwa [hfixT 1 x fun h' => hxt (hKt h')]
  · intro y hy
    by_cases hyt : y ∈ e.target
    · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ e.source, e z = y :=
        ⟨e.symm y, e.map_target hyt, e.right_inv hyt⟩
      obtain ⟨w, hw, hwz⟩ := hSC.superset (show z ∈ C' from hy)
      have hws : w ∈ e.source := by
        by_contra hn
        rw [hfix 1 w fun h' => hn (hKe h')] at hwz
        exact hn (hwz ▸ hz)
      exact ⟨e w, hw, by rw [hT 1 w hws, hwz]⟩
    · exact ⟨y, hy, hfixT 1 y fun h' => hyt (hKt h')⟩
  · obtain ⟨hyt, hyA⟩ := hstay y hy
    refine ⟨⟨hyA, hy.2⟩, fun hcor => hyt ?_⟩
    have hmem : ∀ w : ℂ, ‖w‖ ≤ 1 → g w ∈ e.target := fun w hw => by
      obtain ⟨z, hz, hzw⟩ := heH.superset
        (mem_image_of_mem g (mem_closedBall_zero_iff.2 hw))
      exact hzw ▸ e.map_source (hHe hz)
    rcases hcor with rfl | rfl <;> exact hmem _ (by simp)
  · filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h' => (hstay y hy).1 (hKt h')] with z hz
    exact hfixT 1 z hz

end Canon.PlaneCurves

end
