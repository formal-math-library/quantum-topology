/-
Morse submersions of a clean family of chart functions.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.MorseBottNormalForm

/-!
# Morse submersions

For a family `h` of functions on a space `Q` with parameters in `P` whose fibrewise differential
is `Λ (a x)`, `Λ` injective, and whose locus `a = 0` is at a point clean and submersed over the
parameters, there are coordinates `(u, y)` on `P × Q` at the point in which `h = ∑ i, (y i) ^ 2`
and the locus is `y = 0`; the coordinate `y` restricted to each fibre is a submersion.

## Main results

* `FarTopology.SkeinFloer.surjective_eventually`: surjectivity is open.
* `FarTopology.SkeinFloer.MorseBott.exists_morseSubmersion`: the coordinates.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

/-- A continuous family of linear maps to a finite-dimensional space which is surjective at a
point is surjective near it. -/
theorem surjective_eventually {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {T : X → E →L[ℂ] F} {x : X} (hT : ContinuousAt T x) (hx : Function.Surjective (T x)) :
    ∀ᶠ z in 𝓝 x, Function.Surjective (T z) := by
  have := FiniteDimensional.complete ℂ F
  obtain ⟨R, hR⟩ := ((T x : E →ₗ[ℂ] F)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hx)
  let R' : F →L[ℂ] E := LinearMap.toContinuousLinearMap R
  have h1 : IsUnit ((T x).comp R') := by
    rw [show (T x).comp R' = 1 from ContinuousLinearMap.ext fun v => LinearMap.congr_fun hR v]
    exact isUnit_one
  filter_upwards [(hT.clm_comp continuousAt_const).preimage_mem_nhds
    (Units.isOpen.mem_nhds h1)] with z hz
  obtain ⟨u, hu⟩ := hz
  intro v
  refine ⟨R' ((↑u⁻¹ : F →L[ℂ] F) v), ?_⟩
  have h := DFunLike.congr_fun (Units.mul_inv u) v
  rw [hu] at h
  exact h

universe u

namespace MorseBott

variable {k : ℕ} {P Q : Type u} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

/-- **Existence of Morse submersions for families.** -/
theorem exists_morseSubmersion {h : P × Q → ℂ} {x₀ : P × Q} (hh : AnalyticAt ℂ h x₀)
    {a : P × Q → G} (ha : AnalyticAt ℂ a x₀) {Λ : P × Q → G →L[ℂ] (Q →L[ℂ] ℂ)}
    (hΛ : AnalyticAt ℂ Λ x₀) (hΛinj : Function.Injective (Λ x₀))
    (hdh : ∀ᶠ x in 𝓝 x₀, (fderiv ℂ h x).comp (ContinuousLinearMap.inr ℂ P Q) = Λ x (a x))
    {γ : (Fin k → ℂ) → P × Q} (hγ : AnalyticAt ℂ γ 0) (hγ0 : γ 0 = x₀)
    (hinj : Function.Injective (fderiv ℂ γ 0)) (haγ : ∀ᶠ s in 𝓝 0, a (γ s) = 0)
    (hhγ : ∀ᶠ s in 𝓝 0, h (γ s) = 0)
    (hsub : Function.Surjective fun s => (fderiv ℂ γ 0 s).1)
    (hker : ∀ v, fderiv ℂ a x₀ v = 0 →
      v ∈ (fderiv ℂ γ 0 : (Fin k → ℂ) →ₗ[ℂ] P × Q).range) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph ((Fin k → ℂ) × (Fin m → ℂ)) (P × Q)),
      k + m = Module.finrank ℂ (P × Q) ∧ 0 ∈ e.source ∧ e 0 = x₀ ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ p ∈ e.source, h (e p) = ∑ i, p.2 i ^ 2 ∧ (a (e p) = 0 ↔ p.2 = 0)) ∧
      ∀ x ∈ e.target, Function.Surjective
        ((fderiv ℂ (fun z => (e.symm z).2) x).comp (ContinuousLinearMap.inr ℂ P Q)) := by
  have := FiniteDimensional.complete ℂ G
  have := FiniteDimensional.complete ℂ P
  have := FiniteDimensional.complete ℂ Q
  set γ' := fderiv ℂ γ 0 with hγ'
  have hv₀ : h x₀ = 0 := hγ0 ▸ hhγ.self_of_nhds
  have ha₀ : a x₀ = 0 := hγ0 ▸ haγ.self_of_nhds
  -- the surjection onto the parameters persists along the germ
  have hsub' : ∀ᶠ s in 𝓝 0, Function.Surjective
      ((ContinuousLinearMap.fst ℂ P Q).comp (fderiv ℂ γ s)) :=
    surjective_eventually (continuousAt_const.clm_comp hγ.fderiv.continuousAt) hsub
  -- so the whole differential vanishes along the germ
  have hcrit : ∀ᶠ s in 𝓝 0, fderiv ℂ h (γ s) = 0 := by
    filter_upwards [hhγ.eventually_nhds, haγ, hγ.eventually_analyticAt, hsub',
      hγ.continuousAt.tendsto.eventually (hγ0.symm ▸ hdh),
      hγ.continuousAt.tendsto.eventually (hγ0.symm ▸ hh.eventually_analyticAt)]
      with s hs has hγs hsur hd hhs
    have hzero : (fderiv ℂ h (γ s)).comp (fderiv ℂ γ s) = 0 :=
      ((hhs.differentiableAt.hasFDerivAt.comp s hγs.differentiableAt.hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℂ) s).congr_of_eventuallyEq hs))
    have hfib : ∀ w : Q, fderiv ℂ h (γ s) (0, w) = 0 := fun w => by
      have := DFunLike.congr_fun hd w
      simpa [has] using this
    ext v
    · obtain ⟨u, hu⟩ := hsur v
      have h1 : fderiv ℂ h (γ s) (fderiv ℂ γ s u) = 0 := DFunLike.congr_fun hzero u
      have hsplit : fderiv ℂ γ s u = (v, 0) + (0, (fderiv ℂ γ s u).2) := by
        refine Prod.ext ?_ (by simp)
        simpa using hu
      rw [hsplit, map_add, hfib, add_zero] at h1
      simpa using h1
    · simpa using hfib v
  -- the kernel of the second derivative
  have hH : ∀ v w, fderiv ℂ (fderiv ℂ h) x₀ v (0, w) = Λ x₀ (fderiv ℂ a x₀ v) w := fun v w => by
    let res : ((P × Q) →L[ℂ] ℂ) →L[ℂ] (Q →L[ℂ] ℂ) :=
      (ContinuousLinearMap.compL ℂ Q (P × Q) ℂ).flip (ContinuousLinearMap.inr ℂ P Q)
    have h1 : HasFDerivAt (fun x => res (fderiv ℂ h x))
        (res.comp (fderiv ℂ (fderiv ℂ h) x₀)) x₀ :=
      res.hasFDerivAt.comp x₀ hh.fderiv.differentiableAt.hasFDerivAt
    have h2 := (hΛ.differentiableAt.hasFDerivAt.clm_apply
      ha.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        (f₁ := fun x => res (fderiv ℂ h x)) hdh
    have h3 := DFunLike.congr_fun (DFunLike.congr_fun (h1.unique h2) v) w
    simpa [res, ha₀] using h3
  obtain ⟨m, e, hdim, h0, he0, han, hsymm, he⟩ := exists_normalForm hh hγ hγ0 hinj hcrit
    fun v hv => hker v (hΛinj (ContinuousLinearMap.ext fun w => by rw [← hH, hv]; simp))
  have hx₀t : x₀ ∈ e.target := he0 ▸ e.map_source h0
  -- in these coordinates the germ runs in `y = 0`
  set d := fderiv ℂ e.symm x₀ with hd
  have hde : HasFDerivAt e.symm d x₀ := (hsymm x₀ hx₀t).differentiableAt.hasFDerivAt
  have hdγ : ∀ s, (d (γ' s)).2 = 0 := by
    have hev : (fun s => (e.symm (γ s)).2) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hcrit, hγ.continuousAt.tendsto.eventually
        (hγ0.symm ▸ e.open_target.eventually_mem hx₀t)] with s hs hst
      exact (he _ (e.map_target hst)).2.1 (by rwa [e.right_inv hst])
    have hγd : HasFDerivAt γ γ' 0 := hγ.differentiableAt.hasFDerivAt
    have h1 := ((hγ0.symm ▸ hde : HasFDerivAt e.symm d (γ 0)).comp 0 hγd).snd.unique
      ((hasFDerivAt_const (0 : Fin m → ℂ) (0 : Fin k → ℂ)).congr_of_eventuallyEq hev)
    exact fun s => DFunLike.congr_fun h1 s
  have hed : HasFDerivAt e (fderiv ℂ e 0) 0 := (han 0 h0).differentiableAt.hasFDerivAt
  have hinv : ∀ v, d (fderiv ℂ e 0 v) = v := by
    have h1 : HasFDerivAt (e.symm ∘ e) (d.comp (fderiv ℂ e 0)) 0 :=
      (he0.symm ▸ hde : HasFDerivAt e.symm d (e 0)).comp 0 hed
    have h2 : (e.symm ∘ e) =ᶠ[𝓝 0] id := e.eventually_left_inverse h0
    exact fun v => DFunLike.congr_fun
      (h1.unique ((hasFDerivAt_id (0 : (Fin k → ℂ) × (Fin m → ℂ))).congr_of_eventuallyEq h2)) v
  -- the zero locus of `a` is `y = 0`
  have hiff : ∀ᶠ p in 𝓝 0, a (e p) = 0 ↔ p.2 = 0 := by
    set A : (Fin k → ℂ) × (Fin m → ℂ) →L[ℂ] G := (fderiv ℂ a x₀).comp (fderiv ℂ e 0) with hA
    have hstrict : HasStrictFDerivAt (fun p => a (e p)) A 0 :=
      (he0.symm ▸ ha.hasStrictFDerivAt : HasStrictFDerivAt a (fderiv ℂ a x₀) (e 0)).comp 0
        (han 0 h0).hasStrictFDerivAt
    have hAinj : Function.Injective (A.comp (ContinuousLinearMap.inr ℂ (Fin k → ℂ) (Fin m → ℂ))) :=
      (injective_iff_map_eq_zero _).2 fun w hw => by
        obtain ⟨s, hs⟩ := hker (fderiv ℂ e 0 (0, w)) (by simpa [hA] using hw)
        have h1 : d (fderiv ℂ γ 0 s) = (0, w) := by
          rw [show fderiv ℂ γ 0 s = fderiv ℂ e 0 (0, w) from hs, hinv]
        have h2 := hdγ s
        rw [show γ' s = fderiv ℂ γ 0 s from rfl, h1] at h2
        exact h2
    obtain ⟨c, hc, hanti⟩ := LinearMap.exists_antilipschitzWith
      ((A.comp (ContinuousLinearMap.inr ℂ (Fin k → ℂ) (Fin m → ℂ))) : (Fin m → ℂ) →ₗ[ℂ] G)
      (LinearMap.ker_eq_bot.2 hAinj)
    have hc' : (0 : ℝ) < (2 * (c : ℝ))⁻¹ := by positivity
    have hclose : ∀ᶠ q in 𝓝 ((0 : (Fin k → ℂ) × (Fin m → ℂ)), (0 : (Fin k → ℂ) × (Fin m → ℂ))),
        ‖a (e q.1) - a (e q.2) - A (q.1 - q.2)‖ ≤ (2 * (c : ℝ))⁻¹ * ‖q.1 - q.2‖ :=
      hstrict.isLittleO.def hc'
    have hzero : ∀ᶠ p in 𝓝 0, p.2 = 0 → a (e p) = 0 := by
      filter_upwards [((e.continuousAt h0).tendsto.eventually (he0.symm ▸ hdh)),
        (e.continuousAt h0).tendsto.eventually (he0.symm ▸ (hΛ.continuousAt.preimage_mem_nhds
          (t := {T : G →L[ℂ] (Q →L[ℂ] ℂ) | Function.Injective T})
          (ContinuousLinearMap.isOpen_injective.mem_nhds hΛinj))),
        e.open_source.eventually_mem h0] with p hp hinjp hsrc hp2
      refine hinjp ?_
      rw [map_zero, ← hp, (he p hsrc).2.2 hp2, ContinuousLinearMap.zero_comp]
    have hproj : Tendsto (fun p : (Fin k → ℂ) × (Fin m → ℂ) => (p, ((p.1, 0) : _ × (Fin m → ℂ))))
        (𝓝 0) (𝓝 (0, 0)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [hproj.eventually hclose, hzero,
      (Continuous.tendsto' (f := fun p : (Fin k → ℂ) × (Fin m → ℂ) =>
        ((p.1, 0) : _ × (Fin m → ℂ))) (by fun_prop) 0 0 rfl).eventually hzero] with p hp hp0 hpz
    refine ⟨fun hap => ?_, hp0⟩
    have hdiff : p - (p.1, 0) = ((0 : Fin k → ℂ), p.2) := by ext <;> simp
    rw [hap, hpz rfl, sub_zero, zero_sub, norm_neg, hdiff] at hp
    have hn : ‖((0 : Fin k → ℂ), p.2)‖ = ‖p.2‖ := by simp [Prod.norm_def]
    rw [hn] at hp
    have h3 : ‖p.2‖ ≤ c * ‖A ((0 : Fin k → ℂ), p.2)‖ := by
      have := hanti.le_mul_dist p.2 0
      simpa [dist_eq_norm, Prod.mk_zero_zero] using this
    have h4 : ‖p.2‖ ≤ (2 : ℝ)⁻¹ * ‖p.2‖ := by
      refine h3.trans ((mul_le_mul_of_nonneg_left hp c.coe_nonneg).trans_eq ?_)
      have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      generalize (c : ℝ) = C at hc0 ⊢
      field_simp
    exact norm_le_zero_iff.1 (by linarith)
  -- the coordinate is a submersion on the fibres
  set η : P × Q → (Fin m → ℂ) := fun z => (e.symm z).2 with hη
  have hηd : HasFDerivAt η ((ContinuousLinearMap.snd ℂ _ _).comp d) x₀ := hde.snd
  have hηan : ∀ x ∈ e.target, AnalyticAt ℂ η x := fun x hx => analyticAt_snd.comp (hsymm x hx)
  have hsurj₀ : Function.Surjective
      ((fderiv ℂ η x₀).comp (ContinuousLinearMap.inr ℂ P Q)) := fun w => by
    obtain ⟨s, hs⟩ := hsub (fderiv ℂ e 0 (0, w)).1
    refine ⟨(fderiv ℂ e 0 (0, w)).2 - (γ' s).2, ?_⟩
    have hvec : ((0 : P), (fderiv ℂ e 0 (0, w)).2 - (γ' s).2) = fderiv ℂ e 0 (0, w) - γ' s := by
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_sub]
      rw [sub_eq_zero.2]
      exact hs.symm
    rw [hηd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_snd']
    rw [hvec, map_sub, hinv]
    simp [hdγ]
  have hnear : ∀ᶠ p in 𝓝 0, p ∈ e.source ∧ (a (e p) = 0 ↔ p.2 = 0) ∧
      Function.Surjective ((fderiv ℂ η (e p)).comp (ContinuousLinearMap.inr ℂ P Q)) :=
    (e.open_source.eventually_mem h0).and (hiff.and
      ((e.continuousAt h0).tendsto.eventually (he0.symm ▸
        surjective_eventually ((hηan x₀ hx₀t).fderiv.continuousAt.clm_comp continuousAt_const)
          hsurj₀)))
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.mem_nhds_iff.1 hnear
  refine ⟨m, e.restrOpen V hVo, hdim, ⟨h0, h0V⟩, by simpa using he0,
    fun p hp => by simpa using han p hp.1, fun x hx => by simpa using hsymm x hx.1,
    fun p hp => ⟨?_, (hV hp.2).2.1⟩, fun x hx => ?_⟩
  · change h (e p) = _
    rw [(he p hp.1).1, hv₀, zero_add]
  · have hx' : e.symm x ∈ V := hx.2
    have h3 := (hV hx').2.2
    rw [e.right_inv hx.1] at h3
    simpa using h3

end MorseBott

end FarTopology.SkeinFloer
