/-
Morse submersions of a family of charts at a clean point.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Kappa.MorseSubmersion
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Morse submersions of families of charts

At a clean point of a pair of Lagrangians every family of charts has coordinates `(u, y)` in
which its generating function is `∑ i, (y i) ^ 2` and its critical set is `y = 0`, the coordinate
`y` being a submersion in the coordinate directions.

## Main results

* `FarTopology.SkeinFloer.IsCleanAt`: clean intersection at a point.
* `FarTopology.SkeinFloer.ChartFamily.exists_inverse`: the inverses of the charts of a family.
* `FarTopology.SkeinFloer.ChartFamily.exists_morseSubmersion`: the coordinates.
-/

open Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}

/-- The pair is clean of dimension `k` at `x`: the manifold is parametrised near `x`, and an
immersed germ of dimension `k` in both Lagrangians has as tangents all common tangents of both. -/
def IsCleanAt (L : PairData V) (k : ℕ) (x : V) : Prop :=
  (∃ χ : Coord L.halfDim × Coord L.halfDim → V, AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧
    Function.Injective (fderiv ℂ χ 0) ∧ 𝓝[L.ambient] x ≤ map χ (𝓝 0)) ∧
  ∃ φ : (Fin k → ℂ) → V, AnalyticAt ℂ φ 0 ∧ φ 0 = x ∧ Function.Injective (fderiv ℂ φ 0) ∧
    (∀ᶠ s in 𝓝 0, φ s ∈ L.fst ∩ L.snd) ∧
    ∀ v ∈ tangentConeAt ℂ L.fst x ∩ tangentConeAt ℂ L.snd x, ∃ s, fderiv ℂ φ 0 s = v

/-- The derivative at zero of a curve which starts in a set is tangent to it. -/
theorem mem_tangentConeAt_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {g : ℂ → E} {w : E} (hg : HasDerivAt g w 0) (hS : ∀ᶠ t in 𝓝 0, g t ∈ S) :
    w ∈ tangentConeAt ℂ S (g 0) := by
  have h : (1 : ℂ) ∈ tangentConeAt ℂ {t : ℂ | g t ∈ S} 0 := by
    rw [tangentConeAt_of_mem_nhds hS]
    exact mem_univ _
  have h2 := hg.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h2
  exact tangentConeAt_mono (image_subset_iff.2 fun t ht => ht) h2

namespace ChartFamily

variable (c : ChartFamily L) [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- A chart is immersive: it pulls the form back to a non-degenerate one. -/
theorem eq_zero_of_fderiv_map_eq_zero {x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim}
    (hx : x ∈ c.domain) {a : Coord L.halfDim × Coord L.halfDim}
    (ha : fderiv ℂ c.map x (0, a) = 0) : a = 0 := by
  classical
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have h := c.form_eq x hx a (0, Pi.single j 1)
    rw [ha, map_zero, LinearMap.zero_apply] at h
    simpa [Pi.single_apply, eq_comm] using h
  · have h := c.form_eq x hx a (Pi.single j 1, 0)
    rw [ha, map_zero, LinearMap.zero_apply] at h
    simpa [Pi.single_apply, eq_comm] using h

/-- **The inverses of the charts.**  Near a point of a family the points of the manifold have
coordinates which depend holomorphically on them and on the parameter. -/
theorem exists_inverse {x : V}
    {χ : Coord L.halfDim × Coord L.halfDim → V} (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = x)
    (hinj : Function.Injective (fderiv ℂ χ 0)) (hle : 𝓝[L.ambient] x ≤ Filter.map χ (𝓝 0))
    {t₀ : Coord c.paramDim} {a₀ : Coord L.halfDim × Coord L.halfDim}
    (hy : (t₀, a₀) ∈ c.domain) (hyx : c.map (t₀, a₀) = x) :
    ∃ α : Coord c.paramDim × V → Coord L.halfDim × Coord L.halfDim,
      AnalyticAt ℂ α (t₀, x) ∧ α (t₀, x) = a₀ ∧
      ∀ᶠ p in 𝓝 (t₀, x),
        p.2 ∈ L.ambient → (p.1, α p) ∈ c.domain ∧ c.map (p.1, α p) = p.2 := by
  set T := fderiv ℂ χ 0 with hT
  obtain ⟨R, hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (f := T)
    hinj
  have hRχ : HasFDerivAt (fun w => R (χ w))
      ((ContinuousLinearEquiv.refl ℂ (Coord L.halfDim × Coord L.halfDim)) :
        Coord L.halfDim × Coord L.halfDim →L[ℂ] Coord L.halfDim × Coord L.halfDim) 0 :=
    (R.hasFDerivAt.comp 0 hχ.differentiableAt.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext hR)
  obtain ⟨eR, h0R, -, heR, -, hRsymm, -⟩ :=
    exists_biholomorphism ((R.analyticAt _).comp hχ) hRχ (univ_mem (f := 𝓝 0))
  have heR' : ∀ w, eR w = R (χ w) := fun w => congrFun heR w
  -- near `x` a point of the manifold is determined by its coordinates
  set W : Set V := χ '' eR.source with hW
  have hWnhds : ∀ᶠ v in 𝓝[L.ambient] x, v ∈ W :=
    hle (image_mem_map (eR.open_source.mem_nhds h0R))
  have hWinj : ∀ v ∈ W, ∀ v' ∈ W, R v = R v' → v = v' := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    rw [eR.injOn hw hw' (by rw [heR', heR', h])]
  set y : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim := (t₀, a₀) with hy0
  have hκ : HasFDerivAt c.map (fderiv ℂ c.map y) y :=
    (c.analyticOn_map y hy).differentiableAt.hasFDerivAt
  have htends : Tendsto c.map (𝓝 y) (𝓝[L.ambient] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hyx ▸ (c.analyticOn_map y hy).continuousAt,
      (c.isOpen_domain.eventually_mem hy).mono c.mem_ambient⟩
  have hsrc : ∀ᶠ z in 𝓝 y, z ∈ c.domain ∧ c.map z ∈ W :=
    (c.isOpen_domain.eventually_mem hy).and (htends.eventually hWnhds)
  -- the chart factors through the parametrisation
  have hfac : c.map =ᶠ[𝓝 y] fun z => χ (eR.symm (R (c.map z))) := by
    filter_upwards [hsrc] with z hz
    obtain ⟨w, hw, hwz⟩ := hz.2
    rw [← hwz, ← heR', eR.left_inv hw]
  have hRx : R x ∈ eR.target := by
    rw [← hχ0, ← heR']
    exact eR.map_source h0R
  have hg : HasFDerivAt (fun z => eR.symm (R (c.map z)))
      ((fderiv ℂ eR.symm (R x)).comp (R.comp (fderiv ℂ c.map y))) y := by
    have h1 : HasFDerivAt eR.symm (fderiv ℂ eR.symm (R x)) (R (c.map y)) :=
      hyx.symm ▸ (hRsymm _ hRx).differentiableAt.hasFDerivAt
    exact h1.comp y (R.hasFDerivAt.comp y hκ)
  have hg0 : eR.symm (R (c.map y)) = 0 := by
    rw [hyx, ← hχ0, ← heR', eR.left_inv h0R]
  have hfac' : fderiv ℂ c.map y =
      T.comp ((fderiv ℂ eR.symm (R x)).comp (R.comp (fderiv ℂ c.map y))) :=
    hκ.unique (((hg0.symm ▸ hχ.differentiableAt.hasFDerivAt :
      HasFDerivAt χ T (eR.symm (R (c.map y)))).comp y hg).congr_of_eventuallyEq hfac)
  -- the parameter with the coordinates is a local isomorphism
  let G : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim →
      Coord c.paramDim × Coord L.halfDim × Coord L.halfDim := fun z => (z.1, R (c.map z))
  set D := (ContinuousLinearMap.fst ℂ (Coord c.paramDim) (Coord L.halfDim × Coord L.halfDim)).prod
    (R.comp (fderiv ℂ c.map y)) with hD
  have hDinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : R (fderiv ℂ c.map y v) = 0 := congrArg Prod.snd hv
    have h3 : fderiv ℂ c.map y v = 0 := by
      rw [hfac']
      simp [h2]
    refine Prod.ext h1 (c.eq_zero_of_fderiv_map_eq_zero hy ?_)
    rwa [← h1]
  let i : (Coord c.paramDim × Coord L.halfDim × Coord L.halfDim) ≃L[ℂ]
      (Coord c.paramDim × Coord L.halfDim × Coord L.halfDim) :=
    (LinearEquiv.ofInjectiveEndo (D : _ →ₗ[ℂ] _) hDinj).toContinuousLinearEquiv
  have hG : HasFDerivAt G (i : _ →L[ℂ] _) y :=
    (hasFDerivAt_fst.prodMk (R.hasFDerivAt.comp y hκ)).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  obtain ⟨e, hye, hes, he, -, hsymm, -⟩ :=
    exists_biholomorphism (analyticAt_fst.prod ((R.analyticAt _).comp (c.analyticOn_map y hy)))
      hG hsrc
  have he' : ∀ z, e z = (z.1, R (c.map z)) := fun z => congrFun he z
  have htgt : (t₀, R x) ∈ e.target := by
    have := e.map_source hye
    rwa [he', hyx] at this
  have hback : e.symm (t₀, R x) = y := by
    conv_rhs => rw [← e.left_inv hye, he', hyx]
  refine ⟨fun p => (e.symm (p.1, R p.2)).2, analyticAt_snd.comp ((hsymm _ htgt).comp_of_eq
    (f := fun p : Coord c.paramDim × V => (p.1, R p.2))
    (analyticAt_fst.prod ((R.analyticAt _).comp analyticAt_snd)) rfl), by simp [hback, hy0], ?_⟩
  have hmap : Continuous fun p : Coord c.paramDim × V => (p.1, R p.2) := by fun_prop
  filter_upwards [(hmap.tendsto (t₀, x)).eventually (e.open_target.eventually_mem htgt),
    continuousAt_snd.eventually (eventually_nhdsWithin_iff.1 hWnhds)] with p hp hpW hamb
  obtain ⟨hdom, hmem⟩ := hes (e.map_target hp)
  have h := e.right_inv hp
  rw [he'] at h
  have h1 : (e.symm (p.1, R p.2)).1 = p.1 := congrArg Prod.fst h
  have hz : (p.1, (e.symm (p.1, R p.2)).2) = e.symm (p.1, R p.2) := Prod.ext h1.symm rfl
  rw [hz]
  exact ⟨hdom, hWinj _ hmem _ (hpW hamb) (congrArg Prod.snd h)⟩

omit [FiniteDimensional ℂ V] in
/-- The derivative of the differential in the coordinate directions is analytic. -/
theorem analyticAt_coordGradient {z : Coord c.paramDim × Coord L.halfDim}
    (hz : z ∈ zeroSection c.domain) : AnalyticAt ℂ (coordGradient c.gen) z :=
  analyticAt_pi_iff.2 fun j =>
    ((ContinuousLinearMap.apply ℂ ℂ
      ((0 : Coord c.paramDim), (Pi.single j 1 : Coord L.halfDim))).analyticAt _).comp
      (c.analyticOn_gen z hz).fderiv

/-- **Morse submersions of a family at a clean point.** -/
theorem exists_morseSubmersion {k : ℕ} {x : V} (hx : IsCleanAt L k x)
    {z : Coord c.paramDim × Coord L.halfDim} (hz : z ∈ zeroSection c.domain)
    (hcrit : coordGradient c.gen z = 0) (hzx : c.map (z.1, z.2, 0) = x) :
    ∃ (m : ℕ) (e : OpenPartialHomeomorph ((Fin (c.paramDim + k) → ℂ) × (Fin m → ℂ))
        (Coord c.paramDim × Coord L.halfDim)),
      k + m = L.halfDim ∧ 0 ∈ e.source ∧ e 0 = z ∧ e.target ⊆ zeroSection c.domain ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ p ∈ e.source, c.gen (e p) = ∑ i, p.2 i ^ 2 ∧
        (coordGradient c.gen (e p) = 0 ↔ p.2 = 0)) ∧
      ∀ w ∈ e.target, Function.Surjective
        ((fderiv ℂ (fun u => (e.symm u).2) w).comp
          (ContinuousLinearMap.inr ℂ (Coord c.paramDim) (Coord L.halfDim))) := by
  classical
  obtain ⟨⟨χ, hχ, hχ0, hχinj, hle⟩, φ, hφ, hφ0, hφinj, hφmem, hφtan⟩ := hx
  obtain ⟨t₀, q₀⟩ := z
  have hz' : (t₀, q₀, (0 : Coord L.halfDim)) ∈ c.domain := hz
  change c.map (t₀, q₀, 0) = x at hzx
  obtain ⟨α, hα, hα0, hαev⟩ :=
    c.exists_inverse hχ hχ0 hχinj hle (t₀ := t₀) (a₀ := (q₀, 0)) hz hzx
  have hgrad := c.analyticAt_coordGradient hz
  -- the critical germ over the parameters
  let β : Coord c.paramDim × (Fin k → ℂ) → Coord c.paramDim × V := fun σ => (t₀ + σ.1, φ σ.2)
  have hβ0 : β 0 = (t₀, x) := by simp [β, hφ0]
  have hφ' : AnalyticAt ℂ φ (0 : Coord c.paramDim × (Fin k → ℂ)).2 := hφ
  have hβ : AnalyticAt ℂ β 0 :=
    (analyticAt_const.add analyticAt_fst).prod (hφ'.comp analyticAt_snd)
  let Ψ : Coord c.paramDim × (Fin k → ℂ) → Coord c.paramDim × Coord L.halfDim :=
    fun σ => (t₀ + σ.1, (α (β σ)).1)
  have hα' : AnalyticAt ℂ α (β 0) := hβ0.symm ▸ hα
  have hΨ : AnalyticAt ℂ Ψ 0 :=
    (analyticAt_const.add analyticAt_fst).prod (analyticAt_fst.comp (hα'.comp hβ))
  have hΨ0 : Ψ 0 = (t₀, q₀) := by simp [Ψ, hβ0, hα0]
  have hev : ∀ᶠ σ in 𝓝 0, c.map (t₀ + σ.1, α (β σ)) = φ σ.2 ∧ (α (β σ)).2 = 0 ∧
      coordGradient c.gen (Ψ σ) = 0 ∧ c.gen (Ψ σ) = 0 := by
    filter_upwards [hβ.continuousAt.tendsto.eventually (hβ0.symm ▸ hαev),
      (continuous_snd.tendsto (0 : Coord c.paramDim × (Fin k → ℂ))).eventually hφmem]
      with σ hσ hmem
    obtain ⟨hdom, hmap⟩ := hσ (L.fst_subset hmem.1)
    have h2 : (α (β σ)).2 = 0 :=
      (c.mem_fst_iff (β σ).1 (α (β σ)).1 (α (β σ)).2 hdom).1 (hmap ▸ hmem.1)
    obtain ⟨hzs, hp⟩ :=
      (c.mem_snd_iff (β σ).1 (α (β σ)).1 (α (β σ)).2 hdom).1 (hmap ▸ hmem.2)
    have hg : coordGradient c.gen (Ψ σ) = 0 := hp.symm.trans h2
    exact ⟨hmap, h2, hg, c.gen_eq_zero _ hzs hg⟩
  -- its derivative
  set y₀ : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim := (t₀, q₀, 0) with hy₀
  set Dκ := fderiv ℂ c.map y₀ with hDκ
  set Dα := fderiv ℂ α (t₀, x) with hDα
  set Dφ := fderiv ℂ φ 0 with hDφ
  set Dβ := ((ContinuousLinearMap.fst ℂ (Coord c.paramDim) (Fin k → ℂ))).prod
    (Dφ.comp (ContinuousLinearMap.snd ℂ (Coord c.paramDim) (Fin k → ℂ))) with hDβ
  have hφd : HasFDerivAt φ Dφ (0 : Coord c.paramDim × (Fin k → ℂ)).2 :=
    hφ.differentiableAt.hasFDerivAt
  have hβd : HasFDerivAt β Dβ 0 :=
    (hasFDerivAt_fst.const_add t₀).prodMk (hφd.comp 0 hasFDerivAt_snd)
  have hαβ : HasFDerivAt (fun σ => α (β σ)) (Dα.comp Dβ) 0 :=
    (hβ0.symm ▸ hα.differentiableAt.hasFDerivAt : HasFDerivAt α Dα (β 0)).comp 0 hβd
  have hΨd : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℂ (Coord c.paramDim) (Fin k → ℂ)).prod
      ((ContinuousLinearMap.fst ℂ _ _).comp (Dα.comp Dβ))) 0 :=
    (hasFDerivAt_fst.const_add t₀).prodMk hαβ.fst
  have hlift : HasFDerivAt (fun σ => c.map (t₀ + σ.1, α (β σ)))
      (Dκ.comp ((ContinuousLinearMap.fst ℂ (Coord c.paramDim) (Fin k → ℂ)).prod
        (Dα.comp Dβ))) 0 := by
    have h : HasFDerivAt c.map Dκ (t₀ + (0 : Coord c.paramDim × (Fin k → ℂ)).1, α (β 0)) := by
      rw [hβ0, hα0, Prod.fst_zero, add_zero]
      exact (c.analyticOn_map _ hz).differentiableAt.hasFDerivAt
    exact h.comp 0 ((hasFDerivAt_fst.const_add t₀).prodMk hαβ)
  have hid : ∀ σ : Coord c.paramDim × (Fin k → ℂ), Dκ (σ.1, Dα (σ.1, Dφ σ.2)) = Dφ σ.2 := fun σ =>
    DFunLike.congr_fun (hlift.unique ((hφd.comp 0 hasFDerivAt_snd).congr_of_eventuallyEq
      (hev.mono fun σ hσ => hσ.1))) σ
  have hsnd : ∀ σ : Coord c.paramDim × (Fin k → ℂ), (Dα (σ.1, Dφ σ.2)).2 = 0 := fun σ =>
    DFunLike.congr_fun (hαβ.snd.unique ((hasFDerivAt_const (0 : Coord L.halfDim) 0
      ).congr_of_eventuallyEq (hev.mono fun σ hσ => hσ.2.1))) σ
  have hann : ∀ σ : Coord c.paramDim × (Fin k → ℂ),
      fderiv ℂ (coordGradient c.gen) (t₀, q₀) (σ.1, (Dα (σ.1, Dφ σ.2)).1) = 0 :=
    fun σ => DFunLike.congr_fun (((hΨ0.symm ▸ hgrad.differentiableAt.hasFDerivAt :
      HasFDerivAt (coordGradient c.gen) _ (Ψ 0)).comp 0 hΨd).unique
        ((hasFDerivAt_const (0 : Coord L.halfDim) 0).congr_of_eventuallyEq
          (hev.mono fun σ hσ => hσ.2.2.1))) σ
  -- it exhausts the kernel of the second derivative
  have hcover : ∀ η : Coord L.halfDim,
      fderiv ℂ (coordGradient c.gen) (t₀, q₀) (0, η) = 0 → ∃ s, Dα (0, Dφ s) = (η, 0) := by
    intro η hη
    have hline : HasDerivAt (fun t : ℂ => (t₀, q₀ + t • η)) ((0 : Coord c.paramDim), η) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) t₀).prodMk
        (((hasDerivAt_id (0 : ℂ)).smul_const η).const_add q₀)
    have hcurve : ∀ {b : ℂ → Coord L.halfDim} {S : Set V}, HasDerivAt b 0 0 → b 0 = 0 →
        (∀ᶠ t in 𝓝 0, (t₀, q₀ + t • η, b t) ∈ c.domain → c.map (t₀, q₀ + t • η, b t) ∈ S) →
        Dκ (0, η, 0) ∈ tangentConeAt ℂ S x := by
      intro b S hb hb0 hS
      have hin : HasDerivAt (fun t : ℂ => (t₀, q₀ + t • η, b t))
          ((0 : Coord c.paramDim), η, (0 : Coord L.halfDim)) 0 :=
        (hasDerivAt_const _ t₀).prodMk ((by simpa using
          ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add q₀ :
            HasDerivAt (fun t : ℂ => q₀ + t • η) η 0).prodMk hb)
      have hd : HasFDerivAt c.map Dκ ((fun t : ℂ => (t₀, q₀ + t • η, b t)) 0) := by
        simp only [zero_smul, add_zero, hb0]
        exact (c.analyticOn_map _ hz).differentiableAt.hasFDerivAt
      have hev' : ∀ᶠ t in 𝓝 (0 : ℂ), (t₀, q₀ + t • η, b t) ∈ c.domain :=
        hin.continuousAt.tendsto.eventually
          (c.isOpen_domain.eventually_mem (by simpa [hb0] using hz'))
      have := mem_tangentConeAt_of_curve (hd.comp_hasDerivAt 0 hin)
        (by filter_upwards [hS, hev'] with t h1 h2 using h1 h2)
      simpa [Function.comp_def, hb0, show c.map (t₀, q₀, 0) = x from hzx] using this
    have hgl : HasDerivAt (fun t : ℂ => coordGradient c.gen (t₀, q₀ + t • η)) 0 0 := by
      have := (show HasFDerivAt (coordGradient c.gen)
          (fderiv ℂ (coordGradient c.gen) (t₀, q₀)) (t₀, q₀ + (0 : ℂ) • η) by
        simpa using hgrad.differentiableAt.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hline
      rwa [hη] at this
    have hzl : ∀ᶠ t in 𝓝 (0 : ℂ), (t₀, q₀ + t • η) ∈ zeroSection c.domain :=
      hline.continuousAt.tendsto.eventually
        (c.isOpen_zeroSection.eventually_mem (by simpa using hz))
    have hfst : Dκ (0, η, 0) ∈ tangentConeAt ℂ L.fst x :=
      hcurve (hasDerivAt_const 0 (0 : Coord L.halfDim)) rfl
        (Eventually.of_forall fun t ht => (c.mem_fst_iff _ _ _ ht).2 rfl)
    have hsnd' : Dκ (0, η, 0) ∈ tangentConeAt ℂ L.snd x :=
      hcurve hgl (by simpa using hcrit)
        (hzl.mono fun t ht hd => (c.mem_snd_iff _ _ _ hd).2 ⟨ht, rfl⟩)
    obtain ⟨s, hs⟩ := hφtan _ ⟨hfst, hsnd'⟩
    refine ⟨s, sub_eq_zero.1 (c.eq_zero_of_fderiv_map_eq_zero hz ?_)⟩
    have h1 : ((0 : Coord c.paramDim), Dα (0, Dφ s) - (η, 0)) =
        (0, Dα (0, Dφ s)) - (0, η, 0) := by simp
    rw [h1, map_sub, ← hDκ, hid (0, s), hs, sub_self]
  -- coordinates on the germ
  let Φ : (Fin (c.paramDim + k) → ℂ) ≃L[ℂ] Coord c.paramDim × (Fin k → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hγ : AnalyticAt ℂ (Ψ ∘ Φ) 0 :=
    hΨ.comp_of_eq (Φ.toContinuousLinearMap.analyticAt 0) (map_zero Φ)
  have hγd : fderiv ℂ (Ψ ∘ Φ) 0 = _ :=
    ((map_zero Φ).symm ▸ hΨd : HasFDerivAt Ψ _ (Φ 0)).comp 0 Φ.hasFDerivAt |>.fderiv
  let Λ : Coord L.halfDim →L[ℂ] Coord L.halfDim →L[ℂ] ℂ :=
    ∑ j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin L.halfDim => ℂ) j).smulRight
      (ContinuousLinearMap.proj j)
  have hΛap : ∀ v w, Λ v w = ∑ j, v j * w j := fun v w => by simp [Λ]
  have hdh : ∀ u, (fderiv ℂ c.gen u).comp
      (ContinuousLinearMap.inr ℂ (Coord c.paramDim) (Coord L.halfDim)) =
      Λ (coordGradient c.gen u) := fun u => by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [hΛap]
    have hw : ((0 : Coord c.paramDim), w) =
        ∑ j, w j • ((0 : Coord c.paramDim), (Pi.single j 1 : Coord L.halfDim)) := by
      ext l <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨m, e, hdim, h0, he0, han, hsymm, he, hsurj⟩ := MorseBott.exists_morseSubmersion
    (h := c.gen) (x₀ := (t₀, q₀)) (c.analyticOn_gen _ hz) (a := coordGradient c.gen) hgrad
    (Λ := fun _ => Λ) analyticAt_const
    (fun v w hvw => funext fun j => by
      simpa [hΛap, Pi.single_apply] using DFunLike.congr_fun hvw (Pi.single j 1))
    (Eventually.of_forall hdh) hγ (by simp [hΨ0])
    ((injective_iff_map_eq_zero _).2 fun σ hσ => by
      rw [hγd] at hσ
      have h1 : (Φ σ).1 = 0 := congrArg Prod.fst hσ
      have h2 : (Dα ((Φ σ).1, Dφ (Φ σ).2)).1 = 0 := congrArg Prod.snd hσ
      have h3 : Dα ((Φ σ).1, Dφ (Φ σ).2) = 0 := Prod.ext h2 (hsnd _)
      have h4 := hid (Φ σ)
      rw [h3, h1, Prod.mk_zero_zero, map_zero] at h4
      exact Φ.map_eq_zero_iff.1 (Prod.ext h1 ((injective_iff_map_eq_zero _).1 hφinj _ h4.symm)))
    ((Φ.continuous.tendsto' 0 0 (map_zero Φ)).eventually (hev.mono fun σ hσ => hσ.2.2.1))
    ((Φ.continuous.tendsto' 0 0 (map_zero Φ)).eventually (hev.mono fun σ hσ => hσ.2.2.2))
    (fun τ => ⟨Φ.symm (τ, 0), by simp [hγd]⟩)
    (fun v hv => by
      have hv' : fderiv ℂ (coordGradient c.gen) (t₀, q₀)
          (0, v.2 - (Dα (v.1, Dφ 0)).1) = 0 := by
        have h := hann (v.1, 0)
        rw [show ((0 : Coord c.paramDim), v.2 - (Dα (v.1, Dφ 0)).1) =
          v - (v.1, (Dα (v.1, Dφ 0)).1) by ext <;> simp, map_sub, hv, h, sub_zero]
      obtain ⟨s, hs⟩ := hcover _ hv'
      refine ⟨Φ.symm (v.1, s), ?_⟩
      change fderiv ℂ (Ψ ∘ Φ) 0 (Φ.symm (v.1, s)) = v
      rw [hγd]
      have hsplit : (Dα (v.1, Dφ s)) = Dα (v.1, Dφ 0) + Dα (0, Dφ s) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, map_zero, zero_add]
      ext1
      · simp [Dβ]
      · have : (Dα (v.1, Dφ s)).1 = v.2 := by rw [hsplit, hs]; simp
        simpa [Dβ] using this)
  refine ⟨m, e.restrOpen (e.source ∩ e ⁻¹' zeroSection c.domain)
    (e.isOpen_inter_preimage c.isOpen_zeroSection), ?_, ?_, by simpa using he0, ?_,
    fun p hp => by simpa using han p hp.1, fun w hw => by simpa using hsymm w hw.1,
    fun p hp => by simpa using he p hp.1, fun w hw => by simpa using hsurj w hw.1⟩
  · simp at hdim
    omega
  · exact ⟨h0, h0, by simpa [he0] using hz⟩
  · intro w hw
    have := hw.2.2
    simpa [e.right_inv hw.1] using this

end ChartFamily

end FarTopology.SkeinFloer
