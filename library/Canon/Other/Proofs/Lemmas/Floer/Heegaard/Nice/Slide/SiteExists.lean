import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FrameChange
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.BetaChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Ends
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Side
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.SiteGlue
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.StraightBand

/-!
# A site for a slide of the map

Two edges of different beta circles on one face are joined by a bridge across it; bands along the
two circles, positive on the side of the first edge on which the face is and on the other side of
the second, complete it to the site of a slide in which these edges are the ends.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_siteBand`: a band ready to be glued;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_slideSite`: the site.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- Through a point of a beta circle at height `h` of a chart there is a band ready to be glued to
the chart; the side on which it is positive is the upper one. -/
theorem exists_siteBand {l : Fin m} {h u₁ : ℝ}
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c)
    (hct : c.target = univ) (hline : ∀ z ∈ c.source, z ∈ H.beta l ↔ c z 1 = h)
    (h0 : c.symm !₂[0, h] = F.core false l u₁) (hu : u₁ ∉ F.times false l)
    (hw : ∀ i, H.base i ∈ H.complement) :
    ∃ (σ : Bool) (τ : ℝ → ℝ) (e : ℝ × ℝ → S) (w : ℝ), IsSiteBand H o c l h τ e w ∧
      (∀ x, e (x, 0) = F.core false l (u₁ + sgn σ * x)) ∧
      ∀ᶠ s in 𝓝[>] 0, h < c (F.band false l (u₁, sgn σ * s)) 1 ∧
        c (F.band false l (u₁, sgn (!σ) * s)) 1 < h := by
  have hmem : F.core false l u₁ ∈ c.source := h0 ▸ c.map_target (hct ▸ mem_univ _)
  have hc1 : c (F.core false l u₁) = !₂[0, h] := by rw [← h0, c.right_inv (hct ▸ mem_univ _)]
  -- the direction in which the first coordinate increases
  set γ₀ := coreInChart c (F.band false l) u₁ with hγ₀
  have hp₀ : F.band false l (u₁ + 0, 0) ∈ c.source := by simpa using hmem
  have hγ₀d : HasDerivAt γ₀ (deriv γ₀ 0) 0 :=
    (((F.isOrientedBand false l).contDiffAt_coreInChart hc hp₀).differentiableAt
      (by simp)).hasDerivAt
  have hsrc₀ : ∀ᶠ u in 𝓝 (0 : ℝ), F.core false l (u₁ + u) ∈ c.source :=
    (((F.continuous_band false l).comp (by fun_prop :
      Continuous fun u : ℝ => ((u₁ + u, 0) : ℝ × ℝ)))).continuousAt.eventually_mem
      (c.open_source.mem_nhds (by simpa using hmem))
  have hlevel : ∀ᶠ u in 𝓝 (0 : ℝ), γ₀ u 1 = h := hsrc₀.mono fun u hu =>
    (hline _ hu).1 (F.core_mem_circle false l _)
  have hd1 : deriv γ₀ 0 1 = 0 :=
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (γ₀ 0) (1 : Fin 2)).comp_hasDerivAt (0 : ℝ) hγ₀d).unique
      ((hasDerivAt_const (0 : ℝ) h).congr_of_eventuallyEq hlevel)
  have hd0 : deriv γ₀ 0 0 ≠ 0 := fun hd =>
    (F.isOrientedBand false l).deriv_coreInChart_ne_zero hc (u := 0) hp₀
      (by ext r; fin_cases r <;> simp [hd1, hd, γ₀] at *)
  obtain ⟨σ, hσ⟩ := exists_sgn_mul_pos hd0
  set E : ℝ × ℝ → S := fun q => F.band false l (u₁ + sgn σ * q.1, sgn σ * q.2) with hE
  have hEo : IsOrientedBand o E := F.isOrientedBand_shift false l u₁ σ
  set γ := coreInChart c E 0 with hγdef
  have hγ : γ = fun u => γ₀ (sgn σ * u) := by
    funext u
    simp [γ, γ₀, coreInChart, E]
  have hγd : HasDerivAt γ (sgn σ • deriv γ₀ 0) 0 := by
    rw [hγ]
    have h1 := HasDerivAt.scomp (𝕜' := ℝ) (0 : ℝ) (g₁ := γ₀) (h := fun u : ℝ => sgn σ * u)
      (by rw [mul_zero]; exact hγ₀d) ((hasDerivAt_id' (0 : ℝ)).const_mul (sgn σ))
    simpa [Function.comp_def] using h1
  have hγ0 : deriv γ 0 0 = sgn σ * deriv γ₀ 0 0 := by rw [hγd.deriv]; simp
  have hγ1 : deriv γ 0 1 = 0 := by rw [hγd.deriv]; simp [hd1]
  have hp : E (0, 0) ∈ c.source := by simpa [E] using hmem
  have hsrc : ∀ᶠ u in 𝓝 (0 : ℝ), E (0 + u, 0) ∈ c.source :=
    (((F.continuous_band false l).comp (by fun_prop :
      Continuous fun u : ℝ => ((u₁ + sgn σ * (0 + u), sgn σ * 0) : ℝ × ℝ)))).continuousAt
      |>.eventually_mem (c.open_source.mem_nhds (by simpa using hmem))
  have hγh : ∀ᶠ u in 𝓝 (0 : ℝ), γ u 1 = h := hsrc.mono fun u hu =>
    (hline _ hu).1 (by simpa [E, circle] using F.core_mem_circle false l (u₁ + sgn σ * u))
  -- the germ and the band
  set τ : ℝ → ℝ := fun u => γ u 0 with hτ
  obtain ⟨hgs, hgp⟩ := hEo.chartGerm_spec hc hct hp (v := !₂[0, 1]) (by
    show 0 < deriv γ 0 0 * (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 1 - deriv γ 0 1 * _
    rw [hγ1, hγ0]
    simpa using hσ)
  obtain ⟨e, w, he, hpos, hcore, hgerm, hcurves⟩ := F.exists_straightBand l hu σ hw hgs hgp
    (hsrc.mono fun u hu => by
      simp only [chartGerm, coreInChart, zero_smul, add_zero, c.left_inv hu]
      simp [E])
  refine ⟨σ, τ, e, w, ⟨he, hpos, ?_, hcurves, ?_, ?_⟩, hcore, ?_⟩
  · simp only [hcore]
    have hs : Surjective fun x : ℝ => u₁ + sgn σ * x := fun y =>
      ⟨sgn σ * (y - u₁), by simp only [← mul_assoc, sgn_mul_self, one_mul, add_sub_cancel]⟩
    exact (hs.range_comp (F.core false l)).trans (F.range_core false l)
  · filter_upwards [hgerm, (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually hγh] with q hq hq1
    rw [hq, chartGerm]
    congr 1
    ext r; fin_cases r <;> simp [τ, ← hq1, γ]
  · set U := (fun u : ℝ => E (0 + u, 0)) ⁻¹' c.source
    have hUo : IsOpen U :=
      c.open_source.preimage (hEo.1.contMDiff.continuous.comp (by fun_prop))
    have hτs : ∀ u ∈ U, ContDiffAt ℝ ∞ τ u := fun u hu =>
      (contDiffAt_piLp (p := 2)).1 (hEo.contDiffAt_coreInChart hc hu) 0
    have hcont : ContinuousOn (deriv τ) U :=
      ContDiffOn.continuousOn_deriv_of_isOpen
        (fun u hu => (hτs u hu).contDiffWithinAt) hUo (by simp)
    have hU0 : (0 : ℝ) ∈ U := by simpa [U] using hp
    have hτ0 : 0 < deriv τ 0 := by
      rw [show deriv τ 0 = _ from ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (γ 0) (0 : Fin 2))
        |>.comp_hasDerivAt (0 : ℝ) hγd).deriv]
      simpa using hσ
    filter_upwards [hUo.mem_nhds hU0,
      (hcont.continuousAt (hUo.mem_nhds hU0)).eventually (lt_mem_nhds hτ0)] with u hu hu'
    exact ⟨hτs u hu, hu'⟩
  -- the upper side
  have hG : DifferentiableAt ℝ (c ∘ E) 0 :=
    ((contMDiffAt_of_mem_maximalAtlas hc.1 hp).comp (0 : ℝ × ℝ)
      (hEo.1.contMDiff 0)).mdifferentiableAt (by simp) |>.differentiableAt
  have hdet := hEo.det_inChart_pos hc (q := 0) hp
  set D := fderiv ℝ (c ∘ E) 0
  have hD1 : D (1, 0) = deriv γ 0 := by
    refine (hG.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun u : ℝ => ((u, 0) : ℝ × ℝ))
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))).deriv.symm.trans ?_
    congr 1
    funext u
    simp [γ, coreInChart, Function.comp_def]
  rw [hD1, hγ1, mul_zero, sub_zero, hγ0] at hdet
  have hD2 : 0 < D (0, 1) 1 := by nlinarith
  set f : ℝ → ℝ := fun s => c (E (0, s)) 1 - h with hfdef
  have hGs : HasDerivAt (fun s : ℝ => c (E (0, s))) (D (0, 1)) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((0, s) : ℝ × ℝ))
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hf : HasDerivAt f (D (0, 1) 1) 0 := by
    have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (c (E (0, 0))) (1 : Fin 2)
    exact (hp1.comp_hasDerivAt (0 : ℝ) hGs).sub_const h
  have hev := eventually_mul_pos_of_hasDerivAt hf (by simp [f, E, hc1]) (k := 1)
    (by simpa using hD2)
  filter_upwards [(tendsto_sgn_mul true).eventually hev, (tendsto_sgn_mul false).eventually hev,
    self_mem_nhdsWithin] with s h1 h2 hs
  simp only [one_mul, sgn_true, sgn_false, f, E, mul_zero, add_zero, neg_one_mul, mul_neg] at h1 h2
  rw [sgn_not, neg_mul]
  constructor <;> nlinarith [show (0 : ℝ) < s from hs]

variable [CompactSpace S]

/-- A slide of the map has a site, for the darts or for the other ends of their edges. -/
theorem exists_slideSite (hpoly : H.HasPolygonRegions o) (hw : ∀ i, H.base i ∈ H.complement)
    {t e : H.Dart} (h : F.toSquareMap.CanSlide t e) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart),
      (t' = t ∧ e' = e ∨ t' = F.edgeStep false t ∧ e' = F.edgeStep false e) ∧
        site.AreEnds G t' e' := by
  obtain ⟨i, tt, σt, v, hdt⟩ := F.exists_dartAt false t
  obtain ⟨j, te, σe, v', hde⟩ := F.exists_dartAt false e
  obtain ⟨u, hu⟩ : ∃ u, F.OnEdge false i u v t :=
    let ⟨w, h1, h2⟩ := (((tendsto_sgn_mul σt).eventually hdt.eventually_onEdge).and
      (eventually_sgn_mul_pos σt)).exists
    ⟨_, h1 h2⟩
  obtain ⟨u', hu'⟩ : ∃ u, F.OnEdge false j u v' e :=
    let ⟨w, h1, h2⟩ := (((tendsto_sgn_mul σe).eventually hde.eventually_onEdge).and
      (eventually_sgn_mul_pos σe)).exists
    ⟨_, h1 h2⟩
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl | rfl : v' = v ∨ v' = !v := by cases v <;> cases v' <;> simp
    · exact h.notMem_side (true, false)
        ((F.mem_side_toSquareMap_iff (x := t)).2 (hdt.sideOf_eq.trans hde.sideOf_eq.symm))
    · exact h.notMem_side (true, true) ((F.mem_side_toSquareMap_iff (x := H.flipDart false t)).2
        (hdt.flip_side.sideOf_eq.trans hde.sideOf_eq.symm))
  have hR := (F.sameFace_toSquareMap_iff hpoly).1 h.sameFace
  obtain ⟨c, u₁, u₂, hc, hct, hcz, -, hfree, hfree', h0, h1, habove, hbelow⟩ :=
    F.exists_betaChart hij hu.1 hu'.1 hu.dartRegion (hR ▸ hu'.dartRegion) hw
  have hu₁ := hfree u₁ right_mem_uIcc
  have hu₂ := hfree' u₂ right_mem_uIcc
  obtain ⟨σ, τ, e₀, w₀, hb₀, hcore₀, hup₀⟩ :=
    F.exists_siteBand hc hct (fun z hz => (hcz z hz).2.2.1) h0 hu₁ hw
  obtain ⟨σ', τ', e₁, w₁, hb₁, hcore₁, hup₁⟩ :=
    F.exists_siteBand hc hct (fun z hz => (hcz z hz).2.2.2.1) h1 hu₂ hw
  obtain rfl : σ = v := by
    by_contra hne
    obtain rfl : v = !σ := by cases σ <;> cases v <;> simp_all
    obtain ⟨s, ⟨-, hs1⟩, -, hs2⟩ := (habove.and hup₀).exists
    linarith
  obtain rfl : σ' = !v' := by
    by_contra hne
    obtain rfl : v' = σ' := by cases σ' <;> cases v' <;> simp_all
    obtain ⟨s, ⟨-, hs1⟩, hs2, -⟩ := (hbelow.and hup₁).exists
    linarith
  obtain ⟨site, hsrc, hover, hmap₀, hmap₃⟩ :=
    exists_site_of_bands (F.disjoint false hij) hc hct hcz hb₀ hb₁
  classical
  let band : Bool → Fin m → ℝ × ℝ → S
    | true, l => F.band true l
    | false, l => if l = i then site.levelBand 0 else if l = j then site.levelBand 3
        else F.band false l
  let G : H.CurveFrame o :=
    { isTransverse := F.isTransverse
      band := band
      isOrientedBand := fun a l => by
        cases a
        · simp only [band]
          split_ifs
          exacts [site.isOrientedBand_levelBand (Or.inl (by norm_num)),
            site.isOrientedBand_levelBand (Or.inr (by norm_num)), F.isOrientedBand false l]
        · exact F.isOrientedBand true l
      range_core := fun a l => by
        cases a
        · simp only [band]
          split_ifs with h₁ h₂
          · subst h₁
            simpa [hsrc, circle] using site.range_src
          · subst h₂
            simpa [hover, circle] using site.range_over
          · exact F.range_core false l
        · exact F.range_core true l
      disjoint := F.disjoint }
  have hchange : ∀ (l : Fin m) (u₀ : ℝ) (ε : Bool), (∀ x, G.core false l x =
      F.core false l (u₀ + sgn ε * x)) →
      F.IsTimeChange G false l (fun y => sgn ε * (y - u₀)) ε := fun l u₀ ε hl =>
    { continuous := continuous_const.mul (continuous_id.sub continuous_const)
      strictMono := fun x y hxy => by
        simp only [← mul_assoc, sgn_mul_self, one_mul]
        linarith
      surjective := fun y => ⟨u₀ + sgn ε * y, by
        simp only [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]⟩
      core_eq := fun x => by
        rw [hl, ← mul_assoc, sgn_mul_self, one_mul, add_sub_cancel] }
  have hGt : G.OnEdge false i 0 true t := by
    have := (hchange i u₁ σ fun x => by simp [G, band, CurveFrame.core, hmap₀, hcore₀]).onEdge
      (hu.congr hfree)
    simpa using this
  have hGe : G.OnEdge false j 0 false e := by
    have := (hchange j u₂ (!v') fun x => by
      simp [G, band, CurveFrame.core, hij.symm, hmap₃, hcore₁]).onEdge (hu'.congr hfree')
    simpa using this
  have hbs : G.band false site.src = site.levelBand 0 := by simp [G, band, hsrc]
  have hbo : G.band false site.over = site.levelBand 3 := by simp [G, band, hover, hij.symm]
  have hpar : (e.2.val % 2 = 1 ↔ t.2.val % 2 = 1) := by simpa using h.parity_eq
  by_cases hodd : t.2.val % 2 = 1
  · exact ⟨site, G, t, e, Or.inl ⟨rfl, rfl⟩, hbs, hbo, hsrc ▸ hGt, hover ▸ hGe, hodd,
      hpar.2 hodd⟩
  · refine ⟨site, G, _, _, Or.inr ⟨rfl, rfl⟩, hbs, hbo, ?_, ?_, ?_, ?_⟩
    · rw [hsrc, edgeStep_congr F G]; exact hGt.edgeStep
    · rw [hover, edgeStep_congr F G]; exact hGe.edgeStep
    · have := edgeStep_mod_two (F := F) false t; omega
    · have := edgeStep_mod_two (F := F) false e; have := hpar.not.2 hodd; omega

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
