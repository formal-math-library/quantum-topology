import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.CoreHeight
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.PlaneChart

/-!
# A regular level pulled back to the blown-up domain

A level regular for the height on the knot and on the planar piece of a surgery sphere is a
regular level of the height pulled back to the blown-up domain: near each of its points, inside or
on the frontier, the pulled back height is a coordinate of a chart.

## Main results

* `Canon.PropertyR.SurgerySphere.Blowup.fderiv_comp_toSphere_ne_zero`
* `Canon.PropertyR.SurgerySphere.Blowup.isRegularLevel`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

namespace PropertyR.SurgerySphere.Blowup

open ThinPosition

variable {K : Knot} {S : SurgerySphere K}

/-- Where a function is regular on the planar piece, so is its pullback to the blown-up domain. -/
theorem fderiv_comp_toSphere_ne_zero (B : S.Blowup) {Φ : SphereThree → ℝ} {z : ℂ}
    (hz : z ∈ interior B.domain) {x : S.domain} (hx : S.param x = B.toSphere z)
    (hΦ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) Φ (B.toSphere z))
    (hreg : ¬ IsCriticalPoint (𝓡 2) (fun x => Φ (S.param x)) x) :
    fderiv ℝ (fun w => Φ (B.toSphere w)) z ≠ 0 := by
  have : Nonempty SphereThree := ⟨toSphereThree 0⟩
  obtain ⟨U, f, hU, hdU, hf, hfs, hfi⟩ := B.exists_immersion
  have hzU : z ∈ U := hdU (interior_subset hz)
  have hfz : f z = B.toSphere z := hf (interior_subset hz)
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) f z :=
    (hfs.contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  set P : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → SphereThree := fun y =>
    invFunOn S.map (coreCircle S.tube)ᶜ (S.collar (y, 0))
  have hPs : ContMDiffAt (𝓡 2) (𝓡 3) ∞ P x.1 :=
    contMDiffAt_subtype_iff.1 (S.contMDiff_param x)
  have hPd := hPs.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hPx : P x.1 = B.toSphere z := hx
  have hd := S.collar_isLocalDiffeomorph (x.1, (0 : ℝ))
  set σ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w =>
    (hd.localInverse (S.map (f w))).1
  have hmapz : S.map (f z) = S.collar (x.1, 0) := by rw [hfz, ← hx, S.map_param]
  have hcore : f z ∉ coreCircle S.tube := hfz ▸ (B.mapsTo_planar hz).1
  have hσd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) σ z := by
    refine (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))).comp z
      (MDifferentiableAt.comp (g := hd.localInverse) (I' := 𝓡 3) z ?_
      (((S.isLocalDiffeomorphAt_map hcore).mdifferentiableAt (by simp)).comp z hfd))
    show MDifferentiableAt _ _ hd.localInverse (S.map (f z))
    rw [hmapz]
    exact hd.localInverse_mdifferentiableAt (by simp)
  have hσz : σ z = x.1 := by
    simp only [σ, hmapz, hd.localInverse_left_inv hd.localInverse_mem_target]
  have hev : f =ᶠ[𝓝 z] P ∘ σ := by
    have hsrc : ∀ᶠ w in 𝓝 z, S.map (f w) ∈ hd.localInverse.source :=
      (((S.isLocalDiffeomorphAt_map hcore).contMDiffAt.continuousAt.comp
        hfd.continuousAt).eventually_mem (hd.localInverse.open_source.mem_nhds
          (show S.map (f z) ∈ _ from hmapz ▸ hd.localInverse_mem_source)))
    filter_upwards [isOpen_interior.mem_nhds hz, hsrc] with w hw hws
    obtain ⟨hwc, y, hy⟩ := B.mapsTo_planar hw
    rw [← hf (interior_subset hw)] at hwc hy
    have hy' : hd.localInverse (S.map (f w)) = (y, 0) :=
      S.collar_isOpenEmbedding.injective ((hd.localInverse_right_inv hws).trans hy.symm)
    show f w = invFunOn S.map _ (S.collar ((hd.localInverse (S.map (f w))).1, 0))
    rw [hy']
    exact ((congrArg (invFunOn S.map _) hy).trans (S.injOn_map.leftInvOn_invFunOn hwc)).symm
  have hPσ : MDifferentiableAt (𝓡 2) (𝓡 3) P (σ z) := hσz ▸ hPd
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ z) := by
    have h := hfi z hzU
    rw [hev.mfderiv_eq, mfderiv_comp z hPσ hσd] at h
    exact Injective.of_comp h
  have hsurj : Surjective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ z) := by
    let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ z
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hinj
  intro h0
  refine hreg ⟨?_, ?_⟩
  · exact MDifferentiableAt.comp (g := Φ) x (hx ▸ hΦ)
      (S.contMDiff_param.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
  have hΦP : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (Φ ∘ P) (σ z) :=
    MDifferentiableAt.comp (σ z) (by rwa [hσz, hPx]) hPσ
  have hG : (fun w => Φ (B.toSphere w)) =ᶠ[𝓝 z] (Φ ∘ P) ∘ σ := by
    filter_upwards [hev, isOpen_interior.mem_nhds hz] with w hw hwi
    rw [← hf (interior_subset hwi), hw]
    rfl
  have hzero : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (Φ ∘ P) (σ z) = 0 := by
    ext v
    obtain ⟨u, rfl⟩ := hsurj v
    have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ((Φ ∘ P) ∘ σ) z = 0 := by
      rw [← hG.mfderiv_eq, mfderiv_eq_fderiv]
      exact h0
    rw [mfderiv_comp z hΦP hσd] at h
    exact DFunLike.congr_fun h u
  rw [hσz] at hzero hΦP
  show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((Φ ∘ P) ∘ Subtype.val) x = 0
  rw [mfderiv_comp x hΦP (contMDiff_subtype_val.mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)), hzero]
  exact ContinuousLinearMap.zero_comp _

/-- A level regular for the knot and the planar piece is regular on the blown-up domain. -/
theorem isRegularLevel (B : S.Blowup) {r : ℝ}
    (hK : ∀ t, height K t = r → deriv (height K) t ≠ 0)
    (hreg : ∀ z ∈ interior B.domain, (B.toSphere z).1 3 = r →
      fderiv ℝ (fun w => (B.toSphere w).1 3) z ≠ 0) :
    IsRegularLevel B.domain fun z => (B.toSphere z).1 3 - r := by
  refine isRegularLevel_of_levelCoordinate B.isCompact_domain
    ((contMDiff_sphereHeight.continuous.comp_continuousOn B.continuousOn_toSphere).sub
      continuousOn_const) fun z hz h0 => ?_
  obtain ⟨U, f, hU, hdU, hf, hfs, -⟩ := B.exists_immersion
  by_cases hzi : z ∈ interior B.domain
  · refine isLevelCoordinateAt_of_fderiv_ne_zero hzi ?_ ?_
    · refine (ContMDiffAt.contDiffAt ?_).sub contDiffAt_const
      refine ((contMDiff_sphereHeight _).comp z
        (hfs.contMDiffAt (hU.mem_nhds (hdU hz)))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_interior.mem_nhds hzi] with w hw
      rw [Function.comp_apply, hf (interior_subset hw)]
    · rw [fderiv_sub_const]
      exact hreg z hzi (sub_eq_zero.1 h0)
  · have hzf : z ∈ frontier B.domain := ⟨subset_closure hz, hzi⟩
    rw [B.frontier_eq, mem_iUnion₂] at hzf
    obtain ⟨u, hu, c, rfl⟩ := hzf
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
    set g : ℂ → ℝ := fun w => tubeHeight S.tube (w.re, w.im • (u : ℂ)) - r
    have hth := contDiff_tubeHeight S.seifert.1.isLocalDiffeomorph.contMDiff
    have hg : ContDiffAt ℝ ∞ g θ := by
      refine ((hth.comp ?_).sub contDiff_const).contDiffAt
      exact (Complex.reCLM.contDiff).prodMk (Complex.imCLM.contDiff.smul contDiff_const)
    have hgrim : ∀ a b : ℝ, b ∈ Ico (0 : ℝ) 1 →
        (B.toSphere (B.rim u (Circle.exp a, b))).1 3 - r = g ⟨a, b⟩ := fun a b hb => by
      rw [B.toSphere_rim u hu _ b hb, ← Complex.real_smul]
      rfl
    have hd1 : fderiv ℝ g θ 1 ≠ 0 := by
      have h : HasDerivAt (fun s : ℝ => g s) (fderiv ℝ g θ 1) θ := by
        exact ((hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
          Complex.ofRealCLM.hasDerivAt).congr_deriv (by simp)
      have e : (fun s : ℝ => g s) = fun s => tubeHeight S.tube (s, 0) - r :=
        funext fun s => by simp [g]
      rw [e] at h
      rw [← h.deriv, deriv_sub_const]
      intro hcr
      obtain ⟨t, ht, hte⟩ := S.tubeHeight_core_mem_critical hcr
      have hg0 : g θ = 0 := (hgrim θ 0 (by norm_num)).symm.trans h0
      exact hK t (hte.trans (sub_eq_zero.1 (by simpa [g] using hg0))) ht.2
    set J : Set ℂ := Ioo (θ - 1) (θ + 1) ×ℂ Ioo (-1 : ℝ) 1
    have hmem : ∀ w ∈ J, (Circle.exp w.re, w.im) ∈ (univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1 :=
      fun w hw => ⟨mem_univ _, hw.2⟩
    have hc : ContinuousOn (fun w : ℂ => B.rim u (Circle.exp w.re, w.im)) J := by
      have h : ContinuousOn (B.rim u) (univ ×ˢ Ioo (-1 : ℝ) 1) :=
        continuousOn_iff_continuous_domRestrict.2 (B.rim_isOpenEmbedding u hu).continuous
      exact h.comp (f := fun w : ℂ => (Circle.exp w.re, w.im)) (by fun_prop) hmem
    have hi : InjOn (fun w : ℂ => B.rim u (Circle.exp w.re, w.im)) J := fun a ha b hb e => by
      have e' := congrArg Subtype.val ((B.rim_isOpenEmbedding u hu).injective
        (a₁ := ⟨_, hmem a ha⟩) (a₂ := ⟨_, hmem b hb⟩) e)
      exact Complex.ext (eq_of_exp_eq_exp (by
        have := Real.pi_gt_three
        rw [abs_lt]
        constructor <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]) (congrArg Prod.fst e'))
        (congrArg Prod.snd e' :)
    simpa using isLevelCoordinateAt_of_stripChart (G := fun z => (B.toSphere z).1 3 - r)
      (g := g) (θ := θ) (isOpen_Ioo.reProdIm isOpen_Ioo) hc hi
      (fun w hw => B.rim_mem_iff u hu _ _ hw.2)
      (fun w hw hw0 => hgrim w.re w.im ⟨hw0, hw.2.2⟩)
      (by simp [Complex.mem_reProdIm]) hg hd1

end PropertyR.SurgerySphere.Blowup

end Canon
