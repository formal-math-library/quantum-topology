import Canon.Other.Proofs.Lemmas.Analysis.CriticalBand
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.CoreHeight
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Exclusion
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Extrema
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.GoodLevelExists
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.RegularPair
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Copies.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Copies.Regular

/-!
# A thin knot has a good level

A minimal reducing sphere of a thin knot other than the unknot is put in position. Between a
minimum of the height on the knot and a maximum directly above it some parallel copy has a good
level: just above the minimum there is no high disc and just below the maximum no low one, and a
low and a high disc at one level would give a thinner knot.

## Main results

* `Canon.PropertyR.SurgerySphere.exists_isMinimal_goodLevel`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

open ThinPosition

variable {K : Knot}

/-- A regular level of a copy is regular for the height on the knot. -/
private theorem deriv_height_ne_zero {S : SurgerySphere K} {C : S.ParallelCopies} {t r : ℝ}
    (h : C.IsRegular t r) (u : ℝ) (hu : ThinPosition.height K u = r) :
    deriv (ThinPosition.height K) u ≠ 0 := fun h0 => by
  obtain ⟨s, hs, hse⟩ := exists_mem_critical h0
  exact h.2 ⟨s, hs, hse.trans hu⟩

/-- A regular level of a copy is regular for the height on its blown-up domain. -/
private theorem fderiv_height_copy_ne_zero {S : SurgerySphere K} (C : S.ParallelCopies)
    (B : S.Blowup) {t r : ℝ} (h : C.IsRegular t r) (z : ℂ) (hz : z ∈ interior B.domain)
    (hzr : (C.push t (B.toSphere z)).1 3 = r) :
    fderiv ℝ (fun w => (C.push t (B.toSphere w)).1 3) z ≠ 0 := by
  obtain ⟨x, hx⟩ : B.toSphere z ∈ range S.param := S.range_param.symm.subset (B.mapsTo_planar hz)
  have hp : B.toSphere z ∉ coreCircle S.tube := hx ▸ S.param_notMem x
  refine B.fderiv_comp_toSphere_ne_zero (Φ := fun p => (C.push t p).1 3) hz hx ?_ ?_
  · exact ((contMDiff_sphereHeight.contMDiffAt.comp (B.toSphere z)
      ((C.contMDiffAt_push (q := (t, B.toSphere z)) hp).comp (B.toSphere z)
        (f := fun q => (t, q)) (contMDiffAt_const.prodMk contMDiffAt_id)))).mdifferentiableAt
      (by simp)
  · exact fun hc => h.1 x hc (by rw [← hzr]; exact congrArg (fun p => (C.push t p).1 3) hx)

/-- A regular level of a copy avoids the critical points of the height on its piece. -/
private theorem not_isCriticalPoint_copy {S : SurgerySphere K} (C : S.ParallelCopies) {t r : ℝ}
    (h : C.IsRegular t r) (x : (C.copy t).domain) (hx : (C.copy t).paramHeight x = r) :
    ¬ IsCriticalPoint (𝓡 2) (C.copy t).paramHeight x := by
  have key : ∀ (U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (hU : U = S.domain) (f : U → ℝ), (∀ y : U, f y = C.family t ⟨y.1, hU.le y.2⟩) →
      ∀ y, f y = r → ¬ IsCriticalPoint (𝓡 2) f y := by
    rintro _ rfl f hf y hy hc
    obtain rfl : f = C.family t := funext hf
    exact h.1 y hc hy
  exact key _ (C.domain_copy t) _ (fun y => by
    show ((C.copy t).param y).1 3 = _
    rw [C.param_copy t y]
    rfl) x hx

/-- A thin knot other than the unknot has, for each minimal reducing sphere, a minimal one with a
good level. -/
theorem exists_isMinimal_goodLevel (hK : IsThin K) (hunk : ¬IsUnknotInSphere K.1.sphereImage)
    (S₀ : SurgerySphere K) (hmin : S₀.IsMinimal) :
    ∃ S : SurgerySphere K, S.IsMinimal ∧ Nonempty S.GoodLevel := by
  obtain ⟨S, hpos, hmarks, hred⟩ := S₀.exists_isInPosition hK.generic
  have hS : S.IsMinimal :=
    ⟨hred hmin.1, fun T hT => (congrArg Finset.card hmarks).trans_le (hmin.2 T hT)⟩
  obtain ⟨C⟩ := hpos.exists_parallelCopies
  obtain ⟨B⟩ := S.exists_blowup hS.1.marks_nonempty
  obtain ⟨η₁, hη₁, hdisj'⟩ := C.exists_disjoint
  obtain ⟨η₂, hη₂, hmove'⟩ := C.exists_eventually_isRegular hpos
  set η₀ := min η₁ η₂
  have hη₀ : 0 < η₀ := lt_min hη₁ hη₂
  have hdisj : ∀ t ∈ Icc 0 η₀, ∀ t' ∈ Icc 0 η₀, t ≠ t' →
      Disjoint (C.copy t).planar (C.copy t').planar := fun t ht t' ht' =>
    hdisj' t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ t' ⟨ht'.1, ht'.2.trans (min_le_left _ _)⟩
  have hmove : ∀ t ∈ Icc 0 η₀, ∀ r, C.IsRegular t r → ∀ᶠ t' in 𝓝 t, C.IsRegular t' r :=
    fun t ht => hmove' t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hlowD : ∀ t r, C.IsRegular t r → ∀ P,
      IsLowDisc B.domain (fun z => (C.push t (B.toSphere z)).1 3 - r) P →
      ∃ D : LevelDisc K r, D.IsLow ∧ D.disc ⊆ (C.copy t).planar ∪ K.1.sphereImage :=
    fun t r h P hP => (C.blowup B t).exists_levelDisc_isLow (deriv_height_ne_zero h)
      (fderiv_height_copy_ne_zero C B h) hP
  have hhighD : ∀ t r, C.IsRegular t r → ∀ P,
      IsLowDisc B.domain (fun z => r - (C.push t (B.toSphere z)).1 3) P →
      ∃ D : LevelDisc K r, D.IsHigh ∧ D.disc ⊆ (C.copy t).planar ∪ K.1.sphereImage :=
    fun t r h P hP => (C.blowup B t).exists_levelDisc_isHigh (deriv_height_ne_zero h)
      (fderiv_height_copy_ne_zero C B h) hP
  have hgood : ∀ t r, C.IsRegular t r → r ∈ Ioo (-1) 1 →
      (∃ θ, tubeHeight S.tube (θ, 0) = r) →
      (∀ P, ¬IsLowDisc B.domain (fun z => (C.push t (B.toSphere z)).1 3 - r) P) →
      (∀ P, ¬IsLowDisc B.domain (fun z => r - (C.push t (B.toSphere z)).1 3) P) →
      Nonempty (C.copy t).GoodLevel := fun t r h hr hmeet hl hh =>
    Exists.nonempty <| (C.copy t).exists_goodLevel (C.blowup B t) hr hmeet
      (fun θ hθ h0 => h.2 (hθ ▸ S.tubeHeight_core_mem_critical h0))
      (not_isCriticalPoint_copy C h)
      ((C.blowup B t).isRegularLevel (deriv_height_ne_zero h)
        (fderiv_height_copy_ne_zero C B h)) hl hh
  set crit : Finset ℝ := (hpos.finite_critical.image S.paramHeight).toFinset
  have hcritI : ∀ r, r ∉ crit → r ∉ ThinPosition.height K '' critical K → C.IsRegular 0 r :=
    fun r hr hrK => ⟨fun x hx e => hr (by
      rw [C.family_zero] at hx e
      simp only [crit, Finite.mem_toFinset]
      exact ⟨x, hx, e⟩), hrK⟩
  set g := fun s => tubeHeight S.tube (s, 0)
  have hg : ContDiff ℝ ∞ g := S.contDiff_tubeHeight_core
  obtain ⟨smin, smax, hd₁, hdd₁, hd₂, hdd₂, hlt, hgap⟩ :=
    (S.hasSimpleCriticalPoints_tubeHeight_core hK.generic).exists_minimum_below_maximum hg
      (by positivity : 0 < 2 * Real.pi) S.periodic_tubeHeight_core
  set a := g smin
  set b := g smax
  have hpole : ∀ θ, (S.tube (Circle.exp θ, 0)).1 3 ^ 2 ≠ 1 := fun θ =>
    (S.finite_critical_core hK.generic).1 _
  have habs : ∀ θ, g θ ∈ Ioo (-1 : ℝ) 1 := fun θ => by
    have h₁ : |g θ| ≤ 1 := ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le _ _)).trans_eq (norm_eq_of_mem_sphere _)
    rcases abs_le.1 h₁ with ⟨h₂, h₃⟩
    exact ⟨h₂.lt_of_ne fun e => hpole θ (by show g θ ^ 2 = 1; rw [← e]; norm_num),
      h₃.lt_of_ne fun e => hpole θ (by show g θ ^ 2 = 1; rw [e]; norm_num)⟩
  have hmeet : ∀ r ∈ Ioo a b, ∃ θ, g θ = r := fun r hr => by
    rcases le_total smin smax with h | h
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Ioo h hg.continuous.continuousOn hr
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Ioo' h hg.continuous.continuousOn hr
      exact ⟨θ, hθ⟩
  have hbad : (ThinPosition.height K '' critical K).Finite := hK.generic.finite_critical.image _
  have hfree : ∀ r ∈ Ioo a b, r ∉ ThinPosition.height K '' critical K := by
    rintro _ hr ⟨s, hs, rfl⟩
    obtain ⟨θ, hθ, hθe⟩ := S.exists_critical_tubeHeight_core hs.2
    exact hgap θ hθ (hθe.symm ▸ hr)
  have ha : a ∈ ThinPosition.height K '' critical K := S.tubeHeight_core_mem_critical hd₁
  have hb : b ∈ ThinPosition.height K '' critical K := S.tubeHeight_core_mem_critical hd₂
  have hband₁ : ∀ r ∈ Ioo a b, r ∈ Ioo (-1 : ℝ) 1 := fun r hr =>
    ⟨(habs smin).1.trans hr.1, hr.2.trans (habs smax).2⟩
  set F : ℝ → ℂ → ℝ := fun t z => (C.push t (B.toSphere z)).1 3
  set R : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 η₀ ∧ p.2 ∈ Ioo a b ∧ C.IsRegular p.1 p.2}
  have hF : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (univ ×ˢ B.domain) :=
    (((PiLp.continuous_apply 2 _ (3 : Fin 4)).comp continuous_subtype_val).comp
      C.continuous_push).comp_continuousOn (continuousOn_fst.prodMk
        (B.continuousOn_toSphere.comp continuousOn_snd fun p hp => hp.2))
  have hfr : ∀ t, ∀ z ∈ frontier B.domain, F t z = F 0 z := fun t z hz => by
    obtain ⟨u, hu, z', rfl⟩ : ∃ u ∈ S.marks, z ∈ range fun z' => B.rim u (z', 0) := by
      simpa using B.frontier_eq.subset hz
    have he : B.toSphere (B.rim u (z', 0)) ∈ K.1.sphereImage := by
      rw [B.toSphere_rim u hu z' 0 ⟨le_rfl, one_pos⟩, Complex.ofReal_zero, zero_mul]
      exact S.coreCircle_tube.subset ⟨z', rfl⟩
    simp only [F, C.push_of_mem (S.coreCircle_tube.symm.subset he)]
  -- the levels next to the two extrema
  have hplanar0 : (C.copy 0).planar = S.planar := by
    rw [C.planar_copy 0, funext C.push_zero, image_id']
  have hsub : ∀ {r : ℝ} {D D' : LevelDisc K r} {A A' : Set SphereThree},
      D.disc ⊆ A ∪ K.1.sphereImage → D'.disc ⊆ A' ∪ K.1.sphereImage → Disjoint A A' →
      D.disc ∩ D'.disc ⊆ K.1.sphereImage := fun hA hA' hAA x hx => by
    rcases hA hx.1 with h₁ | h₁
    · exact (hA' hx.2).resolve_left fun h₂ => disjoint_left.1 hAA h₁ h₂
    · exact h₁
  have hregnear : ∀ x : ℝ, ∀ᶠ r in 𝓝[≠] x,
      r ∉ crit ∧ r ∉ ThinPosition.height K '' critical K := fun x =>
    Eventually.mono (nhdsNE_le_cofinite x (crit.finite_toSet.union hbad).compl_mem_cofinite)
      fun r hr => not_or.1 hr
  obtain ⟨r₁, hr₁, ⟨hr₁C, hr₁K⟩, D₁, hD₁, hD₁S⟩ :
      ∃ r₁ ∈ Ioo a b, (r₁ ∉ crit ∧ r₁ ∉ ThinPosition.height K '' critical K) ∧
        ∃ D : LevelDisc K r₁, D.IsLow ∧ Disjoint D.disc S.planar :=
    ((Eventually.and (Ioo_mem_nhdsGT hlt)
      (Eventually.and ((hregnear a).filter_mono (nhdsGT_le_nhdsNE a))
      (S.eventually_exists_lowDisc (hpole smin) hd₁ hdd₁)))).exists
  obtain ⟨r₂, hr₂, ⟨hr₂C, hr₂K⟩, D₂, hD₂, hD₂S⟩ :
      ∃ r₂ ∈ Ioo a b, (r₂ ∉ crit ∧ r₂ ∉ ThinPosition.height K '' critical K) ∧
        ∃ D : LevelDisc K r₂, D.IsHigh ∧ Disjoint D.disc S.planar :=
    ((Eventually.and (Ioo_mem_nhdsLT hlt)
      (Eventually.and ((hregnear b).filter_mono (nhdsLT_le_nhdsNE b))
      (S.eventually_exists_highDisc (hpole smax) hd₂ hdd₂)))).exists
  have h0 : (0 : ℝ) ∈ Icc 0 η₀ := left_mem_Icc.2 hη₀.le
  have h₁ : ∀ P, ¬IsLowDisc B.domain (fun z => r₁ - F 0 z) P := fun P hP => by
    obtain ⟨D, hD, hDs⟩ := hhighD 0 r₁ (hcritI _ hr₁C hr₁K) P hP
    refine hK.not_subset_sphereImage hunk hr₁K hD hD₁ fun x hx => ?_
    exact (hDs hx.1).resolve_left fun h => disjoint_left.1 hD₁S hx.2 (hplanar0 ▸ h)
  have h₂ : ∀ P, ¬IsLowDisc B.domain (fun z => F 0 z - r₂) P := fun P hP => by
    obtain ⟨D, hD, hDs⟩ := hlowD 0 r₂ (hcritI _ hr₂C hr₂K) P hP
    refine hK.not_subset_sphereImage hunk hr₂K hD₂ hD fun x hx => ?_
    exact (hDs hx.2).resolve_left fun h => disjoint_left.1 hD₂S hx.1 (hplanar0 ▸ h)
  -- the sweep
  have hnear : ∀ t r, (t, r) ∈ R → ∃ᶠ t' in 𝓝[≠] t, (t', r) ∈ R := by
    rintro t r ⟨ht, hr, hreg⟩
    have hne : (𝓝[Icc 0 η₀ \ {t}] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      rcases ht.2.lt_or_eq with h | h
      · refine closure_mono (fun x (hx : x ∈ Ioo t η₀) =>
          (⟨⟨ht.1.trans hx.1.le, hx.2.le⟩, hx.1.ne'⟩ : x ∈ Icc 0 η₀ \ {t})) ?_
        rw [closure_Ioo h.ne]
        exact left_mem_Icc.2 h.le
      · refine closure_mono (fun x (hx : x ∈ Ioo 0 t) =>
          (⟨⟨hx.1.le, hx.2.le.trans ht.2⟩, hx.2.ne⟩ : x ∈ Icc 0 η₀ \ {t})) ?_
        rw [closure_Ioo (h ▸ hη₀).ne]
        exact right_mem_Icc.2 ht.1
    have hev : ∀ᶠ t' in 𝓝[Icc 0 η₀ \ {t}] t, (t', r) ∈ R :=
      (Eventually.and (eventually_mem_nhdsWithin (a := t) (s := Icc 0 η₀ \ {t}))
        (nhdsWithin_le_nhds (hmove t ht r hreg))).mono fun t' h => ⟨h.1.1, hr, h.2⟩
    exact hev.frequently.filter_mono (nhdsWithin_mono _ fun x hx => hx.2)
  obtain ⟨⟨t, r⟩, ⟨ht, hr, hreg⟩, hlow, hhigh⟩ :=
    exists_regular_pair_without_side_disc (R := R) (F := F) (C := crit) (a := a) (b := b)
      (A := fun u : S.marks => B.hole u) (fun u => B.isPreconnected_hole u u.2)
      (by rw [B.compl_domain]; ext; simp) B.isCompact_domain.isClosed hF hfr
      (fun p hp => (C.blowup B p.1).isRegularLevel (deriv_height_ne_zero hp.2.2)
        (fderiv_height_copy_ne_zero C B hp.2.2)) hnear
      (fun t t' r hne ⟨ht, _, hreg⟩ ⟨ht', _, hreg'⟩ P Q hP hQ => by
        obtain ⟨D, hD, hDs⟩ := hlowD t r hreg P hP
        obtain ⟨D', hD', hDs'⟩ := hhighD t' r hreg' Q hQ
        exact hK.not_subset_sphereImage hunk hreg.2 hD' hD
          (hsub hDs' hDs (hdisj t' ht' t ht hne.symm)))
      (fun r hr hrC => ⟨h0, hr, hcritI r hrC (hfree r hr)⟩)
      (fun c hc hcI => by
        obtain ⟨x, hx, rfl⟩ :
            ∃ x, IsCriticalPoint (𝓡 2) S.paramHeight x ∧ S.paramHeight x = c := by
          simpa [crit] using hc
        obtain ⟨ε, η, hε, ⟨hη, hηη⟩, hR₀, hRt, r', hr', hbeyond⟩ :=
          C.exists_band hK.generic hpos hx hη₀
        set c := S.paramHeight x
        have hend : ∀ x ∈ ThinPosition.height K '' critical K, x ≠ c →
            x ∉ Icc (c - ε) (c + ε) := fun x hx hne hI => (hR₀ x hI hne).2 hx
        have hIoo : ∀ s ∈ Icc (c - ε) (c + ε), s ∈ Ioo a b := fun s hs =>
          ⟨lt_of_not_ge fun h => hend a ha hcI.1.ne
              ⟨by linarith [hs.1], by linarith [hcI.1]⟩,
            lt_of_not_ge fun h => hend b hb hcI.2.ne'
              ⟨by linarith [hcI.2], by linarith [hs.2]⟩⟩
        refine ⟨ε, η, hε, hη.le, fun s hs hne => ⟨h0, hIoo s hs, hR₀ s hs hne⟩,
          fun t ht => ⟨⟨⟨ht.1, ht.2.trans hηη⟩, hIoo _ ⟨le_rfl, by linarith⟩, (hRt t ht).1⟩,
            ⟨⟨ht.1, ht.2.trans hηη⟩, hIoo _ ⟨by linarith, le_rfl⟩, (hRt t ht).2⟩⟩, r', hr', ?_⟩
        exact hbeyond.imp
          (fun h => ⟨h.1, fun s hs =>
            ⟨⟨hη.le, hηη⟩, hIoo s ⟨hr'.1.le.trans hs.1, hs.2⟩, h.2 s hs⟩⟩)
          fun h => ⟨h.1, fun s hs =>
            ⟨⟨hη.le, hηη⟩, hIoo s ⟨hs.1, hs.2.trans hr'.2.le⟩, h.2 s hs⟩⟩)
      hr₁ hr₂ ⟨h0, hr₁, hcritI _ hr₁C hr₁K⟩ ⟨h0, hr₂, hcritI _ hr₂C hr₂K⟩ h₁ h₂
  obtain ⟨θ, hθ⟩ := hmeet r hr
  exact ⟨C.copy t, C.isMinimal_copy hS t, hgood t r hreg (hband₁ r hr) ⟨θ, hθ⟩ hlow hhigh⟩

end Canon.PropertyR.SurgerySphere

end
