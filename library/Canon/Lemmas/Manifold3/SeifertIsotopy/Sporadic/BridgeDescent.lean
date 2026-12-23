/-
A low and a high stretch next to each other become one falling stretch.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnedStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FallingStretch

/-!
# A minimum and a maximum cancelled along a path

A knot falls through a slab, dips below it, rises through it, turns above it and falls through it
again. When the two turns have pairs of bridges, both are moved into the slab, where their feet run
along two curves of the level. If the path of these curves deforms off the knot, the middle crossing
apart, to
an embedded path with the same germs, then the three passes become one falling stretch and the
knot is thinner.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pairWidth_lt_of_bridge_homotopy`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Between two points of one value with smaller values between there is a local minimum. -/
theorem exists_isLocalMin_of_lt {f : ℝ → ℝ} (hf : Continuous f) {A B : ℝ} (hAB : A < B)
    (hfA : f A = f B) (hlt : ∀ u ∈ Ioo A B, f u < f A) :
    ∃ u ∈ Ioo A B, f u < f A ∧ IsLocalMin f u := by
  have hmid : (A + B) / 2 ∈ Ioo A B := ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hAB.le) hf.continuousOn
  have hu' : f u < f A := (humin (Ioo_subset_Icc_self hmid)).trans_lt (hlt _ hmid)
  have hI : u ∈ Ioo A B :=
    ⟨hu.1.lt_of_ne fun he => hu'.ne (he ▸ rfl), hu.2.lt_of_ne fun he => hu'.ne (he ▸ hfA.symm)⟩
  exact ⟨u, hI, hu', humin.isLocalMin (Icc_mem_nhds hI.1 hI.2)⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

/-- **A low and a high stretch are cancelled along a homotopy of their feet.** The knot falls
through the slab on `[A₀, A₁]` and `[B₂, B₃]`, rises on `[B₁, A₂]`, and has pairs of bridges along
`W` and `W'`. The path of these two curves deforms in the level, off the knot save the middle
crossing, to the embedded path `D` with the germs of the first curve at the start and of the second
at the finish. -/
theorem exists_pairWidth_lt_of_bridge_homotopy
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘ : IsKnotFlow h γ Θ c d) (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hext : HasFiniteExtrema (h ∘ γ)) (hreg : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) ≠ 0)
    {A₀ A₁ B₁ A₂ B₂ B₃ ζ : ℝ} {W W' : ℝ → M}
    (hP : IsTurnPair h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ W W')
    (hc : c ≤ t₀) (ht : t₀ < t₁) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hA : A₀ < A₁) (hBA : B₁ < A₂) (hB : B₂ < B₃) (hwin : B₃ ≤ A₀ + 1)
    (hfall : ∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ) u < 0) (hA₀ : h (γ A₀) = t₁)
    (hrise : ∀ u ∈ Icc B₁ A₂, 0 < deriv (h ∘ γ) u)
    (hfall' : ∀ u ∈ Icc B₂ B₃, deriv (h ∘ γ) u < 0) (hB₃ : h (γ B₃) = t₀)
    (hζ : 0 < ζ) {D : ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D) (hDt : ∀ r, h (D r) = T)
    (hD' : ∀ r, curveVelocity D r ≠ 0) (hDinj : InjOn D (Icc (-1) 3))
    (hDoff : ∀ r ∈ Ioo (-1 : ℝ) 3, D r ∉ range γ)
    (hDl : ∀ r ∈ Icc (-1 : ℝ) (-1 + ζ), D r = W r)
    (hDr : ∀ r ∈ Icc (1 - ζ) 1, D (2 + r) = W' r)
    {H : ℝ × ℝ → M} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc (-1) 3))
    (hHt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (H p) = T)
    (hHl : ∀ r ∈ Icc (-1 : ℝ) 1, H (0, r) = W r)
    (hHr : ∀ r ∈ Icc (-1 : ℝ) 1, H (0, 2 + r) = W' r)
    (hH1 : ∀ r ∈ Icc (-1 : ℝ) 3, H (1, r) = D r)
    (hHend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 3, r ≤ -1 + ζ ∨ 3 - ζ ≤ r → H (s, r) = D r)
    (hHoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3,
      H (s, r) ∈ range γ → H (s, r) = levelProj h Θ T (γ B₁)) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      HasFiniteExtrema (h ∘ f ∘ γ) ∧ pairWidth (h ∘ f ∘ γ) < pairWidth (h ∘ γ) ∧
      ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ s)) ≠ 0 := by
  classical
  obtain ⟨-, hAB₁, hAB₂, ⟨hA₁t, hB₁t⟩, ⟨hA₂t, hB₂t⟩, hbelow, habove, -, -, -, -, hWl, -, -,
    hWr', -, -⟩ := id hP
  have hγc := hγ.continuous
  have hgh : Continuous (h ∘ γ) := hh.continuous.comp hγc
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  have hcd : Icc t₀ t₁ ⊆ Icc c d := Icc_subset_Icc hc hd
  obtain ⟨f, ν, p, m, a₁, q, p', b₁, m', q', hf, ⟨hA₀p, hpA, hpm, hma, haq, hBq, hqp, hpA', hpb,
    hbm, hmq, hBq', hqB⟩, hfix, hheight, ⟨hneg, hpos, hneg', hpa, hqb⟩, ⟨hνs, hνmono, hνmem, hνl,
    hνr, hνm, hνm', hνa, hνb⟩, hX⟩ :=
    exists_turned_stretch hh.continuous hγc hper hΘ (hfin T hTI) hP hc ht hd hT hA
      hBA hB hwin hfall hA₀.le hrise hfall' hB₃.ge (lt_min hζ one_pos)
  set O := Ioo A₀ B₃
  have hOw : O ⊆ Ioo A₀ (A₀ + 1) := Ioo_subset_Ioo le_rfl hwin
  set φ : ℝ → ℝ := fun u => h (f (γ u)) - T
  have hφs : ContDiff ℝ ∞ φ :=
    ((hh.comp (f.contMDiff.comp hγ)).contDiff).sub contDiff_const
  have hdφ : ∀ u, deriv φ u = deriv (fun r => h (f (γ r))) u := fun u => deriv_sub_const _
  set δ := (t₁ - t₀) / 2
  have hB' : IsBandFlow h Θ T δ :=
    hΘ.isBandFlow (by simp only [δ]; linarith) (by simp only [δ]; linarith)
      (by simp only [δ]; linarith)
  have hφδ : ∀ u ∈ O, |φ u| < δ := fun u hu => by
    rw [abs_lt]
    obtain ⟨h1, h2⟩ := hheight u hu
    constructor <;> simp only [φ, δ] <;> linarith
  -- the middle pass
  obtain ⟨a', haI, hνa'⟩ : ∃ a' ∈ Ioo a₁ q, ν a' < -1 + min ζ 1 := by
    obtain ⟨r, hr1, hr2⟩ := ((hνs.continuous.continuousAt.eventually
      (gt_mem_nhds hνa.2)).filter_mono (nhdsWithin_le_nhds (s := Ioi a₁))).and
      (Ioo_mem_nhdsGT haq) |>.exists
    exact ⟨r, hr2, hr1⟩
  obtain ⟨b', hbI, hνb'⟩ : ∃ b' ∈ Ioo p' b₁, 3 - min ζ 1 < ν b' := by
    obtain ⟨r, hr1, hr2⟩ := ((hνs.continuous.continuousAt.eventually
      (lt_mem_nhds hνb.1)).filter_mono (nhdsWithin_le_nhds (s := Iio b₁))).and
      (Ioo_mem_nhdsLT hpb) |>.exists
    exact ⟨r, hr2, hr1⟩
  set a₂ := (a₁ + a') / 2
  set b₂ := (b' + b₁) / 2
  have ha₂ : a₁ < a₂ ∧ a₂ < a' := ⟨by simp only [a₂]; linarith [haI.1],
    by simp only [a₂]; linarith [haI.1]⟩
  have hb₂ : b' < b₂ ∧ b₂ < b₁ := ⟨by simp only [b₂]; linarith [hbI.2],
    by simp only [b₂]; linarith [hbI.2]⟩
  have hmid' : m < a₂ ∧ a₂ < q ∧ p' < b₂ ∧ b₂ < m' :=
    ⟨hma.trans ha₂.1, ha₂.2.trans haI.2, hbI.1.trans hb₂.1, hb₂.2.trans hbm⟩
  obtain ⟨hma₂, ha₂q, hpb₂, hb₂m⟩ := hmid'
  have hIO : Icc a₂ b₂ ⊆ O := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsm : StrictMonoOn φ (Icc m m') := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hφs.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hdφ u ▸ hpos u hu
  have han : AntitoneOn φ (Icc p m) := (strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hφs.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hdφ u ▸ hneg u ⟨hA₀p.trans hu.1, hu.2⟩).antitoneOn
  have han' : AntitoneOn φ (Icc m' q') := (strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hφs.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hdφ u ▸ hneg' u ⟨hu.1, hu.2.trans hqB⟩).antitoneOn
  set X : ℝ → M := fun u => levelProj h Θ T (f (γ u))
  have hXs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ X :=
    (hΘ.smooth.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)).comp
      (f.contMDiff.comp hγ)
  have hXt : ∀ u ∈ O, h (X u) = T := fun u hu =>
    hΘ.height_levelProj hTI (hcd (Ioo_subset_Icc_self (hheight u hu)))
  have hbase : ∀ u ∈ O, (f ∘ γ) u = Θ (φ u) (X u) := fun u _ => by
    simp only [φ, X, comp_apply]
    rw [levelProj, ← hΘ.map_add, sub_add_sub_cancel, sub_self, hΘ.map_zero]
  have hXH : ∀ u ∈ O, X u = H (0, ν u) := fun u hu => by
    rcases le_total (ν u) 1 with h1 | h1
    · exact ((hX u hu).1 h1).trans (hHl _ ⟨(hνmem u).1, h1⟩).symm
    · rw [show ν u = 2 + (ν u - 2) by ring, hHr _ ⟨by linarith, by linarith [(hνmem u).2]⟩]
      exact (hX u hu).2 h1
  -- one crossing for each pass
  have hI₁ : ∀ u ∈ Icc B₁ A₂, h (γ u) ∈ Icc t₀ t₁ := fun u hu => by
    have hst := (strictMonoOn_of_deriv_pos (convex_Icc B₁ A₂) hgh.continuousOn fun r hr =>
      hrise r (interior_subset hr)).monotoneOn
    refine ⟨?_, ?_⟩
    · rw [← hB₁t]
      exact hst (left_mem_Icc.2 hBA.le) hu hu.1
    · rw [← hA₂t]
      exact hst hu (right_mem_Icc.2 hBA.le) hu.2
  have hfoot₁ : ∀ u ∈ Icc B₁ A₂, levelProj h Θ T (γ u) = levelProj h Θ T (γ B₁) := fun u hu =>
    hΘ.levelProj_eq_of_mem hh.continuous hγc (hfin T hTI) hTI (fun r hr => hcd (hI₁ r hr)) hu
      (left_mem_Icc.2 hBA.le)
  set P : Set M := (range γ ∩ h ⁻¹' {T}) \ {levelProj h Θ T (γ B₁)}
  have hP : IsClosed P := ((hfin T hTI).subset sdiff_subset).isClosed
  have hfeet : ∀ r ∈ Ico A₀ (A₀ + 1), r ∉ Icc a₂ b₂ → h ((f ∘ γ) r) - T ∈ φ '' Ioo a₂ b₂ →
      Θ (T - h ((f ∘ γ) r)) ((f ∘ γ) r) ∈ P := by
    intro r hr hr' ⟨u, hu, huv⟩
    have hlo : φ a₂ < φ u := hsm ⟨hma₂.le, by linarith⟩
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1
    have hhi : φ u < φ b₂ := hsm ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith, hb₂m.le⟩ hu.2
    have hφr : φ u = φ r := huv
    have hr₀ : r ∉ Ioo p q := fun hrI => by
      have := lt_of_antitoneOn_strictMonoOn han
        (hsm.mono (Icc_subset_Icc le_rfl (by linarith))) ⟨hma.le, ha₂.1⟩
        (show φ p ≤ φ a₁ by simp only [φ, hpa, le_refl])
        (show r ∈ Ico p a₂ from ⟨hrI.1.le, not_le.1 fun h' => hr' ⟨h', by linarith [hrI.2]⟩⟩)
      linarith
    have hr₁ : r ∉ Ioo p' q' := fun hrI => by
      have := lt_of_strictMonoOn_antitoneOn
        (hsm.mono (Icc_subset_Icc (show m ≤ b₂ by linarith) le_rfl)) han' ⟨hb₂.2, hbm.le⟩
        (show φ b₁ ≤ φ q' by simp only [φ, hqb, le_refl])
        (show r ∈ Ioc b₂ q' from ⟨not_le.1 fun h' => hr' ⟨by linarith [hrI.1], h'⟩, hrI.2.le⟩)
      linarith
    have hfr : f (γ r) = γ r := hfix r hr hr₀ hr₁
    have hv : h (γ r) ∈ Ioo t₀ t₁ := by
      have := hheight u (hIO (Ioo_subset_Icc_self hu))
      simp only [φ, hfr] at hφr
      rwa [show h (γ r) = h (f (γ u)) by linarith]
    show Θ (T - h (f (γ r))) (f (γ r)) ∈ P
    rw [hfr]
    have hmemI : h (γ r) ∈ Icc c d := hcd (Ioo_subset_Icc_self hv)
    refine ⟨⟨(hΘ.levelProj_mem_range_iff hTI hmemI).2 (mem_range_self r),
      hΘ.height_levelProj hTI hmemI⟩, fun hx => ?_⟩
    have hrI := hΘ.mem_pass_of_levelProj_eq hγi hgh (u₀ := A₀) (P := B₁) (Q := A₂)
      (by linarith) hBA.le (by linarith) hr (by
        rw [hB₁t, hA₂t, uIcc_of_le ht.le]
        exact Ioo_subset_Icc_self hv)
      (Or.inl (by linarith)) fun v hv' => hx.trans (hfoot₁ v hv').symm
    exact hr' ⟨by linarith [not_lt.1 fun h' => hr₀ ⟨by linarith [hrI.1], h'⟩],
      by linarith [not_lt.1 fun h' => hr₁ ⟨h', by linarith [hrI.2]⟩]⟩
  have hνopen : ∀ u ∈ Icc a₂ b₂, ν u ∈ Ioo (-1 : ℝ) 3 := fun u hu =>
    ⟨hνa.1.trans_le (hνmono (ha₂.1.le.trans hu.1)), (hνmono (hu.2.trans hb₂.2.le)).trans_lt hνb.2⟩
  have hgerm : ∀ u ∈ O, u ≤ a' ∨ b' ≤ u → (ν u ≤ -1 + ζ ∨ 3 - ζ ≤ ν u) ∧ D (ν u) = X u := by
    intro u hu h1
    rcases h1 with h1 | h1
    · have h2 : ν u < -1 + min ζ 1 := (hνmono h1).trans_lt hνa'
      have h3 : ν u ≤ -1 + ζ := by linarith [min_le_left ζ 1]
      refine ⟨Or.inl h3, ?_⟩
      rw [hDl _ ⟨(hνmem u).1, h3⟩]
      exact ((hX u hu).1 (by linarith [min_le_right ζ 1])).symm
    · have h2 : 3 - min ζ 1 < ν u := hνb'.trans_le (hνmono h1)
      have h3 : 3 - ζ ≤ ν u := by linarith [min_le_left ζ 1]
      refine ⟨Or.inr h3, ?_⟩
      rw [show X u = _ from (hX u hu).2 (by linarith [min_le_right ζ 1]),
        ← hDr (ν u - 2) ⟨by linarith, by linarith [(hνmem u).2]⟩, add_sub_cancel]
  have hK : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f ∘ γ) := f.contMDiff.comp hγ
  have hvel : ∀ s, curveVelocity (f ∘ γ) s ≠ 0 := fun s h0 => by
    refine hγ' s ((f.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (f.mdifferentiable (by simp) (γ s))
      (hγ.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  obtain ⟨g, hg, hgI, hgout⟩ := exists_isotopic_bridge_homotopy hh hΘ.smooth hB' hK
    (hper.comp f) (fun s r he => hγi s r (f.injective he)) hvel isOpen_Ioo
    hOw hIO (a' := a') (b' := b') ha₂.2 (by linarith [haI.2, hbI.1]) hb₂.1 hφs.contDiffOn
    hXs.contMDiffOn (fun u hu => (hφδ u hu).le) hXt hbase
    ((hsm.mono (Icc_subset_Icc hma₂.le hb₂m.le)).injOn)
    (fun u hu => (hdφ u ▸ hpos u ⟨hma₂.trans_le hu.1, hu.2.trans_lt hb₂m⟩).ne')
    hP hfeet
    (H := fun z => H (z.1, ν z.2))
    (hH.comp (continuous_fst.prodMk (hνs.continuous.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, hνmem z.2⟩)
    (fun z hz => hHt _ ⟨hz.1, hνmem z.2⟩)
    (fun z hz hzP => hzP.2 (hHoff z.1 hz.1 _ (hνopen z.2 hz.2) hzP.1.1))
    (fun u hu => (hXH u (hIO hu)).symm)
    (fun s hs u hu hu' => by
      obtain ⟨h1, h2⟩ := hgerm u (hIO hu) (by
        rcases le_or_gt u a' with h | h
        · exact Or.inl h
        · exact Or.inr (not_lt.1 fun h' => hu' ⟨h, h'⟩))
      show H (s, ν u) = X u
      rw [hHend s hs _ (hνmem u) h1, h2])
    ((hD.comp hνs.contMDiff).contMDiffOn.congr fun u _ => hH1 _ (hνmem u))
  have hbase' : ∀ u ∈ O, (f.trans g) (γ u) = Θ (φ u) (D (ν u)) := by
    intro u hu
    show g (f (γ u)) = _
    by_cases hI : u ∈ Icc a₂ b₂
    · rw [show g (f (γ u)) = _ from hgI u hI, hH1 _ (hνmem u)]
    · rw [show g (f (γ u)) = _ from hgout u (Ioo_subset_Ico_self (hOw hu)) hI, hbase u hu,
        (hgerm u hu (by
          rcases le_or_gt u a' with h | h
          · exact Or.inl h
          · exact Or.inr (le_trans hb₂.1.le
              (not_lt.1 fun h' => hI ⟨by linarith [ha₂.2], h'.le⟩)))).2]
  have hiso : Homeomorph.IsotopicThrough ⊤ (f.trans g).toHomeomorph 1 := by
    have h1 := hg.mul hf
    rw [mul_one] at h1
    exact h1
  -- the end passes
  have hoff : ∀ r ∈ Ico A₀ (A₀ + 1), r ∉ O → |h (γ r) - T| < δ →
      ∀ k ∈ Icc (-1 : ℝ) 3, Θ (T - h (γ r)) (γ r) ≠ D k := by
    intro r hr hrO hv k hk he
    obtain ⟨h1, h2⟩ := abs_lt.1 hv
    simp only [δ] at h1 h2
    have hvI : h (γ r) ∈ Ioo t₀ t₁ := ⟨by linarith, by linarith⟩
    have hB₃r : B₃ < r := by
      refine (not_lt.1 fun h => hrO ⟨hr.1.lt_of_ne fun he' => ?_, h⟩).lt_of_ne fun he' => ?_
      · rw [← he', hA₀] at hvI
        exact hvI.2.false
      · rw [← he', hB₃] at hvI
        exact hvI.1.false
    have hmemI : h (γ r) ∈ Icc c d := hcd (Ioo_subset_Icc_self hvI)
    have hfootr : levelProj h Θ T (γ r) = D k := he
    rcases hk.1.eq_or_lt with h1 | h1
    · have hst := (strictAntiOn_of_deriv_neg (convex_Icc A₀ A₁) hgh.continuousOn fun v hv =>
        hfall v (interior_subset hv)).antitoneOn
      have hx : ∀ v ∈ Icc A₀ A₁, levelProj h Θ T (γ r) = levelProj h Θ T (γ v) := fun v hv => by
        rw [hfootr, ← h1, hDl _ ⟨le_rfl, by linarith⟩, hWl]
        exact hΘ.levelProj_eq_of_mem hh.continuous hγc (hfin T hTI) hTI (fun u hu => hcd
          ⟨hA₁t ▸ hst hu (right_mem_Icc.2 hA.le) hu.2,
            hA₀ ▸ hst (left_mem_Icc.2 hA.le) hu hu.1⟩) (right_mem_Icc.2 hA.le) hv
      have := hΘ.mem_pass_of_levelProj_eq hγi hgh le_rfl hA.le (by linarith) hr
        (by rw [hA₀, hA₁t, uIcc_of_ge ht.le]; exact Ioo_subset_Icc_self hvI)
        (Or.inl (by linarith)) hx
      linarith [this.2]
    rcases hk.2.eq_or_lt with h3 | h3
    · have hst := (strictAntiOn_of_deriv_neg (convex_Icc B₂ B₃) hgh.continuousOn fun v hv =>
        hfall' v (interior_subset hv)).antitoneOn
      have hx : ∀ v ∈ Icc B₂ B₃, levelProj h Θ T (γ r) = levelProj h Θ T (γ v) := fun v hv => by
        rw [hfootr, h3, show (3 : ℝ) = 2 + 1 by norm_num, hDr 1 ⟨by linarith, le_rfl⟩, hWr']
        exact hΘ.levelProj_eq_of_mem hh.continuous hγc (hfin T hTI) hTI (fun u hu => hcd
          ⟨hB₃ ▸ hst hu (right_mem_Icc.2 hB.le) hu.2,
            hB₂t ▸ hst (left_mem_Icc.2 hB.le) hu hu.1⟩) (left_mem_Icc.2 hB.le) hv
      have := hΘ.mem_pass_of_levelProj_eq hγi hgh (u₀ := A₀) (by linarith) hB.le hwin
        hr (by rw [hB₂t, hB₃, uIcc_of_ge ht.le]; exact Ioo_subset_Icc_self hvI)
        (Or.inr fun he' => by
          rw [he', hB₃] at hvI
          exact hvI.1.false) hx
      linarith [this.2]
    · exact hDoff k ⟨h1, h3⟩
        (hfootr ▸ (hΘ.levelProj_mem_range_iff hTI hmemI).2 (mem_range_self r))
  obtain ⟨xm, hxm, hxmt, hxmin⟩ := exists_isLocalMin_of_lt hgh hAB₁ (hA₁t.trans hB₁t.symm)
    fun u hu => (hbelow u hu).trans_eq hA₁t.symm
  obtain ⟨xM, hxM, hxMt, hxmax⟩ := exists_isLocalMin_of_lt hgh.neg hAB₂
    (neg_inj.2 (hA₂t.trans hB₂t.symm))
    fun u hu => neg_lt_neg (hA₂t.trans_lt (habove u hu))
  simp only [comp_apply, Pi.neg_apply, hA₁t, hA₂t, neg_lt_neg_iff] at hxmt hxMt
  have hxmax' : IsLocalMax (h ∘ γ) xM := by
    have h1 := hxmax.neg
    simpa only [Pi.neg_apply, neg_neg] using h1
  refine exists_pairWidth_lt_of_embedded_fold (G := f.trans g) hh hΘ.smooth hB' hγ
    hper hγi hγ' hreg hext hiso (u₀ := A₀) (v₀ := B₃) (p := p)
    (q := q') hA₀p (by linarith) hqB hwin hD hDt hD' hDinj hφs hφδ ?_
    (fun u hu => hdφ u ▸ hneg u ⟨hu.1, hu.2.trans hpm⟩)
    (fun u hu => hdφ u ▸ hneg' u ⟨hmq.trans hu.1, hu.2⟩)
    hνs hνmono hνl hνr (fun u hu hu0 => ?_) hbase' (fun r hr hr' => ?_) hoff
    (m := xm) (n := xM) ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    ⟨by linarith [hxM.1], by linarith [hxM.2]⟩ hxmin hxmax' (by linarith)
  · show h (f (γ B₃)) - T = -δ
    have hfB : f (γ B₃) = γ B₃ := by
      rcases hwin.eq_or_lt with h1 | h1
      · rw [h1, hper]
        exact hfix A₀ ⟨le_rfl, by linarith⟩ (fun h => by linarith [h.1]) fun h => by linarith [h.1]
      · exact hfix B₃ ⟨by linarith, h1⟩ (fun h => by linarith [h.2]) fun h => by linarith [h.2]
    rw [hfB, hB₃]
    simp only [δ]
    linarith
  · rw [hdφ u]
    rcases lt_trichotomy u m with h1 | h1 | h1
    · exact (hneg u ⟨hu.1, h1⟩).ne
    · exact absurd hu0 (h1 ▸ hνm.ne')
    rcases lt_trichotomy u m' with h2 | h2 | h2
    · exact (hpos u ⟨h1, h2⟩).ne'
    · exact absurd hu0 (h2 ▸ hνm'.ne')
    · exact (hneg' u ⟨h2, hu.2⟩).ne
  · have h1 := hfix r hr (fun h => hr' ⟨h.1, by linarith [h.2]⟩)
      fun h => hr' ⟨by linarith [h.1], h.2⟩
    show g (f (γ r)) = γ r
    rw [show g (f (γ r)) = _ from hgout r hr fun h => hr' ⟨by linarith [h.1], by linarith [h.2]⟩]
    exact h1

end Manifold3.SeifertIsotopy.Thin
