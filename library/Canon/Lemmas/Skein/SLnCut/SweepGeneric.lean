import Canon.Lemmas.Skein.SLnCut.SweepFinite

/-!
# Webs become generic for a sweep

By steps of a sweep, through which finitely many given pushes keep a web in transverse position,
every web in the interior of the compact set of a window becomes generic for the sweep of its
levels `|x| ≤ δ`, where `δ` depends only on the window.  The last step moves the finitely many
events by different amounts to different levels, with a field which is constant near each of them.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_sweepStep_levels`: the last step.
* `Skein.SLnCut.IsSweepWindow.exists_isSweepGeneric`: the steps to a generic web.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred Relation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ} [FiniteDimensional ℝ E] [T2Space S]
  {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : Coords → S × ℝ} {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ech ψ χ U K)
  (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source)
include hw

omit [T2Space S] in
/-- Near a time at which a curve is at a point where the field of a shift is locally constant
across the wall, the shift adds a constant to `x`. -/
theorem coordX_moved_eventuallyEq {g : Coords → ℝ} (v : ℝ) {κ : Type*}
    {F : κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {k : κ} {s : Set ℝ} {t : ℝ}
    (hF : IsFramedCurve (F k) s) (hs : s ∈ 𝓝 t) (hU : (F k t).proj ∈ ψ '' U)
    (hg : ∀ᶠ q in 𝓝 (fibreInv ψ (F k t).proj), g q = g (fibreInv ψ (F k t).proj)) :
    coordX ψ (moved (sweepShift ψ χ (fun q => g q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) v)
      F k) =ᶠ[𝓝 t] fun r => coordX ψ (F k) r + v * g (fibreInv ψ (F k t).proj) := by
  have hc : ContinuousAt (fun r => fibreInv ψ (F k r).proj) t :=
    ((hw.hasDerivWithinAt_curveCoord hF (mem_of_mem_nhds hs)
      (image_subset_range _ _ hU)).hasDerivAt hs).continuousAt
  have h1 := hw.fibreInv_moved (G := fun q => g q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    v hF (mem_of_mem_nhds hs) hU
  rw [nhdsWithin_eq_nhds.2 hs] at h1
  filter_upwards [h1, hc.eventually hg] with r h1 h2
  refine (congrArg (fun z : Coords => z 0) h1).trans ?_
  simp [coordX, h2]

include hchart

/-- **Events on different levels.**  A small step moves the events to different levels. -/
theorem exists_sweepStep_levels (hT : T.Finite)
    (hTd : ∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x)
    (hgood : IsSweepGood n A ψ χ K T c e) {d d' : ℝ} (hd : d' < d)
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U)
    (hstd : IsStandardVertices ψ U d e) (hnd : IsNondegenerate ψ U d c e) :
    ∃ c' e', SweepStep n A ψ χ K T (c, e) (c', e') ∧ IsSweepGeneric ψ U d' c' e' := by
  have hFc := hw.isWallChart.isFibreChart
  have hp := hgood.1
  have hout := hstd.isOutward hw fun j => (hp.2.1 j).1
  have hKint : Sigma.fst '' webFrames c e ⊆ K := hgood.2.1.trans interior_subset
  set Ev := sweepEvents ψ U d c e
  have hfin : Ev.Finite := hw.finite_sweepEvents hp hKint hmargin hout hnd
  obtain ⟨g, hg, hconst, hinj⟩ := exists_locally_constant_injOn hfin
  set G : Coords → Coords := fun q => g q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hG : ContDiff ℝ ∞ G := hg.smul contDiff_const
  have hG0 : ∀ q ∈ Ev, ∀ᶠ r in 𝓝 q, fderiv ℝ G r = 0 := fun q hq => by
    filter_upwards [eventually_eventually_nhds.2 (hconst q hq)] with r hr
    have h1 : G =ᶠ[𝓝 r] fun _ => g q • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      filter_upwards [hr] with z hz
      simp only [G, hz]
    rw [h1.fderiv_eq, fderiv_fun_const]
    rfl
  set γ : Fin nC ⊕ Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := Sum.elim c e
  set s : Fin nC ⊕ Fin nE → Set ℝ := Sum.elim (fun _ => univ) fun _ => Icc 0 1
  have hfr : ∀ k, IsFramedCurve (γ k) (s k) := Sum.rec (fun i => (hp.1 i).1) fun j => (hp.2.1 j).1
  have hus : ∀ k, UniqueDiffOn ℝ (s k) :=
    Sum.rec (fun _ => uniqueDiffOn_univ) fun _ => uniqueDiffOn_Icc zero_lt_one
  have hIs : ∀ k, Icc (0 : ℝ) 1 ⊆ s k := Sum.rec (fun _ => subset_univ _) fun _ => Subset.rfl
  set D : Fin nC ⊕ Fin nE → ℝ → Coords := fun k t => curveCoord ψ (γ k) (s k) t
  set q : Fin nC ⊕ Fin nE → ℝ → Coords := fun k t => fibreInv ψ (γ k t).proj
  -- critical times are events
  have hcrit : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, InLevels ψ U d (γ k t).proj → D k t 0 = 0 →
      q k t ∈ Ev := by
    intro k t ht hl h0
    obtain ⟨⟨q₁, hq₁, hqt⟩, hd0⟩ := hl
    have hr : (γ k t).proj ∈ range ψ := ⟨q₁, hqt⟩
    have hq' : q k t = q₁ := by simp only [q, ← hqt, hFc.fibreInv_apply]
    rw [hq']
    refine ⟨hq₁, by rwa [← hqt, hFc.fibreInv_apply] at hd0, ?_⟩
    rcases k with i | j
    · exact .inl ⟨i, t, hqt.symm, by rw [hw.deriv_coordX (hp.1 i).1 univ_mem hr]; exact h0⟩
    · have hint : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
        · subst h
          refine absurd (hout (j, false) ⟨⟨q₁, hq₁, hqt⟩, hd0⟩) (not_lt.2 (le_of_eq ?_))
          show endSign false * derivWithin (coordX ψ (e j)) (Icc 0 1) 0 = 0
          rw [hw.derivWithin_coordX (hp.2.1 j).1 (hus (.inr j)) (by simp) hr]
          exact (congrArg (_ * ·) h0).trans (mul_zero _)
        · subst h
          refine absurd (hout (j, true) ⟨⟨q₁, hq₁, hqt⟩, hd0⟩) (not_lt.2 (le_of_eq ?_))
          show endSign true * derivWithin (coordX ψ (e j)) (Icc 0 1) 1 = 0
          rw [hw.derivWithin_coordX (hp.2.1 j).1 (hus (.inr j)) (by simp) hr]
          exact (congrArg (_ * ·) h0).trans (mul_zero _)
      exact .inr (.inl ⟨j, t, hint, hqt.symm,
        by rw [hw.deriv_coordX (hp.2.1 j).1 (Icc_mem_nhds hint.1 hint.2) hr]; exact h0⟩)
  -- no new critical times
  have hnew : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
      InLevels ψ U d (γ k t).proj →
      (D k t + v • fderiv ℝ G (q k t) (D k t)) 0 = 0 → D k t 0 = 0 := by
    refine eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ?_
    have hKk : ∀ r ∈ Icc (0 : ℝ) 1, (γ k r).proj ∈ K := fun r hr => by
      refine hKint (mem_fst_webFrames_iff.2 ?_)
      rcases k with i | j
      exacts [.inl ⟨i, r, rfl⟩, .inr ⟨j, r, hr, rfl⟩]
    have hC := (hw.isCompact_levelTimes (hfr k) (hIs k) hKk hmargin).isClosed
    by_cases hl : InLevels ψ U d (γ k t).proj
    swap
    · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), t)).eventually
        (hC.isOpen_compl.mem_nhds fun h => hl h.2)] with z hz hzI hzl
      exact absurd ⟨hzI, hzl⟩ hz
    have hr : (γ k t).proj ∈ range ψ := image_subset_range _ _ hl.1
    have hqc : ContinuousWithinAt (q k) (s k) t :=
      (hw.hasDerivWithinAt_curveCoord (hfr k) (hIs k ht) hr).continuousWithinAt
    have hmaps : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ s k) (s k) := fun z hz => hz.2
    by_cases h0 : D k t 0 = 0
    · have h1 := (hqc.comp (f := Prod.snd) (x := ((0 : ℝ), t)) continuousWithinAt_snd
        hmaps).eventually (hG0 _ (hcrit k t ht hl h0))
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz hzI _ hz0
      have h2 : fderiv ℝ G (q k z.2) = 0 := hz ⟨trivial, hIs k hzI⟩
      rwa [h2, zero_apply, smul_zero, add_zero] at hz0
    · have hDc := (hw.continuousWithinAt_curveCoord (hfr k) (hus k) (hIs k ht) hr).comp
        (f := Prod.snd) (x := ((0 : ℝ), t)) continuousWithinAt_snd hmaps
      have hF : ContinuousWithinAt
          (fun z : ℝ × ℝ => (D k z.2 + z.1 • fderiv ℝ G (q k z.2) (D k z.2)) 0)
          (univ ×ˢ s k) (0, t) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp_continuousWithinAt
          (hDc.add (continuousWithinAt_fst.smul (((hG.continuous_fderiv (by simp)).continuousAt
            |>.comp_continuousWithinAt (hqc.comp (f := Prod.snd) (x := ((0 : ℝ), t))
              continuousWithinAt_snd hmaps)).clm_apply hDc)))
      have hF0 : ∀ᶠ z in 𝓝[univ ×ˢ s k] ((0 : ℝ), t),
          (D k z.2 + z.1 • fderiv ℝ G (q k z.2) (D k z.2)) 0 ≠ 0 :=
        hF.eventually_ne (by simpa using h0)
      filter_upwards [eventually_nhdsWithin_iff.1 hF0] with z hz hzI _ hz0
      exact absurd hz0 (hz ⟨trivial, hIs k hzI⟩)
  -- different levels
  have hlevels : ∀ᶠ v in 𝓝[≠] (0 : ℝ), ∀ p ∈ Ev, ∀ p' ∈ Ev,
      p 0 + v * g p = p' 0 + v * g p' → p = p' := by
    refine hfin.eventually_all.2 fun p hp => hfin.eventually_all.2 fun p' hp' => ?_
    rcases eq_or_ne (p 0) (p' 0) with h | h
    · filter_upwards [self_mem_nhdsWithin] with v (hv : v ≠ 0) heq
      rw [h, add_right_inj] at heq
      exact hinj hp hp' (mul_left_cancel₀ hv heq)
    · have hne : ∀ᶠ v in 𝓝 (0 : ℝ), p 0 - p' 0 + v * (g p - g p') ≠ 0 :=
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually_ne
          (by simpa using sub_ne_zero.2 h)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hne] with v hv heq
      exact absurd (by linarith) hv
  obtain ⟨v, ⟨⟨hstep, hstd', hlev⟩, hnew⟩, hlv⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    ((hw.eventually_isStandardVertices hchart hT hTd hgood hd hmargin hG hstd).and hnew)).and
      hlevels).exists
  set Φ := sweepShift ψ χ G v
  have hp' := hstep.isSweepGood.1
  have hout' := hstd'.isOutward hw fun j => (hp'.2.1 j).1
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- critical points of the shifted web
  have hkey : ∀ k t, (k.elim (fun _ => True) fun _ => t ∈ Ioo (0 : ℝ) 1) →
      InLevels ψ U d' (moved Φ γ k t).proj → deriv (coordX ψ (moved Φ γ k)) t = 0 →
      q k t ∈ Ev ∧ fibreInv ψ (moved Φ γ k t).proj = q k t + v • G (q k t) ∧
        deriv (deriv (coordX ψ (moved Φ γ k))) t ≠ 0 := by
    intro k t ht hl h0
    have hst : s k ∈ 𝓝 t := by
      rcases k with i | j
      exacts [univ_mem, Icc_mem_nhds ht.1 ht.2]
    have hts := mem_of_mem_nhds hst
    obtain ⟨hl₀, hqq⟩ := hlev (γ k t).proj (hKint (mem_fst_webFrames_iff.2 (by
      rcases k with i | j
      exacts [.inl ⟨i, t, rfl⟩, .inr ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩]))) hl
    have hfr' : IsFramedCurve (moved Φ γ k) (s k) := by
      rcases k with i | j
      exacts [(hp'.1 i).1, (hp'.2.1 j).1]
    have hr : (γ k t).proj ∈ range ψ := image_subset_range _ _ hl₀.1
    have hD0 : D k t 0 = 0 := by
      have h1 : (D k t + v • fderiv ℝ G (q k t) (D k t)) 0 = 0 := by
        rw [← h0, hw.deriv_coordX hfr' hst (image_subset_range _ _ hl.1)]
        exact (congrArg (fun z : Coords => z 0)
          (hw.curveCoord_moved hG v (hfr k) (hus k) hts hl₀.1)).symm
      rcases k with i | j
      · obtain ⟨h2, h3⟩ := hw.curveCoord_fract (hp.1 i).1 (hp.1 i).2.1 hr
        have hI : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        have h4 := hnew (.inl i) _ hI hI (by rw [show γ (.inl i) = c i from rfl, h3]; exact hl₀)
        simp only [D, q, show γ (.inl i) = c i from rfl, show s (.inl i) = univ from rfl,
          h2, h3] at h4 h1 ⊢
        exact h4 h1
      · exact hnew (.inr j) t (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht) hl₀ h1
    have hev : q k t ∈ Ev := by
      rcases k with i | j
      · obtain ⟨⟨q₁, hq₁, hqt⟩, hd0⟩ := hl₀
        have hq' : q (.inl i) t = q₁ := by simp only [q, ← hqt, hFc.fibreInv_apply]
        rw [hq']
        exact ⟨hq₁, by rwa [← hqt, hFc.fibreInv_apply] at hd0,
          .inl ⟨i, t, hqt.symm, by rw [hw.deriv_coordX (hp.1 i).1 univ_mem hr]; exact hD0⟩⟩
      · exact hcrit _ t (Ioo_subset_Icc_self ht) hl₀ hD0
    refine ⟨hev, hqq, ?_⟩
    have heq := hw.coordX_moved_eventuallyEq v (F := γ) (hfr k) hst hl₀.1 (hconst _ hev)
    have hd1 : deriv (coordX ψ (γ k)) t = 0 := by rw [hw.deriv_coordX (hfr k) hst hr]; exact hD0
    have heq' : deriv (coordX ψ (moved Φ γ k)) =ᶠ[𝓝 t] deriv (coordX ψ (γ k)) := by
      filter_upwards [heq.deriv] with r hr
      rw [hr, deriv_add_const]
    rw [heq'.deriv_eq]
    rcases k with i | j
    exacts [hnd.1 i t hl₀ hd1, hnd.2 j t ht hl₀ hd1]
  refine ⟨_, _, hstep, ⟨fun i t h1 h2 h3 => (hkey (.inl i) t trivial ⟨h1, h2⟩ h3).2.2,
    fun j t ht h1 h2 h3 => (hkey (.inr j) t ht ⟨h1, h2⟩ h3).2.2, fun j h1 h2 => ?_,
    fun j h1 h2 => ?_, hstd', ?_⟩⟩
  · simpa [endSign, endTime] using hout' (j, false) ⟨h1, h2⟩
  · have h := hout' (j, true) ⟨h1, h2⟩
    simp only [endSign, endTime] at h
    linarith
  have hpre : ∀ p ∈ sweepEvents ψ U d' (moved Φ c) (moved Φ e), ∃ p₀ ∈ Ev, p = p₀ + v • G p₀ := by
    rintro p ⟨hpU, hpd, hev⟩
    have hlp : ∀ z, z = ψ p → InLevels ψ U d' z := fun z hz =>
      ⟨⟨p, hpU, hz.symm⟩, by rw [hz, hFc.fibreInv_apply]; exact hpd⟩
    rcases hev with ⟨i, t, ht, h0⟩ | ⟨j, t, hti, htp, h0⟩ | ⟨x, hx⟩
    · obtain ⟨h1, h2, -⟩ := hkey (.inl i) t trivial (hlp _ ht) h0
      refine ⟨_, h1, ?_⟩
      rw [← h2]
      exact (hFc.fibreInv_apply p).symm.trans (congrArg (fibreInv ψ) ht.symm)
    · obtain ⟨h1, h2, -⟩ := hkey (.inr j) t hti (hlp _ htp) h0
      refine ⟨_, h1, ?_⟩
      rw [← h2]
      exact (hFc.fibreInv_apply p).symm.trans (congrArg (fibreInv ψ) htp.symm)
    · obtain ⟨hl₀, hqq⟩ := hlev (endFrame e x).proj (hKint (mem_fst_webFrames_iff.2
        (.inr ⟨x.1, endTime x.2, by cases x.2 <;> simp [endTime], rfl⟩))) (hlp _ hx)
      obtain ⟨⟨q₁, hq₁, hqt⟩, hd0⟩ := hl₀
      rw [← hqt, hFc.fibreInv_apply] at hd0
      refine ⟨q₁, ⟨hq₁, hd0, .inr (.inr ⟨x, hqt.symm⟩)⟩, ?_⟩
      rw [← hqt, hFc.fibreInv_apply] at hqq
      rw [← hqq]
      refine (hFc.fibreInv_apply p).symm.trans (congrArg (fibreInv ψ) ?_)
      rw [← hx, hqt]
      rfl
  intro p hp₁ p' hp₂ heq
  obtain ⟨p₀, h1, rfl⟩ := hpre p hp₁
  obtain ⟨p₀', h2, rfl⟩ := hpre p' hp₂
  have h3 : p₀ 0 + v * g p₀ = p₀' 0 + v * g p₀' := by simpa [G] using heq
  rw [hlv p₀ h1 p₀' h2 h3]

/-- **Webs become generic for a sweep.**  There is a bound `δ > 0` such that every web in the
interior of the compact set which finitely many pushes put in transverse position goes by steps,
through which these pushes keep it so, to a web generic for the sweep of the levels `|x| ≤ δ`, which
have a margin in the window. -/
theorem exists_isSweepGeneric : ∃ δ > 0, (∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ δ → q ∈ U) ∧
    ∀ (n nC nE : ℕ)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (T : Set (ℝ × ℝ)), T.Finite →
    (∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x) →
    IsSweepGood n A ψ χ K T c e →
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
      IsSweepGood n A ψ χ K T c' e' ∧ IsSweepGeneric ψ U δ c' e' := by
  obtain ⟨d, hd, hmargin⟩ := hw.exists_margin
  refine ⟨d / 4, by linarith, fun q h1 h2 h3 => hmargin q h1 h2 (by linarith),
    fun n nC nE c e T hT hTd hgood => ?_⟩
  obtain ⟨c₁, e₁, hr₁, hg₁, hstd⟩ := hw.exists_isStandardVertices hT hgood (3 * d / 4)
  obtain ⟨c₂, e₂, hr₂, hg₂, hstd₂, hnd⟩ := hw.exists_isNondegenerate hchart hT hTd hg₁
    (d' := d / 2) (by linarith) (fun q h1 h2 h3 => hmargin q h1 h2 (by linarith)) hstd
  obtain ⟨c₃, e₃, hs, hgen⟩ := hw.exists_sweepStep_levels hchart hT hTd hg₂ (d' := d / 4)
    (by linarith) (fun q h1 h2 h3 => hmargin q h1 h2 (by linarith)) hstd₂ hnd
  exact ⟨c₃, e₃, (hr₁.trans hr₂).tail hs, hs.isSweepGood, hgen⟩

end IsSweepWindow

end Skein.SLnCut
