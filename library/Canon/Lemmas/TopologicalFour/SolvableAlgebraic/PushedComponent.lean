/-
One framed surface pushed off its boundary knot.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.Bicollar
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.PushProfile

/-!
# A pushed surface with its product neighbourhood

A compact surface of `ℝ³` bounded by a knot, with a bicollar that is linear in a tube of the
knot, is pushed to positive depth in `ℝ³ × (0, 1]`: its points near the knot run down the
profile of `TopologicalFour.SolvableAlgebraic.pushRadius`.  The two normal coordinates give a
product neighbourhood that is the tube itself at depth one.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_push`: the product neighbourhood.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Knot Module

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The image of an injective continuous map of an open set of a four-dimensional space is
open in `ℝ³ × ℝ`. -/
theorem isOpen_image_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4) {U : Set E} (hU : IsOpen U)
    {g : E → EuclideanSpace ℝ (Fin 3) × ℝ} (hg : ContinuousOn g U) (hi : InjOn g U) :
    IsOpen (g '' U) :=
  Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [hE]) hU hg hi

/-- **A pushed surface with its product neighbourhood.** -/
theorem exists_push (T : Tube K) {θ : ℝ} {G : Set (EuclideanSpace ℝ (Fin 3))} (hG : IsCompact G)
    (hray : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      (T 0 (t, w) ∈ G ↔ ∃ u : ℝ, 0 ≤ u ∧ w = u * Complex.exp (θ * Complex.I)))
    (hsurf : ∀ p ∈ G \ range (K 0), IsSurfaceAt G p)
    {f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hf : Continuous f)
    (hfi : InjOn f ((G ∪ (fun q : ℝ × ℝ => T 0 (q.1, q.2 * Complex.exp (θ * Complex.I))) ''
      (univ ×ˢ Icc (-1 / 8 : ℝ) 0)) ×ˢ Icc (-ε) ε))
    (hfT : ∀ t u s : ℝ, |u| ≤ 1 / 4 → f (T 0 (t, u * Complex.exp (θ * Complex.I)), s) =
      T 0 (t, (u + s * Complex.I) * Complex.exp (θ * Complex.I)))
    {ρ l : ℝ} (hεl : ε < l) (hlρ : l ≤ ρ) (hρ : ρ + l < 1) (hl : l ≤ 1 / 8) (hε16 : ε ≤ 1 / 32)
    (hε : 0 < ε) :
    ∃ P : EuclideanSpace ℝ (Fin 3) × ℂ → EuclideanSpace ℝ (Fin 3) × ℝ,
      ContinuousOn P (G ×ˢ closedBall 0 ε) ∧ InjOn P (G ×ˢ closedBall 0 ε) ∧
      (∀ y ∈ G, ∀ z ∈ closedBall (0 : ℂ) ε,
        0 < (P (y, z)).2 ∧ (P (y, z)).2 ≤ 1 ∧ ((P (y, z)).2 = 1 ↔ y ∈ range (K 0))) ∧
      (∀ t, ∀ z ∈ closedBall (0 : ℂ) ε, P (K 0 t, z) = (T 0 (t, z), 1)) ∧
      (∀ y ∈ G, ∀ z ∈ closedBall (0 : ℂ) ε,
        (P (y, z)).1 ∈ T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 4)) ∨
          (P (y, z)).1 ∈ f '' (G ×ˢ Icc (-ε) ε) ∧ |(P (y, z)).2 - ρ| ≤ ε) ∧
      ∃ O, IsOpen O ∧ P '' (G ×ˢ ball 0 ε) = O ∩ {q | q.2 ≤ 1} := by
  classical
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hnu : ∀ u : ℝ, ‖(u : ℂ) * e‖ = |u| := fun u => by
    rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs]
  set C := T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 8)) with hC
  have hCc : IsClosed C := (T.isCompact_image_prod 0 (isCompact_closedBall _ _)).isClosed
  -- the two formulas
  set inner' : ℝ × ℝ × ℂ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q =>
    (T 0 (q.1, pushDisc θ q.2.1 q.2.2), pushRadius ρ l q.2.1 q.2.2.re) with hinner
  set P : EuclideanSpace ℝ (Fin 3) × ℂ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q =>
    if h : q.1 ∈ C then
      (T.setDisc 0 (⟨q.1, image_subset_range _ _ h⟩,
        pushDisc θ ‖T.discCoord 0 ⟨q.1, image_subset_range _ _ h⟩‖ q.2),
       pushRadius ρ l ‖T.discCoord 0 ⟨q.1, image_subset_range _ _ h⟩‖ q.2.re)
    else (f (q.1, q.2.im), ρ + q.2.re) with hPdef
  have hPin : ∀ (t : ℝ) (u : ℝ) (z : ℂ), 0 ≤ u → u ≤ 1 / 8 →
      P (T 0 (t, u * e), z) = inner' (t, u, z) := by
    intro t u z hu hu'
    have hmem : T 0 (t, u * e) ∈ C :=
      ⟨(t, u * e), ⟨mem_univ _, by rw [mem_closedBall_zero_iff, hnu, abs_of_nonneg hu]; exact hu'⟩,
        rfl⟩
    rw [hPdef]
    beta_reduce
    rw [dif_pos hmem, show (⟨T 0 (t, u * e), image_subset_range _ _ hmem⟩ : range (T 0)) =
      T.rangeMap 0 (t, u * e) from rfl, Tube.setDisc_rangeMap, Tube.discCoord_rangeMap, hnu,
      abs_of_nonneg hu, hinner]
  have hPout : ∀ y ∉ C, ∀ z, P (y, z) = (f (y, z.im), ρ + z.re) := fun y hy z => dif_neg hy
  have hGC : ∀ y ∈ G, y ∈ C → ∃ t u, 0 ≤ u ∧ u ≤ 1 / 8 ∧ y = T 0 (t, (u : ℝ) * e) := by
    rintro _ hyG ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨u, hu, rfl⟩ := (hray t w (by linarith)).1 hyG
    exact ⟨t, u, hu, by rwa [hnu, abs_of_nonneg hu] at hw, rfl⟩
  have hz : ∀ z ∈ closedBall (0 : ℂ) ε, |z.re| < l ∧ |z.re| < ρ ∧ |z.re| ≤ 1 / 8 ∧
      z.im ∈ Icc (-ε) ε := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := Complex.abs_re_le_norm z
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    exact ⟨by linarith, by linarith, by linarith, h2.1, h2.2⟩
  -- continuity
  have hcont : ContinuousOn P (G ×ˢ closedBall 0 ε) := by
    set F₁ : Set (EuclideanSpace ℝ (Fin 3)) := G ∩ C
    set F₂ : Set (EuclideanSpace ℝ (Fin 3)) := G \ T 0 '' (univ ×ˢ ball (0 : ℂ) (1 / 8))
    have hsplit : G ×ˢ closedBall (0 : ℂ) ε ⊆ F₁ ×ˢ closedBall 0 ε ∪ F₂ ×ˢ closedBall 0 ε := by
      rintro ⟨y, z⟩ ⟨hy, hz⟩
      by_cases h : y ∈ C
      · exact Or.inl ⟨⟨hy, h⟩, hz⟩
      · exact Or.inr ⟨⟨hy, fun h' =>
          h (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) h')⟩, hz⟩
    refine (ContinuousOn.union_of_isClosed ?_ ?_
      ((hG.isClosed.inter hCc).prod isClosed_closedBall)
      ((hG.isClosed.sdiff (T.isOpen_image_prod 0 isOpen_ball)).prod isClosed_closedBall)).mono
      hsplit
    · rw [continuousOn_iff_continuous_domRestrict]
      set v : ↥(F₁ ×ˢ closedBall (0 : ℂ) ε) → range (T 0) := fun q =>
        ⟨q.1.1, image_subset_range _ _ q.2.1.2⟩
      have hv : Continuous v := (continuous_fst.comp continuous_subtype_val).subtype_mk _
      have hu : Continuous fun q => ‖T.discCoord 0 (v q)‖ :=
        continuous_norm.comp ((T.continuous_discCoord 0).comp hv)
      have hpd : Continuous fun q : ↥(F₁ ×ˢ closedBall (0 : ℂ) ε) =>
          pushDisc θ ‖T.discCoord 0 (v q)‖ q.1.2 := by
        unfold pushDisc; fun_prop
      have hpr : Continuous fun q : ↥(F₁ ×ˢ closedBall (0 : ℂ) ε) =>
          pushRadius ρ l ‖T.discCoord 0 (v q)‖ q.1.2.re := by
        unfold pushRadius; fun_prop
      exact (((T.continuous_setDisc 0).comp (hv.prodMk hpd)).prodMk hpr).congr fun q => by
        rw [domRestrict_apply]
        simp only [hPdef, dif_pos q.2.1.2, Function.comp_apply, v]
    · refine ((hf.comp (continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd))).prodMk
        ((continuous_const (y := ρ)).add
          (Complex.continuous_re.comp continuous_snd))).continuousOn.congr ?_
      rintro ⟨y, z⟩ ⟨⟨hy, hyb⟩, -⟩
      by_cases h : y ∈ C
      · obtain ⟨t, u, hu, hu', rfl⟩ := hGC y hy h
        have hu8 : u = 1 / 8 := by
          refine le_antisymm hu' (not_lt.1 fun hlt => hyb ⟨(t, u * e), ⟨mem_univ _, ?_⟩, rfl⟩)
          rw [mem_ball_zero_iff, hnu, abs_of_nonneg hu]
          exact hlt
        subst hu8
        rw [hPin t _ z hu hu', hinner]
        simp only [(push_eighth ρ l θ z).1, (push_eighth ρ l θ z).2]
        show _ = (f (T 0 (t, ((1 / 8 : ℝ) : ℂ) * e), z.im), ρ + z.re)
        rw [hfT t (1 / 8) z.im (by norm_num)]
      · exact hPout y h z
  -- injectivity of the inner formula
  have hinj' : ∀ t t' u u' (z z' : ℂ), u ≤ 1 / 8 → u' ≤ 1 / 8 → z ∈ closedBall (0 : ℂ) ε →
      z' ∈ closedBall (0 : ℂ) ε → inner' (t, u, z) = inner' (t', u', z') →
      u = u' ∧ z = z' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro t t' u u' z z' hu hu' hz1 hz2 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨-, hw, hk⟩ := T.injective h1
    obtain ⟨rfl, rfl⟩ := push_injective hρ hl hu hu' (hz z hz1).1 (hz z' hz2).1 h2 hw
    exact ⟨rfl, rfl, hk⟩
  have hmixed : ∀ t u (z : ℂ), 0 ≤ u → u ≤ 1 / 8 → z ∈ closedBall (0 : ℂ) ε →
      ∀ y ∈ G, y ∉ C → ∀ z' ∈ closedBall (0 : ℂ) ε, inner' (t, u, z) ≠ P (y, z') := by
    intro t u z hu hu' hz1 y hy hyC z' hz2 h
    rw [hPout y hyC z'] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [hinner] at h1 h2
    obtain ⟨hzl, -, hz8, hzi⟩ := hz z hz1
    obtain ⟨hzl', -, -, hzi'⟩ := hz z' hz2
    have ha : phaseA u = 1 := by
      refine le_antisymm (min_le_left _ _) (not_lt.1 fun ha => ?_)
      have := (lt_pushRadius_iff (ρ := ρ) hρ (lt_of_abs_lt hzl)).2 ha
      linarith [lt_of_abs_lt hzl']
    obtain ⟨hw, hR⟩ := pushDisc_eq_of_phaseA (θ := θ) ha hz8
    set R := (1 - phaseD u) * z.re + phaseD u / 8
    rw [hw, ← hfT t R z.im (by linarith)] at h1
    have hmem : T 0 (t, R * e) ∈ G ∪ (fun q : ℝ × ℝ => T 0 (q.1, q.2 * e)) ''
        (univ ×ˢ Icc (-1 / 8 : ℝ) 0) := by
      rcases le_total 0 R with hR0 | hR0
      · exact Or.inl ((hray t _ (by rw [hnu]; linarith)).2 ⟨R, hR0, rfl⟩)
      · exact Or.inr ⟨(t, R), ⟨mem_univ _, by linarith [(abs_le.1 hR).1], hR0⟩, rfl⟩
    have := hfi (x₁ := (T 0 (t, R * e), z.im)) ⟨hmem, hzi⟩ (x₂ := (y, z'.im))
      ⟨Or.inl hy, hzi'⟩ h1
    refine hyC ⟨(t, R * e), ⟨mem_univ _, ?_⟩, (Prod.ext_iff.1 this).1⟩
    rw [mem_closedBall_zero_iff, hnu]
    exact hR
  have hinj : InjOn P (G ×ˢ closedBall 0 ε) := by
    rintro ⟨y, z⟩ ⟨hy, hz1⟩ ⟨y', z'⟩ ⟨hy', hz2⟩ h
    by_cases hC1 : y ∈ C
    · obtain ⟨t, u, hu, hu', rfl⟩ := hGC y hy hC1
      rw [hPin t u z hu hu'] at h
      by_cases hC2 : y' ∈ C
      · obtain ⟨t', u', hv, hv', rfl⟩ := hGC y' hy' hC2
        rw [hPin t' u' z' hv hv'] at h
        obtain ⟨rfl, rfl, hk⟩ := hinj' _ _ _ _ _ _ hu' hv' hz1 hz2 h
        exact Prod.ext (T.apply_eq_iff.2 ⟨rfl, rfl, hk⟩) rfl
      · exact absurd h (hmixed t u z hu hu' hz1 y' hy' hC2 z' hz2)
    · by_cases hC2 : y' ∈ C
      · obtain ⟨t', u', hv, hv', rfl⟩ := hGC y' hy' hC2
        rw [hPin t' u' z' hv hv'] at h
        exact absurd h.symm (hmixed t' u' z' hv hv' hz2 y hy hC1 z hz1)
      · rw [hPout y hC1 z, hPout y' hC2 z'] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        have := hfi (x₁ := (y, z.im)) ⟨Or.inl hy, (hz z hz1).2.2.2⟩ (x₂ := (y', z'.im))
          ⟨Or.inl hy', (hz z' hz2).2.2.2⟩ h1
        simp only [Prod.mk.injEq] at this
        exact Prod.ext this.1 (Complex.ext (add_left_cancel h2) this.2)
  have hcore : ∀ y, y ∈ range (K 0) → y ∈ G ∧ ∃ t, y = T 0 (t, ((0 : ℝ) : ℂ) * e) := by
    rintro _ ⟨t, rfl⟩
    refine ⟨?_, t, by simp [T.core]⟩
    rw [← T.core 0 t]
    exact (hray t 0 (by simp)).2 ⟨0, le_rfl, by simp⟩
  have hedge : ∀ t, ∀ z : ℂ, P (K 0 t, z) = (T 0 (t, z), 1) := by
    intro t z
    rw [show K 0 t = T 0 (t, ((0 : ℝ) : ℂ) * e) by simp [T.core],
      hPin t 0 z le_rfl (by norm_num), hinner]
    simp only [(push_zero ρ l θ z).1, (push_zero ρ l θ z).2]
  refine ⟨P, hcont, hinj, fun y hy z hz1 => ?_, fun t z _ => hedge t z, fun y hy z hz1 => ?_, ?_⟩
  · obtain ⟨hzl, hzρ, -, -⟩ := hz z hz1
    by_cases hC1 : y ∈ C
    · obtain ⟨t, u, hu, hu', rfl⟩ := hGC y hy hC1
      rw [hPin t u z hu hu', hinner]
      obtain ⟨h1, h2, h3⟩ := pushRadius_mem hρ hu hzl hzρ
      refine ⟨h1, h2, h3.trans ⟨fun h => ⟨t, by simp [h, T.core]⟩, fun ⟨s, hs⟩ => ?_⟩⟩
      rw [← T.core 0 s] at hs
      have := (T.injective hs).2.1
      simpa [he] using this.symm
    · rw [hPout y hC1 z]
      have hlt : ρ + z.re < 1 := by linarith [lt_of_abs_lt hzl]
      refine ⟨by linarith [(abs_lt.1 hzρ).1], hlt.le, iff_of_false hlt.ne ?_⟩
      rintro ⟨s, rfl⟩
      exact hC1 ⟨(s, 0), ⟨mem_univ _, mem_closedBall_self (by norm_num)⟩, T.core 0 s⟩
  · by_cases hC1 : y ∈ C
    · obtain ⟨t, u, hu, hu', rfl⟩ := hGC y hy hC1
      rw [hPin t u z hu hu', hinner]
      refine Or.inl ⟨(t, pushDisc θ u z), ⟨mem_univ _, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hz1 ⊢
      linarith [norm_pushDisc_le θ u (z := z)]
    · rw [hPout y hC1 z]
      refine Or.inr ⟨⟨(y, z.im), ⟨hy, (hz z hz1).2.2.2⟩, rfl⟩, ?_⟩
      rw [add_sub_cancel_left]
      exact (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz1)
  -- openness in the half-space
  set H : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {q | q.2 ≤ 1}
  have hsub : G ×ˢ ball (0 : ℂ) ε ⊆ G ×ˢ closedBall 0 ε :=
    Set.prod_mono Subset.rfl ball_subset_closedBall
  have hloc : ∀ p ∈ G ×ˢ ball (0 : ℂ) ε, ∃ W, IsOpen W ∧ P p ∈ W ∧
      W ∩ H ⊆ P '' (G ×ˢ ball 0 ε) := by
    rintro ⟨y, z⟩ ⟨hy, hz1⟩
    by_cases hyK : y ∈ range (K 0)
    · obtain ⟨t, rfl⟩ := hyK
      set U : Set (ℝ × ℝ × ℂ) :=
        Ioo (t - Real.pi) (t + Real.pi) ×ˢ Ioo (-1 / 24 : ℝ) (1 / 24) ×ˢ ball (0 : ℂ) ε
      have hUo : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_ball)
      have hi : InjOn inner' U := by
        rintro ⟨a, u, w⟩ ⟨ha, hu, hw⟩ ⟨a', u', w'⟩ ⟨ha', hu', hw'⟩ h
        obtain ⟨rfl, rfl, k, hk⟩ := hinj' a a' u u' w w' (by linarith [hu.2]) (by linarith [hu'.2])
          (ball_subset_closedBall hw) (ball_subset_closedBall hw') h
        have hk0 : k = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          have h2 : |a - a'| < 2 * Real.pi := by
            rw [abs_lt]; constructor <;> linarith [ha.1, ha.2, ha'.1, ha'.2]
          rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h2
          nlinarith [Real.pi_pos]
        simp only [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
        rw [hk]
      have hc : Continuous inner' := by
        have hpd : Continuous fun q : ℝ × ℝ × ℂ => pushDisc θ q.2.1 q.2.2 := by
          unfold pushDisc; fun_prop
        have hpr : Continuous fun q : ℝ × ℝ × ℂ => pushRadius ρ l q.2.1 q.2.2.re := by
          unfold pushRadius; fun_prop
        exact (((T.continuous 0).comp (continuous_fst.prodMk hpd))).prodMk hpr
      refine ⟨inner' '' U, isOpen_image_four (by simp [Complex.finrank_real_complex]) hUo
        hc.continuousOn hi, ⟨(t, 0, z), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
          ⟨by norm_num, by norm_num⟩, hz1⟩, ?_⟩, ?_⟩
      · rw [show K 0 t = T 0 (t, ((0 : ℝ) : ℂ) * e) by simp [T.core],
          hPin t 0 z le_rfl (by norm_num)]
      · rintro _ ⟨⟨⟨a, u, w⟩, ⟨-, hu, hw⟩, rfl⟩, hH⟩
        have hu0 : 0 ≤ u := by
          by_contra hneg
          have hr : pushRadius ρ l u w.re = 1 - 24 * u * (1 - ρ - l) := by
            have h1 : phaseA u = 24 * u := min_eq_right (by linarith)
            have h2 : phaseB u = 0 := by
              rw [phaseB, max_eq_left (by linarith), min_eq_right zero_le_one]
            rw [pushRadius, h1, h2]
            ring
          have hH' : pushRadius ρ l u w.re ≤ 1 := hH
          nlinarith [not_le.1 hneg]
        refine ⟨(T 0 (a, u * e), w), ⟨(hray a _ ?_).2 ⟨u, hu0, rfl⟩, hw⟩,
          hPin a u w hu0 (by linarith [hu.2])⟩
        rw [hnu, abs_of_nonneg hu0]
        linarith [hu.2]
    · obtain ⟨φ, -, hyφ, hφ⟩ := hsurf y ⟨hy, hyK⟩
      set j : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun a => !₂[0, a.1, a.2]
      have hj : Continuous j := by
        refine (PiLp.continuous_toLp 2 _).comp ?_
        fun_prop
      have hji : Function.Injective j := fun a b h => Prod.ext
        (by simpa [j] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h)
        (by simpa [j] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)
      have hKc : IsClosed (range (K 0)) := by
        rw [← carrier_component K 0]
        exact (K.component 0).isClosed_carrier
      set V : Set (ℝ × ℝ) := j ⁻¹' (φ.target ∩ φ.symm ⁻¹' (range (K 0))ᶜ)
      have hVo : IsOpen V :=
        (φ.isOpen_inter_preimage_symm hKc.isOpen_compl).preimage hj
      have hmap : ∀ a ∈ V, φ.symm (j a) ∈ G := by
        intro a ha
        have h : j a ∈ φ '' (φ.source ∩ G) := by
          rw [hφ]
          exact ⟨ha.1, by simp [j]⟩
        obtain ⟨x, hx, hxa⟩ := h
        rw [← hxa, φ.left_inv hx.1]
        exact hx.2
      set g : (ℝ × ℝ) × ℂ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => P (φ.symm (j q.1), q.2)
      have hmt : MapsTo (fun q : (ℝ × ℝ) × ℂ => (φ.symm (j q.1), q.2)) (V ×ˢ ball 0 ε)
          (G ×ˢ closedBall 0 ε) := fun q hq => ⟨hmap q.1 hq.1, ball_subset_closedBall hq.2⟩
      have hgc : ContinuousOn g (V ×ˢ ball 0 ε) :=
        hcont.comp ((φ.continuousOn_symm.comp (hj.comp continuous_fst).continuousOn
          fun q hq => hq.1.1).prodMk continuousOn_snd) hmt
      have hgi : InjOn g (V ×ˢ ball 0 ε) := by
        intro p hp q hq h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj (hmt hp) (hmt hq) h)
        exact Prod.ext (hji (φ.symm.injOn hp.1.1 hq.1.1 h1)) h2
      refine ⟨g '' (V ×ˢ ball 0 ε), isOpen_image_four (by simp [Complex.finrank_real_complex])
        (hVo.prod isOpen_ball) hgc hgi, ?_, ?_⟩
      · have hy0 : φ y ∈ φ.target ∩ {v | v 0 = 0} := hφ ▸ mem_image_of_mem φ ⟨hyφ, hy⟩
        have hja : j ((φ y) 1, (φ y) 2) = φ y := by
          ext i
          fin_cases i <;> simp [j, show (φ y) 0 = 0 from hy0.2]
        refine ⟨(((φ y) 1, (φ y) 2), z), ⟨?_, hz1⟩, ?_⟩
        · show j _ ∈ φ.target ∩ φ.symm ⁻¹' (range (K 0))ᶜ
          rw [hja]
          exact ⟨hy0.1, show φ.symm (φ y) ∈ (range (K 0))ᶜ by rw [φ.left_inv hyφ]; exact hyK⟩
        · show P (φ.symm (j _), z) = _
          rw [hja, φ.left_inv hyφ]
      · rintro _ ⟨⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩, -⟩
        exact ⟨_, ⟨hmap a ha, hw⟩, rfl⟩
  choose! W hWo hpW hWsub using hloc
  refine ⟨⋃ p ∈ G ×ˢ ball (0 : ℂ) ε, W p, isOpen_biUnion hWo, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨y, z⟩, hp, rfl⟩
    refine ⟨mem_biUnion hp (hpW _ hp), ?_⟩
    obtain ⟨hy, hz1⟩ := hsub hp
    obtain ⟨hzl, hzρ, -, -⟩ := hz z hz1
    show (P (y, z)).2 ≤ 1
    by_cases hC1 : y ∈ C
    · obtain ⟨t, u, hu, hu', rfl⟩ := hGC y hy hC1
      rw [hPin t u z hu hu', hinner]
      exact (pushRadius_mem hρ hu hzl hzρ).2.1
    · rw [hPout y hC1 z]
      show ρ + z.re ≤ 1
      linarith [lt_of_abs_lt hzl]
  · rintro q ⟨hq, hqH⟩
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hq
    exact hWsub p hp ⟨hqp, hqH⟩

end TopologicalFour.SolvableAlgebraic
