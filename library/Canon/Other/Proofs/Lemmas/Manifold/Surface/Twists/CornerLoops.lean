import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CornerPath
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Loop

/-!
# Loops through a crossing

A band about one curve whose fibre over zero is a second curve turns every corner path into a
loop: the corner path in the band, then the rest of the second curve. Any two such loops are
isotopic.

## Main definitions

* `IsFibredBand e a w`
* `cornerCurve e a w Φ`

## Main results

* `Canon.IsFibredBand.exists_isIsotopicToIdIn_cornerLoops`
* `Canon.cornerRange_comm`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A band on the strip of half-width `w` whose fibre over zero runs along `a`, the rest of `a`
staying off the band. -/
structure IsFibredBand (e : ℝ × ℝ → F) (a : SimpleClosedCurve (𝓡 2) F) (w : ℝ) : Prop where
  band : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w
  width_lt : w < 1 / 8
  fibre : ∀ s, |s| < w → e (0, s) = a s
  avoid : ∀ s ∈ Icc w (1 - w), a s ∉ e '' strip w

/-- The path of period two which follows a corner path in the band and the curve outside, with
the parameter halved. -/
def cornerCurve (e : ℝ × ℝ → F) (a : SimpleClosedCurve (𝓡 2) F) (w : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : F :=
  if 2 * t ∈ Ioo (-w) (1 + w) then e (Φ (2 * t), 2 * t - Φ (2 * t)) else a (2 * t - 1)

/-- The points of the loop of a corner path. -/
def cornerRange (e : ℝ × ℝ → F) (a : SimpleClosedCurve (𝓡 2) F) (w : ℝ) (Φ : ℝ → ℝ) : Set F :=
  cornerCurve e a w Φ '' Icc (-(1 / 4)) (3 / 4)

variable {e : ℝ × ℝ → F} {a : SimpleClosedCurve (𝓡 2) F} {w r : ℝ} {Φ : ℝ → ℝ}

/-- A corner path stays in the wider strips. -/
lemma IsCornerPath.mem_strip (hΦ : IsCornerPath r Φ) (hr : r < w) {u : ℝ}
    (hu : u ∈ Ioo (-w) (1 + w)) :
    ((Φ u, u - Φ u) : ℝ × ℝ) ∈ strip w := by
  change |u - Φ u| < w
  have hr0 := hΦ.nonneg
  rcases le_or_gt u (-r) with h | h
  · rw [hΦ.eq_zero u h, abs_lt]
    constructor <;> linarith [hu.1, hr0]
  rcases le_or_gt (1 + r) u with h' | h'
  · rw [hΦ.eq_one u h', abs_lt]
    constructor <;> linarith [hu.2, hr0]
  · exact (hΦ.abs_sub_le u ⟨h.le, h'.le⟩).trans_lt hr

namespace IsFibredBand

variable (hb : IsFibredBand e a w)
include hb

/-- Before the first corner the loop runs along the curve. -/
lemma cornerCurve_of_le {t : ℝ} (h0 : Φ (2 * t) = 0) (ht : 2 * t < w) :
    cornerCurve e a w Φ t = a (2 * t) := by
  rw [cornerCurve]
  split_ifs with h
  · rw [h0, sub_zero, hb.fibre _ (abs_lt.2 ⟨h.1, ht⟩)]
  · simpa using a.periodic.sub_eq (2 * t)

/-- After the second corner the loop runs along the curve. -/
lemma cornerCurve_of_ge {t : ℝ} (h1 : Φ (2 * t) = 1) (ht : 1 - w < 2 * t) :
    cornerCurve e a w Φ t = a (2 * t - 1) := by
  rw [cornerCurve]
  split_ifs with h
  · rw [h1, ← hb.fibre _ (abs_lt.2 (show -w < 2 * t - 1 ∧ 2 * t - 1 < w from
      ⟨by linarith, by linarith [h.2]⟩))]
    simpa using hb.band.periodic 0 (2 * t - 1)
  · rfl

/-- The path of a smooth family of corner paths is smooth. -/
lemma contMDiffAt_cornerCurve {Φ : ℝ → ℝ → ℝ} (hΦ : ∀ s, IsCornerPath r (Φ s))
    (hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => Φ z.1 z.2) (hr : r < w) (z : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun z => cornerCurve e a w (Φ z.1) z.2) z := by
  have hw := hb.band.pos
  have hw' := hb.width_lt
  have h2 : ContDiff ℝ ∞ fun y : ℝ × ℝ => 2 * y.2 := contDiff_const.mul contDiff_snd
  have hev : ∀ {S : Set ℝ}, IsOpen S → 2 * z.2 ∈ S → ∀ᶠ y : ℝ × ℝ in 𝓝 z, 2 * y.2 ∈ S :=
    fun hS hz => h2.continuous.continuousAt.eventually (hS.mem_nhds hz)
  by_cases hin : 2 * z.2 ∈ Ioo (-w) (1 + w)
  · have hp : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
      ((Φ y.1 (2 * y.2), 2 * y.2 - Φ y.1 (2 * y.2)) : ℝ × ℝ) :=
      have h := hs.comp (contDiff_fst.prodMk h2)
      h.prodMk (h2.sub h)
    refine ((hb.band.contMDiffAt _ ((hΦ z.1).mem_strip hr hin)).comp z
      (f := fun y : ℝ × ℝ => ((Φ y.1 (2 * y.2), 2 * y.2 - Φ y.1 (2 * y.2)) : ℝ × ℝ))
      hp.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hev isOpen_Ioo hin] with y hy
    rw [comp_apply, cornerCurve, if_pos hy]
  have hc : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
    (fun y => a (f y)) z :=
    fun hf => (a.contMDiff_toFun.comp hf.contMDiff).contMDiffAt
  rcases le_or_gt (2 * z.2) (-w) with h | h
  · refine (hc h2).congr_of_eventuallyEq ?_
    filter_upwards [hev isOpen_Iio (show 2 * z.2 < -r by linarith)] with y hy
    have hy' : 2 * y.2 < -r := hy
    exact hb.cornerCurve_of_le ((hΦ _).eq_zero _ hy'.le) (by linarith [(hΦ 0).nonneg])
  · have h' : 1 + w ≤ 2 * z.2 := not_lt.1 fun h' => hin ⟨h, h'⟩
    refine (hc (f := fun y : ℝ × ℝ => 2 * y.2 - 1) (h2.sub contDiff_const)).congr_of_eventuallyEq ?_
    filter_upwards [hev isOpen_Ioi (show max (1 + r) (1 - w) < 2 * z.2 from
      max_lt (by linarith) (by linarith))] with y hy
    have hy' : max (1 + r) (1 - w) < 2 * y.2 := hy
    exact hb.cornerCurve_of_ge ((hΦ _).eq_one _ ((le_max_left _ _).trans hy'.le))
      ((le_max_right _ _).trans_lt hy')

/-- The values of the path agree near the ends of a period. -/
lemma cornerCurve_add_one {t : ℝ} (ht : t ∈ Ioo (-(1 / 4) - 1 / 8 : ℝ) (-(1 / 4) + 1 / 8)) :
    cornerCurve e a w Φ (t + 1) = cornerCurve e a w Φ t := by
  have hw := hb.width_lt
  have hw0 := hb.band.pos
  rw [cornerCurve, cornerCurve, if_neg (fun h => by linarith [h.2, ht.1]),
    if_neg (fun h => by linarith [h.1, ht.2])]
  rw [show 2 * (t + 1) - 1 = 2 * t - 1 + 1 + 1 by ring, a.periodic, a.periodic]

/-- The path is injective over a period. -/
lemma injOn_cornerCurve (hΦ : IsCornerPath r Φ) (hr : r < w) :
    InjOn (cornerCurve e a w Φ) (Ico (-(1 / 4) : ℝ) (-(1 / 4) + 1)) := by
  have hw := hb.band.pos
  have hw' := hb.width_lt
  -- a point outside the band is none inside
  have hmixed : ∀ s t : ℝ, 2 * s ∈ Ioo (-w) (1 + w) → 2 * t ∉ Ioo (-w) (1 + w) →
      t ∈ Ico (-(1 / 4) : ℝ) (-(1 / 4) + 1) →
      cornerCurve e a w Φ s ≠ cornerCurve e a w Φ t := fun s t hs ht htI h => by
    rw [cornerCurve, cornerCurve, if_pos hs, if_neg ht] at h
    rcases le_or_gt (2 * t) (-w) with h' | h'
    · refine hb.avoid (2 * t + 1) ⟨by linarith [htI.1], by linarith⟩ ⟨_, hΦ.mem_strip hr hs, ?_⟩
      rw [h, show 2 * t + 1 = 2 * t - 1 + 1 + 1 by ring, a.periodic, a.periodic]
    · have : 1 + w ≤ 2 * t := not_lt.1 fun h'' => ht ⟨h', h''⟩
      exact hb.avoid (2 * t - 1) ⟨by linarith, by linarith [htI.2]⟩ ⟨_, hΦ.mem_strip hr hs, h⟩
  intro s hs t ht h
  by_cases h₁ : 2 * s ∈ Ioo (-w) (1 + w)
  · by_cases h₂ : 2 * t ∈ Ioo (-w) (1 + w)
    · rw [cornerCurve, cornerCurve, if_pos h₁, if_pos h₂] at h
      obtain ⟨e₂, m, e₁⟩ := hb.band.injective_mod _ (hΦ.mem_strip hr h₁) _
        (hΦ.mem_strip hr h₂) h
      obtain ⟨a₁, a₂⟩ := hΦ.mem_Icc (2 * s)
      obtain ⟨b₁, b₂⟩ := hΦ.mem_Icc (2 * t)
      simp only at e₁ e₂
      have hm : -1 ≤ m ∧ m ≤ 1 := by
        have h₁' : ((-1 : ℤ) : ℝ) ≤ m := by push_cast; linarith
        have h₂' : (m : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
        exact ⟨by exact_mod_cast h₁', by exact_mod_cast h₂'⟩
      obtain ⟨hm₁, hm₂⟩ := hm
      interval_cases m
      · push_cast at e₁
        linarith [hΦ.one_lt_of_eq_one (2 * s) (by linarith),
          hΦ.neg_of_eq_zero (2 * t) (by linarith)]
      · push_cast at e₁
        linarith
      · push_cast at e₁
        linarith [hΦ.one_lt_of_eq_one (2 * t) (by linarith),
          hΦ.neg_of_eq_zero (2 * s) (by linarith)]
    · exact absurd h (hmixed s t h₁ h₂ ht)
  · by_cases h₂ : 2 * t ∈ Ioo (-w) (1 + w)
    · exact absurd h.symm (hmixed t s h₂ h₁ hs)
    · rw [cornerCurve, cornerCurve, if_neg h₁, if_neg h₂] at h
      obtain ⟨n, hn⟩ := a.injective_mod _ _ h
      have hs' : 2 * s ≤ -w ∨ 1 + w ≤ 2 * s := by
        by_contra hh; push Not at hh; exact h₁ hh
      have ht' : 2 * t ≤ -w ∨ 1 + w ≤ 2 * t := by
        by_contra hh; push Not at hh; exact h₂ hh
      have hbd : |(n : ℝ)| < 2 ∧ (n = 1 ∨ n = -1 → False) := by
        refine ⟨abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩, ?_⟩
        rintro (rfl | rfl) <;> push_cast at hn <;>
          rcases hs' with h₃ | h₃ <;> rcases ht' with h₄ | h₄ <;>
          linarith [hs.1, hs.2, ht.1, ht.2]
      obtain ⟨hlt, hne⟩ := hbd
      obtain ⟨hn₁, hn₂⟩ : -2 < n ∧ n < 2 := by
        obtain ⟨l₁, l₂⟩ := abs_lt.1 hlt
        exact ⟨by exact_mod_cast l₁, by exact_mod_cast l₂⟩
      obtain rfl : n = 0 := by
        by_contra h0
        exact hne (by omega)
      push_cast at hn
      linarith

/-- The path is immersed. -/
lemma mfderiv_cornerCurve_ne_zero (hΦ : IsCornerPath r Φ) (hr : r < w) (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 2) (cornerCurve e a w Φ) t (1 : ℝ) ≠ 0 := by
  have hcurve : ∀ c : ℝ, mfderiv 𝓘(ℝ) (𝓡 2) (fun s : ℝ => a (2 * s - c)) t (1 : ℝ) ≠ 0 :=
    fun c h => by
    have hd : HasDerivAt (fun s : ℝ => 2 * s - c) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const c
    have hc := mfderiv_comp (I' := 𝓘(ℝ)) t (g := a.toFun) (f := fun s : ℝ => 2 * s - c)
      (a.contMDiff_toFun.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at hc
    rw [show (fun s : ℝ => a (2 * s - c)) = a.toFun ∘ fun s => 2 * s - c from rfl, hc] at h
    set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡 2) a.toFun (2 * t - c)
    have h' : L ((1 : ℝ) • (2 : ℝ)) = 0 := h
    rw [one_smul, show (2 : ℝ) = (2 : ℝ) • (1 : ℝ) by simp, map_smul, smul_eq_zero] at h'
    exact a.immersion _ (h'.resolve_left two_ne_zero)
  by_cases hin : 2 * t ∈ Ioo (-w) (1 + w)
  · intro h
    set p : ℝ → ℝ × ℝ := fun s => (Φ (2 * s), 2 * s - Φ (2 * s))
    have hd : HasDerivAt p (2 * deriv Φ (2 * t), 2 - 2 * deriv Φ (2 * t)) t := by
      have h₁ : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have h₂ := ((hΦ.contDiff.differentiable (by simp)) (2 * t)).hasDerivAt.comp t h₁
      rw [mul_comm] at h₂
      exact h₂.prodMk (h₁.sub h₂)
    have hev : cornerCurve e a w Φ =ᶠ[𝓝 t] e ∘ p := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hin)] with s hs
      exact if_pos hs
    have hmem : p t ∈ strip w := hΦ.mem_strip hr hin
    rw [hev.mfderiv_eq, mfderiv_comp t ((hb.band.contMDiffAt _ hmem).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
    have hinj := (hb.band.bijective_mfderiv _ hmem).1
    set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (p t)
    have h' : D ((1 : ℝ) • (2 * deriv Φ (2 * t), 2 - 2 * deriv Φ (2 * t))) = 0 := h
    rw [one_smul, ← map_zero D] at h'
    have h0 : ((2 * deriv Φ (2 * t), 2 - 2 * deriv Φ (2 * t)) : ℝ × ℝ) = 0 := hinj h'
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h0
    simp only [Prod.fst_zero, Prod.snd_zero] at h₁ h₂
    linarith
  have hr0 := hΦ.nonneg
  rcases le_or_gt (2 * t) (-w) with h | h
  · have hev : cornerCurve e a w Φ =ᶠ[𝓝 t] fun s => a (2 * s - 0) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (isOpen_Iio.mem_nhds (show 2 * t ∈ Iio (min (-r) 0) from
          lt_min (show 2 * t < -r by linarith) (show 2 * t < 0 by linarith [hb.band.pos])))]
            with s hs
      obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (show 2 * s < min (-r) 0 from hs)
      rw [sub_zero, hb.cornerCurve_of_le (hΦ.eq_zero _ h₁.le) (by linarith [hb.band.pos])]
    rw [hev.mfderiv_eq]
    exact hcurve 0
  · have h' : 1 + w ≤ 2 * t := not_lt.1 fun h' => hin ⟨h, h'⟩
    have hev : cornerCurve e a w Φ =ᶠ[𝓝 t] fun s => a (2 * s - 1) := by
      filter_upwards [(continuous_const.mul continuous_id).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (show 2 * t ∈ Ioi (max (1 + r) 1) from
          max_lt (show 1 + r < 2 * t by linarith) (show 1 < 2 * t by linarith [hb.band.pos])))]
            with s hs
      obtain ⟨h₁, h₂⟩ := max_lt_iff.1 (show max (1 + r) 1 < 2 * s from hs)
      rw [hb.cornerCurve_of_ge (hΦ.eq_one _ h₁.le) (by linarith [hb.band.pos])]
    rw [hev.mfderiv_eq]
    exact hcurve 1

/-- The loops of the corner paths between two corner paths form a smooth family of simple closed
curves. -/
theorem exists_cornerLoopFamily {Ψ : ℝ → ℝ} (hΦ : IsCornerPath r Φ) (hΨ : IsCornerPath r Ψ)
    (hr : r < w) :
    ∃ L : ℝ × ℝ → F, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ L ∧ (∀ u t, L (u, t + 1) = L (u, t)) ∧
      ∀ u, ∃ γ : SimpleClosedCurve (𝓡 2) F, (∀ t, γ t = L (u, t)) ∧
        γ.range = cornerRange e a w
          (fun v => (1 - Real.smoothTransition u) * Φ v + Real.smoothTransition u * Ψ v) ∧
        ∀ t ∈ Icc (-(1 / 4) : ℝ) (3 / 4), ∀ᶠ v in 𝓝 t, γ v = cornerCurve e a w
          (fun v => (1 - Real.smoothTransition u) * Φ v + Real.smoothTransition u * Ψ v) v := by
  set c : ℝ → ℝ → ℝ := fun s u =>
    (1 - Real.smoothTransition s) * Φ u + Real.smoothTransition s * Ψ u with hc
  have hpath : ∀ s, IsCornerPath r (c s) := fun s =>
    hΦ.combination hΨ (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hθ : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hcs : ContDiff ℝ ∞ fun z : ℝ × ℝ => c z.1 z.2 :=
    ((contDiff_const.sub hθ).mul (hΦ.contDiff.comp contDiff_snd)).add
      (hθ.mul (hΨ.contDiff.comp contDiff_snd))
  obtain ⟨L, hL, hLper, hLC, hLγ⟩ := exists_loopFamily (I := 𝓡 2)
    (C := fun z => cornerCurve e a w (c z.1) z.2) (lo := -(1 / 4)) (δ := 1 / 8) (by norm_num)
    (fun u t _ => hb.contMDiffAt_cornerCurve hpath hcs hr (u, t))
    fun u t ht => hb.cornerCurve_add_one ht
  refine ⟨L, hL, hLper, fun u => ?_⟩
  obtain ⟨γ, hγu⟩ := hLγ u (hb.injOn_cornerCurve (hpath u) hr)
    fun t _ => hb.mfderiv_cornerCurve_ne_zero (hpath u) hr t
  have hev : ∀ t ∈ Icc (-(1 / 4) : ℝ) (3 / 4), ∀ᶠ v in 𝓝 t, γ v = cornerCurve e a w (c u) v :=
    fun t ht => (hLC u t ⟨ht.1, by linarith [ht.2]⟩).mono fun v hv => (hγu v).trans hv
  refine ⟨γ, hγu, ?_, hev⟩
  rw [SimpleClosedCurve.range, ← γ.periodic.image_Icc one_pos (-(1 / 4)), cornerRange,
    show (-(1 / 4) : ℝ) + 1 = 3 / 4 by norm_num]
  exact image_congr fun t ht => (hev t ht).self_of_nhds

omit hb in
/-- The loop of a corner path stays in a set which holds the band and the curve. -/
theorem cornerRange_subset {U : Set F} (hbU : e '' strip w ⊆ U) (haU : a.range ⊆ U)
    (hΦ : IsCornerPath r Φ) (hr : r < w) : cornerRange e a w Φ ⊆ U := by
  rintro _ ⟨t, -, rfl⟩
  rw [cornerCurve]
  split_ifs with hin
  · exact hbU (mem_image_of_mem e (hΦ.mem_strip hr hin))
  · exact haU (mem_range_self _)

/-- Every corner path gives a simple closed curve, and any two such curves differ by an isotopy
inside each open set that holds the band and the curve. -/
theorem exists_isIsotopicToIdIn_cornerLoops [T2Space F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U) (hbU : e '' strip w ⊆ U)
    (haU : a.range ⊆ U) {Ψ : ℝ → ℝ} (hΦ : IsCornerPath r Φ) (hΨ : IsCornerPath r Ψ) (hr : r < w) :
    ∃ γ δ : SimpleClosedCurve (𝓡 2) F, γ.range = cornerRange e a w Φ ∧
      δ.range = cornerRange e a w Ψ ∧ ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' γ.range = δ.range := by
  obtain ⟨L, hL, hLper, hfam⟩ := hb.exists_cornerLoopFamily hΦ hΨ hr
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_of_family o hL
    (fun u _ => (hfam u).imp fun _ h => h.1) hLper hU fun u _ t => by
      obtain ⟨γ, hγu, hγr, -⟩ := hfam u
      exact cornerRange_subset hbU haU (hΦ.combination hΨ (Real.smoothTransition.nonneg u)
        (Real.smoothTransition.le_one u)) hr (hγr ▸ ⟨t, hγu t⟩)
  obtain ⟨γ, hγ0, hr0, -⟩ := hfam 0
  obtain ⟨δ, hδ1, hr1, -⟩ := hfam 1
  refine ⟨γ, δ, by simpa using hr0, by simpa using hr1, h, hh, ?_⟩
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg Set.range (funext fun t => by simp [comp_apply, hγ0, hδ1, hmove])

end IsFibredBand

/-- Half of the symmetry of the standard loop in two bands that agree, with the coordinates
exchanged, on a square about the crossing. -/
lemma cornerRange_subset_swap {e' : ℝ × ℝ → F} {b : SimpleClosedCurve (𝓡 2) F} {w' δ ε : ℝ}
    (hb : IsFibredBand e a w) (hb' : IsFibredBand e' b w')
    (hcore : ∀ x, e (x, 0) = b x) (hcore' : ∀ x, e' (x, 0) = a x)
    (hswap : ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x))
    (hε : 0 < ε) (hεw : ε < w) (hεw' : ε < w') (hεδ : 2 * ε < δ) :
    cornerRange e' b w' (cornerPath ε) ⊆ cornerRange e a w (cornerPath ε) := by
  have hw := hb.band.pos
  have hw₁ := hb.width_lt
  have hw'₁ := hb'.width_lt
  rintro _ ⟨t, ⟨ht₁, ht₂⟩, rfl⟩
  have hlow : 2 * t ≤ 1 - ε → cornerPath ε (2 * t) = cornerRise ε (2 * t) := cornerPath_of_le hε
  rcases le_or_gt (2 * t) (-ε) with h | h
  · -- along `b` before the first corner
    have h0 : cornerPath ε (2 * t) = 0 := by rw [hlow (by linarith), cornerRise_of_le hε h]
    rw [hb'.cornerCurve_of_le h0 (by linarith)]
    refine ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have h1 : cornerPath ε (2 * (t + 1 / 2)) = 2 * t + 1 := by
      rw [cornerPath_of_le hε (by linarith), cornerRise_of_ge hε (by linarith)]
      ring
    rw [cornerCurve, if_pos ⟨by linarith, by linarith⟩, h1,
      show 2 * (t + 1 / 2) - (2 * t + 1) = 0 by ring, hcore]
    exact b.periodic _
  rcases le_or_gt (2 * t) ε with h' | h'
  · -- the first corner
    have habs : |2 * t| ≤ ε := abs_le.2 ⟨h.le, h'⟩
    obtain ⟨hk₁, hk₂⟩ := cornerRise_bounds hε (2 * t)
    have hm : max (2 * t) 0 ≤ ε := max_le h' hε.le
    have hkt : cornerRise ε (2 * t) - 2 * t < 2 * ε := by
      rcases max_cases (2 * t) 0 with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] at hk₂ <;> linarith
    refine ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [cornerCurve, if_pos ⟨by linarith, by linarith⟩, cornerCurve,
      if_pos ⟨by linarith, by linarith⟩, show 2 * (t + 1 / 2) = 1 + 2 * t by ring,
      cornerPath_add_one hε (by linarith) habs, hlow (by linarith), hswap _ _
        (abs_lt.2 ⟨by linarith [le_max_right (2 * t) 0], by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith [le_max_left (2 * t) 0]⟩),
      show 1 + 2 * t - (1 + (2 * t - cornerRise ε (2 * t))) = cornerRise ε (2 * t) by ring,
        add_comm 1,
      hb.band.periodic]
  rcases le_or_gt (2 * t) (1 - ε) with h'' | h''
  · -- along `a`
    rw [cornerCurve, if_pos ⟨by linarith, by linarith⟩, hlow h'', cornerRise_of_ge hε h'.le,
      sub_self,
      hcore']
    rcases le_or_gt t (1 / 4) with hq | hq
    · refine ⟨t + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hb.cornerCurve_of_ge _ (by linarith)]
      · congr 1
        ring
      · rw [cornerPath_of_ge hε (by linarith), cornerRise_of_ge hε (by linarith)]
        ring
    · refine ⟨t - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hb.cornerCurve_of_le _ (by linarith), show 2 * (t - 1 / 2) = 2 * t - 1 by ring,
        a.periodic.sub_eq]
      rw [cornerPath_of_le hε (by linarith), cornerRise_of_le hε (by linarith)]
  rcases le_or_gt (1 + ε) (2 * t) with h''' | h'''
  · -- along `b` after the second corner
    have h1 : cornerPath ε (2 * t) = 1 := by
      rw [cornerPath_of_ge hε (by linarith), cornerRise_of_ge hε (by linarith)]
      ring
    rw [hb'.cornerCurve_of_ge h1 (by linarith)]
    refine ⟨t - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have h0 : cornerPath ε (2 * (t - 1 / 2)) = 2 * t - 1 := by
      rw [cornerPath_of_le hε (by linarith), cornerRise_of_ge hε (by linarith)]
      ring
    rw [cornerCurve, if_pos ⟨by linarith, by linarith⟩, h0,
      show 2 * (t - 1 / 2) - (2 * t - 1) = 0 by ring, hcore]
  · -- the second corner
    have habs : |2 * t - 1| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hk₁, hk₂⟩ := cornerRise_bounds hε (2 * t - 1)
    have hm : max (2 * t - 1) 0 ≤ ε := max_le (by linarith) hε.le
    have hkt : cornerRise ε (2 * t - 1) - (2 * t - 1) < 2 * ε := by
      rcases max_cases (2 * t - 1) 0 with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rw [hx] at hk₂ <;> linarith
    have hs : cornerPath ε (2 * t) = 1 + (2 * t - 1 - cornerRise ε (2 * t - 1)) := by
      rw [cornerPath_of_ge hε (by linarith)]
      ring
    refine ⟨t - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [cornerCurve, if_pos ⟨by linarith, by linarith⟩, cornerCurve,
      if_pos ⟨by linarith, by linarith⟩, show 2 * (t - 1 / 2) = 2 * t - 1 by ring,
      cornerPath_of_le hε (by linarith), hs,
      show 2 * t - (1 + (2 * t - 1 - cornerRise ε (2 * t - 1))) = cornerRise ε (2 * t - 1) by ring,
      add_comm 1, hb'.band.periodic, hswap _ _
        (abs_lt.2 ⟨by linarith, by linarith [le_max_left (2 * t - 1) 0]⟩)
        (abs_lt.2 ⟨by linarith [le_max_right (2 * t - 1) 0], by linarith⟩)]

/-- The standard loops in two bands that agree, with the coordinates exchanged, on a square about
the crossing have the same points. -/
theorem cornerRange_comm {e' : ℝ × ℝ → F} {b : SimpleClosedCurve (𝓡 2) F} {w' δ ε : ℝ}
    (hb : IsFibredBand e a w) (hb' : IsFibredBand e' b w')
    (hcore : ∀ x, e (x, 0) = b x) (hcore' : ∀ x, e' (x, 0) = a x)
    (hswap : ∀ x y, |x| < δ → |y| < δ → e' (x, y) = e (y, x))
    (hε : 0 < ε) (hεw : ε < w) (hεw' : ε < w') (hεδ : 2 * ε < δ) :
    cornerRange e' b w' (cornerPath ε) = cornerRange e a w (cornerPath ε) :=
  (cornerRange_subset_swap hb hb' hcore hcore' hswap hε hεw hεw' hεδ).antisymm
    (cornerRange_subset_swap hb' hb hcore' hcore (fun x y hx hy => (hswap y x hy hx).symm) hε hεw'
      hεw hεδ)

end Canon
