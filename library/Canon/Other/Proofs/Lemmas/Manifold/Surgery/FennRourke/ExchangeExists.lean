import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.Exchange

/-!
# Completing a link to an exchange

A framed link one component of which runs along the nearer arc in coordinates about another one,
a little beyond the ends of the arc as well, is the first link of an exchange: the further arc
may be put in place of the nearer one.

## Main results

* `Canon.SpatialFramedLink.exists_isTubeExchangeVia`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Inside the bend the arcs stay within radius two. -/
lemma arcRadius_lt_two {y : ℝ} (h : |y| < 2) : arcRadius y < 2 := by
  rcases le_or_gt 1 |y| with h1 | h1
  · rwa [arcRadius_of_one_le h1]
  · nlinarith [sq_arcRadius y, sq_abs y, abs_nonneg y, arcBend_nonneg y, arcBend_le_one y,
      arcRadius_pos y]

/-- Two points of the further arc that differ by a period are the same. -/
lemma eq_of_farArc_eq_add {y z : ℝ} {k : ℤ} (h : farArc y = farArc z + ((k : ℝ), 0)) : y = z := by
  simp only [farArc, Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero, Complex.ofReal_inj] at h
  have hy := abs_le.1 (abs_arcTurn_le y)
  have hz := abs_le.1 (abs_arcTurn_le z)
  have hk : k = 0 := by
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have : -1 < k := by exact_mod_cast h1
    have : k < 1 := by exact_mod_cast h2
    omega
  refine injective_nearArc ?_
  simp only [hk, Int.cast_zero, add_zero, sub_right_inj] at h
  simp [nearArc, h.1, h.2]

/-- The turn and radius of the further arc do not stand still together. -/
lemma deriv_farArc_ne_zero (y : ℝ) : deriv farArc y ≠ 0 := fun e => by
  have h1 := (contDiff_arcTurn.differentiable (by simp) y).hasDerivAt.const_sub (1 / 2 : ℝ)
  have h2 := (contDiff_arcRadius.differentiable (by simp) y).hasDerivAt.ofReal_comp
  rw [show farArc = fun z => (1 / 2 - arcTurn z, (arcRadius z : ℂ)) from rfl,
    (h1.prodMk h2).deriv, Prod.mk_eq_zero, neg_eq_zero, Complex.ofReal_eq_zero] at e
  have hs := ((contDiff_arcRadius.differentiable (by simp) y).hasDerivAt.mul
    ((Real.hasDerivAt_sin _).comp y
      ((contDiff_arcTurn.differentiable (by simp) y).hasDerivAt.const_mul (2 * Real.pi)))).deriv
  rw [show arcRadius * (Real.sin ∘ fun x => 2 * Real.pi * arcTurn x) = id from
    funext fun x => (arcRadius_mul_cos_sin x).2, deriv_id, e.1, e.2] at hs
  simp at hs

/-- Coordinates of period one have the same derivative a period on. -/
lemma fderiv_uncurry_add_int {G : ℝ → ℂ → E} (hG : ∀ x w, G (x + 1) w = G x w) (p : ℝ × ℂ)
    (k : ℤ) : fderiv ℝ (uncurry G) (p + ((k : ℝ), 0)) = fderiv ℝ (uncurry G) p := by
  have he : (fun q : ℝ × ℂ => uncurry G (q + ((k : ℝ), 0))) = uncurry G := funext fun q => by
    have hper : Periodic (fun x => G x q.2) 1 := fun x => hG x _
    simpa [uncurry] using hper.int_mul k q.1
  rw [← fderiv_comp_add_right, he]

namespace SpatialFramedLink

/-- A link with a component along the nearer arc in coordinates about another one, up to a little
beyond its ends, is exchanged to some link. -/
theorem exists_isTubeExchangeVia (L : SpatialFramedLink) {G : ℝ → ℂ → E}
    {i j : Fin L.numComponents} (hij : i ≠ j) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hG : IsFrameMap G)
    (hemb : IsEmbeddedNear G {p | ‖p.2‖ < 3}) (haxis : L.curve j = fun t => G t 0)
    (hfr : AreFramingsHomotopic (L.curve j) (L.framing j) (frameField G))
    (havoid : ∀ k, k ≠ i → k ≠ j → ∀ t x w, ‖w‖ < 2 → L.curve k t ≠ G x w)
    (hin : ∀ u ∈ Icc (-(1 / 32) : ℝ) (17 / 32), L.curve i u = uncurry G (nearArc (8 * u - 2)) ∧
      L.framing i u = σ • tubeNormal G (nearArc (8 * u - 2)))
    (hout : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, ∀ x w, ‖w‖ < 2 → L.curve i u ≠ G x w) :
    ∃ (L' : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      IsTubeExchangeVia G L L' e i j σ := by
  set p : ℝ → ℝ × ℂ := fun u => farArc (8 * u - 2)
  have hp : ContDiff ℝ ∞ p :=
    contDiff_farArc.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hp3 : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ‖(p u).2‖ < 3 := fun u hu => by
    have := arcRadius_le_two (y := 8 * u - 2) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    simp only [p, farArc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (arcRadius_pos _)]
    linarith
  have hGd := hG.contDiff.differentiable (by simp)
  have hN : ContDiff ℝ ∞ fun u => σ • tubeNormal G (p u) :=
    (((hG.contDiff.fderiv_right (m := ∞) (by simp)).comp hp).clm_apply
      contDiff_const).const_smul σ
  -- near the ends the two arcs agree
  have hsame : ∀ u ∈ Icc (-(1 / 32) : ℝ) (17 / 32), 1 ≤ |8 * u - 2| →
      uncurry G (p u) = L.curve i u ∧ σ • tubeNormal G (p u) = L.framing i u := fun u hu hy => by
    obtain ⟨k, hk⟩ := farArc_eq_nearArc_add hy
    obtain ⟨h1, h2⟩ := hin u hu
    have hper : Periodic (fun x => G x (nearArc (8 * u - 2)).2) 1 := fun x => hG.periodic x _
    constructor
    · rw [h1, show p u = _ from hk]
      simpa [uncurry] using hper.int_mul k (nearArc (8 * u - 2)).1
    · rw [h2, show p u = _ from hk, tubeNormal, fderiv_uncurry_add_int hG.periodic]
      rfl
  have hmid : ∀ᶠ u in 𝓝 (1 / 2 : ℝ),
      u ∈ Icc (-(1 / 32) : ℝ) (17 / 32) ∧ 1 ≤ |8 * u - 2| := by
    filter_upwards [Ioo_mem_nhds (show (3 / 8 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 17 / 32 by norm_num)] with u hu
    exact ⟨⟨by linarith [hu.1], hu.2.le⟩, le_abs.2 (.inl (by linarith [hu.1]))⟩
  have hzero : ∀ᶠ u in 𝓝 (0 : ℝ),
      u ∈ Icc (-(1 / 32) : ℝ) (17 / 32) ∧ 1 ≤ |8 * u - 2| := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 32) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 8 by norm_num)] with u hu
    exact ⟨⟨hu.1.le, by linarith [hu.2]⟩, le_abs.2 (.inr (by linarith [hu.2]))⟩
  -- the patched curve and field
  let patch : (ℝ → E) → (ℝ → E) → ℝ → E := fun a b =>
    periodicContinuation one_pos fun u => if u ≤ 1 / 2 then a u else b u
  have patch_spec : ∀ a b : ℝ → E, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → Periodic b 1 →
      a =ᶠ[𝓝 (1 / 2)] b → a =ᶠ[𝓝 0] b →
      ContDiff ℝ ∞ (patch a b) ∧ Periodic (patch a b) 1 ∧
        (∀ u ∈ Icc (0 : ℝ) (1 / 2), patch a b =ᶠ[𝓝 u] a) ∧
        ∀ u ∈ Icc (1 / 2 : ℝ) 1, patch a b =ᶠ[𝓝 u] b := by
    intro a b ha hb hbp hm hz
    set f : ℝ → E := fun u => if u ≤ 1 / 2 then a u else b u with hf
    have hfa : ∀ u ≤ (1 / 2 : ℝ), f =ᶠ[𝓝 u] a := fun u hu => by
      rcases hu.eq_or_lt with rfl | h
      · filter_upwards [hm] with v hv
        simp only [hf, hv, ite_self]
      · filter_upwards [Iio_mem_nhds h] with v hv
        simp only [hf, if_pos (show v ≤ 1 / 2 from le_of_lt hv)]
    have hfb : ∀ u ≥ (1 / 2 : ℝ), f =ᶠ[𝓝 u] b := fun u hu => by
      rcases hu.eq_or_lt with rfl | h
      · filter_upwards [hm] with v hv
        simp only [hf, hv, ite_self]
      · filter_upwards [Ioi_mem_nhds h] with v hv
        simp only [hf, if_neg (not_le.2 (show 1 / 2 < v from hv))]
    have hjoin : ∀ᶠ t in 𝓝 (0 : ℝ), f (t + 1) = f t := by
      filter_upwards [hz, hfa 0 (by norm_num), lt_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)]
        with t h1 h2 h3
      rw [h2, h1, hf]
      simp only [if_neg (show ¬t + 1 ≤ 1 / 2 by linarith), hbp t]
    refine ⟨contDiff_periodicContinuation one_pos (contDiff_ite_le ha hb hm) hjoin,
      periodicContinuation_periodic one_pos _, fun u hu =>
        (periodicContinuation_eventuallyEq one_pos hjoin
          ⟨hu.1, by linarith [hu.2]⟩).trans (hfa u hu.2), fun u hu => ?_⟩
    rcases hu.2.eq_or_lt with rfl | h
    · have h0 : patch a b =ᶠ[𝓝 0] b := ((periodicContinuation_eventuallyEq one_pos hjoin
        ⟨le_rfl, one_pos⟩).trans (hfa 0 (by norm_num))).trans hz
      have ht : Tendsto (fun t : ℝ => t - 1) (𝓝 1) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (1 : ℝ) (f := fun t : ℝ => t - 1)
      filter_upwards [ht.eventually h0] with t h'
      have e1 := periodicContinuation_periodic one_pos f (t - 1)
      have e2 := hbp (t - 1)
      rw [sub_add_cancel] at e1 e2
      exact e1.trans (h'.trans e2.symm)
    · exact (periodicContinuation_eventuallyEq one_pos hjoin
        ⟨by linarith [hu.1], h⟩).trans (hfb u hu.1)
  obtain ⟨hcs, hcp, hca, hcb⟩ := patch_spec (fun u => uncurry G (p u)) (L.curve i)
    (hG.contDiff.comp hp) (L.smooth i) (L.periodic i) (hmid.mono fun u hu => (hsame u hu.1 hu.2).1)
    (hzero.mono fun u hu => (hsame u hu.1 hu.2).1)
  obtain ⟨hws, hwp, hwa, hwb⟩ := patch_spec (fun u => σ • tubeNormal G (p u)) (L.framing i)
    hN (L.isFraming i).smooth (L.isFraming i).periodic
    (hmid.mono fun u hu => (hsame u hu.1 hu.2).2) (hzero.mono fun u hu => (hsame u hu.1 hu.2).2)
  set c := patch (fun u => uncurry G (p u)) (L.curve i)
  set w := patch (fun u => σ • tubeNormal G (p u)) (L.framing i)
  have hcd : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt c
      (fderiv ℝ (uncurry G) (p u) (deriv p u)) u := fun u hu =>
    ((hGd _).hasFDerivAt.comp_hasDerivAt u
      (hp.differentiable (by simp) u).hasDerivAt).congr_of_eventuallyEq (hca u hu)
  have hpd : ∀ u, deriv p u = (8 : ℝ) • deriv farArc (8 * u - 2) := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => 8 * u - 2) 8 u := by
      simpa using ((hasDerivAt_id' u).const_mul (8 : ℝ)).sub_const 2
    exact ((contDiff_farArc.differentiable (by simp) _).hasDerivAt.scomp u h1).deriv
  have hdne : ∀ u ∈ Ico (0 : ℝ) 1, deriv c u ≠ 0 ∧ ∀ d : ℝ, w u ≠ d • deriv c u := fun u hu => by
    rcases le_or_gt u (1 / 2) with h | h
    · have hu' : u ∈ Icc (0 : ℝ) (1 / 2) := ⟨hu.1, h⟩
      have hinj := hemb.2 (p u) (hp3 u hu')
      rw [(hcd u hu').deriv]
      refine ⟨fun e => ?_, fun d e => ?_⟩
      · rw [← map_zero (fderiv ℝ (uncurry G) (p u))] at e
        have := hinj e
        rw [hpd] at this
        exact deriv_farArc_ne_zero _ ((smul_eq_zero.1 this).resolve_left (by norm_num))
      · rw [(hwa u hu').eq_of_nhds, tubeNormal, ← map_smul, ← map_smul] at e
        have h2 := congrArg Prod.snd (hinj e)
        have him : (deriv p u).2.im = 0 := by
          have hd : HasDerivAt (fun u => (p u).2.im) (deriv p u).2.im u :=
            (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt u
              (hp.differentiable (by simp) u).hasDerivAt
          rw [show (fun u => (p u).2.im) = fun _ => (0 : ℝ) from funext fun u => by
            simp [p, farArc]] at hd
          exact hd.unique (hasDerivAt_const u 0)
        have h3 := congrArg Complex.im h2
        simp [him] at h3
        rcases hσ with rfl | rfl <;> norm_num at h3
    · have hu' : u ∈ Icc (1 / 2 : ℝ) 1 := ⟨h.le, hu.2.le⟩
      rw [(hcb u hu').deriv_eq, (hwb u hu').eq_of_nhds]
      exact ⟨L.deriv_ne_zero i u, fun d => (L.isFraming i).ne_smul_deriv u d⟩
  have hdp : ∀ t, ∃ u ∈ Ico (0 : ℝ) 1, deriv c t = deriv c u ∧ w t = w u ∧ c t = c u ∧
      ∃ k : ℤ, t = u + k := fun t => by
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_, ?_, ?_, ⌊t⌋,
      (Int.fract_add_floor t).symm⟩
    · have hper : Periodic (deriv c) 1 := fun u => by
        rw [← deriv_comp_add_const]
        exact congrArg (fun q => deriv q u) (funext hcp)
      simpa using (hper.sub_int_mul_eq ⌊t⌋ (x := t)).symm
    · simpa using (hwp.sub_int_mul_eq ⌊t⌋ (x := t)).symm
    · simpa using (hcp.sub_int_mul_eq ⌊t⌋ (x := t)).symm
  -- a point of the new component is in the tube or on the old one
  have hpart : ∀ u ∈ Ico (0 : ℝ) 1, (u ∈ Ioo 0 (1 / 2) ∧ c u = uncurry G (p u) ∧ ‖(p u).2‖ < 2) ∨
      u ∉ Ioo (0 : ℝ) (1 / 2) ∧ c u = L.curve i u := fun u hu => by
    by_cases h : u ∈ Ioo (0 : ℝ) (1 / 2)
    · refine Or.inl ⟨h, (hca u ⟨h.1.le, h.2.le⟩).eq_of_nhds, ?_⟩
      simp only [p, farArc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (arcRadius_pos _)]
      exact arcRadius_lt_two (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
    · refine Or.inr ⟨h, ?_⟩
      rcases hu.1.eq_or_lt with rfl | h0
      · rw [(hca 0 (by norm_num)).eq_of_nhds]
        exact (hsame 0 (by norm_num) (by norm_num)).1
      · exact (hcb u ⟨not_lt.1 fun h' => h ⟨h0, h'⟩, hu.2.le⟩).eq_of_nhds
  have hclash : ∀ u ∈ Ico (0 : ℝ) 1, ∀ s, u ∈ Ioo (0 : ℝ) (1 / 2) → s ∉ Ioo (0 : ℝ) (1 / 2) →
      s ∈ Ico (0 : ℝ) 1 → c u ≠ L.curve i s := fun u hu s hui hsi hs e => by
    obtain ⟨-, hcu, hr⟩ := (hpart u hu).resolve_right fun h => h.1 hui
    rcases lt_or_ge (1 / 2) s with h | h
    · exact hout s ⟨h, hs.2⟩ _ _ hr (e.symm.trans hcu)
    · -- an end of the arc is not inside it
      obtain rfl | rfl : s = 0 ∨ s = 1 / 2 := by
        rcases hs.1.eq_or_lt with h0 | h0
        · exact Or.inl h0.symm
        · exact Or.inr (le_antisymm h (not_lt.1 fun h' => hsi ⟨h0, h'⟩))
      all_goals
        rw [← (hsame _ (by norm_num) (by norm_num)).1, hcu] at e
        obtain ⟨k, hk⟩ := hemb.1 _ (hp3 u ⟨hui.1.le, hui.2.le⟩) _ (hp3 _ (by norm_num)) e
        linarith [eq_of_farArc_eq_add hk, hui.1, hui.2]
  have hself : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k := fun s t e => by
    obtain ⟨u, hu, -, -, eu, m, rfl⟩ := hdp s
    obtain ⟨v, hv, -, -, ev, n, rfl⟩ := hdp t
    rw [eu, ev] at e
    suffices u = v from ⟨n - m, by rw [this]; push_cast; ring⟩
    by_cases hu' : u ∈ Ioo (0 : ℝ) (1 / 2) <;> by_cases hv' : v ∈ Ioo (0 : ℝ) (1 / 2)
    · rw [(hca u ⟨hu'.1.le, hu'.2.le⟩).eq_of_nhds, (hca v ⟨hv'.1.le, hv'.2.le⟩).eq_of_nhds] at e
      obtain ⟨k, hk⟩ := hemb.1 _ (hp3 u ⟨hu'.1.le, hu'.2.le⟩) _ (hp3 v ⟨hv'.1.le, hv'.2.le⟩) e
      linarith [eq_of_farArc_eq_add hk]
    · exact absurd (e.trans ((hpart v hv).resolve_left fun h => hv' h.1).2)
        (hclash u hu v hu' hv' hv)
    · exact absurd (e.symm.trans ((hpart u hu).resolve_left fun h => hu' h.1).2)
        (hclash v hv u hv' hu' hu)
    · rw [((hpart u hu).resolve_left fun h => hu' h.1).2,
        ((hpart v hv).resolve_left fun h => hv' h.1).2] at e
      obtain ⟨k, hk⟩ := (L.eq_imp i i u v e).2
      have h1 : (-1 : ℝ) < k := by linarith [hu.2, hv.1]
      have h2 : (k : ℝ) < 1 := by linarith [hu.1, hv.2]
      have : -1 < k := by exact_mod_cast h1
      have : k < 1 := by exact_mod_cast h2
      rw [hk, show k = 0 by omega, Int.cast_zero, add_zero]
  have hother : ∀ k, k ≠ i → ∀ s t, c s ≠ L.curve k t := fun k hk s t e => by
    obtain ⟨u, hu, -, -, eu, -⟩ := hdp s
    rw [eu] at e
    rcases hpart u hu with ⟨hui, hcu, hr⟩ | ⟨-, hcu⟩
    · rw [hcu] at e
      rcases eq_or_ne k j with rfl | hkj
      · rw [haxis] at e
        obtain ⟨m, hm⟩ := hemb.1 _ (hp3 u ⟨hui.1.le, hui.2.le⟩) (t, 0) (by simp) e
        simp only [p, farArc, Prod.ext_iff, Prod.snd_add, add_zero] at hm
        exact (arcRadius_pos _).ne (by exact_mod_cast hm.2)
      · exact havoid k hk hkj t _ _ hr e.symm
    · exact hk (L.eq_imp i k u t (hcu.symm.trans e)).1.symm
  let L' : SpatialFramedLink :=
    { numComponents := L.numComponents
      curve := update L.curve i c
      smooth := fun k => by
        rcases eq_or_ne k i with rfl | hk
        · simpa using hcs
        · simpa [hk] using L.smooth k
      periodic := fun k => by
        rcases eq_or_ne k i with rfl | hk
        · simpa using hcp
        · simpa [hk] using L.periodic k
      deriv_ne_zero := fun k t => by
        rcases eq_or_ne k i with rfl | hk
        · obtain ⟨u, hu, hd, -⟩ := hdp t
          simpa [hd] using (hdne u hu).1
        · simpa [hk] using L.deriv_ne_zero k t
      eq_imp := fun a b s t e => by
        rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
        · exact ⟨rfl, hself s t (by simpa using e)⟩
        · exact absurd (by simpa [hb] using e) (hother b hb s t)
        · exact L.eq_imp _ _ s t (by simpa [ha] using e)
        · rcases eq_or_ne b i with rfl | hb'
          · exact absurd (by simpa [ha] using e.symm) (hother a ha t s)
          · exact L.eq_imp a b s t (by simpa [ha, hb'] using e)
      framing := update L.framing i w
      isFraming := fun k => by
        rcases eq_or_ne k i with rfl | hk
        · simp only [update_self]
          refine ⟨hws, hwp, fun t d => ?_⟩
          obtain ⟨u, hu, hd, hw, -⟩ := hdp t
          rw [hd, hw]
          exact (hdne u hu).2 d
        · simpa [hk] using L.isFraming k }
  refine ⟨L', Equiv.refl _, hij, hσ, hG, hemb, haxis, hfr, fun k hk => ?_, havoid,
    fun u hu => hin u ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun u hu => ?_, fun u hu => ?_, hout⟩
  · simp [L', hk]
  · simp only [L', Equiv.refl_apply, update_self]
    exact ⟨(hca u hu).eq_of_nhds, (hwa u hu).eq_of_nhds⟩
  · simp only [L', Equiv.refl_apply, update_self]
    exact ⟨(hcb u hu).eq_of_nhds, (hwb u hu).eq_of_nhds⟩

end SpatialFramedLink

end Canon
