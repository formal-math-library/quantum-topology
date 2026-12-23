import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Arcs over a half turn of a band

Over a half turn a band is an open strip, which the exponential carries to the upper half plane,
the middle line to the semicircle. An embedded arc across the strip which follows the middle line
near both ends is therefore carried onto the middle line by an isotopy inside the strip.

## Main results

* `Canon.IsAnnularBand.exists_isotopy_strip_arc`: the straightened arc.
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold Topology ContDiff Real

namespace Canon

open PlaneCurves

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {e : ℝ × ℝ → F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A band is injective over turns in an interval of length one. -/
theorem IsAnnularBand.injOn_strip (he : IsAnnularBand (𝓡 2) e) {a b : ℝ} (h : b ≤ a + 1) :
    InjOn e (Ioo a b ×ˢ univ) := fun p hp q hq hpq =>
  (he.isBandOn (w := |p.2| + |q.2| + 1) (by positivity)).injOn_window ((a + b) / 2)
    ⟨show |p.2| < _ by linarith [abs_nonneg q.2], show |p.1 - (a + b) / 2| < 1 / 2 from
      abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩
    ⟨show |q.2| < _ by linarith [abs_nonneg p.2], show |q.1 - (a + b) / 2| < 1 / 2 from
      abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩⟩ hpq

/-- An embedded arc over the first half turn of a band which follows the middle line near both
ends is carried onto the middle line by an isotopy inside this strip. -/
theorem IsAnnularBand.exists_isotopy_strip_arc (he : IsAnnularBand (𝓡 2) e) {u : ℝ → F}
    (hu : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ u)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡 2) u t (1 : ℝ) ≠ 0) (hinj : InjOn u (Icc 0 1))
    (hmem : MapsTo u (Ioo 0 1) (e '' (Ioo 0 (1 / 2) ×ˢ univ))) (h0 : u 0 = e (0, 0))
    (h1 : u 1 = e (1 / 2, 0)) (hg0 : ∀ᶠ t in 𝓝 0, u t ∈ range fun x => e (x, 0))
    (hg1 : ∀ᶠ t in 𝓝 1, u t ∈ range fun x => e (x, 0)) :
    ∃ g : F → F, IsIsotopicToIdIn (𝓡 2) (e '' (Ioo 0 (1 / 2) ×ˢ univ)) g ∧
      g '' (u '' Ioo 0 1) = (fun x => e (x, 0)) '' Ioo 0 (1 / 2) := by
  have hπ := Real.pi_pos
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the exponential and the plane over the half turn
  set E : ℝ × ℝ → ℂ := fun q =>
    cexp (((2 * π * q.2 : ℝ) : ℂ) + ((2 * π * q.1 : ℝ) : ℂ) * I) with hE
  have hEre : ∀ q, (E q).re = Real.exp (2 * π * q.2) * Real.cos (2 * π * q.1) := fun q => by
    simp [hE, exp_re]
  have hEim : ∀ q, (E q).im = Real.exp (2 * π * q.2) * Real.sin (2 * π * q.1) := fun q => by
    simp [hE, exp_im]
  have hEq : ∀ p q, E p = E q → p.2 = q.2 ∧ ∃ n : ℤ, p.1 = q.1 + n := by
    intro p q h
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
    have hr := congrArg Complex.re hm
    have hi := congrArg Complex.im hm
    simp at hr hi
    exact ⟨by nlinarith, m, by nlinarith⟩
  have heq : ∀ p q, E p = E q → e p = e q := fun p q h => by
    obtain ⟨h2, m, h1⟩ := hEq p q h
    rw [show p = (q.1 + m, q.2) from Prod.ext h1 h2, he.apply_add_int]
  set L : ℂ → ℝ × ℝ := fun w => (1 / 4 - Real.arctan w.re / (2 * π), w.im / (2 * π)) with hL
  set S : Set (ℝ × ℝ) := Ioo 0 (1 / 2) ×ˢ univ with hS
  have hLS : ∀ w, L w ∈ S := fun w => by
    have h1 := Real.arctan_lt_pi_div_two w.re
    have h2 := Real.neg_pi_div_two_lt_arctan w.re
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> simp only [hL]
    · rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
    · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]; linarith
  have hEL : ∀ w, E (L w) = semiChartInv 0 1 w := fun w => by
    have e1 : 2 * π * (L w).1 = π / 2 - Real.arctan w.re := by simp only [hL]; field_simp; ring
    have e2 : 2 * π * (L w).2 = w.im := by simp only [hL]; field_simp
    apply Complex.ext
    · rw [hEre, e1, e2, Real.cos_pi_div_two_sub, Real.sin_arctan]
      simp [semiChartInv, Complex.exp_ofReal_re]
      ring
    · rw [hEim, e1, e2, Real.sin_pi_div_two_sub, Real.cos_arctan]
      simp [semiChartInv, Complex.exp_ofReal_re]
      ring
  have hLsurj : ∀ q ∈ S, ∃ w, L w = q := fun q hq => by
    refine ⟨⟨Real.tan (π / 2 - 2 * π * q.1), 2 * π * q.2⟩, Prod.ext ?_ ?_⟩
    · show 1 / 4 - Real.arctan (Real.tan (π / 2 - 2 * π * q.1)) / (2 * π) = q.1
      rw [Real.arctan_tan (by nlinarith [hq.1.2]) (by nlinarith [hq.1.1])]
      field_simp
      ring
    · show 2 * π * q.2 / (2 * π) = q.2
      field_simp
  set ψ : ℂ → F := fun w => e (L w)
  have hψi : Injective ψ := fun a b h => by
    have h' := (he.injOn_strip (by norm_num)) (hLS a) (hLS b) h
    have hr : Real.arctan a.re / (2 * π) = Real.arctan b.re / (2 * π) := by
      have := congrArg Prod.fst h'; simp only [hL] at this; linarith
    have hi : a.im / (2 * π) = b.im / (2 * π) := congrArg Prod.snd h'
    field_simp at hr hi
    exact Complex.ext (Real.arctan_injective hr) hi
  have hLc : ContDiff ℝ ∞ L :=
    (contDiff_const.sub ((Real.contDiff_arctan.comp reCLM.contDiff).div_const _)).prodMk
      (imCLM.contDiff.div_const _)
  have hψs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ := he.contMDiff.comp hLc.contMDiff
  have hψl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ := fun w => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem hψs.contMDiffOn ?_
    set k : ℝ := -((1 / (1 + w.re ^ 2)) / (2 * π))
    have hk : k ≠ 0 := neg_ne_zero.2 (by positivity)
    have hLd : HasFDerivAt L ((k • reCLM).prod ((1 / (2 * π)) • imCLM)) w := by
      have h1 : HasDerivAt (fun r : ℝ => 1 / 4 - Real.arctan r / (2 * π)) k w.re :=
        ((Real.hasDerivAt_arctan w.re).div_const (2 * π)).const_sub _
      have h2 : HasDerivAt (fun r : ℝ => r / (2 * π)) (1 / (2 * π)) w.im :=
        (hasDerivAt_id w.im).div_const _
      exact (h1.comp_hasFDerivAt w reCLM.hasFDerivAt).prodMk
        (h2.comp_hasFDerivAt w imCLM.hasFDerivAt)
    rw [show ψ = e ∘ L from rfl, mfderiv_comp w ((he.contMDiff.mdifferentiable (by simp)) _)
      hLd.hasMFDerivAt.mdifferentiableAt, hLd.hasMFDerivAt.mfderiv]
    refine (he.bijective_mfderiv _).comp (Function.bijective_iff_has_inverse.2
      ⟨fun v : ℝ × ℝ => (⟨v.1 / k, v.2 * (2 * π)⟩ : ℂ), fun v => ?_, fun v => ?_⟩)
    · refine Complex.ext ?_ ?_
      · show k * v.re / k = v.re
        field_simp
      · show 1 / (2 * π) * v.im * (2 * π) = v.im
        field_simp
    · refine Prod.ext ?_ ?_
      · show k * (v.1 / k) = v.1
        field_simp
      · show 1 / (2 * π) * (v.2 * (2 * π)) = v.2
        field_simp
  -- the arc in the coordinates
  set S₀ : Set (ℝ × ℝ) := Ioo (-1 / 4) (3 / 4) ×ˢ univ with hS₀
  have hSS₀ : S ⊆ S₀ := fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
  have hcval : ∀ p ∈ S₀, invFunOn e S₀ (e p) = p := fun p hp =>
    (he.injOn_strip (by norm_num)).leftInvOn_invFunOn hp
  set U : Set ℝ := u ⁻¹' (e '' S₀)
  have hU : IsOpen U := (he.isLocalDiffeomorph.isOpenMap _
    (isOpen_Ioo.prod isOpen_univ)).preimage hu.continuous
  set c : ℝ → ℝ × ℝ := fun t => invFunOn e S₀ (u t)
  have hc : ∀ t ∈ U, c t ∈ S₀ ∧ e (c t) = u t := fun t ht => ⟨invFunOn_mem ht, invFunOn_eq ht⟩
  have hcs : ∀ t ∈ U, ContDiffAt ℝ ∞ c t := fun t ht => by
    obtain ⟨p, hp, hpe⟩ := ht
    have hl := he.isLocalDiffeomorph p
    set Li := hl.localInverse
    have hsrc : u t ∈ Li.source := hpe ▸ hl.localInverse_mem_source
    have hcm : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ Li (u t) := hpe ▸ hl.localInverse_contMDiffAt
    have hLt : Li (u t) = p := hpe ▸ hl.localInverse_left_inv hl.localInverse_mem_target
    have hev : c =ᶠ[𝓝 t] fun s => Li (u s) := by
      filter_upwards [hu.continuous.continuousAt.eventually_mem (Li.open_source.mem_nhds hsrc),
        (hcm.continuousAt.comp hu.continuous.continuousAt).eventually_mem
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show (Li ∘ u) t ∈ S₀ by
            rw [comp_apply, hLt]; exact hp))] with s hs hs'
      show invFunOn e S₀ (u s) = Li (u s)
      conv_lhs => rw [← hl.localInverse_right_inv hs]
      exact hcval _ hs'
    exact (contMDiffAt_iff_contDiffAt.1 (hcm.comp t hu.contMDiffAt)).congr_of_eventuallyEq hev
  have hmemS : ∀ t ∈ Ioo (0 : ℝ) 1, t ∈ U ∧ c t ∈ S := fun t ht => by
    obtain ⟨p, hp, hpe⟩ := hmem ht
    exact ⟨⟨p, hSS₀ hp, hpe⟩, by show invFunOn e S₀ (u t) ∈ S; rwa [← hpe, hcval p (hSS₀ hp)]⟩
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ S₀ := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hh : ((1 / 2 : ℝ), (0 : ℝ)) ∈ S₀ := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hc0 : c 0 = (0, 0) := by show invFunOn e S₀ (u 0) = _; rw [h0, hcval _ hz]
  have hc1 : c 1 = (1 / 2, 0) := by show invFunOn e S₀ (u 1) = _; rw [h1, hcval _ hh]
  have hUI : Icc (0 : ℝ) 1 ⊆ U := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [⟨_, hz, h0.symm⟩, ⟨_, hh, h1.symm⟩, (hmemS t h).1]
  have hax : ∀ t₀ ∈ Icc (0 : ℝ) 1, (∀ᶠ t in 𝓝 t₀, u t ∈ range fun x => e (x, 0)) →
      ∀ᶠ t in 𝓝 t₀, (c t).2 = 0 := fun t₀ ht₀ hg => by
    filter_upwards [hg, hU.mem_nhds (hUI ht₀)] with t ⟨x, hx⟩ htU
    exact (he.injective_mod _ _ ((hc t htU).2.trans hx.symm)).1
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt c (deriv c t) t ∧ deriv c t ≠ 0 := fun t ht => by
    have hct := hcs t (hUI ht)
    refine ⟨(hct.differentiableAt (by simp)).hasDerivAt, fun h => hd t ht ?_⟩
    have hev : u =ᶠ[𝓝 t] e ∘ c := by
      filter_upwards [hU.mem_nhds (hUI ht)] with s hs using (hc s hs).2.symm
    have hm := mfderiv_comp t ((he.contMDiff.mdifferentiable (by simp)) (c t))
      (hct.differentiableAt (by simp)).mdifferentiableAt
    rw [hev.mfderiv_eq, hm, mfderiv_eq_fderiv]
    have h' : fderiv ℝ c t 1 = 0 := by rw [fderiv_apply_one_eq_deriv, h]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (c t)) h').trans (map_zero _)
  set w : ℝ → ℂ := fun t => E (c t) with hw
  have hwd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w
      (E (c t) * (((2 * π * (deriv c t).2 : ℝ) : ℂ) + ((2 * π * (deriv c t).1 : ℝ) : ℂ) * I)) t :=
    fun t ht => by
    have h := (hcd t ht).1
    exact (((hasFDerivAt_snd.comp_hasDerivAt t h).const_mul (2 * π)).ofReal_comp.add
      (((hasFDerivAt_fst.comp_hasDerivAt t h).const_mul (2 * π)).ofReal_comp.mul_const I)).cexp
  have htr : ∀ t₀ ∈ Icc (0 : ℝ) 1, (∀ᶠ t in 𝓝 t₀, u t ∈ range fun x => e (x, 0)) →
      Real.sin (2 * π * (c t₀).1) = 0 → (deriv w t₀).im ≠ 0 := fun t₀ ht₀ hg hs => by
    have hsnd : (deriv c t₀).2 = 0 :=
      (hasFDerivAt_snd.comp_hasDerivAt t₀ (hcd t₀ ht₀).1).unique
        ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq (hax t₀ ht₀ hg))
    have hfst : (deriv c t₀).1 ≠ 0 := fun h => (hcd t₀ ht₀).2 (Prod.ext h hsnd)
    have hcos : Real.cos (2 * π * (c t₀).1) ≠ 0 := fun h => by
      have := Real.sin_sq_add_cos_sq (2 * π * (c t₀).1)
      rw [hs, h] at this; norm_num at this
    rw [(hwd t₀ ht₀).deriv]
    simp [hEre, hEim, hs, hsnd]
    exact ⟨hcos, hfst⟩
  have hwarc : IsHalfPlaneArc w := by
    refine ⟨⟨U, hU, hUI, fun t ht => ?_⟩, fun t ht => ?_, fun s hs t ht hst => ?_, fun t ht => ?_,
      ?_, ?_, htr 0 I0 hg0 (by simp [hc0]), htr 1 I1 hg1 (by
        rw [hc1, show 2 * π * ((1 / 2 : ℝ), (0 : ℝ)).1 = π by ring, Real.sin_pi])⟩
    · have h := hcs t ht
      exact (((ofRealCLM.contDiff.contDiffAt.comp t (contDiffAt_const.mul h.snd)).add
        ((ofRealCLM.contDiff.contDiffAt.comp t
          (contDiffAt_const.mul h.fst)).mul contDiffAt_const)).cexp).contDiffWithinAt
    · rw [(hwd t ht).deriv]
      refine mul_ne_zero (exp_ne_zero _) fun h => (hcd t ht).2 ?_
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp [hπ.ne'] at hr hi
      exact Prod.ext hi hr
    · refine hinj hs ht ?_
      rw [← (hc s (hUI hs)).2, ← (hc t (hUI ht)).2]
      exact heq _ _ hst
    · obtain ⟨-, ⟨hl, hr⟩, -⟩ := hmemS t ht
      simp only [hw, hEim]
      exact mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
    · simp [hw, hEim, hc0]
    · simp only [hw, hEim, hc1]
      rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi, mul_zero]
  set v : ℝ → ℂ := fun s => E (s / 2, 0) with hv
  have hvd : ∀ s, HasDerivAt v (E (s / 2, 0) * ((π : ℂ) * I)) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => ((2 * π * (0 : ℝ) : ℝ) : ℂ) +
        ((2 * π * (s / 2) : ℝ) : ℂ) * I) ((π : ℂ) * I) s := by
      simpa [mul_comm (2 : ℝ), mul_assoc] using (((hasDerivAt_id s).div_const 2).const_mul
        (2 * π)).ofReal_comp.mul_const I |>.const_add (((2 * π * (0 : ℝ) : ℝ) : ℂ))
    exact h2.cexp
  have hvarc : IsHalfPlaneArc v := by
    refine ⟨⟨univ, isOpen_univ, subset_univ _, ?_⟩, fun s _ => ?_, fun s hs t ht hst => ?_,
      fun s hs => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hv, hE]
      exact ((contDiff_const.add ((ofRealCLM.contDiff.comp (contDiff_const.mul
        (contDiff_id.div_const 2))).mul contDiff_const)).cexp).contDiffOn
    · rw [(hvd s).deriv]
      exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.2 hπ.ne') I_ne_zero)
    · obtain ⟨-, m, hm⟩ := hEq _ _ hst
      simp only at hm
      have l1 : ((m : ℤ) : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
      have l2 : (-1 : ℝ) < m := by linarith [hs.1, hs.2, ht.1, ht.2]
      have l1' : m < 1 := by exact_mod_cast l1
      have l2' : (-1 : ℤ) < m := by exact_mod_cast l2
      obtain rfl : m = 0 := by omega
      simp at hm
      linarith
    · simp only [hv, hEim]
      exact mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1]) (by nlinarith [hs.2]))
    · simp [hv, hEim]
    · simp only [hv, hEim]
      rw [show 2 * π * ((1 : ℝ) / 2) = π by ring, Real.sin_pi, mul_zero]
    · rw [(hvd 0).deriv]; simp [hEre, hEim, hπ.ne']
    · rw [(hvd 1).deriv]
      simp [hEre, hEim, show 2 * π * (2⁻¹ : ℝ) = π by ring, hπ.ne']
  have hv0 : v 0 = w 0 := by simp [hv, hw, hc0]
  have hv1 : v 1 = w 1 := by simp only [hv, hw, hc1]
  have hnear0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), v t ∈ w '' Icc 0 1 := by
    obtain ⟨d, hd0, hd1⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (nhdsWithin_le_nhds (s := Ici (0 : ℝ)) (hax 0 I0 hg0))
    set δ := min d (1 / 2)
    have hδ : δ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hd0 (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    filter_upwards [Ico_mem_nhdsGE (show (0 : ℝ) < 2 * (c δ).1 by
      linarith [(hmemS δ hδ).2.1.1])] with t ht
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hδ.1.le
      (fun r hr => ((hcs r (hUI ⟨hr.1, hr.2.trans hδ.2.le⟩)).continuousAt.fst).continuousWithinAt)
      (show t / 2 ∈ Icc (c 0).1 (c δ).1 by
        rw [hc0]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨s, ⟨hs.1, hs.2.trans hδ.2.le⟩, congrArg E (Prod.ext hst ?_)⟩
    exact hd1 ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hnear1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), v t ∈ w '' Icc 0 1 := by
    obtain ⟨d, hd0, hd1⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
      (nhdsWithin_le_nhds (s := Iic (1 : ℝ)) (hax 1 I1 hg1))
    set δ := max d (1 / 2)
    have hδ : δ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hd0 (by norm_num)⟩
    filter_upwards [Ioc_mem_nhdsLE (show 2 * (c δ).1 < (1 : ℝ) by
      linarith [(hmemS δ hδ).2.1.2])] with t ht
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hδ.2.le
      (fun r hr => ((hcs r (hUI ⟨hδ.1.le.trans hr.1, hr.2⟩)).continuousAt.fst).continuousWithinAt)
      (show t / 2 ∈ Icc (c δ).1 (c 1).1 by
        rw [hc1]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨s, ⟨hδ.1.le.trans hs.1, hs.2⟩, congrArg E (Prod.ext hst ?_)⟩
    exact hd1 ⟨(le_max_left _ _).trans hs.1, hs.2⟩
  -- the motion of the half plane
  obtain ⟨T, K, hK, hKH, hfix, hT⟩ := exists_motion_halfPlaneArcs 1 (fun _ => w) (fun _ => v)
    (fun _ => hwarc) (fun _ => hvarc) Subsingleton.pairwise Subsingleton.pairwise
    (fun _ => hv0) (fun _ => hv1) (fun _ => hnear0) (fun _ => hnear1)
  obtain ⟨T', hT'fix, hT'⟩ := exists_motion_conj isOpen_upperHalfSet isOpen_univ
    (contDiffOn_semiChart one_pos) (contDiff_semiChartInv (m := 0) (c := 1)).contDiffOn
    (mapsTo_univ _ _) (fun z _ => semiChartInv_mem one_pos z)
    (fun x hx => semiChartInv_semiChart one_pos hx)
    (fun y _ => semiChart_semiChartInv one_pos y) T hK hKH hfix
  set C := semiChart 0 1 '' K
  have hC : IsCompact C :=
    hK.image_of_continuousOn ((contDiffOn_semiChart one_pos).continuousOn.mono hKH)
  have hsmooth : ∀ A : ℝ → ℂ → ℂ, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ => A p.1 p.2) → ContDiff ℝ ∞ fun p : ℝ × ℂ => A p.1 p.2 := fun A hA => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hA
    exact hA.contDiff
  refine ⟨extendById ψ (T'.toFun 1), isIsotopicToIdIn_extendById hψl
    (hC.image hψs.continuous) (hsmooth _ T'.contMDiff_toFun)
    (hsmooth _ T'.contMDiff_invFun) T'.left_inv T'.right_inv T'.zero
    (fun t a b hab => congrArg _ (congrArg _ (hψi hab)))
    (fun t a b hab => congrArg _ (congrArg _ (hψi hab))) (fun t z hz => hT'fix t z hz)
    (by rintro _ ⟨z, -, rfl⟩; exact ⟨L z, hLS z, rfl⟩), ?_⟩
  have hkey : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ p ∈ S, extendById ψ (T'.toFun 1) (u t) = e p ∧
      E p = T.toFun 1 (w t) := fun t ht => by
    obtain ⟨z, hz⟩ := hLsurj _ (hmemS t ht).2
    have hzm := semiChartInv_mem (m := 0) one_pos z
    refine ⟨L (T'.toFun 1 z), hLS _, ?_, ?_⟩
    · rw [← (hc t (hmemS t ht).1).2, ← hz]
      exact extendById_apply hψi _ z
    · rw [hEL]
      have h := hT' 1 _ hzm
      rw [semiChart_semiChartInv one_pos] at h
      have hup : T.toFun 1 (semiChartInv 0 1 z) ∈ upperHalfSet := by
        by_contra hn
        have h' := congrArg (T.invFun 1) (hfix 1 _ fun h => hn (hKH h))
        rw [T.left_inv, T.left_inv] at h'
        rw [h'] at hn
        exact hn hzm
      rw [h, semiChartInv_semiChart one_pos hup, ← hEL, hz]
  have hTfix : ∀ z : ℂ, z.im = 0 → T.toFun 1 z = z := fun z hz =>
    hfix 1 z fun h => (show (0 : ℝ) < z.im from hKH h).ne' hz
  have hTinj : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
  ext y
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨p, -, hgp, hEp⟩ := hkey t ht
    obtain ⟨s, hs, hsv⟩ := (hT 0).subset
      (mem_image_of_mem _ (mem_image_of_mem w (Ioo_subset_Icc_self ht)))
    rw [← hEp] at hsv
    rw [hgp, ← heq _ _ hsv]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · refine absurd (hwarc.injOn (Ioo_subset_Icc_self ht) I0 (hTinj ?_)) ht.1.ne'
      rw [hTfix _ hwarc.im_zero, ← hEp, ← hsv]
      exact hv0
    · refine absurd (hwarc.injOn (Ioo_subset_Icc_self ht) I1 (hTinj ?_)) ht.2.ne
      rw [hTfix _ hwarc.im_one, ← hEp, ← hsv]
      exact hv1
    · exact ⟨s / 2, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : 2 * x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, htv⟩ := (hT 0).superset
      (mem_image_of_mem v (Ioo_subset_Icc_self hx'))
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rw [hTfix _ hwarc.im_zero, ← hv0] at htv
      exact absurd (hvarc.injOn I0 (Ioo_subset_Icc_self hx') htv) hx'.1.ne
    · rw [hTfix _ hwarc.im_one, ← hv1] at htv
      exact absurd (hvarc.injOn I1 (Ioo_subset_Icc_self hx') htv) hx'.2.ne'
    · obtain ⟨p, -, hgp, hEp⟩ := hkey t ht'
      refine ⟨u t, mem_image_of_mem u ht', hgp.trans ?_⟩
      show e p = e (x, 0)
      rw [show x = 2 * x / 2 by ring]
      exact heq _ _ (hEp.trans htv)

end Canon

end
