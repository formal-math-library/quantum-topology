import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Small shifts with one velocity

Two families of small shifts of an embedded closed curve that leave it with the same transverse
velocity can be joined by straight segments that miss the curve, so a nowhere zero function on
the complement winds equally often along both.
-/

noncomputable section

open Set Filter Asymptotics
open scoped Topology ContDiff

namespace Canon

/-- A family of curves that leaves the closed curve `δ` with velocity `w`. -/
structure IsShift (δ w : ℝ → EuclideanSpace ℝ (Fin 3))
    (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smoothAt : ∀ t, ContDiffAt ℝ 1 P (t, 0)
  periodic : ∀ s, Function.Periodic (fun t => P (t, s)) 1
  start : ∀ t, P (t, 0) = δ t
  velocity : ∀ t, fderiv ℝ P (t, 0) (0, 1) = w t

variable {δ w : ℝ → EuclideanSpace ℝ (Fin 3)} {P Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The straight shift along a field. -/
lemma isShift_line (hδ : ContDiff ℝ 1 δ) (hw : ContDiff ℝ 1 w) (hδp : Function.Periodic δ 1)
    (hwp : Function.Periodic w 1) : IsShift δ w fun p => δ p.1 + p.2 • w p.1 where
  smoothAt t :=
    ((hδ.comp contDiff_fst).add (contDiff_snd.smul (hw.comp contDiff_fst))).contDiffAt
  periodic s t := by simp [hδp t, hwp t]
  start t := by simp
  velocity t := by
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => δ p.1 + p.2 • w p.1) (t, 0) :=
      (((hδ.comp contDiff_fst).add (contDiff_snd.smul (hw.comp contDiff_fst))).differentiable
        one_ne_zero) _
    have h1 := hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
    have h2 : HasDerivAt (fun s : ℝ => δ t + s • w t) (w t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w t)).const_add (δ t)
    exact h1.unique h2

/-- The image of the straight shift under a map that is smooth near the curve. -/
lemma IsShift.map (h : IsShift δ w P) {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ t, ContDiffAt ℝ 1 F (δ t)) :
    IsShift (fun t => F (δ t)) (fun t => fderiv ℝ F (δ t) (w t)) fun p => F (P p) where
  smoothAt t := ((h.start t).symm ▸ hF t : ContDiffAt ℝ 1 F (P (t, 0))).comp _ (h.smoothAt t)
  periodic s t := congrArg F (h.periodic s t)
  start t := congrArg F (h.start t)
  velocity t := by
    have hF' : DifferentiableAt ℝ F (P (t, 0)) :=
      ((h.start t).symm ▸ hF t : ContDiffAt ℝ 1 F (P (t, 0))).differentiableAt one_ne_zero
    rw [fderiv_fun_comp _ hF' ((h.smoothAt t).differentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, h.velocity, h.start]

namespace IsShift

lemma fderiv_apply (h : IsShift δ w P) (t a s : ℝ) :
    fderiv ℝ P (t, 0) (a, s) = a • deriv δ t + s • w t := by
  have hd := ((h.smoothAt t).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
  rw [show P ∘ (fun u : ℝ => (u, (0 : ℝ))) = δ from funext h.start] at h1
  rw [show ((a, s) : ℝ × ℝ) = a • (1, 0) + s • (0, 1) by simp, map_add, map_smul, map_smul,
    h.velocity, h1.deriv]

lemma continuousAt (h : IsShift δ w P) (t : ℝ) : ContinuousAt P (t, 0) :=
  (h.smoothAt t).continuousAt

/-- Small shifts stay away from what the curve avoids. -/
lemma eventually_segment_mem (hP : IsShift δ w P) (hQ : IsShift δ w Q)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hmem : ∀ t, δ t ∈ U) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (1 - u) • P (t, s) + u • Q (t, s) ∈ U := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun s (p : ℝ × ℝ) => (1 - p.1) • P (p.2, s) + p.1 • Q (p.2, s) ∈ U) fun p _ => by
      have hc : ContinuousAt (fun z : ℝ × (ℝ × ℝ) =>
          (1 - z.2.1) • P (z.2.2, z.1) + z.2.1 • Q (z.2.2, z.1)) (0, p) :=
        ((continuousAt_const.sub (continuous_fst.comp continuous_snd).continuousAt).smul
          (ContinuousAt.comp_of_eq (g := P) (f := fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.1))
            (hP.continuousAt p.2) (by fun_prop) rfl)).add
          ((continuous_fst.comp continuous_snd).continuousAt.smul
            (ContinuousAt.comp_of_eq (g := Q) (f := fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.1))
              (hQ.continuousAt p.2) (by fun_prop) rfl))
      exact hc.eventually_mem (hU.mem_nhds (by
        show (1 - p.1) • P (p.2, 0) + p.1 • Q (p.2, 0) ∈ U
        rw [hP.start, hQ.start, ← add_smul, sub_add_cancel, one_smul]; exact hmem _))]
    with s hs u hu t
  obtain ⟨t', ht', e⟩ := (show Function.Periodic
    (fun t => (1 - u) • P (t, s) + u • Q (t, s)) 1 from fun x => by
      simp [show P (x + 1, s) = P (x, s) from hP.periodic s x,
        show Q (x + 1, s) = Q (x, s) from hQ.periodic s x]).exists_mem_Ico₀ one_pos t
  rw [e]
  exact hs (u, t') ⟨hu, Ico_subset_Icc_self ht'⟩

/-- The segments between small shifts with one transverse velocity miss the curve. -/
lemma eventually_segment_ne (hP : IsShift δ w P) (hQ : IsShift δ w Q) (hδ : Continuous δ)
    (hp : Function.Periodic δ 1) (hinj : ∀ a b, δ a = δ b → ∃ k : ℤ, b = a + k)
    (hreg : ∀ t, deriv δ t ≠ 0) (hne : ∀ t (c : ℝ), w t ≠ c • deriv δ t) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t',
      (1 - u) • P (t, s) + u • Q (t, s) ≠ δ t' := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  refine eventually_nhdsWithin_iff.2 ?_
  suffices H : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 (0, p), z.1 ≠ 0 → z.2.1 ∈ Icc (0 : ℝ) 1 →
        (1 - z.2.1) • P (z.2.2.1, z.1) + z.2.1 • Q (z.2.2.1, z.1) ≠ δ z.2.2.2 by
    filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s (p : ℝ × ℝ × ℝ) => s ≠ 0 → p.1 ∈ Icc (0 : ℝ) 1 →
        (1 - p.1) • P (p.2.1, s) + p.1 • Q (p.2.1, s) ≠ δ p.2.2) H]
      with s hs hs0 u hu t t' e
    have hper : Function.Periodic (fun t => (1 - u) • P (t, s) + u • Q (t, s)) 1 := fun x => by
      simp [show P (x + 1, s) = P (x, s) from hP.periodic s x,
        show Q (x + 1, s) = Q (x, s) from hQ.periodic s x]
    obtain ⟨a, ha, ea⟩ := hper.exists_mem_Ico₀ one_pos t
    obtain ⟨b, hb, eb⟩ := hp.exists_mem_Ico₀ one_pos t'
    exact hs (u, a, b) ⟨hu, Ico_subset_Icc_self ha, Ico_subset_Icc_self hb⟩ hs0 hu
      (ea.symm.trans (e.trans eb))
  intro p _
  obtain ⟨u₀, t₀, t₁⟩ := p
  by_cases heq : δ t₀ = δ t₁
  swap
  · set z₀ : ℝ × ℝ × ℝ × ℝ := (0, u₀, t₀, t₁)
    have cu : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1) z₀ :=
      (continuous_fst.comp continuous_snd).continuousAt
    have cts : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.2.1, z.1)) z₀ :=
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk continuous_fst).continuousAt
    have cP : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => P (z.2.2.1, z.1)) z₀ :=
      (hP.continuousAt t₀).comp_of_eq cts rfl
    have cQ : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => Q (z.2.2.1, z.1)) z₀ :=
      (hQ.continuousAt t₀).comp_of_eq cts rfl
    have cd : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => δ z.2.2.2) z₀ :=
      (hδ.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
    have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ =>
        (1 - z.2.1) • P (z.2.2.1, z.1) + z.2.1 • Q (z.2.2.1, z.1) - δ z.2.2.2) z₀ :=
      (((continuousAt_const.sub cu).smul cP).add (cu.smul cQ)).sub cd
    filter_upwards [hc.eventually_ne (y := 0) (by
      show (1 - u₀) • P (t₀, 0) + u₀ • Q (t₀, 0) - δ t₁ ≠ 0
      rw [hP.start, hQ.start, ← add_smul, sub_add_cancel, one_smul, sub_ne_zero]
      exact heq)] with z hz _ _ e
    exact hz (sub_eq_zero.2 e)
  obtain ⟨k, rfl⟩ := hinj _ _ heq
  -- near the diagonal both shifts agree to first order with an injective linear map
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ P (t₀, 0) with hL
  have hQL : fderiv ℝ Q (t₀, 0) = L :=
    ContinuousLinearMap.ext fun x => (hQ.fderiv_apply t₀ x.1 x.2).trans
      (hP.fderiv_apply t₀ x.1 x.2).symm
  have hker : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
    rw [hL, hP.fderiv_apply] at hx
    rcases eq_or_ne x.2 0 with h2 | h2
    · rw [h2, zero_smul, add_zero, smul_eq_zero] at hx
      exact Prod.ext (hx.resolve_right (hreg _)) h2
    · refine absurd ?_ (hne t₀ (-(x.2⁻¹ * x.1)))
      rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hx, inv_smul_smul₀ h2]
  obtain ⟨K, hK0, hanti⟩ := LinearMap.exists_antilipschitzWith L.toLinearMap
    (LinearMap.ker_eq_bot.2 hker)
  have hc0 : (0 : ℝ) < ((K : ℝ) + 1)⁻¹ / 2 := by positivity
  have hstrict : ∀ {R : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, IsShift δ w R →
      fderiv ℝ R (t₀, 0) = L → ∀ᶠ x : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((t₀, 0), (t₀, 0)),
        ‖R x.1 - R x.2 - L (x.1 - x.2)‖ ≤ ((K : ℝ) + 1)⁻¹ / 2 * ‖x.1 - x.2‖ := fun {R} hR e =>
    ((e ▸ (hR.smoothAt t₀).hasStrictFDerivAt one_ne_zero :
      HasStrictFDerivAt R L (t₀, 0)).isLittleO.def hc0)
  have hev := (hstrict hP rfl).and (hstrict hQ hQL)
  have hT : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => ((z.2.2.1, z.1), (z.2.2.2 - k, (0 : ℝ))))
      (𝓝 (0, u₀, t₀, t₀ + k)) (𝓝 ((t₀, 0), (t₀, 0))) := by
    have : Continuous fun z : ℝ × ℝ × ℝ × ℝ => ((z.2.2.1, z.1), (z.2.2.2 - k, (0 : ℝ))) := by
      fun_prop
    simpa using this.tendsto (0, u₀, t₀, t₀ + k)
  filter_upwards [hT.eventually hev] with ⟨s, u, t, t'⟩ hz hs0 hu e
  obtain ⟨h1, h2⟩ := hz
  simp only at h1 h2 hs0 hu e
  set x : ℝ × ℝ := (t, s)
  set y : ℝ × ℝ := (t' - k, 0)
  have hy : ∀ {R}, IsShift δ w R → R y = δ t' := fun hR => by
    simpa [y] using (hR.start _).trans (hp.sub_int_mul_eq k (x := t'))
  have hxy : x - y ≠ 0 := fun h => hs0 (by simpa [x, y] using congrArg Prod.snd h)
  have hlow : ‖x - y‖ ≤ K * ‖L (x - y)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist (x - y) 0
  have hz0 : ‖L (x - y)‖ ≤ ((K : ℝ) + 1)⁻¹ / 2 * ‖x - y‖ := by
    have e' : -L (x - y) = (1 - u) • (P x - P y - L (x - y)) + u • (Q x - Q y - L (x - y)) := by
      rw [hy hP, hy hQ]
      have : (1 - u) • P x + u • Q x - δ t' = 0 := sub_eq_zero.2 e
      linear_combination (norm := module) -this
    rw [← norm_neg, e']
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
      abs_of_nonneg (sub_nonneg.2 hu.2)]
    nlinarith [norm_nonneg (P x - P y - L (x - y)), norm_nonneg (Q x - Q y - L (x - y)), hu.1, hu.2]
  have hpos := norm_pos_iff.2 hxy
  have := hlow.trans (mul_le_mul_of_nonneg_left hz0 K.2)
  have hK1 : (K : ℝ) * (((K : ℝ) + 1)⁻¹ / 2) < 1 := by
    rw [← mul_div_assoc, div_lt_one two_pos, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith [K.coe_nonneg]
  nlinarith

/-- A nowhere zero function on the complement winds equally often along both small shifts. -/
lemma eventually_hasLogShift (hP : IsShift δ w P) (hQ : IsShift δ w Q) (hδ : Continuous δ)
    (hp : Function.Periodic δ 1) (hinj : ∀ a b, δ a = δ b → ∃ k : ℤ, b = a + k)
    (hreg : ∀ t, deriv δ t ≠ 0) (hne : ∀ t (c : ℝ), w t ≠ c • deriv δ t)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hmem : ∀ t, δ t ∈ U)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContinuousOn f (U \ range δ))
    (h0 : ∀ x ∈ U \ range δ, f x ≠ 0) {k : ℤ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f (P (t, s))) k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), HasLogShift (fun t => f (Q (t, s))) k := by
  have hK := isCompact_Icc (a := (0 : ℝ)) (b := 1)
  have hcont : ∀ {R}, IsShift δ w R → ∀ᶠ s in 𝓝 (0 : ℝ), Continuous fun t => R (t, s) := by
    intro R hR
    filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s t => ContinuousAt R (t, s)) fun t _ => by
        have hev := (hR.smoothAt t).eventually (by simp)
        have hT : Tendsto (fun z : ℝ × ℝ => (z.2, z.1)) (𝓝 (0, t)) (𝓝 (t, 0)) :=
          (continuous_snd.prodMk continuous_fst).tendsto (0, t)
        exact (hT.eventually hev).mono fun z hz => hz.continuousAt] with s hs
    have hper : Function.Periodic (fun t => R (t, s)) 1 := hR.periodic s
    refine continuous_iff_continuousAt.2 fun t => ?_
    set n : ℤ := ⌊t⌋
    have h1 : ContinuousAt (fun t => R (t, s)) (t - n) :=
      ContinuousAt.comp_of_eq (g := R) (f := fun t : ℝ => (t, s))
        (hs (t - n) ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩)
        (by fun_prop) rfl
    have h2 := ContinuousAt.comp_of_eq (g := fun t => R (t, s)) (f := fun t : ℝ => t - n) h1
      (by fun_prop : ContinuousAt _ t) rfl
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simpa using hper.sub_int_mul_eq n (x := x)
  filter_upwards [h, nhdsGT_le_nhdsNE 0 (hP.eventually_segment_ne hQ hδ hp hinj hreg hne),
    nhdsWithin_le_nhds (hP.eventually_segment_mem hQ hU hmem),
    nhdsWithin_le_nhds (hcont hP), nhdsWithin_le_nhds (hcont hQ)] with s hs hn hm cP cQ
  set σ := fun u : ℝ => Real.smoothTransition u
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hin : ∀ u t, (1 - σ u) • P (t, s) + σ u • Q (t, s) ∈ U \ range δ := fun u t =>
    ⟨hm _ (hσ u) t, fun ⟨t', e⟩ => hn _ (hσ u) t t' e.symm⟩
  have hσc : Continuous fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.continuous.comp continuous_fst
  have := hasLogShift_of_homotopy (a := 0) (k := k)
    (F := fun u t => f ((1 - σ u) • P (t, s) + σ u • Q (t, s)))
    (hf.comp_continuous (((continuous_const.sub hσc).smul (cP.comp continuous_snd)).add
      (hσc.smul (cQ.comp continuous_snd))) fun p => hin p.1 p.2)
    (fun u t => by
      simp only [show P (t + 1, s) = P (t, s) from hP.periodic s t,
        show Q (t + 1, s) = Q (t, s) from hQ.periodic s t])
    (fun u t => h0 _ (hin u t)) (by simpa [σ] using hs) 1
  simpa [σ] using this

end IsShift

end Canon
