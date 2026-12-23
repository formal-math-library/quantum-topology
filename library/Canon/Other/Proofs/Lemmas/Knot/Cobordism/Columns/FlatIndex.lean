import Canon.Other.Proofs.Lemmas.Analysis.SecondDerivativeTest
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableWindow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent

/-!
# Surfaces that bend the same way at their critical points

If at every critical point over a disc the time, taken with a fixed sign, bends upwards in some
direction then so it does after a small shift, and then that signed time has no local maximum
there. As a death has a maximum of the time and a birth a minimum, the column then has no deaths if
the sign is positive and no births if it is negative.

## Main results

* `LinkCobordism.exists_stable_bends`;
* `LinkCobordism.not_isLocalMaxOn_of_bends`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- The second derivative of the time along a moved chart. -/
private theorem fderiv_fderiv_time_shift {w : SpaceTime → SpaceTime} (hw : ContDiff ℝ ∞ w)
    {f : ℝ × ℝ → SpaceTime} {y : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f y) (v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun z => (f z + w (f z)).2) y v v =
      fderiv ℝ (fderiv ℝ fun z => (f z).2) y v v +
        (fderiv ℝ w (f y) (fderiv ℝ (fderiv ℝ f) y v v) +
          fderiv ℝ (fderiv ℝ w) (f y) (fderiv ℝ f y v) (fderiv ℝ f y v)).2 := by
  let s := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have hd : ∀ z, DifferentiableAt ℝ f z → HasFDerivAt (fun z => (f z + w (f z)).2)
      (s.comp (fderiv ℝ f z + (fderiv ℝ w (f z)).comp (fderiv ℝ f z))) z := fun z hz =>
    s.hasFDerivAt.comp z (hz.hasFDerivAt.add
      (((hw.differentiable (by simp)) _).hasFDerivAt.comp z hz.hasFDerivAt))
  have hd₀ : ∀ z, DifferentiableAt ℝ f z →
      fderiv ℝ (fun z => (f z).2) z = s.comp (fderiv ℝ f z) := fun z hz =>
    (s.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
  have hdiff := hf.differentiableAt (by simp)
  have hev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    ((hf.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)).mono fun z hz =>
      hz.differentiableAt one_ne_zero
  have h₁ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    (((hf.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 1)
      le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fun z => fderiv ℝ w (f z))
      ((fderiv ℝ (fderiv ℝ w) (f y)).comp (fderiv ℝ f y)) y :=
    ((hw.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable (by simp)
      _).hasFDerivAt.comp y hdiff.hasFDerivAt
  have h₀ := (hasFDerivAt_const s y).clm_comp (h₁.add (h₂.clm_comp h₁))
  have h₀' := (hasFDerivAt_const s y).clm_comp h₁
  rw [(h₀.congr_of_eventuallyEq (hev.mono fun z hz => (hd z hz).fderiv)).fderiv,
    (h₀'.congr_of_eventuallyEq (hev.mono fun z hz => hd₀ z hz)).fderiv]
  simp [s]

/-- Where the signed time bends upwards at the critical points it has no local maximum. -/
theorem not_isLocalMaxOn_of_bends {σ : ℝ} (hσ : σ ≠ 0) {q : SpaceTime} (hq : q ∈ T.carrier)
    (hin : q.2 ∈ Ioo 0 1) (h : T.IsCriticalPoint q → T.Bends σ q) :
    ¬ IsLocalMaxOn (fun r : SpaceTime => σ * r.2) T.carrier q := by
  intro hmax
  have hlocal : ∀ θ : SurfaceChart T.carrier, q ∈ θ.source →
      IsLocalMax (fun y => σ * (θ.toFun y).2) (θ.inv q) := fun θ hθ => by
    obtain ⟨hy, hfy⟩ := θ.right_inv q hθ hq
    have ht : Tendsto θ.toFun (𝓝 (θ.inv q)) (𝓝[T.carrier] q) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [hfy] using (θ.contDiffAt_toFun hy).continuousAt.tendsto,
        eventually_of_mem (θ.isOpen_dom.mem_nhds hy) fun z hz => (θ.mapsTo z hz).2.1⟩
    exact (ht.eventually hmax).mono fun z hz => by simpa [hfy] using hz
  obtain ⟨n, θ, hθ⟩ := T.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ q hq hin
  obtain ⟨hy, hfy⟩ := (θ i).right_inv q hi hq
  have hcrit : T.IsCriticalPoint q := by
    rw [← hfy, isCriticalPoint_toFun_iff _ hy]
    have := (hlocal _ hi).fderiv_eq_zero
    have hd : DifferentiableAt ℝ (fun y => ((θ i).toFun y).2) ((θ i).inv q) :=
      (contDiffAt_snd.comp _ ((θ i).contDiffAt_toFun hy)).differentiableAt (by simp)
    rwa [fderiv_const_mul hd, smul_eq_zero, or_iff_right hσ] at this
  obtain ⟨χ, hχ, v, hv⟩ := h hcrit
  obtain ⟨hy', -⟩ := χ.right_inv q hχ hq
  have hg : ContDiffAt ℝ ∞ (fun z => (χ.toFun z).2) (χ.inv q) :=
    contDiffAt_snd.comp _ (χ.contDiffAt_toFun hy')
  refine Manifold.not_isLocalMax_of_hessian_pos
    ((contDiffAt_const.mul hg).of_le (WithTop.coe_le_coe.2 le_top))
    (hlocal χ hχ).fderiv_eq_zero (v := v) ?_ (hlocal χ hχ)
  have hdiff : ∀ᶠ z in 𝓝 (χ.inv q), fderiv ℝ (fun z => σ * (χ.toFun z).2) z =
      σ • fderiv ℝ (fun z => (χ.toFun z).2) z :=
    eventually_of_mem (χ.isOpen_dom.mem_nhds hy') fun z hz => fderiv_const_mul
      ((contDiffAt_snd.comp _ (χ.contDiffAt_toFun hz)).differentiableAt (by simp)) σ
  rw [Filter.EventuallyEq.fderiv_eq hdiff, fderiv_fun_const_smul
    ((hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp))]
  simpa using hv

/-- Where the signed time bends upwards at every critical point over a disc during an interval,
it does so for all small shifts. -/
theorem exists_stable_bends {σ : ℝ} {centre : ℝ × ℝ} {radius a b : ℝ} (hab : a ≤ b)
    (h : ∀ p ∈ T.columnPiece centre radius a b, T.IsCriticalPoint p → T.Bends σ p) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', |a' - a| ≤ ε → |b' - b| ≤ ε →
        ∀ q ∈ S.columnPiece centre radius a' b', S.IsCriticalPoint q → S.Bends σ q := by
  set A : Set SpaceTime := {p | shadowPoint p ∈ roundDisc centre radius ∧ p.2 ∈ Icc a b}
  have hA : IsClosed A := (isClosed_le (by fun_prop [shadowPoint]) continuous_const).inter
    (isClosed_Icc.preimage continuous_snd)
  obtain ⟨ε, hε, hP⟩ := T.exists_size_forall hA (P := fun w x =>
    (∀ v ∈ tangentSpan ((fun q => q + w q) '' T.carrier) (x + w x), v.2 = 0) →
      ∃ θ : SurfaceChart ((fun q => q + w q) '' T.carrier), x + w x ∈ θ.source ∧
        ∃ v, 0 < σ * fderiv ℝ (fderiv ℝ fun y => (θ.toFun y).2) (θ.inv (x + w x)) v v)
    fun δ w x p hw hδ hx hxp hp => by
      have hpS := T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
      by_cases hc : T.IsCriticalPoint p
      swap
      · exact (T.eventually_not_horizontal hw hδ hx hxp hc).mono fun m ⟨v, hv, hv2⟩ hall =>
          absurd (hall v hv) hv2
      obtain ⟨χ, hpχ, v, hv⟩ := h p ⟨hpS, hp.1, hp.2⟩ hc
      have hy₀ := (χ.right_inv p hpχ hpS).1
      have hf := χ.contDiffAt_toFun hy₀
      have hy : Tendsto (fun m => χ.inv (x m)) atTop (𝓝 (χ.inv p)) :=
        ((χ.contDiffAt_inv hpχ).continuousAt.tendsto).comp hxp
      -- along the chart the Hessian tends to that at the limit and the shift adds little
      have hd1 : ContinuousAt (fderiv ℝ χ.toFun) (χ.inv p) :=
        (hf.fderiv_right (m := 0) (WithTop.coe_le_coe.2 le_top)).continuousAt
      have hd2 : ContinuousAt (fderiv ℝ (fderiv ℝ χ.toFun)) (χ.inv p) :=
        ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
          le_rfl).continuousAt
      have ht2 : ContinuousAt (fderiv ℝ (fderiv ℝ fun z => (χ.toFun z).2)) (χ.inv p) :=
        (((contDiffAt_snd.comp _ hf).fderiv_right (m := 1)
          (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0) le_rfl).continuousAt
      have h0 : Tendsto (fun m => fderiv ℝ (w m) (χ.toFun (χ.inv (x m)))
          (fderiv ℝ (fderiv ℝ χ.toFun) (χ.inv (x m)) v v) +
          fderiv ℝ (fderiv ℝ (w m)) (χ.toFun (χ.inv (x m)))
            (fderiv ℝ χ.toFun (χ.inv (x m)) v) (fderiv ℝ χ.toFun (χ.inv (x m)) v))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun m => (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.le_of_opNorm_le _ ((hw m).norm_fderiv_le _) _))
          ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((hw m).norm_fderiv_fderiv_le _) (norm_nonneg _))
            (norm_nonneg _))))) ?_
        have h1v := ((hd1.clm_apply (continuousAt_const (y := v))).tendsto.comp hy).norm
        have h2v := (((hd2.clm_apply (continuousAt_const (y := v))).clm_apply
          (continuousAt_const (y := v))).tendsto.comp hy).norm
        simpa using (hδ.mul h2v).add ((hδ.mul h1v).mul h1v)
      have hlim := ((((ht2.clm_apply (continuousAt_const (y := v))).clm_apply
        (continuousAt_const (y := v))).tendsto.comp hy).add
          ((continuous_snd.tendsto _).comp h0)).const_mul σ
      simp only [Prod.snd_zero, add_zero] at hlim
      filter_upwards [hxp.eventually (χ.isOpen_source.mem_nhds hpχ),
        hδ.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
        hlim.eventually_const_lt hv] with m hm hm2 hpos _
      obtain ⟨e, he, hs, hs'⟩ := (hw m).exists_equiv hm2
      have hint : ∀ r, (e r).2 ∈ Ioo (0 : ℝ) 1 ↔ r.2 ∈ Ioo (0 : ℝ) 1 := fun r => by
        rw [he]
        exact (hw m).snd_mem_Ioo_iff hm2 r
      have hex : e.symm (x m + w m (x m)) = x m := by
        rw [Equiv.symm_apply_eq, he]
      rw [← he]
      refine ⟨χ.map e hs hs' hint, (show e.symm (x m + w m (x m)) ∈ χ.source from hex.symm ▸ hm), v, ?_⟩
      change 0 < σ * fderiv ℝ (fderiv ℝ fun y => (e (χ.toFun y)).2)
        (χ.inv (e.symm (x m + w m (x m)))) v v
      simp only [he, hex]
      rw [fderiv_fderiv_time_shift (hw m).contDiff
        (χ.contDiffAt_toFun (χ.right_inv _ hm (hx m)).1)]
      exact hpos
  refine ⟨ε, hε, fun w hw S hS a' b' ha hb q ⟨hqS, hqd, hqt⟩ hq => ?_⟩
  rw [hS] at hqS
  obtain ⟨x, hx, rfl⟩ := hqS
  obtain ⟨t, ht, hdist⟩ := exists_time hab ha hb hqt
  have h := hP w hw x hx ⟨((x + w x).1, t), ⟨hqd, ht⟩, hdist⟩ (hS ▸ hq.2)
  rw [Bends, hS]
  exact h

end Canon.LinkCobordism

end
