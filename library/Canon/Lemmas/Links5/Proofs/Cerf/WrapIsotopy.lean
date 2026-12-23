/-
An isotopy of a level which pulls a strip off a circle.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.LevelIsotopy
import Canon.Lemmas.Links5.Proofs.Cerf.WrapArc

/-!
# Pulling a strip across a circle

In the chart of a slide the strip over the graph of `slideGraph` is moved, by an isotopy of the
level, to the strip over the arc `wrapArc`.

## Main results

* `Links5.Cerf.exists_wrap_isotopy`.
-/

open Set Filter Function Metric Manifold HandleCalculus HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ}

/-- An isotopy of the level moves the strip over the graph of `slideGraph` to the strip over
`wrapArc` and keeps a closed set which the slab of the chart between the two heights misses. -/
theorem exists_wrap_isotopy (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {Φ : ℂ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ slideDomain) (hinj : InjOn Φ slideDomain)
    (himm : ∀ p ∈ slideDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    (hlev : MapsTo Φ slideDomain {x | h x = 0}) {ε : ℝ} (hε : ε < 1) {Z : Set M}
    (hZ : IsClosed Z)
    (hΦZ : ∀ p ∈ slideDomain, |p.1.re| ≤ 7 → p.2 ∈ Icc 0 ε → Φ p ∉ Z) :
    ∃ g : M → M, (∀ x : ℝ, |x| ≤ 15 / 2 → ∀ v ∈ Icc 0 ε,
        g (Φ (⟨x, slideGraph x⟩, v)) = Φ (wrapArc x, v)) ∧ (∀ y ∈ Z, g y = y) ∧
      ∀ (m : ℕ) (T : Fin m → ℝ × ℂ → M), IsTubeSystem {x | h x = 0} T →
        AreIsotopicTubes {x | h x = 0} T fun i p => g (T i p) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℝ × ℝ, |q.1| < 8 → |q.2| < 1 →
      (pullArc t q.1, q.2) ∈ slideDomain := fun t ht q h1 h2 =>
    ⟨half_lt_norm_pullArc ht _, (abs_re_pullArc_le ht _).trans_lt (max_lt (by norm_num) h1),
      (abs_im_pullArc_le ht _).trans_lt (by norm_num), h2⟩
  have hK : ∀ {r : ℝ} {q : ℝ × ℝ}, r < 8 → q ∈ Icc (-r) r ×ˢ Icc 0 ε → |q.1| < 8 ∧ |q.2| < 1 :=
    fun hr hq => ⟨(abs_le.2 hq.1).trans_lt hr, abs_lt.2 ⟨neg_one_lt_zero.trans_le hq.2.1,
      hq.2.2.trans_lt hε⟩⟩
  have hN : IsOpen {q : ℝ × ℝ | |q.1| < 8 ∧ |q.2| < 1} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (pullArc q.1 q.2.1, q.2.2) :=
    (contDiff_pullArc.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 4) ∞
      (fun q : ℝ × ℝ × ℝ => Φ (pullArc q.1 q.2.1, q.2.2))
      (Icc 0 1 ×ˢ {q : ℝ × ℝ | |q.1| < 8 ∧ |q.2| < 1}) :=
    hΦ.comp (f := fun q : ℝ × ℝ × ℝ => (pullArc q.1 q.2.1, q.2.2))
      (hs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn
      fun q hq => hmem q.1 hq.1 q.2 hq.2.1 hq.2.2
  have hK₁ : ∀ q ∈ Icc (-(15 / 2) : ℝ) (15 / 2) ×ˢ Icc 0 ε, |q.1| < 8 ∧ |q.2| < 1 := fun q hq =>
    hK (by norm_num) hq
  have hinjt : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun q : ℝ × ℝ => Φ (pullArc t q.1, q.2))
      (Icc (-(15 / 2) : ℝ) (15 / 2) ×ˢ Icc 0 ε) := fun t ht q hq q' hq' e => by
    have := Prod.mk.inj (hinj (hmem t ht q (hK₁ q hq).1 (hK₁ q hq).2)
      (hmem t ht q' (hK₁ q' hq').1 (hK₁ q' hq').2) e)
    exact Prod.ext (injective_pullArc ht this.1) this.2
  have himmt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (-(15 / 2) : ℝ) (15 / 2) ×ˢ Icc 0 ε,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) (fun q : ℝ × ℝ => Φ (pullArc t q.1, q.2)) q) := by
    intro t ht q hq
    have hm := himm _ (hmem t ht q (hK₁ q hq).1 (hK₁ q hq).2)
    have hΦm : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ (pullArc t q.1, q.2) := by
      by_contra hn
      rw [mfderiv_zero_of_not_mdifferentiableAt hn] at hm
      exact zero_ne_one (α := ℝ) (congrArg Prod.snd (@hm (0, 0) (0, 1) rfl))
    have hp : HasDerivAt (pullArc t) (deriv (pullArc t) q.1) q.1 :=
      (((contDiff_pullArc.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)) q.1).hasDerivAt
    have hD : HasFDerivAt (fun q : ℝ × ℝ => (pullArc t q.1, q.2)) _ q :=
      (hp.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
    rw [show (fun q : ℝ × ℝ => Φ (pullArc t q.1, q.2)) = Φ ∘ fun q : ℝ × ℝ => (pullArc t q.1, q.2)
      from rfl, (hΦm.hasMFDerivAt.comp q hD.hasMFDerivAt).mfderiv]
    refine hm.comp fun v w e => ?_
    have e' := Prod.mk.inj (show (v.1 • deriv (pullArc t) q.1, v.2) =
      (w.1 • deriv (pullArc t) q.1, w.2) from e)
    exact Prod.ext (smul_left_injective ℝ (deriv_pullArc_ne_zero ht q.1) e'.1) e'.2
  obtain ⟨g, h1, h2, -, h3⟩ := exists_level_isotopy_of_stationary hh hreg hN hF
    (fun t ht q hq => hlev (hmem t ht q hq.1 hq.2))
    (isCompact_Icc.prod isCompact_Icc) hK₁ hinjt himmt
    (K₁ := Icc (-7) 7 ×ˢ Icc 0 ε) (isCompact_Icc.prod isCompact_Icc)
    (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) Subset.rfl)
    (fun q hq hq' t ht => by
      have : 7 ≤ |q.1| := by
        by_contra! h7
        exact hq' ⟨abs_le.1 h7.le, hq.2⟩
      simp only [pullArc_of_seven_le _ this])
    hZ.isOpen_compl fun t ht q hq =>
      hΦZ _ (hmem t ht q (hK (by norm_num) hq).1 (hK (by norm_num) hq).2)
        ((abs_re_pullArc_le ht _).trans (max_le le_rfl (abs_le.2 hq.1))) hq.2
  refine ⟨g, fun x hx v hv => ?_, fun y hy => h2 y (not_not.2 hy), h3⟩
  have := h1 (x, v) ⟨abs_le.1 hx, hv⟩
  simpa only [pullArc_zero, pullArc_one] using this

end Links5.Cerf
