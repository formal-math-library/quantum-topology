/-
The end vectors of a continuous family of lifted arcs leaving a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel
import Canon.Lemmas.Skein.RogerYang.Classical.Polar

/-!
# End vectors in families

A smooth family of curves that leave one puncture with nonzero velocities has, for small times, a
continuous logarithm in the chart at the puncture, down to the time `0` up to the logarithm of the
time.  So a continuous family of lifts of these curves follows one translate of the lift of the
exponential disc, and the end vectors are one vector times the signs of the frames, whose angles
are continuous in the parameter.

## Main statements

* `Skein.RogerYang.Classical.exists_log_chart`: the logarithms in the chart.
* `Skein.RogerYang.Classical.EndModel.exists_hasEndVec_family`: the end vectors of a family.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- **Logarithms in the chart.**  A smooth family of curves that leave the point `v` with nonzero
velocities is, for small times `t`, the family of the points with coordinate
`exp (log t + L (r, t))`, with `L` continuous up to `t = 0`, where it gives the velocity. -/
theorem exists_log_chart (v : Sbar) (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    {k : ℝ × ℝ → Sbar}
    (hk : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ k (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, k (r, 0) = v)
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin
      (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v (k (r, t))) (Icc 0 1) 0 ≠ 0) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ L : ℝ × ℝ → ℂ, ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) δ) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, κ (Complex.exp (L (r, 0))) =
        derivWithin (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v (k (r, t))) (Icc 0 1) 0) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) δ, ((Real.log t : ℂ) + L (r, t)).re < ρ ∧
        k (r, t) = chartPoint v κ (Complex.exp ((Real.log t : ℂ) + L (r, t))) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) v
  -- small times stay in the chart
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ Ioc (0 : ℝ) 1,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) d, k q ∈ e.source := by
    set C := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ k ⁻¹' e.sourceᶜ
    have hC : IsClosed (Prod.snd '' C) := by
      refine (IsCompact.image ?_ continuous_snd).isClosed
      exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hk.continuousOn.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
          e.open_source.isClosed_compl) inter_subset_left
    have h00 : (0 : ℝ) ∈ (Prod.snd '' C)ᶜ := by
      rintro ⟨⟨r, t⟩, ⟨⟨hr, -⟩, hq⟩, rfl⟩
      exact hq (show k (r, 0) ∈ e.source by
        rw [h0 r hr]
        exact mem_chart_source _ v)
    obtain ⟨ε, hε, hεC⟩ := Metric.mem_nhds_iff.1 (hC.isOpen_compl.mem_nhds h00)
    refine ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) one_pos, min_le_right _ _⟩, fun q hq => ?_⟩
    by_contra hn
    refine hεC (show q.2 ∈ Metric.ball (0 : ℝ) ε from ?_)
      ⟨q, ⟨⟨hq.1, hq.2.1, hq.2.2.trans (min_le_right _ _)⟩, hn⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.2.1]
    linarith [hq.2.2.trans (min_le_left _ _)]
  set D := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) d
  have hg : ContDiffOn ℝ ∞ (fun q => e (k q)) D := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiffOn_chart (I := 𝓡 2) (x := v)).comp
      (hk.mono (prod_mono le_rfl (Icc_subset_Icc_right hd.2))) hde
  have hu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hd.1)
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q =>
    fderivWithin ℝ (fun q => e (k q)) D q (0, 1)
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) d,
      HasDerivWithinAt (fun t => e (k (r, t))) (G (r, t)) (Icc 0 d) t := fun r hr t ht =>
    (hg.differentiableOn (by simp) (r, t) ⟨hr, ht⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const _ _ r).prodMk (hasDerivWithinAt_id _ _)) fun s hs => ⟨hr, hs⟩
  have hG0 : ∀ r ∈ Icc (0 : ℝ) 1,
      G (r, 0) = derivWithin (fun t => e (k (r, t))) (Icc 0 1) 0 := fun r hr => by
    have h1 : Icc (0 : ℝ) d = Icc 0 1 ∩ Iic d := by
      rw [← Ici_inter_Iic, ← Ici_inter_Iic, inter_assoc, Iic_inter_Iic, min_eq_right hd.2]
    rw [← derivWithin_inter (t := Iic d) (Iic_mem_nhds hd.1), ← h1]
    exact ((hline r hr 0 ⟨le_rfl, hd.1.le⟩).derivWithin
      (uniqueDiffOn_Icc hd.1 _ ⟨le_rfl, hd.1.le⟩)).symm
  -- the coordinate in rescaled time, and its velocity
  have hsmul : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ((q.1, d * q.2) : ℝ × ℝ) ∈ D := fun q hq =>
    ⟨hq.1, mul_nonneg hd.1.le hq.2.1, mul_le_of_le_one_right hd.1.le hq.2.2⟩
  have hsc : ContinuousOn (fun q : ℝ × ℝ => ((q.1, d * q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := Continuous.continuousOn (by fun_prop)
  obtain ⟨δ, hδ, L, hL, hL0, hLz⟩ := exists_polar (P := ℝ) (K := Icc (0 : ℝ) 1)
    (z := fun q => κ.symm (e (k (q.1, d * q.2)) - e v))
    (z' := fun q => d • κ.symm (G (q.1, d * q.2))) isCompact_Icc (convex_Icc 0 1)
    ((κ.symm.continuous.comp_continuousOn
      (((hg.continuousOn_fderivWithin hu (by simp)).clm_apply continuousOn_const).comp hsc
        hsmul)).const_smul d)
    (κ.symm.continuous.comp_continuousOn
      ((hg.continuousOn.comp hsc hsmul).sub continuousOn_const))
    (fun r hr => by simp [h0 r hr])
    (fun r hr => by
      simp only [mul_zero, hG0 r hr, ne_eq, smul_eq_zero, hd.1.ne', false_or,
        map_eq_zero_iff _ κ.symm.injective]
      exact hne r hr)
    (fun r hr s hs => by
      have h1 := (hline r hr (d * s) (hsmul (r, s) ⟨hr, hs⟩).2).scomp s
        ((hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_mul d)
        fun u hu => (hsmul (r, u) ⟨hr, hu⟩).2
      have h2 := κ.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivWithinAt s (h1.sub_const (e v))
      exact h2.congr_deriv (by simp))
  -- back to the time, and small enough
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (Complex.continuous_re.comp_continuousOn hL)
  set ε := min (d * δ) (Real.exp (ρ + Real.log d - B - 1))
  have hε : 0 < ε := lt_min (mul_pos hd.1 hδ.1) (Real.exp_pos _)
  have hεd : ε ≤ d * δ := min_le_left _ _
  refine ⟨ε, ⟨hε, hεd.trans ((mul_le_of_le_one_right hd.1.le hδ.2).trans hd.2)⟩,
    fun q => L (q.1, q.2 / d) - (Real.log d : ℂ),
    (hL.comp (Continuous.continuousOn (f := fun q : ℝ × ℝ => ((q.1, q.2 / d) : ℝ × ℝ))
      (by fun_prop)) fun q hq => ⟨hq.1, div_nonneg hq.2.1 hd.1.le,
      (div_le_iff₀' hd.1).2 (hq.2.2.trans hεd)⟩).sub continuousOn_const,
    fun r hr => ?_, fun r hr t ht => ?_⟩
  · dsimp only
    rw [zero_div, Complex.exp_sub, hL0 r hr, ← Complex.ofReal_exp, Real.exp_log hd.1, mul_zero,
      hG0 r hr, Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hd.1.ne')]
    exact κ.apply_symm_apply _
  · have htd : t / d ∈ Icc 0 δ := ⟨div_nonneg ht.1.le hd.1.le,
      (div_le_iff₀' hd.1).2 (ht.2.trans hεd)⟩
    have hb : (L (r, t / d)).re ≤ B := hB ⟨(r, t / d), ⟨hr, htd⟩, rfl⟩
    have hlog : Real.log t ≤ ρ + Real.log d - B - 1 :=
      (Real.log_le_iff_le_exp ht.1).2 (ht.2.trans (min_le_right _ _))
    refine ⟨by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]; linarith, ?_⟩
    have hz := hLz r hr _ htd
    simp only [mul_div_cancel₀ t hd.1.ne'] at hz
    have hmem : k (r, t) ∈ e.source :=
      hde _ ⟨hr, ht.1.le, ht.2.trans (hεd.trans (mul_le_of_le_one_right hd.1.le hδ.2))⟩
    have he : Complex.exp ((Real.log t : ℂ) + (L (r, t / d) - (Real.log d : ℂ))) =
        κ.symm (e (k (r, t)) - e v) := by
      rw [hz, Complex.exp_add, Complex.exp_sub, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        Real.exp_log ht.1, Real.exp_log hd.1]
      push_cast
      ring
    rw [chartPoint, he, κ.apply_symm_apply, add_sub_cancel, e.left_inv hmem]

namespace EndModel

variable {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι} {h : ℝ}

/-- **The end vectors of a family.**  The lifts of a smooth family of curves leaving the puncture
follow one translate `M` of the lift of the disc, with a continuous angle of the velocities. -/
theorem exists_hasEndVec_family (E : EndModel ι j N p Γ v h) (hΓ : IsSpinGroup ι j N p Γ)
    (hι : Function.Injective ι) {k : ℝ × ℝ → Sbar}
    (hk : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ k (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ r ∈ Icc (0 : ℝ) 1, k (r, 0) = v.1)
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, derivWithin
      (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (k (r, t))) (Icc 0 1) 0 ≠ 0)
    {α : ℝ × ℝ → ℍ} {b : ℝ} (hb : 0 < b)
    (hα : ContinuousOn α (Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) b))
    (hp : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) b, ι (p (α q)) = k q) :
    ∃ (θ : ℝ → ℝ) (M : SL(2, ℝ)), M ∈ Γ ∧ ContinuousOn θ (Icc 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∃ s : ℝ, 0 < s ∧
        derivWithin (fun t => chartAt (EuclideanSpace ℝ (Fin 2)) v.1 (k (r, t))) (Icc 0 1) 0 =
          s • planeDir E.coord (θ r)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ φ a, E.HasEndVec (fun t => α (r, t)) φ a
        (((punctureSign j N v.1 E.coord (θ r + φ) a : ℤˣ) : ℤ) • mobVec M E.vec) := by
  obtain ⟨δ, hδ, L, hL, hL0, hLk⟩ :=
    exists_log_chart v.1 E.coord (Real.log E.radius) hk h0 hne
  set ε := min δ b
  have hε : 0 < ε := lt_min hδ.1 hb
  set w : ℝ × ℝ → ℂ := fun q => (Real.log q.2 : ℂ) + L q
  set D := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) ε
  have hDb : D ⊆ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) b :=
    prod_mono le_rfl (Ioc_subset_Ioc_right (min_le_right _ _))
  have hwD : ∀ q ∈ D, (w q).re < Real.log E.radius ∧
      k q = chartPoint v.1 E.coord (Complex.exp (w q)) := fun q hq =>
    hLk q.1 hq.1 q.2 ⟨hq.2.1, hq.2.2.trans (min_le_left _ _)⟩
  have hw : ContinuousOn w D := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_snd.log fun q hq => hq.2.1.ne')).add
      (hL.mono (prod_mono le_rfl fun t ht => ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩))
  have hU := hΓ.isUniformization
  have hpe : ∀ q ∈ D, p (E.lift (w q)) = p (α q) := fun q hq => hι <| by
    rw [E.proj_lift _ (hwD q hq).1, hp q (hDb hq), (hwD q hq).2]
  have hq₀ : ((0, ε) : ℝ × ℝ) ∈ D := ⟨left_mem_Icc.2 zero_le_one, right_mem_Ioc.2 hε⟩
  obtain ⟨M, hM, hM0⟩ := (hU.2.2.2 _ _).1 (hpe _ hq₀)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hU.2.1 hU.2.2.1 hU.2.2.2
  have heq : ∀ q ∈ D, α q = M • E.lift (w q) := cov.eqOn_of_comp_eqOn
    (isPreconnected_Icc.prod isPreconnected_Ioc) (hα.mono hDb)
    ((continuous_const_smul M).comp_continuousOn (E.continuous_lift.comp_continuousOn hw))
    (fun q hq => by simp only [Function.comp_apply]; rw [hU.apply_smul hM, hpe q hq])
    hq₀ hM0.symm
  have hsl : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => L (r, t)) (Icc 0 δ) := fun r hr =>
    hL.comp (Continuous.continuousOn (f := fun t : ℝ => ((r, t) : ℝ × ℝ)) (by fun_prop))
      fun t ht => ⟨hr, ht⟩
  refine ⟨fun r => (L (r, 0)).im, M, hM, Complex.continuous_im.comp_continuousOn
    (hL.comp (Continuous.continuousOn (f := fun r : ℝ => ((r, 0) : ℝ × ℝ)) (by fun_prop))
      fun r hr => ⟨hr, le_rfl, hδ.1.le⟩), fun r hr => ?_, fun r hr φ a => ?_⟩
  · refine ⟨Real.exp (L (r, 0)).re, Real.exp_pos _, ?_⟩
    rw [← hL0 r hr, planeDir, ← map_smul, Complex.real_smul, Circle.coe_exp, Complex.ofReal_exp,
      ← Complex.exp_add, Complex.re_add_im]
  · refine ⟨ε, (L (r, 0)).im, fun t => w (r, t), M, hε, hM,
      hw.comp (Continuous.continuousOn (f := fun t : ℝ => ((r, t) : ℝ × ℝ)) (by fun_prop))
        (fun t ht => ⟨hr, ht⟩), ?_, fun t ht => ⟨(hwD (r, t) ⟨hr, ht⟩).1, heq (r, t) ⟨hr, ht⟩⟩,
      rfl⟩
    have h1 : Tendsto (fun t => L (r, t)) (𝓝[>] 0) (𝓝 (L (r, 0))) :=
      ((hsl r hr) 0 (left_mem_Icc.2 hδ.1.le)).mono_left
        ((nhdsWithin_Ioo_eq_nhdsGT hδ.1).symm.trans_le (nhdsWithin_mono _ Ioo_subset_Icc_self))
    refine ((Complex.continuous_im.tendsto _).comp h1).congr fun t => ?_
    simp [w]

end EndModel

end Skein.RogerYang.Classical
