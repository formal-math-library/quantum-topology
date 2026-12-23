/-
Zeros of a planar map that leave a domain through its boundary.
-/
import Canon.Lemmas.Manifold.SignedZeros.Graph
import Canon.Lemmas.Manifold.SignedZeros.HalfSpace
import Canon.Lemmas.Manifold.SignedZeros.Parts
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Zeros that leave a planar domain through a boundary interval

A domain `V` of the upper half plane contains one side of the interval `[-ρ, ρ]`.  The maps `w` of
`V` near a map `w₀` may have zeros that leave `V` through the interval, so that the number of zeros
in `V` is not constant.  It is determined by a map `m` of the interval with which `w` is joined
there without zeros.

## Main results

* `SignedZeros.IsOrientedAtlas.hasZeroNumber_of_segment_closure`: the number of zeros does not
  change along a segment without zeros on the frontier.
* `SignedZeros.exists_hasZeroNumber_of_boundary`: the number of zeros in `V`.

The map `w` is continued below the interval by the segment to `m` and then by a multiple of the
height, so that no zero leaves the larger domain; the zeros in the added strip are those where `m`
meets the upper half of the imaginary axis.
-/

open Complex Filter Metric Set
open scoped Topology

noncomputable section

namespace SignedZeros

section Segment

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {κ : X → OpenPartialHomeomorph X E} {U : Set X} {f g : X → E} {n : ℤ}

omit [T2Space X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The zeros of a map without zeros on the frontier form a compact set. -/
theorem isCompact_zeros_of_closure (hUc : IsCompact (closure U)) (hf : ContinuousOn f (closure U))
    (h0 : ∀ x ∈ closure U, x ∉ U → f x ≠ 0) : IsCompact (U ∩ f ⁻¹' {0}) := by
  have h1 : U ∩ f ⁻¹' {0} = closure U ∩ f ⁻¹' {0} :=
    Subset.antisymm (inter_subset_inter_left _ subset_closure) fun x hx =>
      ⟨by_contra fun h => h0 x hx.1 h hx.2, hx.2⟩
  rw [h1]
  exact hUc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_closure
    isClosed_singleton) inter_subset_left

/-- The number of zeros does not change along a segment without zeros on the frontier. -/
theorem IsOrientedAtlas.hasZeroNumber_of_segment_closure (hκ : IsOrientedAtlas κ) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hf : ContinuousOn f (closure U))
    (hg : ContinuousOn g (closure U))
    (h0 : ∀ x ∈ closure U, x ∉ U → ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • f x + t • g x ≠ 0)
    (h : HasZeroNumber κ U f n) : HasZeroNumber κ U g n := by
  have hF : ContinuousOn (fun q : ℝ × X => (1 - q.1) • f q.2 + q.1 • g q.2)
      (univ ×ˢ closure U) := by
    have hf' : ContinuousOn (fun q : ℝ × X => f q.2) (univ ×ˢ closure U) :=
      hf.comp continuousOn_snd fun q hq => hq.2
    have hg' : ContinuousOn (fun q : ℝ × X => g q.2) (univ ×ˢ closure U) :=
      hg.comp continuousOn_snd fun q hq => hq.2
    exact (ContinuousOn.smul (by fun_prop) hf').add (ContinuousOn.smul (by fun_prop) hg')
  have h1 := hκ.hasZeroNumber_of_homotopy (F := fun t x => (1 - t) • f x + t • g x) (n := n)
    (Ω := univ ×ˢ U) (isOpen_univ.prod hU) (hF.mono (prod_mono_right subset_closure)) ?_
    (by simpa using h)
  · simpa using h1
  · have h2 := hF.mono (prod_mono_left (subset_univ (Icc (0 : ℝ) 1)))
    have h3 := h2.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_closure)
      (isClosed_singleton (x := (0 : E)))
    convert ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hUc).of_isClosed_subset h3
      inter_subset_left using 1
    ext ⟨t, x⟩
    exact ⟨fun hq => ⟨⟨hq.2.1, subset_closure hq.1.2⟩, hq.2.2⟩, fun hq =>
      ⟨⟨trivial, by_contra fun hx => h0 x hq.1.2 hx t hq.1.1 hq.2⟩, hq.1.1, hq.2⟩⟩

end Segment

/-- **Zeros that leave a planar domain through a boundary interval.**  Let `V` be a bounded domain
of the upper half plane that contains one side of the interval `[-ρ, ρ]`, let `w₀` have no zeros on
the rest of the frontier, and let `m₀` be a map of the interval that is joined with `w₀` at the end
points, where its real part has the sign of the end point.  For `w` and `m` near `w₀` and `m₀` that
are joined on the interval without zeros, `w` has a fixed number `K` of zeros in `V` if `m` does not
meet the upper half of the imaginary axis, and one less if `m` stays above the real axis. -/
theorem exists_hasZeroNumber_of_boundary {V D : Set ℂ} {w₀ : ℂ → ℂ} {m₀ : ℝ → ℂ} {ρ : ℝ}
    (hV : IsOpen V) (hVim : ∀ z ∈ V, 0 < z.im) (hD : IsCompact D) (hVD : closure V ⊆ D)
    (hρ : 0 < ρ) (hρV : ∀ x ∈ Icc (-ρ) ρ, ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → z ∈ V)
    (hw₀ : ContinuousOn w₀ D) (hm₀ : ContinuousOn m₀ (Icc (-ρ) ρ))
    (h1 : ∀ z ∈ closure V, z ∉ V → (∀ x ∈ Ioo (-ρ) ρ, (x : ℂ) ≠ z) → w₀ z ≠ 0)
    (h2 : ∀ x : ℝ, x = ρ ∨ x = -ρ → 0 < x * (m₀ x).re ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • w₀ x + s • m₀ x ≠ 0) :
    ∃ K : ℤ, ∃ ε > 0, ∀ (w : ℂ → ℂ) (m : ℝ → ℂ), ContinuousOn w D → ContinuousOn m (Icc (-ρ) ρ) →
      (∀ z ∈ D, ‖w z - w₀ z‖ < ε) → (∀ x ∈ Icc (-ρ) ρ, ‖m x - m₀ x‖ < ε) →
      (∀ x ∈ Icc (-ρ) ρ, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • w x + s • m x ≠ 0) →
      ((∀ x ∈ Icc (-ρ) ρ, 0 ≤ (m x).im → (m x).re ≠ 0) →
        HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V w K) ∧
      ((∀ x ∈ Icc (-ρ) ρ, 0 < (m x).im) →
        HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) V w (K - 1)) := by
  have hκ := isOrientedAtlas_refl (E := ℂ)
  have hVc : IsCompact (closure V) := hD.of_isClosed_subset isClosed_closure hVD
  have hVim' : ∀ z ∈ closure V, 0 ≤ z.im := fun z hz => by
    have h3 := closure_mono (t := {z : ℂ | 0 < z.im}) hVim hz
    rwa [closure_setOfPred_lt_im] at h3
  -- the points of the interval are on the frontier
  have hIV : ∀ x ∈ Icc (-ρ) ρ, (x : ℂ) ∈ closure V := fun x hx => by
    have h3 : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
      rw [closure_setOfPred_lt_im]
      exact (ofReal_im x).ge
    exact mem_closure_iff_frequently.2
      (((mem_closure_iff_frequently.1 h3).and_eventually (hρV x hx)).mono fun z hz => hz.2 hz.1)
  -- a strip below the interval is added to `V`
  let S : Set ℂ := Ioo (-ρ) ρ ×ℂ Ioc (-2) 0
  let Q : Set ℂ := Icc (-ρ) ρ ×ℂ Icc (-2) 0
  have hQ : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hSQ : S ⊆ Q := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩
  have hVS : IsOpen (V ∪ S) := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    by_cases hzV : z ∈ V
    · exact mem_of_superset (hV.mem_nhds hzV) subset_union_left
    have hzS : z ∈ S := hz.resolve_left hzV
    have h3 : ∀ᶠ y in 𝓝 z, 0 < y.im → y ∈ V := by
      rcases hzS.2.2.lt_or_eq with h | h
      · filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h)] with y hy hy'
          using absurd hy hy'.not_gt
      · have h4 : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
        exact h4 ▸ hρV z.re (Ioo_subset_Icc_self hzS.1)
    filter_upwards [h3, continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hzS.1),
      continuous_im.continuousAt.eventually (lt_mem_nhds hzS.2.1)] with y hy hy' hy''
    rcases lt_or_ge 0 y.im with h | h
    · exact .inl (hy h)
    · exact .inr ⟨hy', hy'', h⟩
  have hVSc : closure (V ∪ S) ⊆ closure V ∪ Q := by
    rw [closure_union]
    exact union_subset_union_right _ (closure_minimal hSQ hQ.isClosed)
  have hVSk : IsCompact (closure (V ∪ S)) :=
    (hVc.union hQ).of_isClosed_subset isClosed_closure hVSc
  -- the continuation of `w`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hm₀
  let P (z : ℂ) : ℂ := z.re + (max z.im 0 : ℝ) * I
  let c (x : ℝ) : ℝ := max (-ρ) (min x ρ)
  let τ (z : ℂ) : ℝ := max 0 (min (-z.im) 1)
  let W (w : ℂ → ℂ) (m : ℝ → ℂ) (z : ℂ) : ℂ :=
    (1 - τ z) • w (P z) + τ z • m (c z.re) + (((C + 2) * min (z.im + 1) 0 : ℝ) : ℂ) * I
  have hc : ∀ x, c x ∈ Icc (-ρ) ρ := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcx : ∀ x ∈ Icc (-ρ) ρ, c x = x := fun x hx => by
    simp only [c, min_eq_left hx.2, max_eq_right hx.1]
  have hτ : ∀ z, τ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hPV : ∀ z ∈ closure V, P z = z := fun z hz => by
    simp only [P, max_eq_left (hVim' z hz)]
    exact re_add_im z
  have hPQ : ∀ z ∈ Q, P z = z.re := fun z hz => by
    simp [P, max_eq_right hz.2.2]
  have hPD : MapsTo P (closure V ∪ Q) D := by
    rintro z (hz | hz)
    · exact hVD (by rwa [hPV z hz])
    · exact hVD (by rw [hPQ z hz]; exact hIV _ hz.1)
  have hτc : Continuous τ := continuous_const.max (continuous_im.neg.min continuous_const)
  have hPc : Continuous P := (continuous_ofReal.comp continuous_re).add
    ((continuous_ofReal.comp (continuous_im.max continuous_const)).mul continuous_const)
  have hWc : ∀ w m, ContinuousOn w D → ContinuousOn m (Icc (-ρ) ρ) →
      ContinuousOn (W w m) (closure V ∪ Q) := fun w m hw hm => by
    have h3 : ContinuousOn (fun z => w (P z)) (closure V ∪ Q) := hw.comp hPc.continuousOn hPD
    have h4 : ContinuousOn (fun z : ℂ => m (c z.re)) (closure V ∪ Q) :=
      hm.comp (continuous_const.max (continuous_re.min continuous_const)).continuousOn
        fun z _ => hc z.re
    refine (((continuous_const.sub hτc).continuousOn.smul h3).add
      (hτc.continuousOn.smul h4)).add (Continuous.continuousOn ?_)
    exact (continuous_ofReal.comp (continuous_const.mul
      ((continuous_im.add continuous_const).min continuous_const))).mul continuous_const
  have hWV : ∀ w m, ∀ z ∈ closure V, W w m z = w z := fun w m z hz => by
    have h3 := hVim' z hz
    have h4 : τ z = 0 := by
      simp only [τ, max_eq_left_iff]
      exact (min_le_left _ _).trans (by linarith)
    simp only [W, h4, hPV z hz, min_eq_right (show 0 ≤ z.im + 1 by linarith)]
    simp
  have hWQ : ∀ w m, ∀ z ∈ Q, -1 ≤ z.im → W w m z = (1 - τ z) • w z.re + τ z • m z.re :=
    fun w m z hz h3 => by
      simp only [W, hPQ z hz, hcx _ hz.1, min_eq_right (show 0 ≤ z.im + 1 by linarith)]
      simp
  have hWQ' : ∀ w m, ∀ z ∈ Q, z.im ≤ -1 →
      W w m z = m z.re + (((C + 2) * (z.im + 1) : ℝ) : ℂ) * I := fun w m z hz h3 => by
    have h4 : τ z = 1 := by
      simp only [τ, min_eq_right (show 1 ≤ -z.im by linarith), max_eq_right zero_le_one]
    simp only [W, h4, hcx _ hz.1, min_eq_left (show z.im + 1 ≤ 0 by linarith)]
    simp
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith, hρ.le⟩)
  -- for `w₀` it has no zeros on the frontier
  have h0 : ∀ z ∈ closure (V ∪ S), z ∉ V ∪ S → W w₀ m₀ z ≠ 0 := fun z hz hzn => by
    rcases hVSc hz with hzV | hzQ
    · rw [hWV _ _ z hzV]
      refine h1 z hzV (fun h => hzn (.inl h)) fun x hx hxz => hzn (.inr ?_)
      rw [← hxz]
      exact ⟨by simpa using hx, by simp⟩
    have h3 : (z.re = ρ ∨ z.re = -ρ) ∨ z.im = -2 := by
      by_contra! h
      exact hzn (.inr ⟨⟨hzQ.1.1.lt_of_ne' h.1.2, hzQ.1.2.lt_of_ne h.1.1⟩,
        hzQ.2.1.lt_of_ne' h.2, hzQ.2.2⟩)
    rcases le_total (-1) z.im with him | him
    · rw [hWQ _ _ z hzQ him]
      exact (h2 z.re (h3.resolve_right fun h => by linarith)).2 (τ z) (hτ z)
    · rw [hWQ' _ _ z hzQ him]
      intro h
      have hre := congrArg re h
      have him' := congrArg im h
      simp at hre him'
      rcases h3 with h3 | h3
      · simpa [hre] using (h2 z.re h3).1
      · have h4 := (le_abs_self _).trans ((abs_im_le_norm _).trans (hC z.re hzQ.1))
        rw [h3] at him'
        linarith
  obtain ⟨δ, hδ, hδW⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ closure (V ∪ S) \ (V ∪ S), δ ≤ ‖W w₀ m₀ z‖ :=
    (hVSk.diff hVS).exists_forall_le' (a := (0 : ℝ))
      ((hWc w₀ m₀ hw₀ hm₀).mono fun z hz => hVSc hz.1).norm
      fun z hz => norm_pos_iff.2 (h0 z hz.1 hz.2)
  obtain ⟨K, hK⟩ := hκ.exists_hasZeroNumber hVS
    ((hWc w₀ m₀ hw₀ hm₀).mono (subset_closure.trans hVSc))
    (isCompact_zeros_of_closure hVSk ((hWc w₀ m₀ hw₀ hm₀).mono hVSc) h0)
  have hm1 : 0 < (m₀ ρ).re := (mul_pos_iff_of_pos_left hρ).1 (h2 ρ (.inl rfl)).1
  have hm2 : 0 < -(m₀ (-ρ)).re := (mul_pos_iff_of_pos_left hρ).1
    ((h2 (-ρ) (.inr rfl)).1.trans_eq (neg_mul_comm _ _))
  refine ⟨K, min (min δ 1) (min (m₀ ρ).re (-(m₀ (-ρ)).re)), by positivity,
    fun w m hw hm hwε hmε hwm => ?_⟩
  set ε := min (min δ 1) (min (m₀ ρ).re (-(m₀ (-ρ)).re))
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hερ : ε ≤ (m₀ ρ).re := (min_le_right _ _).trans (min_le_left _ _)
  have hερ' : ε ≤ -(m₀ (-ρ)).re := (min_le_right _ _).trans (min_le_right _ _)
  have hWw := hWc w m hw hm
  have hne : ∀ z ∈ closure (V ∪ S), z ∉ V ∪ S → ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • W w₀ m₀ z + t • W w m z ≠ 0 := fun z hz hzn t ht h => by
    have h3 : W w m z - W w₀ m₀ z =
        (1 - τ z) • (w (P z) - w₀ (P z)) + τ z • (m (c z.re) - m₀ (c z.re)) := by
      simp only [W]
      module
    have h4 := convex_ball (0 : ℂ) ε (mem_ball_zero_iff.2 (hwε _ (hPD (hVSc hz))))
      (mem_ball_zero_iff.2 (hmε _ (hc z.re))) (sub_nonneg.2 (hτ z).2) (hτ z).1 (by ring)
    rw [← h3, mem_ball_zero_iff] at h4
    have h5 : W w₀ m₀ z = -(t • (W w m z - W w₀ m₀ z)) := by
      rw [← sub_eq_zero, ← h]
      module
    have h6 := hδW z ⟨hz, hzn⟩
    rw [h5, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at h6
    exact absurd (h6.trans (mul_le_of_le_one_left (norm_nonneg _) ht.2))
      (not_le.2 (h4.trans_le hεδ))
  have hK' := hκ.hasZeroNumber_of_segment_closure hVS hVSk ((hWc w₀ m₀ hw₀ hm₀).mono hVSc)
    (hWw.mono hVSc) hne hK
  -- the zeros in the strip
  have hS0 : ∀ z ∈ S, W w m z = 0 → z.im < -1 ∧ (m z.re).re = 0 ∧ 0 ≤ (m z.re).im :=
    fun z hz h => by
      rcases le_or_gt (-1) z.im with him | him
      · rw [hWQ _ _ z (hSQ hz) him] at h
        exact absurd h (hwm z.re (Ioo_subset_Icc_self hz.1) (τ z) (hτ z))
      · rw [hWQ' _ _ z (hSQ hz) him.le] at h
        have hre := congrArg re h
        have him' := congrArg im h
        simp at hre him'
        refine ⟨him, hre, ?_⟩
        nlinarith
  have hwV : ContinuousOn w (closure V) := hw.mono hVD
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · exact hκ.hasZeroNumber_of_subset hVS hV (hWw.mono (subset_closure.trans hVSc))
      (hwV.mono subset_closure) hK' (fun z hz hz0 => hz.resolve_right fun hzS =>
        h3 _ (Ioo_subset_Icc_self hzS.1) (hS0 z hzS hz0).2.2 (hS0 z hzS hz0).2.1)
      (fun z hz _ => .inl hz) fun z hz => hWV w m z (subset_closure hz.2)
  · let B : Set ℂ := Ioo (-ρ) ρ ×ℂ Ioo (-2) (-1)
    have hB : IsOpen B := isOpen_Ioo.reProdIm isOpen_Ioo
    have hBS : B ⊆ S := fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
    have hBc : closure B ⊆ Icc (-ρ) ρ ×ℂ Icc (-2) (-1) := closure_minimal
      (fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
      (isClosed_Icc.reProdIm isClosed_Icc)
    have hBQ : closure B ⊆ Q := fun z hz =>
      ⟨(hBc hz).1, (hBc hz).2.1, by linarith [(hBc hz).2.2]⟩
    have hpos : ∀ {a b t : ℝ}, 0 < a → 0 < b → t ∈ Icc (0 : ℝ) 1 → 0 < (1 - t) * a + t * b :=
      fun ha hb ht => convex_Ioi (0 : ℝ) ha hb (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hmn : ∀ x ∈ Icc (-ρ) ρ, (m x).im < C + 1 := fun x hx => by
      have h4 := norm_add_le (m x - m₀ x) (m₀ x)
      rw [sub_add_cancel] at h4
      linarith [hmε x hx, hC x hx, (le_abs_self _).trans (abs_im_le_norm (m x))]
    have hmr : ∀ x ∈ Icc (-ρ) ρ, |(m x).re - (m₀ x).re| < ε := fun x hx =>
      (abs_re_le_norm (m x - m₀ x)).trans_lt (hmε x hx)
    have h4 : HasZeroNumber (fun _ => OpenPartialHomeomorph.refl ℂ) B (W w m) 1 := by
      classical
      have h5 := hasZeroNumber_affine (T := .id ℝ ℂ) (by simp [ContinuousLinearMap.det]) hB
        (⟨0, -3 / 2⟩ : ℂ)
      rw [if_pos ⟨⟨by simpa using hρ, hρ⟩, by norm_num, by norm_num⟩] at h5
      refine hκ.hasZeroNumber_of_segment_closure (f := fun z => z - ⟨0, -3 / 2⟩) hB
        (hQ.of_isClosed_subset isClosed_closure hBQ) (by fun_prop)
        (hWw.mono fun z hz => .inr (hBQ hz)) (fun z hz hzn t ht h => ?_)
        (by simpa [ContinuousLinearMap.det] using h5)
      have hzI := (hBc hz).1
      rw [hWQ' _ _ z (hBQ hz) (hBc hz).2.2] at h
      have hre := congrArg re h
      have him := congrArg im h
      simp at hre him
      have h6 : (z.re = ρ ∨ z.re = -ρ) ∨ z.im = -2 ∨ z.im = -1 := by
        by_contra! h7
        exact hzn ⟨⟨hzI.1.lt_of_ne' h7.1.2, hzI.2.lt_of_ne h7.1.1⟩,
          (hBc hz).2.1.lt_of_ne' h7.2.1, (hBc hz).2.2.lt_of_ne h7.2.2⟩
      have h7 := abs_lt.1 (hmr z.re hzI)
      rcases h6 with (h6 | h6) | h6 | h6
      · rw [h6] at hre h7
        exact (hpos hρ (b := (m ρ).re) (by linarith [h7.1]) ht).ne' hre
      · rw [h6] at hre h7
        linarith [hpos hρ (b := -(m (-ρ)).re) (by linarith [h7.2]) ht]
      · rw [h6] at him
        linarith [hpos one_half_pos (b := C + 2 - (m z.re).im) (by linarith [hmn z.re hzI]) ht]
      · rw [h6] at him
        linarith [hpos one_half_pos (h3 z.re hzI) ht]
    have hw0 : ∀ z ∈ closure V, z ∉ V → w z ≠ 0 := fun z hz hzn => by
      by_cases h5 : z ∈ V ∪ S
      · have h6 := h5.resolve_left hzn
        have h7 : (z.re : ℂ) = z :=
          Complex.ext rfl (by simp [le_antisymm h6.2.2 (hVim' z hz)])
        simpa [h7] using hwm z.re (Ioo_subset_Icc_self h6.1) 0 (left_mem_Icc.2 zero_le_one)
      · have h6 := hne z (closure_mono subset_union_left hz) h5 1 (right_mem_Icc.2 zero_le_one)
        simpa [hWV _ _ z hz] using h6
    obtain ⟨N, hN⟩ := hκ.exists_hasZeroNumber hV (hwV.mono subset_closure)
      (isCompact_zeros_of_closure hVc hwV hw0)
    have h5 := hκ.hasZeroNumber_iUnion (V := fun b => cond b V B) (f := W w m)
      (n := fun b => cond b N 1) ?_ ?_
    · rw [← union_eq_iUnion, Fintype.sum_bool] at h5
      have h6 := hκ.hasZeroNumber_of_subset hVS (hV.union hB)
        (hWw.mono (subset_closure.trans hVSc))
        (hWw.mono ((union_subset_union_right _ hBS).trans (subset_closure.trans hVSc))) hK'
        (fun z hz hz0 => hz.imp_right fun hzS => ⟨hzS.1, hzS.2.1, (hS0 z hzS hz0).1⟩)
        (fun z hz _ => hz.imp_right fun h => hBS h) fun z _ => rfl
      have h7 := hκ.hasZeroNumber_unique (hV.union hB)
        (hWw.mono ((union_subset_union_right _ hBS).trans (subset_closure.trans hVSc))) h6 h5
      rw [h7]
      simpa using hN
    · exact pairwise_disjoint_on_bool.2 (disjoint_left.2 fun z hz hz' => by
        linarith [hVim z hz, hz'.2.2])
    · rintro (_ | _)
      · exact h4
      · exact hN.congr fun z hz => (hWV w m z (subset_closure hz)).symm

end SignedZeros
