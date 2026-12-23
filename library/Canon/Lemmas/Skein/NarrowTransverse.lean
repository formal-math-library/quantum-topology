/-
Narrowing the bands of a tangle until it is vertically transverse to a cut.
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.Wall.AmbientFinite
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Narrowing bands over a cut

The cores of the bands of a stated tangle are the curves `t ↦ b (t, 0)`.  Suppose that the cores
cross a closed subset `c` of the interior of the surface transversally, that the segments across
the bands through these crossing points are vertical and upward, and that the crossing points
have distinct heights.  Then the bands can be narrowed, keeping their cores and their ends, to a
tangle which is isotopic to the first one and vertically transverse to `c`.

## Main results

* `Skein.IsVerticalCrossing.eventually`: near a vertical transversal crossing of a band over `c`
  the band lies over `c` only on that segment, and crosses there in the same way.
* `Skein.StatedTangle.exists_isotopicB_isVerticallyTransverse_of_core`: narrowing.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S] {c : Set S}

/-- **Local uniqueness of a crossing.**  Near a parameter `(t, 0)` where a smooth band crosses
`c × ℝ` vertically and transversally, the band lies over `c` only at the parameters `(t, s)`, and
it crosses `c × ℝ` vertically and transversally at them. -/
theorem IsVerticalCrossing.eventually {b : ℝ × ℝ → S × ℝ} {t : ℝ} {V : Set (ℝ × ℝ)}
    (h : IsVerticalCrossing I c b (t, 0)) (hc0 : (b (t, 0)).1 ∈ c) (hV : V ∈ 𝓝 (t, (0 : ℝ)))
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ b V) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), (b q).1 ∈ c → q.1 = t ∧ IsVerticalCrossing I c b q := by
  obtain ⟨hvert, hmono, U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  set f : ℝ × ℝ → S := fun q => (b q).1 with hfdef
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f V := contMDiff_fst.comp_contMDiffOn hb
  have hU' : interior U ∈ 𝓝 (f (t, 0)) := interior_mem_nhds.2 hU
  have hV' : interior V ∈ 𝓝 ((t, 0) : ℝ × ℝ) := interior_mem_nhds.2 hV
  set W : Set (ℝ × ℝ) := interior V ∩ f ⁻¹' interior U with hW
  have hWo : IsOpen W :=
    (hf.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_interior
  have hWm : ((t, 0) : ℝ × ℝ) ∈ W :=
    ⟨mem_of_mem_nhds hV', show f (t, 0) ∈ interior U from mem_of_mem_nhds hU'⟩
  have hg : ContDiffOn ℝ ∞ (φ ∘ f) W :=
    contMDiffOn_iff_contDiffOn.1 (hφ.comp (hf.mono (inter_subset_left.trans interior_subset))
      fun q hq => show f q ∈ U from interior_subset (show f q ∈ interior U from hq.2))
  set D : ℝ × ℝ → ℝ := fun q => fderiv ℝ (φ ∘ f) q (1, 0) with hD
  have hDc : ContinuousOn D W :=
    (hg.continuousOn_fderiv_of_isOpen hWo (by simp)).clm_apply continuousOn_const
  have hline : ∀ q ∈ W, HasDerivAt (fun x : ℝ => (φ ∘ f) (x, q.2)) (D q) q.1 := by
    intro q hq
    have h1 : HasFDerivAt (φ ∘ f) (fderiv ℝ (φ ∘ f) q) q :=
      ((hg.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hq)).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact h1.comp_hasDerivAt q.1 h2
  have hd' : D (t, 0) = d := (hline _ hWm).unique hder
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hWo.mem_nhds hWm)
      ((hDc.continuousAt (hWo.mem_nhds hWm)).eventually_ne (hd'.symm ▸ hd)))
  have hzero : ∀ q ∈ W, f q ∈ c → (φ ∘ f) q = 0 := fun q hq hqc =>
    (hcU ▸ (⟨hqc, interior_subset hq.2⟩ : f q ∈ c ∩ U) : f q ∈ {z ∈ U | φ z = 0}).2
  filter_upwards [Metric.ball_mem_nhds ((t, 0) : ℝ × ℝ) (lt_min hε zero_lt_one)] with q hq hqc
  rw [Metric.mem_ball, lt_min_iff, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq,
    Real.dist_eq, sub_zero] at hq
  have hq2 : q.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hq.2.2.le
  have hmem : ∀ x : ℝ, |x - t| ≤ |q.1 - t| → (x, q.2) ∈ W ∧ D (x, q.2) ≠ 0 := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨hx.trans_lt hq.1.1, hq.1.2⟩
  have hqW : q ∈ W := (hmem q.1 le_rfl).1
  have hseg : f (t, q.2) = f (t, 0) := hvert q.2 hq2
  have htW : (t, q.2) ∈ W := (hmem t (by simp)).1
  have hval : (φ ∘ f) (t, q.2) = (φ ∘ f) q := by
    rw [hzero q hqW hqc, hzero _ htW (hseg.symm ▸ hc0)]
  have ht : q.1 = t := by
    by_contra hne
    obtain ⟨x, hx, hDx⟩ : ∃ x : ℝ, |x - t| ≤ |q.1 - t| ∧ D (x, q.2) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hin : ∀ x ∈ Icc q.1 t, |x - t| ≤ |q.1 - t| := fun x hx => by
          rw [abs_of_nonpos (sub_nonpos.2 hx.2), abs_of_nonpos (sub_nonpos.2 hlt.le)]
          linarith [hx.1]
        obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_zero (f := fun x => (φ ∘ f) (x, q.2))
          (f' := fun x => D (x, q.2)) hlt
          (fun x hx => (hline _ (hmem x (hin x hx)).1).continuousAt.continuousWithinAt) hval.symm
          fun x hx => hline _ (hmem x (hin x (Ioo_subset_Icc_self hx))).1
        exact ⟨x, hin x (Ioo_subset_Icc_self hx), hx'⟩
      · have hin : ∀ x ∈ Icc t q.1, |x - t| ≤ |q.1 - t| := fun x hx => by
          rw [abs_of_nonneg (sub_nonneg.2 hx.1), abs_of_nonneg (sub_nonneg.2 hlt.le)]
          linarith [hx.2]
        obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_zero (f := fun x => (φ ∘ f) (x, q.2))
          (f' := fun x => D (x, q.2)) hlt
          (fun x hx => (hline _ (hmem x (hin x hx)).1).continuousAt.continuousWithinAt) hval
          fun x hx => hline _ (hmem x (hin x (Ioo_subset_Icc_self hx))).1
        exact ⟨x, hin x (Ioo_subset_Icc_self hx), hx'⟩
    exact (hmem x hx).2 hDx
  have hfq : f q = f (t, 0) := by rw [← hseg, ← ht]
  refine ⟨ht, fun s hs => ?_, ?_, U, ?_, φ, hφ, hcU, D q, (hmem q.1 le_rfl).2,
    hline q hqW⟩
  · rw [ht]
    exact (hvert s hs).trans hfq.symm
  · rw [ht]
    exact hmono
  · show U ∈ 𝓝 (f q)
    rw [hfq]
    exact hU

/-- The vertical transversal crossings of a periodic band are periodic. -/
theorem IsVerticalCrossing.of_periodic {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ} {k : ℤ}
    (hper : ∀ x s, b (x + k, s) = b (x, s)) (h : IsVerticalCrossing I c b (p.1 + k, p.2)) :
    IsVerticalCrossing I c b p := by
  obtain ⟨h1, h2, U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  simp only [hper] at h1 h2 hU
  refine ⟨h1, h2, U, hU, φ, hφ, hcU, d, hd, ?_⟩
  have h3 := hder.comp_add_const p.1 (k : ℝ)
  simpa only [Function.comp_def, hper] using h3

/-- A band crosses vertically and transversally after thinning if it does so at the corresponding
parameter and the width of the thinning is constant near this time. -/
theorem IsVerticalCrossing.comp_thinMap {b : ℝ × ℝ → S × ℝ} {ρ : ℝ → ℝ} {p : ℝ × ℝ} {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hρ : ∀ᶠ x in 𝓝 p.1, ρ x = r)
    (h : IsVerticalCrossing I c b (p.1, r * p.2)) :
    IsVerticalCrossing I c (b ∘ thinMap ρ) p := by
  obtain ⟨h1, h2, U, hU, φ, hφ, hcU, d, hd, hder⟩ := h
  have hρp : ρ p.1 = r := hρ.self_of_nhds
  have hmaps : MapsTo (fun s => r * s) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun s hs => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hr.1]
    exact mul_le_one₀ hr.2 (abs_nonneg s) (abs_le.2 hs)
  refine ⟨fun s hs => ?_, ?_, U, ?_, φ, hφ, hcU, d, hd, hder.congr_of_eventuallyEq ?_⟩
  · simp only [comp_apply, thinMap, hρp]
    exact h1 (r * s) (hmaps hs)
  · simp only [comp_apply, thinMap, hρp]
    exact fun s hs s' hs' hss => h2 (hmaps hs) (hmaps hs') (mul_lt_mul_of_pos_left hss hr.1)
  · simpa only [comp_apply, thinMap, hρp] using hU
  · filter_upwards [hρ] with x hx
    simp only [comp_apply, thinMap, hx]

section Uniform

variable {ι : Type*} [Finite ι] {b : ι → ℝ × ℝ → S × ℝ}

/-- **A width that works for all bands.**  Let finitely many bands be continuous on the rectangle
and smooth near the parameters at which their cores lie over the closed set `c`, let the cores
cross there vertically and transversally, let the crossing points of the cores have distinct
heights, and let two parameters with the same core point give the same segment.  Then, for some
relative width `r`, every point over `c` of the middle parts of width `r` is a vertical
transversal crossing, and two of these points with the same height coincide. -/
theorem exists_width_of_core (hc : IsClosed c) (hb : ∀ i, ContinuousOn (b i) bandRect)
    (hsm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (b i (t, 0)).1 ∈ c → bandRect ∈ 𝓝 (t, (0 : ℝ)) ∨
      ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (b i))
    (hsmOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (b i) bandRect)
    (hcross : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (b i (t, 0)).1 ∈ c →
      IsVerticalCrossing I c (b i) (t, 0))
    (hheight : ∀ i k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (b i (t, 0)).1 ∈ c →
      (b k (t', 0)).1 ∈ c → (b i (t, 0)).2 = (b k (t', 0)).2 →
      ∀ s ∈ Icc (-1 : ℝ) 1, b i (t, s) = b k (t', s)) :
    ∃ r ∈ Ioc (0 : ℝ) 1,
      (∀ i, ∀ q ∈ bandRect, (b i (q.1, r * q.2)).1 ∈ c →
        IsVerticalCrossing I c (b i) (q.1, r * q.2)) ∧
      ∀ i k, ∀ q ∈ bandRect, ∀ q' ∈ bandRect, (b i (q.1, r * q.2)).1 ∈ c →
        (b k (q'.1, r * q'.2)).1 ∈ c → (b i (q.1, r * q.2)).2 = (b k (q'.1, r * q'.2)).2 →
        b i (q.1, r * q.2) = b k (q'.1, r * q'.2) := by
  -- near the core, a band lies over `c` only on the segments through the core crossings
  have hloc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝[bandRect] (t, (0 : ℝ)),
      (b i q).1 ∈ c → (b i (t, 0)).1 ∈ c ∧ q.1 = t ∧ IsVerticalCrossing I c (b i) q := by
    intro i t ht
    by_cases hct : (b i (t, 0)).1 ∈ c
    · obtain ⟨V, hV, hVs⟩ : ∃ V ∈ 𝓝 (t, (0 : ℝ)),
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (b i) V := by
        rcases hsm i t ht hct with h | h
        · exact ⟨_, h, hsmOn i⟩
        · exact ⟨univ, univ_mem, h.contMDiffOn⟩
      exact (((hcross i t ht hct).eventually hct hV hVs).filter_mono nhdsWithin_le_nhds).mono
        fun q hq hqc => ⟨hct, hq hqc⟩
    · have h0 : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by norm_num⟩
      exact ((((hb i).fst _ h0).eventually_mem (hc.isOpen_compl.mem_nhds hct))).mono
        fun q hq hqc => absurd hqc hq
  -- the rectangle, narrowed to the width `0`, is sent into the core
  have hnarrow : ∀ q₀ ∈ bandRect, Tendsto (fun z : ℝ × ℝ × ℝ => (z.2.1, z.1 * z.2.2))
      (𝓝[Icc (-1 : ℝ) 1 ×ˢ bandRect] (0, q₀)) (𝓝[bandRect] (q₀.1, (0 : ℝ))) := by
    intro q₀ _
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ⟨hz.2.1, ?_⟩⟩
    · have hcont : Continuous fun z : ℝ × ℝ × ℝ => (z.2.1, z.1 * z.2.2) := by fun_prop
      simpa using (hcont.tendsto (0, q₀)).mono_left nhdsWithin_le_nhds
    · rw [mem_Icc, ← abs_le, abs_mul]
      exact mul_le_one₀ (abs_le.2 hz.1) (abs_nonneg _) (abs_le.2 hz.2.2)
  have hA : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ bandRect, r ∈ Icc (-1 : ℝ) 1 → q ∈ bandRect →
      (b i (q.1, r * q.2)).1 ∈ c → IsVerticalCrossing I c (b i) (q.1, r * q.2) := by
    intro i
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q₀ hq₀ => ?_
    filter_upwards [eventually_nhdsWithin_iff.1 ((hnarrow q₀ hq₀).eventually (hloc i q₀.1 hq₀.1))]
      with z hz hr hq hzc
    exact (hz ⟨hr, hq⟩ hzc).2.2
  have hB : ∀ i k, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ bandRect ×ˢ bandRect, r ∈ Icc (-1 : ℝ) 1 →
      x ∈ bandRect ×ˢ bandRect → (b i (x.1.1, r * x.1.2)).1 ∈ c →
      (b k (x.2.1, r * x.2.2)).1 ∈ c → (b i (x.1.1, r * x.1.2)).2 = (b k (x.2.1, r * x.2.2)).2 →
      b i (x.1.1, r * x.1.2) = b k (x.2.1, r * x.2.2) := by
    intro i k
    have hK : IsCompact (bandRect ×ˢ bandRect) :=
      (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    refine hK.eventually_forall_of_forall_eventually fun x₀ hx₀ => ?_
    have h0 : ∀ {q : ℝ × ℝ}, q ∈ bandRect → ((q.1, 0) : ℝ × ℝ) ∈ bandRect := fun hq =>
      ⟨hq.1, by norm_num⟩
    have hpair : Tendsto (fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => ((z.1, z.2.1), (z.1, z.2.2)))
        (𝓝[Icc (-1 : ℝ) 1 ×ˢ (bandRect ×ˢ bandRect)] (0, x₀))
        ((𝓝[Icc (-1 : ℝ) 1 ×ˢ bandRect] (0, x₀.1)) ×ˢ
          (𝓝[Icc (-1 : ℝ) 1 ×ˢ bandRect] (0, x₀.2))) := by
      refine Tendsto.prodMk ?_ ?_ <;>
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
      · exact ((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.1)).tendsto
          (0, x₀)).mono_left nhdsWithin_le_nhds
      · exact ⟨hz.1, hz.2.1⟩
      · exact ((by fun_prop : Continuous fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.2)).tendsto
          (0, x₀)).mono_left nhdsWithin_le_nhds
      · exact ⟨hz.1, hz.2.2⟩
    have hT := ((hnarrow x₀.1 hx₀.1).prodMap (hnarrow x₀.2 hx₀.2)).comp hpair
    have hev : ∀ᶠ w in (𝓝[bandRect] (x₀.1.1, (0 : ℝ))) ×ˢ (𝓝[bandRect] (x₀.2.1, (0 : ℝ))),
        w.1 ∈ bandRect → w.2 ∈ bandRect → (b i w.1).1 ∈ c → (b k w.2).1 ∈ c →
          (b i w.1).2 = (b k w.2).2 → b i w.1 = b k w.2 := by
      by_cases hne : (b i (x₀.1.1, 0)).2 ≠ (b k (x₀.2.1, 0)).2
      · have h2 := ((hb i).snd _ (h0 hx₀.1)).tendsto
        have h2' := ((hb k).snd _ (h0 hx₀.2)).tendsto
        have hd : ∀ᶠ y : ℝ × ℝ in 𝓝 (b i (x₀.1.1, 0)).2 ×ˢ 𝓝 (b k (x₀.2.1, 0)).2, y.1 ≠ y.2 := by
          rw [← nhds_prod_eq]
          exact (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hne
        exact ((h2.prodMap h2').eventually hd).mono fun w hw _ _ _ _ he => absurd he hw
      · rw [not_not] at hne
        filter_upwards [(hloc i x₀.1.1 hx₀.1.1).prod_mk (hloc k x₀.2.1 hx₀.2.1)]
          with w hw hw1 hw2 hc1 hc2 he
        obtain ⟨hct, ht, -, hmono, -⟩ := hw.1 hc1
        obtain ⟨hct', ht', -⟩ := hw.2 hc2
        have hseg := hheight i k x₀.1.1 hx₀.1.1 x₀.2.1 hx₀.2.1 hct hct' hne
        have e : b k w.2 = b i (w.1.1, w.2.2) := by
          rw [ht, hseg w.2.2 hw2.2, ← ht']
        have hs : w.1.2 = w.2.2 := hmono.injOn hw1.2 hw2.2 (he.trans (congrArg Prod.snd e))
        rw [e, ← hs]
    filter_upwards [eventually_nhdsWithin_iff.1 (hT.eventually hev)] with z hz hr hx
    have hmem : ∀ q ∈ bandRect, (q.1, z.1 * q.2) ∈ bandRect := fun q hq => ⟨hq.1, by
      rw [mem_Icc, ← abs_le, abs_mul]
      exact mul_le_one₀ (abs_le.2 hr) (abs_nonneg _) (abs_le.2 hq.2)⟩
    exact hz ⟨hr, hx⟩ (hmem _ hx.1) (hmem _ hx.2)
  obtain ⟨r, ⟨hrA, hrB⟩, hr⟩ :=
    ((((eventually_all.2 hA).and (eventually_all.2 fun i => eventually_all.2 (hB i))).filter_mono
      nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hr' : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  exact ⟨r, hr, fun i q hq => hrA i q hq hr' hq,
    fun i k q hq q' hq' => hrB i k (q, q') ⟨hq, hq'⟩ hr' ⟨hq, hq'⟩⟩

end Uniform

namespace StatedTangle

/-- **Narrowing.**  Let a stated tangle have a parametrisation by bands whose cores cross the
closed subset `c`, disjoint from the boundary of the surface, transversally, with vertical upward
segments across the bands at these points, the crossing points having distinct heights.  Then
there is an isotopic tangle with the same ends and states, inside the first one and containing
its cores, which is vertically transverse to `c`. -/
theorem exists_isotopicB_isVerticallyTransverse_of_core [IsManifold I ∞ S] (hc : IsClosed c)
    (hcb : Disjoint c (I.boundary S)) {T : StatedSurfaceTangle I S} {n m : ℕ}
    {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ}
    (hp : IsTangleParam I (I.boundary S) cl a)
    (hT : T.1 = (bandSystemSet cl a, bandEnds a σ))
    (hcl : ∀ i t, (cl i (t, 0)).1 ∈ c → IsVerticalCrossing I c (cl i) (t, 0))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, 0)).1 ∈ c → IsVerticalCrossing I c (a j) (t, 0))
    (hh : ∀ p ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
      ∀ q ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
      p.1 ∈ c → q.1 ∈ c → p.2 = q.2 → p = q) :
    ∃ T' : StatedSurfaceTangle I S, T.IsotopicB T' ∧ T'.1.2 = T.1.2 ∧ T'.1.1 ⊆ T.1.1 ∧
      ((⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) ⊆ T'.1.1 ∧
      T'.IsVerticallyTransverse c := by
  obtain ⟨⟨⟨hclsm, hclper, -, hclinj, -⟩, hasm, -, hainj, habd, hdisj⟩, hend, -, -⟩ := id hp
  have hends : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 ∉ c :=
    fun j t ht s hs hmem => disjoint_left.1 hcb hmem (hend j t ht s hs).1
  set b : Fin n ⊕ Fin m → ℝ × ℝ → S × ℝ := Sum.elim cl a with hbdef
  have hperk : ∀ i (k : ℤ) x s, cl i (x + k, s) = cl i (x, s) := fun i k x s => by
    have := (show Function.Periodic (fun x => cl i (x, s)) 1 from fun y => hclper i y s).int_mul k x
    simpa using this
  have hcore : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
      b l (t, 0) ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 := by
    rintro (i | j) t ht
    · exact Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
  have h0mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ((t, 0) : ℝ × ℝ) ∈ bandRect := fun ht =>
    ⟨ht, by norm_num⟩
  obtain ⟨r, hr, hrA, hrB⟩ := exists_width_of_core (I := I) (b := b) hc
    (fun l => by
      cases l with
      | inl i => exact (hclsm i).continuous.continuousOn
      | inr j => exact (hasm j).continuousOn)
    (fun l t ht htc => by
      cases l with
      | inl i => exact Or.inr (hclsm i)
      | inr j =>
        refine Or.inl (prod_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne ht.1 fun h => ?_)
          (lt_of_le_of_ne ht.2 fun h => ?_)) (Icc_mem_nhds (by norm_num) (by norm_num)))
        · exact hends j t (Or.inl h.symm) 0 (by norm_num) htc
        · exact hends j t (Or.inr h) 0 (by norm_num) htc)
    (fun l => by
      cases l with
      | inl i => exact (hclsm i).contMDiffOn
      | inr j => exact hasm j)
    (fun l t ht htc => by
      cases l with
      | inl i => exact hcl i t htc
      | inr j => exact ha j t ht htc)
    (fun l l' t ht t' ht' htc htc' hh' s hs => by
      have he := hh _ (hcore l t ht) _ (hcore l' t' ht') htc htc' hh'
      rcases l with i | j <;> rcases l' with i' | j'
      · obtain ⟨rfl, -, k, rfl⟩ := hclinj i i' t 0 t' 0 (by norm_num) (by norm_num) he
        exact (hperk i k t s).symm
      · exact absurd he (fun he => disjoint_left.1 hdisj ⟨i, t, 0, by norm_num, he⟩
          (mem_iUnion.2 ⟨j', _, h0mem ht', rfl⟩))
      · exact absurd he (fun he => disjoint_left.1 hdisj ⟨i', t', 0, by norm_num, rfl⟩
          (mem_iUnion.2 ⟨j, _, h0mem ht, he⟩))
      · obtain ⟨rfl, he'⟩ := hainj j j' _ (h0mem ht) _ (h0mem ht') he
        obtain rfl : t = t' := (Prod.ext_iff.1 he').1
        rfl)
  -- no band lies over `c` near the ends
  have hnear : ∀ j, ∀ t₀ ∈ ({0, 1} : Set ℝ), ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (-1 : ℝ) 1,
      t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-1 : ℝ) 1 → (a j (t, s)).1 ∉ c := by
    intro j t₀ ht₀
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ hs₀ => ?_
    have h01 : t₀ ∈ Icc (0 : ℝ) 1 := by
      rcases ht₀ with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    filter_upwards [eventually_nhdsWithin_iff.1
      (((hasm j).continuousOn.fst (t₀, s₀) ⟨h01, hs₀⟩).eventually_mem
        (hc.isOpen_compl.mem_nhds (hends j t₀ ht₀ s₀ hs₀)))] with z hz h1 h2
    exact hz ⟨h1, h2⟩
  obtain ⟨δ₀, hδ₀, hnear0⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun j => hnear j 0 (Or.inl rfl))
  obtain ⟨δ₁, hδ₁, hnear1⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun j => hnear j 1 (Or.inr rfl))
  set ε : ℝ := min δ₀ δ₁ / 2 with hεdef
  have hε : 0 < ε := half_pos (lt_min hδ₀ hδ₁)
  have hε0 : ε < δ₀ := (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_left _ _)
  have hε1 : ε < δ₁ := (half_lt_self (lt_min hδ₀ hδ₁)).trans_le (min_le_right _ _)
  have hfar : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 ∈ c →
      t ∈ Ioo ε (1 - ε) := by
    intro j t ht s hs htc
    by_contra hout
    rcases le_or_gt t ε with h | h
    · exact hnear0 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith) j s hs ht hs htc
    · have h' : 1 - ε ≤ t := not_lt.1 fun h' => hout ⟨h, h'⟩
      exact hnear1 (by rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith)
        j s hs ht hs htc
  set ρ : ℝ → ℝ := fun t =>
    1 - (1 - r) * (Real.smoothTransition (t / ε) * Real.smoothTransition ((1 - t) / ε)) with hρdef
  have hρsm : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))))
  have hρ01 : ∀ t, ρ t ∈ Ioc (0 : ℝ) 1 := fun t => by
    have h1 := mul_nonneg (Real.smoothTransition.nonneg (t / ε))
      (Real.smoothTransition.nonneg ((1 - t) / ε))
    have h2 := mul_le_one₀ (Real.smoothTransition.le_one (t / ε))
      (Real.smoothTransition.nonneg ((1 - t) / ε)) (Real.smoothTransition.le_one ((1 - t) / ε))
    constructor <;> simp only [hρdef] <;> nlinarith [hr.1, hr.2]
  have hρ0 : ρ 0 = 1 := by simp [hρdef, Real.smoothTransition.zero]
  have hρ1 : ρ 1 = 1 := by simp [hρdef, Real.smoothTransition.zero]
  have hρmid : ∀ t ∈ Ioo ε (1 - ε), ρ t = r := fun t ht => by
    have h1 : 1 ≤ t / ε := (one_le_div hε).2 ht.1.le
    have h2 : 1 ≤ (1 - t) / ε := (one_le_div hε).2 (by linarith [ht.2])
    simp [hρdef, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
  set cl' : Fin n → ℝ × ℝ → S × ℝ := fun i => cl i ∘ thinMap fun _ => r with hcl'
  set a' : Fin m → ℝ × ℝ → S × ℝ := fun j => a j ∘ thinMap ρ with ha'
  have hp' : IsTangleParam I (I.boundary S) cl' a' :=
    hp.thin (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => hr) (fun _ => hρsm)
      (fun _ => hρ01) (fun _ => hρ0) fun _ => hρ1
  have hendeq : bandEnds a' σ = bandEnds a σ :=
    bandEnds_thin (ρa := fun _ => ρ) (fun _ => hρ0) (fun _ => hρ1) σ
  let T' : StatedSurfaceTangle I S :=
    ⟨(bandSystemSet cl' a', bandEnds a' σ), n, m, cl', a', σ, hp', rfl, rfl⟩
  -- the points over `c` of the narrowed bands, in the rectangle
  have hpt : ∀ p ∈ bandSystemSet cl' a', p.1 ∈ c →
      ∃ l, ∃ q ∈ bandRect, p = b l (q.1, r * q.2) := by
    rintro p (⟨i, t, s, hs, rfl⟩ | hp₁) hpc
    · refine ⟨Sum.inl i, (Int.fract t, s), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        abs_le.1 hs⟩, ?_⟩
      show cl i (t, r * s) = cl i (Int.fract t, r * s)
      rw [← hperk i ⌊t⌋ (Int.fract t), Int.fract_add_floor]
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp₁
      refine ⟨Sum.inr j, q, hq, ?_⟩
      have hmid := hfar j q.1 hq.1 (ρ q.1 * q.2) (thinMap_mem_bandRect (hρ01 ·) hq).2 hpc
      show a j (q.1, ρ q.1 * q.2) = a j (q.1, r * q.2)
      rw [hρmid _ hmid]
  refine ⟨T', ?_, hendeq.trans (congrArg Prod.snd hT).symm, ?_, ?_,
    ⟨n, m, cl', a', σ, hp', rfl, fun i p hp2 hpc => ?_, fun j p hp2 hpc => ?_,
      fun p hpT q hqT hpc hqc hpq => ?_⟩⟩
  · exact isotopicB_thin_comp_diffeotopy hp σ (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => hr) (fun _ => hρsm) (fun _ => hρ01) (fun _ => hρ0) (fun _ => hρ1)
      isInteriorDiffeotopy_id hT rfl
  · rw [hT]
    exact union_subset_union (bandSet_thin_subset fun _ _ => hr)
      (arcBandSet_thin_subset fun _ => hρ01)
  · rintro p (hp₁ | hp₁)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp₁
      exact Or.inl ⟨i, t, 0, by norm_num, by simp [hcl', thinMap]⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp₁
      exact Or.inr (mem_iUnion.2 ⟨j, (t, 0), h0mem ht, by simp [ha', thinMap]⟩)
  · refine IsVerticalCrossing.comp_thinMap hr (Eventually.of_forall fun _ => rfl) ?_
    refine IsVerticalCrossing.of_periodic (k := -⌊p.1⌋) (hperk i _) ?_
    have e : p.1 + ((-⌊p.1⌋ : ℤ) : ℝ) = Int.fract p.1 := by
      rw [Int.cast_neg, ← sub_eq_add_neg]
      exact Int.self_sub_floor p.1
    rw [e]
    refine hrA (Sum.inl i) (Int.fract p.1, p.2)
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp2⟩ ?_
    show (cl i (Int.fract p.1, r * p.2)).1 ∈ c
    rw [← hperk i ⌊p.1⌋ (Int.fract p.1), Int.fract_add_floor]
    exact hpc
  · have hmid := hfar j p.1 hp2.1 (ρ p.1 * p.2) (thinMap_mem_bandRect (hρ01 ·) hp2).2 hpc
    refine IsVerticalCrossing.comp_thinMap hr ?_ (hrA (Sum.inr j) p hp2 ?_)
    · filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with x hx using hρmid x hx
    · show (a j (p.1, r * p.2)).1 ∈ c
      rw [← hρmid _ hmid]
      exact hpc
  · obtain ⟨l, x, hx, rfl⟩ := hpt p hpT hpc
    obtain ⟨l', x', hx', rfl⟩ := hpt q hqT hqc
    exact hrB l l' x hx x' hx' hpc hqc hpq

end StatedTangle

end Skein
