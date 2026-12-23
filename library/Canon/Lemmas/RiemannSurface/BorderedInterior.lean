/-
The interior of a Riemann surface with boundary, in half-disc coordinates.
-/
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Half-disc coordinates and holomorphic functions inside

Every point of a Riemann surface with boundary has arbitrarily small neighbourhoods which stay
connected without the point and whose interior part is connected and dense in them.  A function
holomorphic in the interior which is constant near one point is constant on the interior points of
its component, and elsewhere it is open.

## Main results

* `BorderedRiemannSurface.exists_halfDisc`: the neighbourhoods.
* `BorderedRiemannSurface.isClopen_setOf_eventually_const`: the identity theorem.
* `BorderedRiemannSurface.nhds_le_map_nhds`: the open mapping theorem.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace EuclideanHalfSpace

/-- The complex coordinate of the half-plane is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  have : toComplex = fun p : EuclideanHalfSpace 2 =>
      ((p.val 1 : ℝ) : ℂ) + ((p.val 0 : ℝ) : ℂ) * Complex.I :=
    funext fun p => Complex.ext (by simp [toComplex]) (by simp [toComplex])
  rw [this]
  fun_prop

/-- The complex coordinate of the half-plane is injective. -/
theorem toComplex_injective : Function.Injective toComplex :=
  Function.LeftInverse.injective ofComplex_toComplex

end EuclideanHalfSpace

namespace BorderedRiemannSurface

open EuclideanHalfSpace

/-- A punctured disc is connected. -/
theorem isPreconnected_ball_diff_singleton {c : ℂ} {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  set B := Metric.ball c r
  have hB : Convex ℝ B := convex_ball c r
  have hA := (hB.inter (convex_halfSpace_gt
    (f := Complex.re) Complex.reLm.isLinear c.re)).isPreconnected
  have hA' := (hB.inter (convex_halfSpace_lt
    (f := Complex.re) Complex.reLm.isLinear c.re)).isPreconnected
  have hC := (hB.inter (convex_halfSpace_gt
    (f := Complex.im) Complex.imLm.isLinear c.im)).isPreconnected
  have hC' := (hB.inter (convex_halfSpace_lt
    (f := Complex.im) Complex.imLm.isLinear c.im)).isPreconnected
  have hmem : ∀ w : ℂ, ‖w‖ < r → c + w ∈ B := fun w hw => by
    simpa [B, dist_eq_norm] using hw
  have hcor : ∀ a b : ℝ, |a| < r / 2 → |b| < r / 2 → c + (a + b * Complex.I) ∈ B := fun a b ha hb =>
    hmem _ (lt_of_le_of_lt (norm_add_le _ _) (by simp; linarith))
  have h4 : |r / 4| < r / 2 ∧ |-(r / 4)| < r / 2 := by
    rw [abs_neg, abs_of_pos (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have h₁ := IsPreconnected.union (c + ((r / 4 : ℝ) + (r / 4 : ℝ) * Complex.I))
    (s := B ∩ {w : ℂ | c.re < w.re}) (t := B ∩ {w : ℂ | c.im < w.im})
    ⟨hcor _ _ h4.1 h4.1, by simp; linarith⟩ ⟨hcor _ _ h4.1 h4.1, by simp; linarith⟩ hA hC
  have h₂ := IsPreconnected.union (c + ((-(r / 4) : ℝ) + (-(r / 4) : ℝ) * Complex.I))
    (s := B ∩ {w : ℂ | w.re < c.re}) (t := B ∩ {w : ℂ | w.im < c.im})
    ⟨hcor _ _ h4.2 h4.2, by simp; linarith⟩ ⟨hcor _ _ h4.2 h4.2, by simp; linarith⟩ hA' hC'
  have h₃ := IsPreconnected.union (c + ((r / 4 : ℝ) + (-(r / 4) : ℝ) * Complex.I))
    (Or.inl ⟨hcor _ _ h4.1 h4.2, by simp; linarith⟩ :
      _ ∈ B ∩ {w : ℂ | c.re < w.re} ∪ B ∩ {w : ℂ | c.im < w.im})
    (Or.inr ⟨hcor _ _ h4.1 h4.2, by simp; linarith⟩ :
      _ ∈ B ∩ {w : ℂ | w.re < c.re} ∪ B ∩ {w : ℂ | w.im < c.im}) h₁ h₂
  convert h₃ using 1
  ext w
  simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hw, hne⟩ => ?_, ?_⟩
  · rcases lt_trichotomy w.re c.re with h | h | h
    · exact Or.inr (Or.inl ⟨hw, h⟩)
    · rcases lt_trichotomy w.im c.im with h' | h' | h'
      · exact Or.inr (Or.inr ⟨hw, h'⟩)
      · exact absurd (Complex.ext h h') hne
      · exact Or.inl (Or.inr ⟨hw, h'⟩)
    · exact Or.inl (Or.inl ⟨hw, h⟩)
  · rintro ((⟨hw, h⟩ | ⟨hw, h⟩) | (⟨hw, h⟩ | ⟨hw, h⟩)) <;>
      exact ⟨hw, by rintro rfl; exact lt_irrefl _ h⟩

/-- A disc is connected above the real line, also without its centre on or above the line, and
the open upper part is dense in it. -/
theorem halfBall_properties {c : ℂ} {r : ℝ} (hc : 0 ≤ c.im) (hr : 0 < r)
    (hr' : 0 < c.im → r ≤ c.im) :
    let B := Metric.ball c r ∩ {w | 0 ≤ w.im}
    IsPreconnected (B \ {c}) ∧ Convex ℝ (Metric.ball c r ∩ {w | 0 < w.im}) ∧
      (Metric.ball c r ∩ {w | 0 < w.im}).Nonempty ∧
      B ⊆ closure (Metric.ball c r ∩ {w | 0 < w.im}) := by
  intro B
  set A := Metric.ball c r ∩ {w : ℂ | 0 < w.im}
  have hconv : Convex ℝ A := (convex_ball c r).inter
    (convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear 0)
  have hcl : B ⊆ closure A := by
    intro w hw
    refine mem_closure_of_tendsto (f := fun t : ℝ => w + t * Complex.I) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have : Continuous fun t : ℝ => w + t * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · have : Continuous fun t : ℝ => w + t * Complex.I := by fun_prop
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (this.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
          (by simpa using hw.1)))] with t ht ht'
      have h0 : 0 ≤ w.im := hw.2
      refine ⟨ht', show 0 < (w + t * Complex.I).im from ?_⟩
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      linarith [mem_Ioi.1 ht]
  refine ⟨?_, hconv, ⟨c + (r / 2 : ℝ) * Complex.I, ?_, ?_⟩, hcl⟩
  · rcases hc.lt_or_eq with h | h
    · have hB : B = Metric.ball c r := inter_eq_left.2 fun w hw => by
        have h1 := Complex.abs_im_le_norm (w - c)
        rw [Metric.mem_ball, dist_eq_norm] at hw
        rw [Complex.sub_im] at h1
        show 0 ≤ w.im
        linarith [neg_abs_le (w.im - c.im), hr' h]
      rw [hB]
      exact isPreconnected_ball_diff_singleton hr
    · refine hconv.isPreconnected.subset_closure (fun w hw => ⟨⟨hw.1, (le_of_lt hw.2 : (0 : ℝ) ≤ w.im)⟩, fun e => ?_⟩)
        fun w hw => hcl hw.1
      have := hw.2
      rw [show w = c from e] at this
      exact absurd h.symm this.ne'
  · simp [Metric.mem_ball, dist_eq_norm, abs_of_pos hr, hr]
  · show 0 < (c + (r / 2 : ℝ) * Complex.I).im
    simp; linarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The points of the open half-plane in the image of a chart. -/
def insideTarget (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) : Set ℂ :=
  {z | 0 < z.im ∧ ofComplex z ∈ e.target}

/-- The inverse of a chart, in the complex coordinate. -/
def insideParam (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) (z : ℂ) : X :=
  e.symm (ofComplex z)

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The inside of the image of a chart is open. -/
theorem isOpen_insideTarget (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)) :
    IsOpen (insideTarget e) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (e.open_target.preimage continuous_ofComplex)

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The inverse of a chart is continuous in the complex coordinate. -/
theorem continuousAt_insideParam {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {z : ℂ}
    (hz : ofComplex z ∈ e.target) : ContinuousAt (insideParam e) z :=
  (e.continuousAt_symm hz).comp continuous_ofComplex.continuousAt

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The complex coordinate of the point with a given complex coordinate. -/
theorem toComplex_insideParam {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {z : ℂ}
    (hz : z ∈ insideTarget e) : toComplex (e (insideParam e z)) = z := by
  rw [insideParam, e.right_inv hz.2, toComplex_ofComplex hz.1.le]

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- A point of the domain of a chart is recovered from its complex coordinate. -/
theorem insideParam_toComplex {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {q : X}
    (hq : q ∈ e.source) : insideParam e (toComplex (e q)) = q := by
  rw [insideParam, ofComplex_toComplex, e.left_inv hq]

/-- The interior points are those with positive imaginary part, in any chart. -/
theorem isInteriorPoint_iff [IsManifold (𝓡∂ 2) ∞ X]
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source) :
    (𝓡∂ 2).IsInteriorPoint q ↔ 0 < (toComplex (e q)).im := by
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hq]
  rw [OpenPartialHomeomorph.extend_target, interior_inter,
    ((𝓡∂ 2).continuous_symm.isOpen_preimage _ e.open_target).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace, OpenPartialHomeomorph.extend_coe,
    Function.comp_apply]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [mem_preimage, ModelWithCorners.left_inv]
  exact e.map_source hq

/-- A point with a complex coordinate above the real line is inside. -/
theorem insideParam_mem_interior [IsManifold (𝓡∂ 2) ∞ X]
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : z ∈ insideTarget e) :
    insideParam e z ∈ (𝓡∂ 2).interior X :=
  (isInteriorPoint_iff he (e.map_target hz.2)).2 (by
    rw [show e (e.symm (ofComplex z)) = ofComplex z from e.right_inv hz.2,
      toComplex_ofComplex hz.1.le]
    exact hz.1)

/-- The complex coordinate of an interior point lies in the inside of the image. -/
theorem toComplex_mem_insideTarget [IsManifold (𝓡∂ 2) ∞ X]
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {q : X} (hq : q ∈ e.source)
    (hi : q ∈ (𝓡∂ 2).interior X) : toComplex (e q) ∈ insideTarget e :=
  ⟨(isInteriorPoint_iff he hq).1 hi, by rw [ofComplex_toComplex]; exact e.map_source hq⟩

/-- The interior is open. -/
theorem isOpen_interior [IsManifold (𝓡∂ 2) ∞ X] : IsOpen ((𝓡∂ 2).interior X) :=
  (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)

omit [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The inverse of a chart carries the neighbourhoods of a complex coordinate inside to those of
the point. -/
theorem map_insideParam_nhds {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} {z : ℂ}
    (hz : z ∈ insideTarget e) : map (insideParam e) (𝓝 z) = 𝓝 (insideParam e z) := by
  refine le_antisymm (continuousAt_insideParam hz.2) fun S hS => ?_
  have hsrc : insideParam e z ∈ e.source := e.map_target hz.2
  have h1 : Tendsto (fun r => toComplex (e r)) (𝓝 (insideParam e z)) (𝓝 z) := by
    have := continuous_toComplex.continuousAt.comp (e.continuousAt hsrc)
    simpa [ContinuousAt, Function.comp_def, toComplex_insideParam hz] using this
  filter_upwards [h1.eventually_mem (mem_map.1 hS), e.open_source.mem_nhds hsrc] with r hr hr'
  simpa [insideParam_toComplex hr'] using hr

/-- **Half-discs.**  In every neighbourhood of a point there is an open one which stays connected
without the point and whose interior part is the image of a convex set of complex coordinates,
dense in it. -/
theorem exists_halfDisc [IsManifold (𝓡∂ 2) ∞ X] {q : X} {N : Set X} (hN : N ∈ 𝓝 q) :
    ∃ U ⊆ N, IsOpen U ∧ q ∈ U ∧ IsPreconnected (U \ {q}) ∧
      ∃ e ∈ atlas (EuclideanHalfSpace 2) X, U ⊆ e.source ∧ ∃ A ⊆ insideTarget e,
        IsOpen A ∧ Convex ℝ A ∧ A.Nonempty ∧ insideParam e '' A = U ∩ (𝓡∂ 2).interior X ∧
        U ⊆ closure (insideParam e '' A) := by
  let e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  have hq : q ∈ e.source := mem_chart_source _ q
  set c := toComplex (e q) with hcdef
  have hc : 0 ≤ c.im := (e q).2
  have hct : ofComplex c ∈ e.target := by
    rw [hcdef, ofComplex_toComplex]; exact e.map_source hq
  have hcq : insideParam e c = q := insideParam_toComplex hq
  obtain ⟨O, hON, hOo, hqO⟩ := mem_nhds_iff.1 hN
  have hpre : insideParam e ⁻¹' O ∩ ofComplex ⁻¹' e.target ∈ 𝓝 c :=
    inter_mem ((continuousAt_insideParam hct).preimage_mem_nhds (by
      rw [hcq]; exact hOo.mem_nhds hqO))
      ((e.open_target.preimage continuous_ofComplex).mem_nhds hct)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hpre
  let r := if 0 < c.im then min δ c.im else δ
  have hr : 0 < r := by by_cases h : 0 < c.im <;> simp [r, h, hδ]
  have hrδ : r ≤ δ := by by_cases h : 0 < c.im <;> simp [r, h]
  have hrc : 0 < c.im → r ≤ c.im := fun h => by simp [r, h]
  obtain ⟨hpc, hconv, hne, hdense⟩ := halfBall_properties hc hr hrc
  set B := Metric.ball c r ∩ {w : ℂ | 0 ≤ w.im}
  set A := Metric.ball c r ∩ {w : ℂ | 0 < w.im}
  let U := e.source ∩ (fun p => toComplex (e p)) ⁻¹' Metric.ball c r
  have hballt : ∀ w ∈ Metric.ball c r, insideParam e w ∈ O ∧ ofComplex w ∈ e.target :=
    fun w hw => hball (Metric.ball_subset_ball hrδ hw)
  have himg : insideParam e '' B = U := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨e.map_target (hballt w hw.1).2, ?_⟩
      show toComplex (e (e.symm (ofComplex w))) ∈ Metric.ball c r
      rw [e.right_inv (hballt w hw.1).2, toComplex_ofComplex (hw.2 : (0 : ℝ) ≤ w.im)]
      exact hw.1
    · rintro p ⟨hp, hp'⟩
      exact ⟨_, ⟨hp', (e p).2⟩, insideParam_toComplex hp⟩
  have hcont : ContinuousOn (insideParam e) B := fun w hw =>
    (continuousAt_insideParam (hballt w hw.1).2).continuousWithinAt
  have hAt : A ⊆ insideTarget e := fun w hw => ⟨hw.2, (hballt w hw.1).2⟩
  refine ⟨U, ?_, (continuous_toComplex.comp_continuousOn e.continuousOn).isOpen_inter_preimage
      e.open_source Metric.isOpen_ball, ⟨hq, Metric.mem_ball_self hr⟩, ?_, e, he,
    inter_subset_left, A, hAt, Metric.isOpen_ball.inter (isOpen_lt continuous_const
      Complex.continuous_im), hconv, hne, ?_, ?_⟩
  · rw [← himg]
    rintro _ ⟨w, hw, rfl⟩
    exact hON (hballt w hw.1).1
  · have hdiff : U \ {q} = insideParam e '' (B \ {c}) := by
      refine Subset.antisymm ?_ ?_
      · rintro p ⟨hp, hne'⟩
        rw [← himg] at hp
        obtain ⟨w, hw, rfl⟩ := hp
        exact ⟨w, ⟨hw, fun h => hne' (by rw [show w = c from h, hcq]; rfl)⟩, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        refine ⟨himg ▸ mem_image_of_mem _ hw.1, fun h => hw.2 ?_⟩
        have h' : insideParam e w = q := h
        have h1 : toComplex (e (insideParam e w)) = w := by
          rw [insideParam, e.right_inv (hballt w hw.1.1).2, toComplex_ofComplex hw.1.2]
        rw [mem_singleton_iff, ← h1, h']
    rw [hdiff]
    exact hpc.image _ (hcont.mono sdiff_subset)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨himg ▸ mem_image_of_mem _ ⟨hw.1, (le_of_lt hw.2 : (0 : ℝ) ≤ w.im)⟩,
        insideParam_mem_interior he (hAt hw)⟩
    · rintro p ⟨⟨hp, hp'⟩, hi⟩
      exact ⟨_, ⟨hp', (isInteriorPoint_iff he hp).1 hi⟩, insideParam_toComplex hp⟩
  · rw [← himg]
    rintro _ ⟨w, hw, rfl⟩
    exact ((continuousAt_insideParam (hballt w hw.1).2).continuousWithinAt.mem_closure_image
      (hdense hw))

/-- Every point is a limit of interior points other than itself. -/
theorem frequently_mem_interior [IsManifold (𝓡∂ 2) ∞ X] (q : X) :
    ∃ᶠ r in 𝓝[≠] q, r ∈ (𝓡∂ 2).interior X := by
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro O hqO hO
  obtain ⟨U, hUO, -, -, -, e, -, -, A, hA, hAo, -, hAne, hAU, -⟩ :=
    exists_halfDisc (hO.mem_nhds hqO)
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ A, b ≠ a :=
    nonempty_of_mem (inter_mem (nhdsWithin_le_nhds (hAo.mem_nhds ha)) self_mem_nhdsWithin :
      A ∩ {a}ᶜ ∈ 𝓝[≠] a)
  rcases ne_or_eq (insideParam e a) q with h | h
  · have := hAU ▸ mem_image_of_mem (insideParam e) ha
    exact ⟨_, hUO this.1, this.2, h⟩
  · have := hAU ▸ mem_image_of_mem (insideParam e) hb
    refine ⟨_, hUO this.1, this.2, fun h' => hba ?_⟩
    have := congrArg (fun p => toComplex (e p)) ((h'.trans h.symm) : insideParam e b = insideParam e a)
    simpa [toComplex_insideParam (hA ha), toComplex_insideParam (hA hb)] using this

variable {v : X → ℂ}
  (hv : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, DifferentiableOn ℂ (v ∘ insideParam e)
    (insideTarget e))

include hv

/-- **Identity theorem.**  The points near which a function holomorphic inside takes one given
value at all interior points form a set that is open and closed. -/
theorem isClopen_setOf_eventually_const [IsManifold (𝓡∂ 2) ∞ X] (c : ℂ) :
    IsClopen {q : X | ∀ᶠ r in 𝓝 q, r ∈ (𝓡∂ 2).interior X → v r = c} := by
  refine ⟨isClosed_iff_nhds.2 fun q hq => ?_, isOpen_setOfPred_eventually_nhds⟩
  obtain ⟨U, -, hUo, hqU, -, e, he, -, A, hA, hAo, hconv, -, hAU, hcl⟩ :=
    exists_halfDisc (q := q) univ_mem
  obtain ⟨s, hsU, hs⟩ := hq U (hUo.mem_nhds hqU)
  obtain ⟨O, hO, hOo, hsO⟩ := mem_nhds_iff.1 hs
  obtain ⟨_, hO', a, ha, rfl⟩ := mem_closure_iff.1 (hcl hsU) O hOo hsO
  have hW : AnalyticOnNhd ℂ (v ∘ insideParam e) A :=
    ((hv e he).mono hA).analyticOnNhd hAo
  have hev : (v ∘ insideParam e) =ᶠ[𝓝 a] fun _ => c := by
    filter_upwards [(continuousAt_insideParam (hA ha).2).preimage_mem_nhds (hOo.mem_nhds hO'),
      hAo.mem_nhds ha] with w hw hwA
    exact hO hw (insideParam_mem_interior he (hA hwA))
  have hall := hW.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconv.isPreconnected
    ha hev
  filter_upwards [hUo.mem_nhds hqU] with r hr hi
  obtain ⟨w, hw, rfl⟩ : r ∈ insideParam e '' A := hAU ▸ ⟨hr, hi⟩
  exact hall hw

/-- **Open mapping.**  At an interior point near which it is not constant, a function holomorphic
inside is open. -/
theorem nhds_le_map_nhds [IsManifold (𝓡∂ 2) ∞ X] {q : X} (hi : q ∈ (𝓡∂ 2).interior X)
    (hne : ¬ ∀ᶠ r in 𝓝 q, v r = v q) : 𝓝 (v q) ≤ map v (𝓝 q) := by
  let e := chartAt (EuclideanHalfSpace 2) q
  have hq : q ∈ e.source := mem_chart_source _ q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  set z := toComplex (e q) with hzdef
  have hz : z ∈ insideTarget e := toComplex_mem_insideTarget he hq hi
  have hzq : insideParam e z = q := insideParam_toComplex hq
  have hmap : map (v ∘ insideParam e) (𝓝 z) = map v (𝓝 q) := by
    rw [← map_map, map_insideParam_nhds hz, hzq]
  rcases ((hv e he).analyticAt ((isOpen_insideTarget e).mem_nhds hz)
    ).eventually_constant_or_nhds_le_map_nhds with h | h
  · refine absurd ?_ hne
    rw [← hzq, ← map_insideParam_nhds hz, eventually_map]
    exact h
  · rw [hmap] at h
    simpa [hzq] using h

end BorderedRiemannSurface

end
