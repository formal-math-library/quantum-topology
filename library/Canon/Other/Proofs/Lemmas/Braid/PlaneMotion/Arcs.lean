import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Basic
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CompCurve
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.IsotopicNear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Arcs put into a knot

Where a knot meets the slab over a closed set of the plane in the vertical lines over finitely
many inner points, regular arcs in the slab with disjoint images that continue the lines may take
the place of the lines. The result is a knot.

## Main results

* `Canon.PlaneMotion.MeetsInLines.replace` : the knot with the arcs in the place of the lines.
* `Canon.PlaneMotion.MeetsInLines.isotopicNear_replace_family` : a smooth family of arcs gives
  knots that are isotopic near the slab.
* `Canon.PlaneMotion.MeetsInLines.isotopicNear_comp_replace_family` : this remains true after a
  map of an open set that contains all these knots and keeps the slab.
* `Canon.PlaneMotion.MeetsInLines.isotopicNear_replace_of_image_eq` : only the image of the arcs
  matters.
* `Canon.PlaneMotion.IsArcs.lineMap` : arcs that are graphs in one order may be interpolated
  linearly.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The slab over a set of the plane between the heights `0` and `1`; over a point, a segment. -/
def slab (C : Set ℂ) : Set V := {y | shadow y ∈ C ∧ y 2 ∈ Icc (0 : ℝ) 1}

lemma slab_mono {C D : Set ℂ} (h : C ⊆ D) : slab C ⊆ slab D := fun _ hy => ⟨h hy.1, hy.2⟩

lemma isClosed_slab {C : Set ℂ} (hC : IsClosed C) : IsClosed (slab C) :=
  (hC.preimage contDiff_shadow.continuous).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2))

lemma convex_slab {C : Set ℂ} (hC : Convex ℝ C) : Convex ℝ (slab C) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, by simpa using convex_Icc (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩
  rw [show shadow (a • x + b • y) = a • shadow x + b • shadow y by
    apply Complex.ext <;> simp [shadow]]
  exact hC hx.1 hy.1 ha hb hab

lemma point_eq_add_smul (q : ℂ) (z : ℝ) : point q z = point q 0 + z • point 0 1 := by
  ext i
  fin_cases i <;> simp [point]

lemma contDiff_point_left (q : ℂ) : ContDiff ℝ ∞ (point q) :=
  contDiff_point.comp (f := fun z : ℝ => (q, z)) (contDiff_const.prodMk contDiff_id)

lemma hasDerivAt_point (q : ℂ) (z : ℝ) : HasDerivAt (point q) (point 0 1) z := by
  rw [show point q = fun z => point q 0 + z • point 0 1 from funext (point_eq_add_smul q)]
  simpa using ((hasDerivAt_id z).smul_const (point 0 1)).const_add (point q 0)

lemma hasDerivAt_two {f : ℝ → V} {f' : V} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => f s 2) (f' 2) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h

/-- The velocity of a vertical stretch of a curve is vertical. -/
lemma eq_smul_of_shadow_eventually {c : ℝ → V} {D : V} {t : ℝ} {q : ℂ} (hc : HasDerivAt c D t)
    (h : ∀ᶠ s in 𝓝 t, shadow (c s) = q) : D = D 2 • point 0 1 :=
  hc.unique (((hasDerivAt_point q _).scomp t (hasDerivAt_two hc)).congr_of_eventuallyEq
    (h.mono fun s hs => by simp [← hs]))

/-- The knot meets the slab over `C` in the segments over the finitely many inner points `S`. -/
structure MeetsInLines (K : Knot) (C S : Set ℂ) : Prop where
  isClosed : IsClosed C
  finite : S.Finite
  subset : S ⊆ interior C
  inter_slab : range K.curve ∩ slab C = slab S

/-- Regular disjoint arcs in the slab over `C` that continue the vertical lines over the points
of `S`. -/
structure IsArcs (C S : Set ℂ) (A : ℂ → ℝ → V) : Prop where
  contDiff : ∀ q ∈ S, ContDiff ℝ ∞ (A q)
  ends : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, A q z = point q z
  mem : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, A q z ∈ slab C
  deriv_ne_zero : ∀ q ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1, deriv (A q) z ≠ 0
  injective : ∀ q ∈ S, ∀ q' ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1,
    A q z = A q' z' → q = q' ∧ z = z'

/-- The segments themselves. -/
theorem isArcs_point {C S : Set ℂ} (hS : S ⊆ C) : IsArcs C S point where
  contDiff q _ := contDiff_point_left q
  ends _ _ _ _ := rfl
  mem q hq z hz := ⟨by simpa using hS hq, by simpa using hz⟩
  deriv_ne_zero q _ z _ := by
    rw [(hasDerivAt_point q z).deriv]
    exact fun h => one_ne_zero (α := ℝ) (by simpa using congrArg (fun y : V => y 2) h)
  injective _ _ _ _ _ _ _ _ h := point_inj.1 h

open Classical in
/-- A curve with the arcs in the place of the vertical segments of the slab. -/
def replaceCurve (C : Set ℂ) (A : ℂ → ℝ → V) (c : ℝ → V) (t : ℝ) : V :=
  if c t ∈ slab C then A (shadow (c t)) (c t 2) else c t

lemma replaceCurve_of_mem {C : Set ℂ} {A : ℂ → ℝ → V} {c : ℝ → V} {t : ℝ} (h : c t ∈ slab C) :
    replaceCurve C A c t = A (shadow (c t)) (c t 2) := if_pos h

lemma replaceCurve_of_notMem {C : Set ℂ} {A : ℂ → ℝ → V} {c : ℝ → V} {t : ℝ}
    (h : c t ∉ slab C) : replaceCurve C A c t = c t := if_neg h

namespace MeetsInLines

variable {K : Knot} {C S : Set ℂ} (h : MeetsInLines K C S)

include h

lemma shadow_mem {t : ℝ} (ht : K.curve t ∈ slab C) : shadow (K.curve t) ∈ S :=
  (h.inter_slab.subset ⟨mem_range_self t, ht⟩).1

/-- Near a time at which the knot is on a segment it is on that segment or beyond its ends. -/
lemma eventually_line {t₀ : ℝ} (ht₀ : K.curve t₀ ∈ slab C) :
    ∀ᶠ t in 𝓝 t₀, (K.curve t ∈ slab C → shadow (K.curve t) = shadow (K.curve t₀)) ∧
      (K.curve t ∉ slab C → K.curve t 2 ∉ Ioo (0 : ℝ) 1) := by
  set q := shadow (K.curve t₀) with hq
  have hqS : q ∈ S := h.shadow_mem ht₀
  have hU : IsOpen (interior C \ (S \ {q})) :=
    isOpen_interior.sdiff (h.finite.sdiff.isClosed)
  filter_upwards [(contDiff_shadow.continuous.comp
    K.contDiff_curve.continuous).continuousAt.preimage_mem_nhds
      (hU.mem_nhds ⟨h.subset hqS, by simp [q]⟩)] with t ht
  refine ⟨fun hs => ?_, fun hs hz => hs ⟨interior_subset ht.1, Ioo_subset_Icc_self hz⟩⟩
  by_contra hne
  exact ht.2 ⟨h.shadow_mem hs, hne⟩

/-- Some point of the knot is outside the slab. -/
theorem exists_notMem : ∃ t, K.curve t ∉ slab C := by
  by_contra hall
  push Not at hall
  set f := fun t => K.curve t 2
  have hc := fun t => (K.contDiff_curve.differentiable (by simp) t).hasDerivAt
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := fun t => deriv K.curve t 2)
    zero_lt_one (fun t _ => (hasDerivAt_two (hc t)).continuousAt.continuousWithinAt)
    (congrArg (fun v : V => v 2) (by simpa using (K.periodic_curve 0).symm))
    fun t _ => hasDerivAt_two (hc t)
  have := eq_smul_of_shadow_eventually (hc t)
    ((h.eventually_line (hall t)).mono fun s hs => hs.1 (hall s))
  exact K.deriv_curve_ne_zero t (this.trans (by rw [ht, zero_smul]))

lemma replaceCurve_eventuallyEq (A : ℂ → ℝ → V) {t : ℝ} (ht : K.curve t ∉ slab C) :
    replaceCurve C A K.curve =ᶠ[𝓝 t] K.curve := by
  filter_upwards [K.contDiff_curve.continuous.continuousAt.eventually
    ((isClosed_slab h.isClosed).isOpen_compl.mem_nhds ht)] with s hs
  exact replaceCurve_of_notMem hs

/-- A family of arcs gives curves that are smooth, also in the parameter. -/
theorem contDiff_replaceCurve {A : ℝ → ℂ → ℝ → V}
    (hA : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 q x.2)
    (hends : ∀ s, ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, A s q z = point q z) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => replaceCurve C (A x.1) K.curve x.2 := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ => K.curve x.2 := K.contDiff_curve.comp contDiff_snd
  by_cases ht₀ : K.curve x₀.2 ∈ slab C
  · set q := shadow (K.curve x₀.2)
    have hz : ContDiff ℝ ∞ fun x : ℝ × ℝ => K.curve x.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hc
    have hG : ContDiff ℝ ∞ fun x : ℝ × ℝ =>
        K.curve x.2 + (A x.1 q (K.curve x.2 2) - point q (K.curve x.2 2)) :=
      hc.add (((hA q (h.shadow_mem ht₀)).comp (contDiff_fst.prodMk hz)).sub
        ((contDiff_point_left q).comp hz))
    refine hG.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (h.eventually_line ht₀)] with x hx
    by_cases hs : K.curve x.2 ∈ slab C
    · rw [replaceCurve_of_mem hs, hx.1 hs]
      simp [q, ← hx.1 hs]
    · rw [replaceCurve_of_notMem hs, hends _ q (h.shadow_mem ht₀) _ (hx.2 hs)]
      simp
  · refine hc.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuous.continuousAt.eventually
      ((isClosed_slab h.isClosed).isOpen_compl.mem_nhds ht₀)] with x hx
    exact replaceCurve_of_notMem hx

variable {A A' : ℂ → ℝ → V} (hA : IsArcs C S A) (hA' : IsArcs C S A')

include hA

lemma replaceCurve_mem {t : ℝ} (ht : K.curve t ∈ slab C) :
    replaceCurve C A K.curve t ∈ slab C := by
  rw [replaceCurve_of_mem ht]
  exact hA.mem _ (h.shadow_mem ht) _ ht.2

lemma contDiff_replace : ContDiff ℝ ∞ (replaceCurve C A K.curve) :=
  (h.contDiff_replaceCurve (A := fun _ => A)
    (fun q hq => (hA.contDiff q hq).comp contDiff_snd) fun _ => hA.ends).comp
    (f := fun t : ℝ => ((0 : ℝ), t)) (contDiff_const.prodMk contDiff_id)

lemma deriv_replaceCurve_ne_zero (t : ℝ) : deriv (replaceCurve C A K.curve) t ≠ 0 := by
  set D := deriv K.curve t with hD
  have hc : HasDerivAt K.curve D t := (K.contDiff_curve.differentiable (by simp) t).hasDerivAt
  by_cases ht : K.curve t ∈ slab C
  swap
  · rw [(h.replaceCurve_eventuallyEq A ht).deriv_eq]
    exact K.deriv_curve_ne_zero t
  set q := shadow (K.curve t)
  set z₀ := K.curve t 2
  have hq := h.shadow_mem ht
  have hArc : HasDerivAt (A q) (deriv (A q) z₀) z₀ :=
    ((hA.contDiff q hq).differentiable (by simp) z₀).hasDerivAt
  by_cases hz : z₀ ∈ Ioo (0 : ℝ) 1
  · -- in the slab the curve runs along the arc
    have hev : ∀ᶠ s in 𝓝 t, shadow (K.curve s) = q ∧
        replaceCurve C A K.curve s = A q (K.curve s 2) := by
      filter_upwards [h.eventually_line ht,
        (hasDerivAt_two hc).continuousAt.eventually (isOpen_Ioo.mem_nhds hz)] with s hs hs2
      have hmem : K.curve s ∈ slab C := by_contra fun hn => hs.2 hn hs2
      exact ⟨hs.1 hmem, by rw [replaceCurve_of_mem hmem, hs.1 hmem]⟩
    have hvert := eq_smul_of_shadow_eventually hc (hev.mono fun _ hs => hs.1)
    rw [((hArc.scomp t (hasDerivAt_two hc)).congr_of_eventuallyEq
      (hev.mono fun _ hs => hs.2)).deriv]
    exact smul_ne_zero (fun h0 => K.deriv_curve_ne_zero t (hvert.trans (by rw [h0, zero_smul])))
      (hA.deriv_ne_zero q hq z₀ hz)
  · -- at an end the arc continues the line
    have hφ : HasDerivAt (fun z => A q z - point q z) 0 z₀ := by
      have hd := hArc.sub (hasDerivAt_point q z₀)
      have key : ∀ {I : Set ℝ}, UniqueDiffWithinAt ℝ I z₀ → z₀ ∈ I →
          (∀ z ∈ I, z ∉ Ioo (0 : ℝ) 1) → deriv (A q) z₀ - point 0 1 = 0 := fun hI hz₀ hout =>
        hI.eq_deriv _ hd.hasDerivWithinAt ((hasDerivWithinAt_const z₀ _ (0 : V)).congr_of_mem
          (fun z hz => sub_eq_zero.2 (hA.ends q hq z (hout z hz))) hz₀)
      suffices deriv (A q) z₀ - point 0 1 = 0 by simpa [this, Pi.sub_def] using hd
      rcases not_and_or.1 hz with h0 | h1
      · exact key (uniqueDiffOn_Iic _ _ self_mem_Iic) self_mem_Iic
          fun z hzI hio => h0 (hio.1.trans_le hzI)
      · exact key (uniqueDiffOn_Ici _ _ self_mem_Ici) self_mem_Ici
          fun z hzI hio => h1 (hzI.trans_lt hio.2)
    have hG : HasDerivAt (replaceCurve C A K.curve) D t := by
      refine HasDerivAt.congr_of_eventuallyEq
        (f := fun s => K.curve s + (A q (K.curve s 2) - point q (K.curve s 2))) ?_ ?_
      · simpa [Function.comp_def, Pi.add_def] using
          hc.add (hφ.scomp t (hasDerivAt_two hc))
      filter_upwards [h.eventually_line ht] with s hs
      by_cases hss : K.curve s ∈ slab C
      · rw [replaceCurve_of_mem hss, hs.1 hss]
        simp [q, ← hs.1 hss]
      · rw [replaceCurve_of_notMem hss, hA.ends q hq _ (hs.2 hss)]
        simp
    exact hG.deriv ▸ K.deriv_curve_ne_zero t

lemma replaceCurve_eq_iff {s t : ℝ}
    (he : replaceCurve C A K.curve s = replaceCurve C A K.curve t) :
    K.curve s = K.curve t := by
  by_cases hs : K.curve s ∈ slab C <;> by_cases ht : K.curve t ∈ slab C
  · rw [replaceCurve_of_mem hs, replaceCurve_of_mem ht] at he
    obtain ⟨e, e'⟩ := hA.injective _ (h.shadow_mem hs) _ (h.shadow_mem ht) _ hs.2 _ ht.2 he
    rw [← point_shadow (K.curve s), ← point_shadow (K.curve t), e, e']
  · exact absurd (replaceCurve_of_notMem (A := A) ht ▸ he ▸ h.replaceCurve_mem hA hs) ht
  · exact absurd (replaceCurve_of_notMem (A := A) hs ▸ he.symm ▸ h.replaceCurve_mem hA ht) hs
  · rwa [replaceCurve_of_notMem hs, replaceCurve_of_notMem ht] at he

/-- The knot with the arcs in the place of its segments in the slab. -/
def replace : Knot :=
  Knot.ofCurve (replaceCurve C A K.curve) (h.contDiff_replace hA)
    (fun t => by unfold replaceCurve; rw [K.periodic_curve t])
    (h.deriv_replaceCurve_ne_zero hA)
    fun _ _ he => K.coe_eq_of_curve_eq (h.replaceCurve_eq_iff hA he)

@[simp] lemma replace_curve : (h.replace hA).curve = replaceCurve C A K.curve := rfl

/-- Outside the slab the knot is unchanged, inside it is the arcs. -/
theorem range_replace : range (h.replace hA).curve =
    (range K.curve \ slab C) ∪ ⋃ q ∈ S, A q '' Icc 0 1 := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    rw [replace_curve]
    by_cases ht : K.curve t ∈ slab C
    · exact Or.inr (mem_biUnion (h.shadow_mem ht)
        ⟨K.curve t 2, ht.2, (replaceCurve_of_mem ht).symm⟩)
    · rw [replaceCurve_of_notMem ht]
      exact Or.inl ⟨mem_range_self t, ht⟩
  · rintro (⟨⟨t, rfl⟩, ht⟩ | hy)
    · exact ⟨t, replaceCurve_of_notMem ht⟩
    · obtain ⟨q, hq, z, hz, rfl⟩ := mem_iUnion₂.1 hy
      obtain ⟨⟨t, ht⟩, hts⟩ := h.inter_slab.symm.subset
        (show point q z ∈ slab S from ⟨by simpa using hq, by simpa using hz⟩)
      exact ⟨t, by rw [replace_curve, replaceCurve, ht, if_pos hts]; simp⟩

include hA'

/-- Arcs that agree give the same curve. -/
theorem replace_congr (e : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, A q z = A' q z) :
    (h.replace hA).curve = (h.replace hA').curve := by
  funext t
  simp only [replace_curve, replaceCurve]
  split
  · next ht => exact e _ (h.shadow_mem ht) _ ht.2
  · rfl

/-- Only the image of the arcs matters. -/
theorem isotopicNear_replace_of_image_eq
    (e : ⋃ q ∈ S, A q '' Icc 0 1 = ⋃ q ∈ S, A' q '' Icc 0 1) :
    (h.replace hA).IsotopicNear (slab C) (h.replace hA') := by
  obtain ⟨t, ht⟩ := h.exists_notMem
  have e₁ := h.replaceCurve_eventuallyEq A ht
  have e₂ := h.replaceCurve_eventuallyEq A' ht
  refine .of_range_eq (by rw [h.range_replace, h.range_replace, e]) (s₀ := t) (t₀ := t)
    (e₁.eq_of_nhds.trans e₂.eq_of_nhds.symm) ?_
  rw [replace_curve, replace_curve, e₁.deriv_eq, e₂.deriv_eq]

omit hA hA'

/-- The segments give the knot back. -/
theorem replace_point :
    (h.replace (isArcs_point (h.subset.trans interior_subset))).curve = K.curve := by
  funext t
  simp [replaceCurve]

variable {A : ℝ → ℂ → ℝ → V}

/-- A smooth family of arcs, slowed down to stop at both ends of the unit interval, gives a
smooth family of curves. -/
theorem contDiff_replaceCurve_smoothTransition
    (hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 q x.2)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsArcs C S (A s)) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => replaceCurve C (A (Real.smoothTransition x.1)) K.curve x.2 :=
  h.contDiff_replaceCurve (A := fun s => A (Real.smoothTransition s))
    (fun q hq => (hsm q hq).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    fun _ => (hA _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩).ends

/-- A smooth family of arcs gives knots that are isotopic near the slab. -/
theorem isotopicNear_replace_family
    (hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 q x.2)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsArcs C S (A s)) :
    (h.replace (hA 0 (by simp))).IsotopicNear (slab C) (h.replace (hA 1 (by simp))) :=
  .of_family
    (H := fun s t => replaceCurve C (A (Real.smoothTransition s)) K.curve t) (a := 0) (b := 1)
    (h.contDiff_replaceCurve_smoothTransition hsm hA)
    (fun _ _ => ⟨h.replace (hA _ ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩), rfl⟩)
    (isClosed_slab h.isClosed)
    (fun s _ t ht v => by
      have hm : K.curve t ∉ slab C := fun hm => ht (h.replaceCurve_mem (hA _
        ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩) hm)
      simp [replaceCurve_of_notMem hm])
    (by simp [Real.smoothTransition.zero]) (by simp [Real.smoothTransition.one])

/-- A smooth family of arcs gives knots that are isotopic near the slab also after a map that is
smooth, injective and of injective differential on an open set containing all these knots and
that keeps the slab. -/
theorem isotopicNear_comp_replace_family (hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 q x.2)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsArcs C S (A s)) {ψ : V → V} {U : Set V} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hinj : InjOn ψ U) (hd : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
    (hout : range K.curve \ slab C ⊆ U)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, A s q z ∈ U)
    (hkeep : MapsTo ψ (slab C ∩ U) (slab C))
    {K₀ K₁ : Knot} (h₀ : K₀.curve = ψ ∘ (h.replace (hA 0 (by simp))).curve)
    (h₁ : K₁.curve = ψ ∘ (h.replace (hA 1 (by simp))).curve) :
    K₀.IsotopicNear (slab C) K₁ := by
  have hI : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hmem : ∀ s, range (h.replace (hA _ (hI s))).curve ⊆ U := fun s => by
    rw [h.range_replace]
    exact union_subset hout (iUnion₂_subset fun q hq => image_subset_iff.2 (hin _ (hI s) q hq))
  refine .of_family
    (H := fun s t => ψ (replaceCurve C (A (Real.smoothTransition s)) K.curve t)) (a := 0) (b := 1)
    (contDiff_iff_contDiffAt.2 fun x => ?_)
    (fun s _ => Knot.exists_curve_eq_comp hU hψ hinj hd _ (hmem s))
    (isClosed_slab h.isClosed)
    (fun s _ t ht v => by
      have hm : K.curve t ∉ slab C := fun hm =>
        ht (hkeep ⟨h.replaceCurve_mem (hA _ (hI s)) hm, hmem s ⟨t, rfl⟩⟩)
      simp [replaceCurve_of_notMem hm])
    (h₀.trans (by simp [Real.smoothTransition.zero, Function.comp_def]))
    (h₁.trans (by simp [Real.smoothTransition.one, Function.comp_def]))
  exact (hψ.contDiffAt (hU.mem_nhds (hmem x.1 ⟨x.2, rfl⟩))).comp x
    (h.contDiff_replaceCurve_smoothTransition hsm hA).contDiffAt

end MeetsInLines

namespace IsArcs

variable {C S : Set ℂ} {A A' : ℂ → ℝ → V}

/-- Two systems of arcs that are graphs over one increasing coordinate `g` and lie in the same
order with respect to a second coordinate `f` may be interpolated linearly in a convex slab. -/
theorem lineMap (hC : Convex ℝ C) (hA : IsArcs C S A) (hA' : IsArcs C S A') (g f : V →L[ℝ] ℝ)
    (hg : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, g (A' q z) = g (A q z))
    (hmono : ∀ q ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1, 0 < g (deriv (A q) z))
    (horder : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1,
      g (A q z) = g (A q' z') → 0 < f (A q z - A q' z') * f (A' q z - A' q' z'))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsArcs C S fun q z => AffineMap.lineMap (A q z) (A' q z) s := by
  have hgs : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1,
      g (AffineMap.lineMap (A q z) (A' q z) s) = g (A q z) := fun q hq z hz => by
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, hg q hq z hz]
    simp [sub_mul]
  have hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun z => AffineMap.lineMap (A q z) (A' q z) s := fun q hq => by
    simp only [AffineMap.lineMap_apply_module]
    exact ((hA.contDiff q hq).const_smul _).add ((hA'.contDiff q hq).const_smul _)
  have hgd : ∀ q ∈ S, ∀ z, HasDerivAt (fun z => g (A q z)) (g (deriv (A q) z)) z := fun q hq z =>
    g.hasFDerivAt.comp_hasDerivAt z ((hA.contDiff q hq).differentiable (by simp) z).hasDerivAt
  refine ⟨hsm, fun q hq z hz => by simp [hA.ends q hq z hz, hA'.ends q hq z hz],
    fun q hq z hz => (convex_slab hC).lineMap_mem (hA.mem q hq z hz) (hA'.mem q hq z hz) hs,
    fun q hq z hz h0 => ?_, fun q hq q' hq' z hz z' hz' e => ?_⟩
  · refine (hmono q hq z hz).ne' ((hgd q hq z).unique ?_)
    have h1 := g.hasFDerivAt.comp_hasDerivAt z ((hsm q hq).differentiable (by simp) z).hasDerivAt
    rw [h0, map_zero] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hz.1 hz.2] with w hw
    exact (hgs q hq w hw).symm
  · have eg : g (A q z) = g (A q' z') :=
      (hgs q hq z hz).symm.trans ((congrArg g e).trans (hgs q' hq' z' hz'))
    have hqq : q = q' := by
      by_contra hne
      have hp := horder q hq q' hq' hne z hz z' hz' eg
      have e0 : (1 - s) * f (A q z - A q' z') + s * f (A' q z - A' q' z') = 0 := by
        have := congrArg f e
        simp only [AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul] at this
        simp only [map_sub]
        linarith
      rcases mul_pos_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · nlinarith [mul_nonneg hs.1 hb.le, mul_nonneg (sub_nonneg.2 hs.2) ha.le, hs.1, hs.2]
      · nlinarith [mul_nonneg hs.1 (neg_nonneg.2 hb.le),
          mul_nonneg (sub_nonneg.2 hs.2) (neg_nonneg.2 ha.le), hs.1, hs.2]
    subst hqq
    refine ⟨rfl, (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (g.continuous.comp (hA.contDiff q hq).continuous).continuousOn fun w hw => ?_).injOn
        hz hz' eg⟩
    rw [interior_Icc] at hw
    exact ((hgd q hq w).deriv).symm ▸ hmono q hq w hw

end IsArcs

end Canon.PlaneMotion
