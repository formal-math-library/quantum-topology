/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Relative.SubBand
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Analysis.InverseWithin

/-!
# Reversing and reparametrising the framed points of a relative skein module

The relative framed links with the framed points `ξ` are, as subsets, the relative framed links
for every system of framed points with the same arcs run through in the same direction, and for
the system of the reversed arcs: a rectangle of a parametrisation is run through crosswise by
another function near its two ends, respectively lengthwise in the other direction.  The same
holds for isotopies of bands, skein triples and unions with trivial framed knots, so the
relative skein modules are identified, the class of a link going to the class of the same set
(`Skein.Directed.RelSkeinModule.exists_linearEquiv_of_forall_imp`; for the reversed arcs,
`Skein.exists_linearEquiv_reverse`).

## Main results

* `Skein.Directed.RelSkeinModule.exists_linearEquiv_of_forall_imp`: two systems of framed points
  with the same relative framed links, isotopies of bands and skein triples have the same relative
  skein module.
* `Skein.KRel.IsEndReparam`: increasing reparametrisations of the interval `[-1, 1]`, with
  their inverses (`Skein.KRel.IsEndReparam.exists_inverse`).
* `Skein.KRel.endBlend`: the blend of the identity with two reparametrisations near the two
  ends of a rectangle.
* `Skein.IsRelLinkParam.comp_neg`, `Skein.exists_linearEquiv_reverse`: reversing all framed
  points.
* `Skein.IsFramedPoints.reparam`, `Skein.IsRelLinkParam.reparam`,
  `Skein.Directed.IsRelLink.reparam`, `Skein.Directed.RelBandIsotopic.reparam`,
  `Skein.Directed.IsRelSkeinTriple.reparam`: framed points run through by increasing
  reparametrisations have the same links, isotopies of bands and skein triples.
* `Skein.IsArcCrossStrip.exists_depth`: a piece of a crossing cut across a rectangle keeps a
  positive depth from its ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- **Framed points with the same links have the same relative skein module.**  If every
relative framed link, isotopy of bands and skein triple for the framed points `ξ` is one for
the framed points `ξ'`, and conversely, there is a linear equivalence of the relative skein
modules which sends the class of every relative framed link to the class of the same set. -/
theorem Directed.RelSkeinModule.exists_linearEquiv_of_forall_imp {o : Manifold.Orientation I W}
    {N : Set W} {k : ℕ} {ξ ξ' : Fin k → ℝ → W}
    (hl : ∀ L, Directed.IsRelLink I N ξ L → Directed.IsRelLink I N ξ' L)
    (hiso : ∀ L L', Directed.RelBandIsotopic I N ξ L L' → Directed.RelBandIsotopic I N ξ' L L')
    (htri : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o N ξ Lp L0 Li →
      Directed.IsRelSkeinTriple o N ξ' Lp L0 Li)
    (hl' : ∀ L, Directed.IsRelLink I N ξ' L → Directed.IsRelLink I N ξ L)
    (hiso' : ∀ L L', Directed.RelBandIsotopic I N ξ' L L' → Directed.RelBandIsotopic I N ξ L L')
    (htri' : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o N ξ' Lp L0 Li →
      Directed.IsRelSkeinTriple o N ξ Lp L0 Li)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o N ξ R A ≃ₗ[R] Directed.RelSkeinModule o N ξ' R A,
      ∀ L, Directed.IsRelLink I N ξ L →
        e (Directed.RelSkeinModule.mk o N ξ R A L) = Directed.RelSkeinModule.mk o N ξ' R A L := by
  have huni : ∀ {ζ ζ' : Fin k → ℝ → W},
      (∀ L, Directed.IsRelLink I N ζ L → Directed.IsRelLink I N ζ' L) →
      ∀ L L', Directed.IsRelTrivialUnion o N ζ L L' → Directed.IsRelTrivialUnion o N ζ' L L' :=
    fun h L L' hu => ⟨h L hu.1, h L' hu.2.1, hu.2.2⟩
  let f : Directed.RelSkeinModule o N ξ R A →ₗ[R] Directed.RelSkeinModule o N ξ' R A :=
    Directed.RelSkeinModule.lift (fun L => Directed.RelSkeinModule.mk o N ξ' R A L)
      (fun L L' h => Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ' R A (hiso L L' h))
      (fun Lp L0 Li h => Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o N ξ' R A
        (htri Lp L0 Li h))
      (fun L L' h => Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o N ξ' R A (huni hl L L' h))
  let g : Directed.RelSkeinModule o N ξ' R A →ₗ[R] Directed.RelSkeinModule o N ξ R A :=
    Directed.RelSkeinModule.lift (fun L => Directed.RelSkeinModule.mk o N ξ R A L)
      (fun L L' h => Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A (hiso' L L' h))
      (fun Lp L0 Li h => Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o N ξ R A
        (htri' Lp L0 Li h))
      (fun L L' h => Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o N ξ R A (huni hl' L L' h))
  have hf : ∀ L, Directed.IsRelLink I N ξ L →
      f (Directed.RelSkeinModule.mk o N ξ R A L) = Directed.RelSkeinModule.mk o N ξ' R A L :=
    fun L hL => Directed.RelSkeinModule.lift_mk _ _ _ _ hL
  have hg : ∀ L, Directed.IsRelLink I N ξ' L →
      g (Directed.RelSkeinModule.mk o N ξ' R A L) = Directed.RelSkeinModule.mk o N ξ R A L :=
    fun L hL => Directed.RelSkeinModule.lift_mk _ _ _ _ hL
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, hf⟩
  · refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    rw [LinearMap.comp_apply, hg L hL, hf L (hl' L hL), LinearMap.id_apply]
  · refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    rw [LinearMap.comp_apply, hf L hL, hg L (hl L hL), LinearMap.id_apply]

/-! ### Increasing reparametrisations of the interval `[-1, 1]` -/

namespace KRel

/-- The function `φ` is an *increasing reparametrisation of the interval `[-1, 1]`*: it is
smooth on the interval, with positive derivative within it, and fixes its two end points. -/
structure IsEndReparam (φ : ℝ → ℝ) : Prop where
  /-- The function is smooth on the interval. -/
  contDiffOn : ContDiffOn ℝ ∞ φ (Icc (-1) 1)
  /-- Its derivative within the interval is positive. -/
  derivWithin_pos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < derivWithin φ (Icc (-1) 1) t
  /-- It fixes the left end point. -/
  apply_neg_one : φ (-1) = -1
  /-- It fixes the right end point. -/
  apply_one : φ 1 = 1

namespace IsEndReparam

variable {φ : ℝ → ℝ}

/-- An increasing reparametrisation has its derivative within the interval. -/
theorem hasDerivWithinAt (h : IsEndReparam φ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt φ (derivWithin φ (Icc (-1) 1) t) (Icc (-1) 1) t :=
  ((h.contDiffOn.differentiableOn (by simp)) t ht).hasDerivWithinAt

/-- An increasing reparametrisation is strictly increasing on the interval. -/
theorem strictMonoOn (h : IsEndReparam φ) : StrictMonoOn φ (Icc (-1) 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) h.contDiffOn.continuousOn
    (fun _ ht => (h.hasDerivWithinAt (interior_subset ht)).mono interior_subset)
    fun t ht => h.derivWithin_pos t (interior_subset ht)

/-- An increasing reparametrisation maps the interval into itself. -/
theorem mapsTo (h : IsEndReparam φ) : MapsTo φ (Icc (-1) 1) (Icc (-1) 1) := by
  intro t ht
  have hm := h.strictMonoOn.monotoneOn
  constructor
  · calc (-1 : ℝ) = φ (-1) := h.apply_neg_one.symm
      _ ≤ φ t := hm (left_mem_Icc.2 (by norm_num)) ht ht.1
  · calc φ t ≤ φ 1 := hm ht (right_mem_Icc.2 (by norm_num)) ht.2
      _ = 1 := h.apply_one

/-- The reparametrisation read from the other end, `t ↦ -φ (-t)`, is an increasing
reparametrisation. -/
theorem flip (h : IsEndReparam φ) : IsEndReparam fun t => -φ (-t) where
  contDiffOn := (h.contDiffOn.comp contDiff_neg.contDiffOn
    fun t ht => ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩).neg
  derivWithin_pos t ht := by
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
    have h1 : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Icc (-1) 1) t :=
      (hasDerivWithinAt_id t _).neg
    have h2 : HasDerivWithinAt (fun t => -φ (-t))
        (-((-1 : ℝ) • derivWithin φ (Icc (-1) 1) (-t))) (Icc (-1) 1) t :=
      ((h.hasDerivWithinAt ht').scomp t h1 fun s hs => ⟨neg_le_neg hs.2, neg_le.1 hs.1⟩).neg
    rw [h2.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    simpa using h.derivWithin_pos (-t) ht'
  apply_neg_one := by simp [h.apply_one]
  apply_one := by simp [h.apply_neg_one]

/-- **The inverse of an increasing reparametrisation** of the interval `[-1, 1]` is an
increasing reparametrisation. -/
theorem exists_inverse (h : IsEndReparam φ) :
    ∃ ψ : ℝ → ℝ, IsEndReparam ψ ∧ ∀ t ∈ Icc (-1 : ℝ) 1, φ (ψ t) = t := by
  have hsurj : SurjOn φ (Icc (-1) 1) (Icc (-1) 1) := by
    have hiv := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) h.contDiffOn.continuousOn
    rwa [h.apply_neg_one, h.apply_one] at hiv
  have hψm : ∀ t ∈ Icc (-1 : ℝ) 1, Function.invFunOn φ (Icc (-1) 1) t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => Function.invFunOn_mem (hsurj ht)
  have hφψ : ∀ t ∈ Icc (-1 : ℝ) 1, φ (Function.invFunOn φ (Icc (-1) 1) t) = t :=
    fun t ht => Function.invFunOn_eq (hsurj ht)
  have hψφ : ∀ t ∈ Icc (-1 : ℝ) 1, Function.invFunOn φ (Icc (-1) 1) (φ t) = t := fun t ht =>
    h.strictMonoOn.injOn (hψm _ (h.mapsTo ht)) ht (hφψ _ (h.mapsTo ht))
  -- the inverse is continuous: the image of a closed subset of the interval is compact
  have hcont : ContinuousOn (Function.invFunOn φ (Icc (-1) 1)) (Icc (-1) 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨φ '' (C ∩ Icc (-1) 1), ((isCompact_Icc.inter_left hC).image_of_continuousOn
      (h.contDiffOn.continuousOn.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyI⟩
      exact ⟨⟨_, ⟨hy, hψm y hyI⟩, hφψ y hyI⟩, hyI⟩
    · rintro ⟨⟨x, ⟨hxC, hxI⟩, rfl⟩, hyI⟩
      refine ⟨?_, hyI⟩
      change Function.invFunOn φ (Icc (-1) 1) (φ x) ∈ C
      rw [hψφ x hxI]
      exact hxC
  have hU : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hsm : ContDiffOn ℝ ∞ (Function.invFunOn φ (Icc (-1) 1)) (Icc (-1) 1) := by
    refine ContDiffOn.of_leftInverse h.contDiffOn hU (fun x hx => ?_) hcont hψm hφψ
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 _ (h.derivWithin_pos x hx).ne'), hasFDerivWithinAt_iff_hasDerivWithinAt.2 ?_⟩
    simpa using h.hasDerivWithinAt hx
  refine ⟨Function.invFunOn φ (Icc (-1) 1), ⟨hsm, fun t ht => ?_, ?_, ?_⟩, hφψ⟩
  · have hd := ((hsm.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hcomp := (h.hasDerivWithinAt (hψm t ht)).scomp t hd hψm
    have hid : HasDerivWithinAt (φ ∘ Function.invFunOn φ (Icc (-1) 1)) (1 : ℝ) (Icc (-1) 1) t :=
      (hasDerivWithinAt_id t _).congr (fun y hy => hφψ y hy) (hφψ t ht)
    have he := (hU t ht).eq_deriv _ hcomp hid
    rw [smul_eq_mul] at he
    have hpos := h.derivWithin_pos _ (hψm t ht)
    exact (mul_pos_iff_of_pos_right hpos).1 (by rw [he]; exact one_pos)
  · have h1 := hψφ (-1) (left_mem_Icc.2 (by norm_num))
    rwa [h.apply_neg_one] at h1
  · have h1 := hψφ 1 (right_mem_Icc.2 (by norm_num))
    rwa [h.apply_one] at h1

end IsEndReparam

/-- The weight of an end of a rectangle at depth `s`: a smooth function of `s` with values in
`[0, 1]`, equal to `1` at `s = 0` and to `0` for `s ≥ δ`. -/
def endWeight (δ s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s / δ)

/-- The weight of an end is a smooth function of the depth. -/
theorem contDiff_endWeight (δ : ℝ) : ContDiff ℝ ∞ (endWeight δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The weight of an end is not negative. -/
theorem endWeight_nonneg (δ s : ℝ) : 0 ≤ endWeight δ s := Real.smoothTransition.nonneg _

/-- The weight of an end is at most `1`. -/
theorem endWeight_le_one (δ s : ℝ) : endWeight δ s ≤ 1 := Real.smoothTransition.le_one _

/-- The weight of an end is `1` at depth `0`. -/
theorem endWeight_zero (δ : ℝ) : endWeight δ 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The weight of an end vanishes at the depths from `δ` on. -/
theorem endWeight_of_le {δ s : ℝ} (hδ : 0 < δ) (hs : δ ≤ s) : endWeight δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have h1 : 1 ≤ s / δ := (one_le_div hδ).2 hs
    have h2 : 2 * s / δ = 2 * (s / δ) := by ring
    rw [h2]
    linarith)

/-- At every depth one of the two ends of a rectangle has weight zero. -/
theorem endWeight_eq_zero_or {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (s : ℝ) :
    endWeight δ s = 0 ∨ endWeight δ (1 - s) = 0 := by
  rcases le_or_gt δ s with h | h
  · exact Or.inl (endWeight_of_le hδ h)
  · exact Or.inr (endWeight_of_le hδ (by linarith))

/-- The blend of the identity with two reparametrisations of the interval `[-1, 1]`, near the
two ends of a rectangle: the function `(s, t) ↦ t + w₀ (ν₀ t - t) + w₁ (ν₁ t - t)` with the
weights `w₀ = endWeight δ s` and `w₁ = endWeight δ (1 - s)`.  It is `ν₀` at `s = 0`, `ν₁` at
`s = 1` and the second variable for `δ ≤ s ≤ 1 - δ`. -/
def endBlend (δ : ℝ) (ν₀ ν₁ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.2 + endWeight δ q.1 * (ν₀ q.2 - q.2) + endWeight δ (1 - q.1) * (ν₁ q.2 - q.2)

section EndBlend

variable {δ : ℝ} {ν₀ ν₁ : ℝ → ℝ}

/-- At the end `s = 0` of the rectangle the blend is the first reparametrisation. -/
theorem endBlend_zero (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (t : ℝ) : endBlend δ ν₀ ν₁ (0, t) = ν₀ t := by
  simp only [endBlend, endWeight_zero, sub_zero, endWeight_of_le hδ (by linarith : δ ≤ 1)]
  ring

/-- At the end `s = 1` of the rectangle the blend is the second reparametrisation. -/
theorem endBlend_one (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (t : ℝ) : endBlend δ ν₀ ν₁ (1, t) = ν₁ t := by
  simp only [endBlend, endWeight_zero, sub_self, endWeight_of_le hδ (by linarith : δ ≤ 1)]
  ring

/-- At the depths between `δ` and `1 - δ` the blend is the crosswise variable. -/
theorem endBlend_of_mem (hδ : 0 < δ) {s : ℝ} (hs : δ ≤ s) (hs' : s ≤ 1 - δ) (t : ℝ) :
    endBlend δ ν₀ ν₁ (s, t) = t := by
  simp only [endBlend, endWeight_of_le hδ hs, endWeight_of_le hδ (by linarith : δ ≤ 1 - s)]
  ring

/-- The blend keeps the edge `t = -1` of the rectangle. -/
theorem endBlend_neg_one (h₀ : IsEndReparam ν₀) (h₁ : IsEndReparam ν₁) (s : ℝ) :
    endBlend δ ν₀ ν₁ (s, -1) = -1 := by
  simp only [endBlend, h₀.apply_neg_one, h₁.apply_neg_one]
  ring

/-- The blend keeps the edge `t = 1` of the rectangle. -/
theorem endBlend_pos_one (h₀ : IsEndReparam ν₀) (h₁ : IsEndReparam ν₁) (s : ℝ) :
    endBlend δ ν₀ ν₁ (s, 1) = 1 := by
  simp only [endBlend, h₀.apply_one, h₁.apply_one]
  ring

/-- The blend is smooth on the rectangle `[0, 1] × [-1, 1]`. -/
theorem contDiffOn_endBlend (h₀ : IsEndReparam ν₀) (h₁ : IsEndReparam ν₁) :
    ContDiffOn ℝ ∞ (endBlend δ ν₀ ν₁) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hsnd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    contDiff_snd.contDiffOn
  have hw₀ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => endWeight δ q.1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((contDiff_endWeight δ).comp contDiff_fst).contDiffOn
  have hw₁ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => endWeight δ (1 - q.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((contDiff_endWeight δ).comp (contDiff_const.sub contDiff_fst)).contDiffOn
  have hν₀ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ν₀ q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    h₀.contDiffOn.comp hsnd fun q hq => hq.2
  have hν₁ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ν₁ q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    h₁.contDiffOn.comp hsnd fun q hq => hq.2
  exact (hsnd.add (hw₀.mul (hν₀.sub hsnd))).add (hw₁.mul (hν₁.sub hsnd))

/-- The blend has values in `[-1, 1]` on the rectangle `[0, 1] × [-1, 1]`. -/
theorem endBlend_mem (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (h₀ : IsEndReparam ν₀)
    (h₁ : IsEndReparam ν₁) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endBlend δ ν₀ ν₁ q ∈ Icc (-1 : ℝ) 1 := by
  have hm₀ := h₀.mapsTo hq.2
  have hm₁ := h₁.mapsTo hq.2
  have hq2 : q.2 ∈ Icc (-1 : ℝ) 1 := hq.2
  rcases endWeight_eq_zero_or hδ hδ' q.1 with h | h
  · have hw := endWeight_nonneg δ (1 - q.1)
    have hw' := endWeight_le_one δ (1 - q.1)
    simp only [endBlend, h, zero_mul, add_zero]
    constructor <;> nlinarith [hm₁.1, hm₁.2, hq2.1, hq2.2]
  · have hw := endWeight_nonneg δ q.1
    have hw' := endWeight_le_one δ q.1
    simp only [endBlend, h, zero_mul, add_zero]
    constructor <;> nlinarith [hm₀.1, hm₀.2, hq2.1, hq2.2]

/-- The derivative of the blend in the second variable, within the rectangle
`[0, 1] × [-1, 1]`, is positive. -/
theorem fderivWithin_endBlend_pos (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (h₀ : IsEndReparam ν₀)
    (h₁ : IsEndReparam ν₁) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < fderivWithin ℝ (endBlend δ ν₀ ν₁) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1) := by
  obtain ⟨s, t⟩ := q
  have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
  have ht : t ∈ Icc (-1 : ℝ) 1 := hq.2
  have hd := hasDerivWithinAt_snd_of_rect hs
    (((contDiffOn_endBlend (δ := δ) h₀ h₁).differentiableOn (by simp)) (s, t) hq)
  have hid : HasDerivWithinAt (fun t : ℝ => t) 1 (Icc (-1 : ℝ) 1) t := hasDerivWithinAt_id t _
  have hd' : HasDerivWithinAt (fun t => endBlend δ ν₀ ν₁ (s, t))
      (1 + endWeight δ s * (derivWithin ν₀ (Icc (-1) 1) t - 1) +
        endWeight δ (1 - s) * (derivWithin ν₁ (Icc (-1) 1) t - 1)) (Icc (-1 : ℝ) 1) t :=
    (hid.add (((h₀.hasDerivWithinAt ht).sub hid).const_mul (endWeight δ s))).add
      (((h₁.hasDerivWithinAt ht).sub hid).const_mul (endWeight δ (1 - s)))
  rw [(uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht).eq_deriv _ hd hd']
  have hp₀ := h₀.derivWithin_pos t ht
  have hp₁ := h₁.derivWithin_pos t ht
  have key : ∀ w d : ℝ, 0 ≤ w → w ≤ 1 → 0 < d → 0 < 1 + w * (d - 1) := by
    intro w d hw hw' hd
    have hm : 0 < min 1 d := lt_min one_pos hd
    nlinarith [mul_nonneg (sub_nonneg.2 hw') (sub_nonneg.2 (min_le_left 1 d)),
      mul_nonneg hw (sub_nonneg.2 (min_le_right 1 d))]
  rcases endWeight_eq_zero_or hδ hδ' s with h | h
  · rw [h, zero_mul, add_zero]
    exact key _ _ (endWeight_nonneg δ (1 - s)) (endWeight_le_one δ (1 - s)) hp₁
  · rw [h, zero_mul, add_zero]
    exact key _ _ (endWeight_nonneg δ s) (endWeight_le_one δ s) hp₀

end EndBlend

end KRel

/-! ### Reversing the framed points -/

section Reverse

variable {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Rectangles run through lengthwise in the other direction sweep out the same set. -/
theorem arcSet_reverse (a : Fin m → ℝ × ℝ → W) :
    arcSet (fun j q => a j (1 - q.1, q.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, 1 - s, t, by linarith, by linarith, ht, rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, 1 - s, t, by linarith, by linarith, ht, by simp⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- A piece cut across a rectangle is a piece cut across the rectangle run through lengthwise
in the other direction. -/
theorem IsArcCrossStrip.reverse {a : Fin m → ℝ × ℝ → W} {φ : EuclideanSpace ℝ (Fin 3) → W}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsArcCrossStrip a φ σ) :
    IsArcCrossStrip (fun j q => a j (1 - q.1, q.2)) φ σ := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  refine ⟨j, 1 - t₀, -c, e, neg_ne_zero.2 hc, he, fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h t ht s hs
  refine ⟨by linarith, by linarith, ?_⟩
  have e1 : 1 - (1 - t₀ + -c * t) = t₀ + c * t := by ring
  change a j (1 - (1 - t₀ + -c * t), e * s) = φ (σ (t, s))
  rw [e1]
  exact h2

/-- **Reversing the framed points.**  The closed bands of a parametrised relative framed link
and its rectangles run through lengthwise in the other direction parametrise a relative framed
link for the reversed framed points `t ↦ ξ i (-t)`. -/
theorem IsRelLinkParam.comp_neg {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) :
    IsRelLinkParam I N (fun i t => ξ i (-t)) b (fun j q => a j (1 - q.1, q.2)) := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hends, hall⟩ := h
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : MapsTo (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ) := by fun_prop
  have hρinj : ∀ q : ℝ × ℝ,
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ)) q) := by
    intro q
    have hd : HasFDerivAt (fun q : ℝ × ℝ => ((1 - q.1, q.2) : ℝ × ℝ))
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    intro v v' hv
    exact Prod.ext (neg_injective (Prod.ext_iff.1 hv).1) (Prod.ext_iff.1 hv).2
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  refine ⟨hb, hbN, fun j => (hsm j).comp hρ.contMDiff.contMDiffOn hmaps, fun j p hp => ?_,
    fun j j' p hp p' hp' heq => ?_, fun i j s t ht p hp => hba i j s t ht _ (hmaps hp),
    fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · exact KRel.injective_mfderivWithin_comp (hsm j) hD hmaps hp
      (hρ.differentiable (by simp)).differentiableAt (hρinj p) (himm j _ (hmaps hp))
  · obtain ⟨hjj, hpp⟩ := hinj j j' _ (hmaps hp) _ (hmaps hp') heq
    refine ⟨hjj, Prod.ext ?_ (Prod.ext_iff.1 hpp).2⟩
    have h1 : 1 - p.1 = 1 - p'.1 := (Prod.ext_iff.1 hpp).1
    linarith
  · refine ⟨(hbd j _ (hmaps hp)).1, (hbd j _ (hmaps hp)).2.trans ?_⟩
    change 1 - p.1 = 0 ∨ 1 - p.1 = 1 ↔ p.1 = 0 ∨ p.1 = 1
    constructor
    · rintro (h0 | h1)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h0 | h1)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  · obtain ⟨i, i', hii⟩ := hends j
    refine ⟨i', i, fun t ht => ?_⟩
    change a j (1 - 0, t) = ξ i' (- -t) ∧ a j (1 - 1, t) = ξ i (-t)
    rw [sub_zero, sub_self, neg_neg]
    exact ⟨(hii t ht).2, (hii t ht).1⟩
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    change a j (1 - 0, 0) = ξ i (-0) ∨ a j (1 - 1, 0) = ξ i (-0)
    rw [sub_zero, sub_self, neg_zero]
    exact hj.symm

/-- A relative framed link is a relative framed link for the reversed framed points. -/
theorem Directed.IsRelLink.comp_neg {L : Set W} (h : Directed.IsRelLink I N ξ L) :
    Directed.IsRelLink I N (fun i t => ξ i (-t)) L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  exact ⟨n, m, b, _, hp.comp_neg, by rw [arcSet_reverse]⟩

/-- A relative framed link which respects the directions respects the reversed directions. -/
theorem IsDirectedRelLink.comp_neg {L : Set W} (h : IsDirectedRelLink I N ξ L) :
    IsDirectedRelLink I N (fun i t => ξ i (-t)) L := by
  obtain ⟨⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, ht⟩, hL⟩, h'⟩ := h
  exact ⟨⟨n, m, b, a, ⟨⟨fun i => -δ i, fun i => (abs_neg _).trans (hδ i), by
    simpa only [neg_mul, neg_neg] using hp⟩, ht⟩, hL⟩, Directed.IsRelLink.comp_neg h'⟩

/-- An isotopy of bands is an isotopy of bands for the reversed framed points. -/
theorem Directed.RelBandIsotopic.comp_neg {L L' : Set W} (h : Directed.RelBandIsotopic I N ξ L L') :
    Directed.RelBandIsotopic I N (fun i t => ξ i (-t)) L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  refine ⟨n, m, b, fun u j q => a u j (1 - q.1, q.2), hb, fun j => ?_,
    fun u hu => (hp u hu).comp_neg, by rw [arcSet_reverse]; exact hL,
    by rw [arcSet_reverse]; exact hL'⟩
  have hΨ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, 1 - q.2.1, q.2.2) : ℝ × ℝ × ℝ) := by
    fun_prop
  exact (ha j).comp hΨ.contMDiff.contMDiffOn fun q hq =>
    ⟨mem_univ _, ⟨by linarith [hq.2.1.2], by linarith [hq.2.1.1]⟩, hq.2.2⟩

/-- A skein triple of relative framed links is a skein triple for the reversed framed
points. -/
theorem Directed.IsRelSkeinTriple.comp_neg {o : Manifold.Orientation I W} {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) :
    Directed.IsRelSkeinTriple o N (fun i t => ξ i (-t)) Lp L0 Li := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hL, hs1, hs2⟩, hrest⟩ := h
  exact ⟨h0.comp_neg, hi.comp_neg, φ, hφ, hφN, ⟨n, m, b, _, hp.comp_neg,
    by rw [arcSet_reverse]; exact hL, hs1.imp id IsArcCrossStrip.reverse,
    hs2.imp id IsArcCrossStrip.reverse⟩, hrest⟩

/-- **Reversing all framed points gives the same relative skein module**: there is a linear
equivalence of the relative skein module with the framed points `ξ` onto the one with the
reversed framed points `t ↦ ξ i (-t)` which sends the class of every relative framed link to
the class of the same set. -/
theorem exists_linearEquiv_reverse (o : Manifold.Orientation I W) (N : Set W)
    (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule o N ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o N (fun i t => ξ i (-t)) R A,
      ∀ L, Directed.IsRelLink I N ξ L →
        e (Directed.RelSkeinModule.mk o N ξ R A L) =
          Directed.RelSkeinModule.mk o N (fun i t => ξ i (-t)) R A L :=
  Directed.RelSkeinModule.exists_linearEquiv_of_forall_imp (fun _ h => h.comp_neg)
    (fun _ _ h => h.comp_neg) (fun _ _ _ h => h.comp_neg)
    (fun _ h => by simpa using h.comp_neg) (fun _ _ h => by simpa using h.comp_neg)
    (fun _ _ _ h => by simpa using h.comp_neg) R A

end Reverse

/-! ### Reparametrising the framed points -/

section Reparam

variable {N : Set W} {k n m : ℕ} {ξ ξ' : Fin k → ℝ → W} {τ : Fin k → ℝ → ℝ}

/-- Framed points run through by increasing reparametrisations of the interval `[-1, 1]` are
framed points. -/
theorem IsFramedPoints.reparam (hξ : IsFramedPoints I N ξ) (hτ : ∀ i, KRel.IsEndReparam (τ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) : IsFramedPoints I N ξ' := by
  obtain ⟨hsm, hd, hinj, hbd⟩ := hξ
  have hU : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  refine ⟨fun i => ?_, fun i t ht h0 => ?_, fun i j t ht t' ht' h => ?_, fun i t ht => ?_⟩
  · exact ((hsm i).comp (contMDiffOn_iff_contDiffOn.2 (hτ i).contDiffOn) (hτ i).mapsTo).congr
      (hξ' i)
  · have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (τ i t) :=
      (hsm i _ ((hτ i).mapsTo ht)).mdifferentiableWithinAt (by simp)
    have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (τ i) (Icc (-1) 1) t :=
      ((hτ i).contDiffOn.differentiableOn (by simp) t ht).mdifferentiableWithinAt
    have hcomp := mfderivWithin_comp t hg hf (hτ i).mapsTo (hU t ht).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at hcomp
    have hcongr : mfderivWithin 𝓘(ℝ, ℝ) I (ξ' i) (Icc (-1) 1) t =
        mfderivWithin 𝓘(ℝ, ℝ) I (ξ i ∘ τ i) (Icc (-1) 1) t :=
      mfderivWithin_congr (hξ' i) (hξ' i t ht)
    rw [hcongr, hcomp] at h0
    refine hd i _ ((hτ i).mapsTo ht) (ContinuousLinearMap.ext_ring ?_)
    have h1 := congrArg (fun A => A (1 : ℝ)) h0
    have hd1 : fderivWithin ℝ (τ i) (Icc (-1) 1) t 1 = derivWithin (τ i) (Icc (-1) 1) t :=
      fderivWithin_derivWithin
    have e : derivWithin (τ i) (Icc (-1) 1) t • (1 : ℝ) =
        fderivWithin ℝ (τ i) (Icc (-1) 1) t 1 := by rw [hd1, smul_eq_mul, mul_one]
    have h2 : derivWithin (τ i) (Icc (-1) 1) t •
        mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (τ i t) (1 : ℝ) = 0 :=
      ((mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (τ i t)).map_smul
        (derivWithin (τ i) (Icc (-1) 1) t) (1 : ℝ)).symm.trans
        ((congrArg (mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (τ i t)) e).trans h1)
    exact (smul_eq_zero.1 h2).resolve_left ((hτ i).derivWithin_pos t ht).ne'
  · rw [hξ' i t ht, hξ' j t' ht'] at h
    obtain ⟨rfl, h2⟩ := hinj i j _ ((hτ i).mapsTo ht) _ ((hτ j).mapsTo ht') h
    exact ⟨rfl, (hτ i).strictMonoOn.injOn ht ht' h2⟩
  · rw [hξ' i t ht]
    exact hbd i _ ((hτ i).mapsTo ht)

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The rectangles run through crosswise by the blend of two reparametrisations sweep out the
same set. -/
theorem arcSet_endBlend (a : Fin m → ℝ × ℝ → W) (hτ : ∀ i, KRel.IsEndReparam (τ i)) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (i₀ i₁ : Fin m → Fin k) :
    arcSet (fun j q =>
      a j (q.1, KRel.endBlend δ (fun t => -τ (i₀ j) (-t)) (τ (i₁ j)) q)) = arcSet a :=
  arcSet_subband
    (fun _ => (KRel.contDiffOn_endBlend (hτ _).flip (hτ _)).continuousOn)
    (fun _ _ hq => KRel.endBlend_mem hδ hδ' (hτ _).flip (hτ _) hq)
    fun _ s _ => ⟨KRel.endBlend_neg_one (hτ _).flip (hτ _) s,
      KRel.endBlend_pos_one (hτ _).flip (hτ _) s⟩

/-- The ends of a rectangle run through crosswise by the blend of the reparametrisations of
its two framed points are the reparametrised framed points. -/
theorem KRel.endBlend_ends (hξ : IsFramedPoints I N ξ)
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) {a : ℝ × ℝ → W} {i₀ i₁ i i' : Fin k}
    (hi : ∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = ξ i₀ (-t) ∧ a (1, t) = ξ i₁ t)
    (hi' : ∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = ξ i (-t) ∧ a (1, t) = ξ i' t) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ' i (-t) = ξ i (-(KRel.endBlend δ (fun t => -τ i₀ (-t)) (τ i₁) (0, t))) ∧
      ξ' i' t = ξ i' (KRel.endBlend δ (fun t => -τ i₀ (-t)) (τ i₁) (1, t)) := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have e0 : i = i₀ := (hξ.2.2.1 i i₀ (-0) (by simp) (-0) (by simp)
    (by rw [← (hi' 0 h00).1, (hi 0 h00).1])).1
  have e1 : i' = i₁ := (hξ.2.2.1 i' i₁ 0 h00 0 h00 (by rw [← (hi' 0 h00).2, (hi 0 h00).2])).1
  subst e0 e1
  rw [KRel.endBlend_zero hδ hδ', KRel.endBlend_one hδ hδ', neg_neg]
  exact ⟨hξ' i (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩, hξ' i' t ht⟩

/-- **Reparametrising the framed points.**  Let `b`, `a` parametrise a relative framed link
with the framed points `ξ`, the rectangle `a j` running from the framed point `ξ (i₀ j)` to the
framed point `ξ (i₁ j)`.  The closed bands and the rectangles run through crosswise, near their
two ends, by the reparametrisations of their two framed points parametrise a relative framed
link for the framed points `ξ i ∘ τ i`. -/
theorem IsRelLinkParam.reparam {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (hξ : IsFramedPoints I N ξ)
    (hτ : ∀ i, KRel.IsEndReparam (τ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 2) {i₀ i₁ : Fin m → Fin k}
    (hi : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ (i₀ j) (-t) ∧ a j (1, t) = ξ (i₁ j) t) :
    IsRelLinkParam I N ξ' b fun j q =>
      a j (q.1, KRel.endBlend δ (fun t => -τ (i₀ j) (-t)) (τ (i₁ j)) q) :=
  h.subband hξ _ (fun _ => KRel.contDiffOn_endBlend (hτ _).flip (hτ _))
    (fun _ _ hq => KRel.fderivWithin_endBlend_pos hδ hδ' (hτ _).flip (hτ _) hq)
    (fun _ _ hq => KRel.endBlend_mem hδ hδ' (hτ _).flip (hτ _) hq)
    fun j _ _ hii _ ht => KRel.endBlend_ends hξ hξ' hδ hδ' (hi j) hii ht

/-- A relative framed link is a relative framed link for the reparametrised framed points. -/
theorem Directed.IsRelLink.reparam {L : Set W} (h : Directed.IsRelLink I N ξ L)
    (hξ : IsFramedPoints I N ξ)
    (hτ : ∀ i, KRel.IsEndReparam (τ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) : Directed.IsRelLink I N ξ' L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := h
  choose i₀ i₁ hi using hp.2.2.2.2.2.2.2.1
  exact ⟨n, m, b, _, hp.reparam hξ hτ hξ' one_half_pos le_rfl hi,
    by rw [arcSet_endBlend a hτ one_half_pos le_rfl]⟩

/-- An isotopy of bands is an isotopy of bands for the reparametrised framed points. -/
theorem Directed.RelBandIsotopic.reparam {L L' : Set W} (h : Directed.RelBandIsotopic I N ξ L L')
    (hξ : IsFramedPoints I N ξ) (hτ : ∀ i, KRel.IsEndReparam (τ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) :
    Directed.RelBandIsotopic I N ξ' L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  choose i₀ i₁ hi using (hp 0 h0).2.2.2.2.2.2.2.1
  -- the framed points at the two ends of a rectangle do not change along the isotopy
  have hcont : ∀ j (s : ℝ), s ∈ Icc (0 : ℝ) 1 → Continuous fun u : ℝ => a u j (s, 0) :=
    fun j s hs => (ha j).continuousOn.comp_continuous (f := fun u : ℝ => (u, s, (0 : ℝ)))
      (by fun_prop) fun u => ⟨mem_univ _, hs, h00⟩
  have hconst : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      a u j (0, t) = ξ (i₀ j) (-t) ∧ a u j (1, t) = ξ (i₁ j) t := by
    intro u hu j
    obtain ⟨i, i', hii⟩ := (hp u hu).2.2.2.2.2.2.2.1 j
    have hT : IsDiscrete (range fun i : Fin k => ξ i 0) := (finite_range _).isDiscrete
    have c0 : a u j (0, 0) = a 0 j (0, 0) :=
      isPreconnected_Icc.constant_of_mapsTo hT (hcont j 0 h0).continuousOn
        (fun v hv => by
          obtain ⟨l, l', hl⟩ := (hp v hv).2.2.2.2.2.2.2.1 j
          exact ⟨l, ((hl 0 h00).1.trans (by rw [neg_zero])).symm⟩) hu h0
    have c1 : a u j (1, 0) = a 0 j (1, 0) :=
      isPreconnected_Icc.constant_of_mapsTo hT
        (hcont j 1 (right_mem_Icc.2 zero_le_one)).continuousOn
        (fun v hv => by
          obtain ⟨l, l', hl⟩ := (hp v hv).2.2.2.2.2.2.2.1 j
          exact ⟨l', (hl 0 h00).2.symm⟩) hu h0
    have e0 : i = i₀ j := (hξ.2.2.1 i (i₀ j) (-0) (by simp) (-0) (by simp)
      (by rw [← (hii 0 h00).1, c0, (hi j 0 h00).1])).1
    have e1 : i' = i₁ j :=
      (hξ.2.2.1 i' (i₁ j) 0 h00 0 h00 (by rw [← (hii 0 h00).2, c1, (hi j 0 h00).2])).1
    subst e0 e1
    exact hii
  have key := relBandIsotopic_subband (ξ' := ξ') hb ha hp hξ
    (fun _ j => KRel.endBlend (1 / 2) (fun t => -τ (i₀ j) (-t)) (τ (i₁ j)))
    (fun _ => (KRel.contDiffOn_endBlend (hτ _).flip (hτ _)).comp contDiff_snd.contDiffOn
      fun _ hq => hq.2)
    (fun _ _ _ _ hq => KRel.fderivWithin_endBlend_pos one_half_pos le_rfl (hτ _).flip (hτ _) hq)
    (fun _ _ _ hq => KRel.endBlend_mem one_half_pos le_rfl (hτ _).flip (hτ _) hq)
    fun u hu j _ _ hii _ ht =>
      KRel.endBlend_ends hξ hξ' one_half_pos le_rfl (hconst u hu j) hii ht
  rwa [arcSet_endBlend _ hτ one_half_pos le_rfl, arcSet_endBlend _ hτ one_half_pos le_rfl]
    at key

omit [T2Space W] in
/-- The image of the standard ball under an oriented coordinate ball in the interior of a
region misses the boundary of the region. -/
theorem IsOrientedBall.notMem_regionBoundary {o : Manifold.Orientation I W}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) : φ p ∉ regionBoundary I N :=
  (mem_diff_regionBoundary_iff.2 ⟨hφN (mem_image_of_mem φ hp),
    isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint⟩).2

/-- A piece cut across a rectangle of a relative framed link off the boundary of the region
keeps a positive depth `δ₀` from the two ends of the rectangle: it is a piece cut across every
family of rectangles which agrees with the given one at the depths from `δ₀` on. -/
theorem IsArcCrossStrip.exists_depth {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I N ξ b a) {φ : EuclideanSpace ℝ (Fin 3) → W}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsArcCrossStrip a φ σ)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, φ (σ (t, 0)) ∉ regionBoundary I N) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, ∀ a' : Fin m → ℝ × ℝ → W,
      (∀ j s, δ ≤ s → s ≤ 1 - δ → ∀ t, a' j (s, t) = a j (s, t)) → IsArcCrossStrip a' φ σ := by
  obtain ⟨j, t₀, c, e, hc, he, H⟩ := h
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have hstrict : ∀ t ∈ Icc (-3 : ℝ) 3, 0 < t₀ + c * t ∧ t₀ + c * t < 1 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := H t ht 0 h00
    have hmem : ((t₀ + c * t, e * 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨h1, h2⟩, by simp⟩
    have hnb : ¬(t₀ + c * t = 0 ∨ t₀ + c * t = 1) := fun hor =>
      hσ t ht (h3 ▸ (hp.2.2.2.2.2.2.1 j _ hmem).2.2 hor)
    exact ⟨lt_of_le_of_ne h1 fun h => hnb (Or.inl h.symm),
      lt_of_le_of_ne h2 fun h => hnb (Or.inr h)⟩
  obtain ⟨ha1, ha2⟩ := hstrict (-3) ⟨le_rfl, by norm_num⟩
  obtain ⟨hb1, hb2⟩ := hstrict 3 ⟨by norm_num, le_rfl⟩
  refine ⟨min (min (t₀ + c * (-3)) (t₀ + c * 3)) (min (1 - (t₀ + c * (-3))) (1 - (t₀ + c * 3))),
    lt_min (lt_min ha1 hb1) (lt_min (by linarith) (by linarith)),
    fun δ hδ a' ha' => ⟨j, t₀, c, e, hc, he, fun t ht s hs => ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := H t ht s hs
  have hδ1 : δ ≤ t₀ + c * (-3) := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ t₀ + c * 3 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ 1 - (t₀ + c * (-3)) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 - (t₀ + c * 3) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrange : δ ≤ t₀ + c * t ∧ t₀ + c * t ≤ 1 - δ := by
    rcases le_total 0 c with hc0 | hc0
    · have e1 := mul_nonneg hc0 (by linarith [ht.1] : (0 : ℝ) ≤ t + 3)
      have e2 := mul_nonneg hc0 (by linarith [ht.2] : (0 : ℝ) ≤ 3 - t)
      constructor <;> linarith
    · have e1 := mul_nonneg_of_nonpos_of_nonpos hc0 (by linarith [ht.2] : t - 3 ≤ 0)
      have e2 := mul_nonneg_of_nonpos_of_nonpos hc0 (by linarith [ht.1] : -3 - t ≤ 0)
      constructor <;> linarith
  exact ⟨h1, h2, (ha' j _ hrange.1 hrange.2 _).trans h3⟩

/-- A skein triple of relative framed links is a skein triple for the reparametrised framed
points: the rectangles are changed at depths below those of the pieces of the crossing. -/
theorem Directed.IsRelSkeinTriple.reparam {o : Manifold.Orientation I W} {Lp L0 Li : Set W}
    (h : Directed.IsRelSkeinTriple o N ξ Lp L0 Li) (hξ : IsFramedPoints I N ξ)
    (hτ : ∀ i, KRel.IsEndReparam (τ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (τ i t)) :
    Directed.IsRelSkeinTriple o N ξ' Lp L0 Li := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, hp, hL, hs1, hs2⟩, hrest⟩ := h
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have hD : ∀ {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ q ∈ standardBall) →
      IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, ∀ a' : Fin m → ℝ × ℝ → W,
        (∀ j s, δ ≤ s → s ≤ 1 - δ → ∀ t, a' j (s, t) = a j (s, t)) →
        IsCrossStrip b φ σ ∨ IsArcCrossStrip a' φ σ := by
    intro σ hσ hs
    rcases hs with hs | hs
    · exact ⟨1, one_pos, fun _ _ _ _ => Or.inl hs⟩
    · obtain ⟨δ₀, hδ₀, H⟩ := hs.exists_depth hp fun t ht =>
        hφ.notMem_regionBoundary hφN (hσ _ ⟨ht, h00⟩)
      exact ⟨δ₀, hδ₀, fun δ hδ a' ha' => Or.inr (H δ hδ a' ha')⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := hD (fun q hq => overStrip_mem_standardBall hq) hs1
  obtain ⟨δ₂, hδ₂, H₂⟩ := hD (fun q hq => underStrip_mem_standardBall hq) hs2
  choose i₀ i₁ hii using hp.2.2.2.2.2.2.2.1
  have hδ : 0 < min (1 / 2) (min δ₁ δ₂) := lt_min one_half_pos (lt_min hδ₁ hδ₂)
  have hδ' : min (1 / 2) (min δ₁ δ₂) ≤ 1 / 2 := min_le_left _ _
  have hagree : ∀ j s, min (1 / 2) (min δ₁ δ₂) ≤ s → s ≤ 1 - min (1 / 2) (min δ₁ δ₂) → ∀ t,
      a j (s, KRel.endBlend (min (1 / 2) (min δ₁ δ₂)) (fun t => -τ (i₀ j) (-t)) (τ (i₁ j))
        (s, t)) = a j (s, t) :=
    fun j s hs hs' t => by rw [KRel.endBlend_of_mem hδ hs hs']
  exact ⟨h0.reparam hξ hτ hξ', hi.reparam hξ hτ hξ', φ, hφ, hφN,
    ⟨n, m, b, _, hp.reparam hξ hτ hξ' hδ hδ' hii, by rw [arcSet_endBlend a hτ hδ hδ']; exact hL,
      H₁ _ ((min_le_right _ _).trans (min_le_left _ _)) _ hagree,
      H₂ _ ((min_le_right _ _).trans (min_le_right _ _)) _ hagree⟩, hrest⟩

end Reparam

end Skein
