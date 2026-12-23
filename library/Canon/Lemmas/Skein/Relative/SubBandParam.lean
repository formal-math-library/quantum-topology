/-
Sub-band reparametrisations of the rectangles of a relative framed link, and the equivalences of
relative skein modules which take a link to its sub-bands.
-/
import Canon.Lemmas.Skein.Relative.SubBand
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.Rails.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sub-band reparametrisations

The rectangles of a parametrised relative framed link with the framed points `ξ` can be cut down
crosswise to sub-bands which end on sub-arcs `ξ'` of the framed points.  This file names the
functions `ν j` which do this, the rectangles they cut out, and the property of two systems of
framed points that their relative skein modules are identified by taking each link to its
sub-bands.

## Main definitions

* `Skein.IsSubBandParam ξ ξ' a ν`: the functions `ν j` reparametrise the rectangles `a` onto
  sub-bands ending on the framed points `ξ'`; these are the hypotheses of
  `Skein.IsRelLinkParam.subband`.
* `Skein.subRect a ν`: the sub-bands `(s, t) ↦ a j (s, ν j (s, t))`.
* `Skein.SubBandEquivalent I o ξ ξ' R A`: a linear equivalence of the relative skein modules of
  `ξ` and `ξ'` takes the class of every parametrised link to the class of each of its sub-bands.

## Main results

* `Skein.IsSubBandParam.isRelLinkParam`: the sub-bands parametrise a relative framed link with
  the framed points `ξ'`.
* `Skein.IsRelFamily.end_eq`: the ends of a rectangle do not change along a family of relative
  framed links.
* `Skein.IsSubBandParam.comp`: sub-bands of sub-bands.
* `Skein.IsRelLinkParam.exists_isSubBandParam`: when the framed points `ξ'` are sub-arcs of the
  framed points `ξ`, every parametrised link has a sub-band reparametrisation onto `ξ'`; it
  keeps the centre lines when the sub-arcs keep the centres, and sweeps out the same set when
  the sub-arcs are the whole arcs.
* `Skein.IsSubBandParam.relBandIsotopic`, `Skein.IsSubBandParam.relBandIsotopic_of_isRelFamily`:
  the sub-bands of one link for two reparametrisations, and the sub-bands of the two ends of a
  family of links, are joined by an isotopy of bands.
* `Skein.SubBandEquivalent.exists_isRelFramingOf`: an equivalence which takes links to their
  sub-bands takes framings of a system of curves to framings of the same system.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ}

/-- The functions `ν j` reparametrise the rectangles `a` onto sub-bands which end on the framed
points `ξ'`, sub-arcs of the framed points `ξ`: the hypotheses of `IsRelLinkParam.subband`. -/
structure IsSubBandParam (ξ ξ' : Fin k → ℝ → W) (a : Fin m → ℝ × ℝ → W)
    (ν : Fin m → ℝ × ℝ → ℝ) : Prop where
  /-- Each `ν j` is smooth on the rectangle `[0, 1] × [-1, 1]`. -/
  contDiffOn : ∀ j, ContDiffOn ℝ ∞ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- Each `ν j` increases in the second variable. -/
  deriv_pos : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    0 < fderivWithin ℝ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1)
  /-- Each `ν j` has its values in `[-1, 1]`. -/
  mem : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ν j q ∈ Icc (-1 : ℝ) 1
  /-- The framed points `ξ'` parametrise the ends of the sub-bands. -/
  ends : ∀ j i i', (∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) = ξ i (-t) ∧ a j (1, t) = ξ i' t) →
    ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i (-t) = ξ i (-(ν j (0, t))) ∧ ξ' i' t = ξ i' (ν j (1, t))

/-- The sub-bands of the rectangles `a` cut out by `ν`. -/
def subRect (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ) : Fin m → ℝ × ℝ → W :=
  fun j q => a j (q.1, ν j q)

/-- The sub-bands of a parametrised relative framed link with the framed points `ξ`, cut out by
a sub-band reparametrisation onto the framed points `ξ'`, parametrise a relative framed link
with the framed points `ξ'`. -/
theorem IsSubBandParam.isRelLinkParam {ξ ξ' : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {ν : Fin m → ℝ × ℝ → ℝ} (hν : IsSubBandParam ξ ξ' a ν)
    (hp : IsRelLinkParam I univ ξ b a) (hξ : IsFramedPoints I univ ξ) :
    IsRelLinkParam I univ ξ' b (subRect a ν) :=
  hp.subband hξ ν hν.contDiffOn hν.deriv_pos hν.mem hν.ends

/-- **The ends of a rectangle do not change along a family.**  If at one time of a family of
relative framed links the rectangle `j` runs from the framed point `ξ i` to the framed point
`ξ i'`, then it does so at all times. -/
theorem IsRelFamily.end_eq {ξ : Fin k → ℝ → W} {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a) (hξ : IsFramedPoints I univ ξ)
    {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) {j : Fin m} {i i' : Fin k}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, a u j (0, t) = ξ i (-t) ∧ a u j (1, t) = ξ i' t) :
    ∀ t ∈ Icc (-1 : ℝ) 1, a u' j (0, t) = ξ i (-t) ∧ a u' j (1, t) = ξ i' t := by
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0 := hba.endGerm_zero_eq hξ hu hu' (j := j) (e := false) (i := i) fun t ht => by
    rw [endGerm_false, (h (-t) (hneg t ht)).1, neg_neg]
  have h1 := hba.endGerm_zero_eq hξ hu hu' (j := j) (e := true) (i := i') fun t ht => by
    rw [endGerm_true, sub_zero]
    exact (h t ht).2
  intro t ht
  refine ⟨?_, ?_⟩
  · have h2 := h0 (-t) (hneg t ht)
    rwa [endGerm_false, neg_neg] at h2
  · have h2 := h1 t ht
    rwa [endGerm_true, sub_zero] at h2

omit [TopologicalSpace W] [T2Space W] in
/-- **Sub-bands of sub-bands.**  A sub-band reparametrisation of the rectangles `a` onto the
framed points `ξ'`, followed by one of the sub-bands onto the framed points `ξ''`, is a sub-band
reparametrisation of the rectangles `a` onto `ξ''`. -/
theorem IsSubBandParam.comp {ξ ξ' ξ'' : Fin k → ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {ν ν' : Fin m → ℝ × ℝ → ℝ} (hν : IsSubBandParam ξ ξ' a ν)
    (hν' : IsSubBandParam ξ' ξ'' (subRect a ν) ν') :
    IsSubBandParam ξ ξ'' a fun j q => ν j (q.1, ν' j q) := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : ∀ j, MapsTo (fun q : ℝ × ℝ => ((q.1, ν' j q) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun j q hq => ⟨hq.1, hν'.mem j q hq⟩
  have hρ : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((q.1, ν' j q) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun j => contDiff_fst.contDiffOn.prodMk (hν'.contDiffOn j)
  have m0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have m1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  refine ⟨fun j => (hν.contDiffOn j).comp (hρ j) (hmaps j), fun j q hq => ?_,
    fun j q hq => hν.mem j _ (hmaps j hq), fun j i i' hii t ht => ?_⟩
  · have hg : DifferentiableWithinAt ℝ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (q.1, ν' j q) :=
      (hν.contDiffOn j).differentiableOn (by simp) _ (hmaps j hq)
    have hν'd : DifferentiableWithinAt ℝ (ν' j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      (hν'.contDiffOn j).differentiableOn (by simp) q hq
    have hf : HasFDerivWithinAt (fun q : ℝ × ℝ => ((q.1, ν' j q) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (fderivWithin ℝ (ν' j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      hasFDerivWithinAt_fst.prodMk hν'd.hasFDerivWithinAt
    have hc := hg.hasFDerivWithinAt.comp q hf (hmaps j)
    have he : ((0 : ℝ), fderivWithin ℝ (ν' j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1)) =
        fderivWithin ℝ (ν' j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1) •
          ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    change 0 < fderivWithin ℝ (ν j ∘ fun q : ℝ × ℝ => ((q.1, ν' j q) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1)
    rw [hc.fderivWithin (hD q hq), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', he, map_smul, smul_eq_mul]
    exact mul_pos (hν'.deriv_pos j q hq) (hν.deriv_pos j _ (hmaps j hq))
  · -- the ends of the sub-bands cut out by `ν` lie on `ξ'`
    have hii' : ∀ t ∈ Icc (-1 : ℝ) 1,
        subRect a ν j (0, t) = ξ' i (-t) ∧ subRect a ν j (1, t) = ξ' i' t := fun t ht =>
      ⟨by rw [(hν.ends j i i' hii t ht).1]; exact (hii _ (hν.mem j _ (m0 t ht))).1,
        by rw [(hν.ends j i i' hii t ht).2]; exact (hii _ (hν.mem j _ (m1 t ht))).2⟩
    have h1 := hν'.ends j i i' hii' t ht
    have h2 := hν.ends j i i' hii (ν' j (0, t)) (hν'.mem j _ (m0 t ht))
    have h3 := hν.ends j i i' hii (ν' j (1, t)) (hν'.mem j _ (m1 t ht))
    exact ⟨h1.1.trans h2.1, h1.2.trans h3.2⟩

/-- The function `t ↦ -φ (-t)`: a reparametrisation onto a sub-arc, read against the direction
of the arc. -/
theorem IsSubArcParam.neg_comp_neg {φ : ℝ → ℝ} (h : IsSubArcParam φ) :
    IsSubArcParam fun t => -φ (-t) := by
  obtain ⟨hs, hd, hm⟩ := h
  have hneg : MapsTo (fun t : ℝ => -t) (Icc (-1 : ℝ) 1) (Icc (-1) 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨(hs.comp contDiff_neg.contDiffOn hneg).neg, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : HasDerivWithinAt φ (derivWithin φ (Icc (-1) 1) (-t)) (Icc (-1) 1) (-t) :=
      (hs.differentiableOn (by simp) _ (hneg ht)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun t : ℝ => -φ (-t))
        (-(derivWithin φ (Icc (-1) 1) (-t) * -1)) (Icc (-1) 1) t :=
      (h1.comp t (hasDerivWithinAt_neg t _) hneg).neg
    rw [h2.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    simpa using hd _ (hneg ht)
  · have h3 := hm (hneg ht)
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩

/-- The straight-line blend `(s, t) ↦ (1 - s) ψ₀ t + s ψ₁ t` of two reparametrisations onto
sub-arcs is smooth on the rectangle `[0, 1] × [-1, 1]`. -/
private theorem contDiffOn_subBlend {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : IsSubArcParam ψ₀)
    (h₁ : IsSubArcParam ψ₁) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (1 - q.1) * ψ₀ q.2 + q.1 * ψ₁ q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  have hsnd : MapsTo (fun q : ℝ × ℝ => q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (-1) 1) :=
    fun q hq => hq.2
  have e₀ := h₀.1.comp contDiff_snd.contDiffOn hsnd
  have e₁ := h₁.1.comp contDiff_snd.contDiffOn hsnd
  exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul e₀).add (contDiff_fst.contDiffOn.mul e₁)

/-- The straight-line blend of two reparametrisations onto sub-arcs has its values in
`[-1, 1]`. -/
private theorem subBlend_mem {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : IsSubArcParam ψ₀) (h₁ : IsSubArcParam ψ₁)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (1 - q.1) * ψ₀ q.2 + q.1 * ψ₁ q.2 ∈ Icc (-1 : ℝ) 1 := by
  have e₀ := h₀.2.2 hq.2
  have e₁ := h₁.2.2 hq.2
  have hs0 : 0 ≤ q.1 := hq.1.1
  have hs1 : 0 ≤ 1 - q.1 := sub_nonneg.2 hq.1.2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e₀.1 hs1, mul_le_mul_of_nonneg_left e₁.1 hs0]
  · nlinarith [mul_le_mul_of_nonneg_left e₀.2 hs1, mul_le_mul_of_nonneg_left e₁.2 hs0]

/-- The straight-line blend of two reparametrisations onto sub-arcs increases in the second
variable. -/
private theorem fderivWithin_subBlend_pos {ψ₀ ψ₁ : ℝ → ℝ} (h₀ : IsSubArcParam ψ₀)
    (h₁ : IsSubArcParam ψ₁) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < fderivWithin ℝ (fun q : ℝ × ℝ => (1 - q.1) * ψ₀ q.2 + q.1 * ψ₁ q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q (0, 1) := by
  obtain ⟨s, t⟩ := q
  have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
  have ht : t ∈ Icc (-1 : ℝ) 1 := hq.2
  have d₀ : HasDerivWithinAt ψ₀ (derivWithin ψ₀ (Icc (-1) 1) t) (Icc (-1) 1) t :=
    (h₀.1.differentiableOn (by simp) t ht).hasDerivWithinAt
  have d₁ : HasDerivWithinAt ψ₁ (derivWithin ψ₁ (Icc (-1) 1) t) (Icc (-1) 1) t :=
    (h₁.1.differentiableOn (by simp) t ht).hasDerivWithinAt
  have e1 := KRel.hasDerivWithinAt_snd_of_rect hs
    ((contDiffOn_subBlend h₀ h₁).differentiableOn (by simp) (s, t) hq)
  have e2 : HasDerivWithinAt (fun t => (1 - s) * ψ₀ t + s * ψ₁ t)
      ((1 - s) * derivWithin ψ₀ (Icc (-1) 1) t + s * derivWithin ψ₁ (Icc (-1) 1) t)
      (Icc (-1) 1) t := (d₀.const_mul (1 - s)).add (d₁.const_mul s)
  rw [(uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ e1 e2]
  have p₀ := h₀.2.1 t ht
  have p₁ := h₁.2.1 t ht
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    simpa using p₀
  · have h3 : 0 ≤ (1 - s) * derivWithin ψ₀ (Icc (-1) 1) t :=
      mul_nonneg (sub_nonneg.2 hs.2) p₀.le
    have h4 : 0 < s * derivWithin ψ₁ (Icc (-1) 1) t := mul_pos h p₁
    linarith

/-- **Sub-band reparametrisations exist.**  Let the framed points `ξ'` be sub-arcs of the
framed points `ξ`, run through by the functions `φ i`.  Then the rectangles of every parametrised
relative framed link with the framed points `ξ` have a sub-band reparametrisation onto `ξ'`: on
a rectangle which runs from `ξ i₀` to `ξ i₁` it is the straight-line blend
`(s, t) ↦ (1 - s) (-φ i₀ (-t)) + s φ i₁ t`.  It keeps the centre lines of the rectangles when
the sub-arcs keep the centres, and the sub-bands sweep out the same set as the rectangles when
the sub-arcs are the whole arcs. -/
theorem IsRelLinkParam.exists_isSubBandParam {ξ ξ' : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a) (hξ : IsFramedPoints I univ ξ)
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsSubArcParam (φ i))
    (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (φ i t)) :
    ∃ ν : Fin m → ℝ × ℝ → ℝ, IsSubBandParam ξ ξ' a ν ∧
      ((∀ i, φ i 0 = 0) → ∀ j s, ν j (s, 0) = 0) ∧
      ((∀ i, φ i (-1) = -1 ∧ φ i 1 = 1) → arcSet (subRect a ν) = arcSet a) := by
  choose i₀ i₁ hi using hp.2.2.2.2.2.2.2.1
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hψ : ∀ j, IsSubArcParam fun t => -φ (i₀ j) (-t) := fun j => (hφ _).neg_comp_neg
  have hsm : ∀ j, ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ => (1 - q.1) * -φ (i₀ j) (-q.2) + q.1 * φ (i₁ j) q.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j => contDiffOn_subBlend (hψ j) (hφ _)
  have hmem : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (1 - q.1) * -φ (i₀ j) (-q.2) + q.1 * φ (i₁ j) q.2 ∈ Icc (-1 : ℝ) 1 :=
    fun j q hq => subBlend_mem (hψ j) (hφ _) hq
  refine ⟨fun j q => (1 - q.1) * -φ (i₀ j) (-q.2) + q.1 * φ (i₁ j) q.2,
    ⟨hsm, fun j q hq => fderivWithin_subBlend_pos (hψ j) (hφ _) hq, hmem,
      fun j i i' hii t ht => ?_⟩, fun h0 j s => ?_, fun he => ?_⟩
  · have e0 : i = i₀ j := (hξ.2.2.1 i (i₀ j) 0 h00 0 h00 (by
      rw [← neg_zero, ← (hii 0 h00).1, (hi j 0 h00).1])).1
    have e1 : i' = i₁ j := (hξ.2.2.1 i' (i₁ j) 0 h00 0 h00 (by
      rw [← (hii 0 h00).2, (hi j 0 h00).2])).1
    subst e0 e1
    constructor
    · rw [hξ' _ (-t) (hneg t ht)]
      simp
    · rw [hξ' _ t ht]
      simp
  · simp [h0]
  · refine arcSet_subband (fun j => (hsm j).continuousOn) hmem fun j s _ => ⟨?_, ?_⟩
    · simp only [neg_neg, (he _).1, (he _).2]
      ring
    · simp only [(he _).1, (he _).2]
      ring

/-- **Sub-bands of the two ends of a family are isotopic.**  Let `(b, a)` be a family of
relative framed links with the framed points `ξ`.  Then the sub-bands of its link at time `0`,
for one sub-band reparametrisation onto the framed points `ξ'`, and the sub-bands of its link at
time `1`, for another, are joined by an isotopy of bands with the framed points `ξ'`: along the
family one passes from the first reparametrisation to the second by a convex combination. -/
theorem IsSubBandParam.relBandIsotopic_of_isRelFamily {ξ ξ' : Fin k → ℝ → W}
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hξ : IsFramedPoints I univ ξ) {ν ν' : Fin m → ℝ × ℝ → ℝ}
    (hν : IsSubBandParam ξ ξ' (a 0) ν) (hν' : IsSubBandParam ξ ξ' (a 1) ν') :
    Directed.RelBandIsotopic I univ ξ' (bandSet (b 0) ∪ arcSet (subRect (a 0) ν))
      (bandSet (b 1) ∪ arcSet (subRect (a 1) ν')) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have m0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have m1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  have key := relBandIsotopic_subband (ξ' := ξ') hba.1 hba.2.1 hba.2.2 hξ
    (fun u j q => (1 - Real.smoothTransition u) * ν j q + Real.smoothTransition u * ν' j q)
    (fun j => ?_) (fun u _ j q hq => ?_) (fun u j q hq => ?_) fun u hu j i i' hii t ht => ?_
  · simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul,
      zero_mul, add_zero, sub_self, zero_add] at key
    exact key
  · have hsnd : MapsTo (fun q : ℝ × ℝ × ℝ => q.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      fun q hq => hq.2
    have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hρ).contDiffOn.mul
      ((hν.contDiffOn j).comp contDiff_snd.contDiffOn hsnd)).add
      (hρ.contDiffOn.mul ((hν'.contDiffOn j).comp contDiff_snd.contDiffOn hsnd))
  · have d : HasFDerivWithinAt (ν j) (fderivWithin ℝ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      ((hν.contDiffOn j).differentiableOn (by simp) q hq).hasFDerivWithinAt
    have d' : HasFDerivWithinAt (ν' j)
        (fderivWithin ℝ (ν' j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      ((hν'.contDiffOn j).differentiableOn (by simp) q hq).hasFDerivWithinAt
    have e : HasFDerivWithinAt
        (fun q => (1 - Real.smoothTransition u) * ν j q + Real.smoothTransition u * ν' j q)
        ((1 - Real.smoothTransition u) • fderivWithin ℝ (ν j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q +
          Real.smoothTransition u • fderivWithin ℝ (ν' j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      (d.const_mul (1 - Real.smoothTransition u)).add (d'.const_mul (Real.smoothTransition u))
    rw [e.fderivWithin (hD q hq)]
    have p := hν.deriv_pos j q hq
    have p' := hν'.deriv_pos j q hq
    have r0 := Real.smoothTransition.nonneg u
    have r1 := Real.smoothTransition.le_one u
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases r0.eq_or_lt with h | h
    · rw [← h]
      simpa using p
    · have h3 := mul_nonneg (sub_nonneg.2 r1) p.le
      have h4 := mul_pos h p'
      linarith
  · have e := hν.mem j q hq
    have e' := hν'.mem j q hq
    have r0 := Real.smoothTransition.nonneg u
    have r1 : 0 ≤ 1 - Real.smoothTransition u := sub_nonneg.2 (Real.smoothTransition.le_one u)
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left e.1 r1, mul_le_mul_of_nonneg_left e'.1 r0]
    · nlinarith [mul_le_mul_of_nonneg_left e.2 r1, mul_le_mul_of_nonneg_left e'.2 r0]
  · -- the two reparametrisations agree on the ends, where both parametrise `ξ'`
    have A := hν.ends j i i' (hba.end_eq hξ hu h0 hii) t ht
    have B := hν'.ends j i i' (hba.end_eq hξ hu h1 hii) t ht
    have c0 : ν j (0, t) = ν' j (0, t) := neg_injective
      (hξ.2.2.1 i i _ (hneg _ (hν.mem j _ (m0 t ht))) _ (hneg _ (hν'.mem j _ (m0 t ht)))
        (A.1.symm.trans B.1)).2
    have c1 : ν j (1, t) = ν' j (1, t) :=
      (hξ.2.2.1 i' i' _ (hν.mem j _ (m1 t ht)) _ (hν'.mem j _ (m1 t ht))
        (A.2.symm.trans B.2)).2
    have e0 : (1 - Real.smoothTransition u) * ν j (0, t) +
        Real.smoothTransition u * ν' j (0, t) = ν j (0, t) := by
      rw [← c0]
      ring
    have e1 : (1 - Real.smoothTransition u) * ν j (1, t) +
        Real.smoothTransition u * ν' j (1, t) = ν j (1, t) := by
      rw [← c1]
      ring
    rw [e0, e1]
    exact A

/-- **Two sub-band reparametrisations give isotopic links.**  The sub-bands of a parametrised
relative framed link for two sub-band reparametrisations onto the same framed points `ξ'` are
joined by an isotopy of bands with the framed points `ξ'`. -/
theorem IsSubBandParam.relBandIsotopic {ξ ξ' : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {ν ν' : Fin m → ℝ × ℝ → ℝ} (hν : IsSubBandParam ξ ξ' a ν)
    (hν' : IsSubBandParam ξ ξ' a ν') (hp : IsRelLinkParam I univ ξ b a)
    (hξ : IsFramedPoints I univ ξ) :
    Directed.RelBandIsotopic I univ ξ' (bandSet b ∪ arcSet (subRect a ν))
      (bandSet b ∪ arcSet (subRect a ν')) :=
  IsSubBandParam.relBandIsotopic_of_isRelFamily hp.isRelFamily_const hξ hν hν'

variable (I) in
/-- The relative skein modules of the framed points `ξ` and of their sub-arcs `ξ'` are
identified by a linear equivalence which takes the class of a parametrised relative framed link
to the class of each of its sub-bands ending on `ξ'`. -/
def SubBandEquivalent (o : Manifold.Orientation I W) (ξ ξ' : Fin k → ℝ → W) (R : Type*)
    [CommRing R] (A : Rˣ) : Prop :=
  ∃ e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A,
    ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ),
      IsRelLinkParam I univ ξ b a → IsSubBandParam ξ ξ' a ν →
      e (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
        Directed.RelSkeinModule.mk o univ ξ' R A (bandSet b ∪ arcSet (subRect a ν))

/-- **Sub-band equivalences respect framings.**  Let the framed points `ξ'` be sub-arcs of the
framed points `ξ` about the same centres, and let the linear equivalence `e` of the relative
skein modules take the class of every parametrised link to the class of each of its sub-bands.
Then `e` takes the class of a framing of the system of curves `K` with the framed points `ξ` to
the class of a framing of `K` with the framed points `ξ'`. -/
theorem SubBandEquivalent.exists_isRelFramingOf {o : Manifold.Orientation I W}
    {ξ ξ' : Fin k → ℝ → W} {R : Type*} [CommRing R] {A : Rˣ}
    (hξ : IsFramedPoints I univ ξ) {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsSubArcParam (φ i))
    (hφ0 : ∀ i, φ i 0 = 0) (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (φ i t))
    {e : Directed.RelSkeinModule o univ ξ R A ≃ₗ[R] Directed.RelSkeinModule o univ ξ' R A}
    (he : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (ν : Fin m → ℝ × ℝ → ℝ),
      IsRelLinkParam I univ ξ b a → IsSubBandParam ξ ξ' a ν →
      e (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
        Directed.RelSkeinModule.mk o univ ξ' R A (bandSet b ∪ arcSet (subRect a ν)))
    {L K : Set W} (hL : Directed.IsRelFramingOf I univ ξ L K) :
    ∃ L', Directed.IsRelFramingOf I univ ξ' L' K ∧
      e (Directed.RelSkeinModule.mk o univ ξ R A L) =
        Directed.RelSkeinModule.mk o univ ξ' R A L' := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := hL
  obtain ⟨ν, hν, hc, -⟩ := hp.exists_isSubBandParam hξ hφ hξ'
  refine ⟨bandSet b ∪ arcSet (subRect a ν),
    ⟨⟨n, m, b, subRect a ν, hν.isRelLinkParam hp hξ, rfl⟩,
      n, m, b, subRect a ν, hν.isRelLinkParam hp hξ, rfl, ?_⟩, he n m b a ν hp hν⟩
  simp only [subRect, hc hφ0]

end Skein
