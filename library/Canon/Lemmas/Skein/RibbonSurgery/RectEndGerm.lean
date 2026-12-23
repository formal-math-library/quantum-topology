/-
Changes of parameters of a rectangle with a prescribed germ at an end.
-/
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.RectInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of parameters with a prescribed germ at an end

Let `ψ` be an embedding of the rectangle `[0, 1] × [-1, 1]` into itself that carries the end
`x = 0` into itself and the long sides into the long sides, for example the parameters, in a band
with ends, of a standard ribbon at one of its ends.  A change of parameters of the rectangle
agrees, at a constant speed, with `ψ` on a prescribed part of it and is the identity away from
the image of `ψ` and from the end.  So a band may be read so that it runs along a standard ribbon
with the standard transversals.

## Main statements

* `Skein.RibbonSurgery.exists_isRectReparam_blend`: the germ at the end.
* `Skein.RibbonSurgery.exists_isRectReparam_endGerm`: the prescribed part.
-/

open scoped ContDiff Topology Manifold
open Set Function Filter

noncomputable section

namespace Skein

namespace RibbonSurgery

variable {ψ : ℝ × ℝ → ℝ × ℝ}

/-- The map `(x, t) ↦ (μ x, t)`. -/
def speedMap (μ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (μ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem speedMap_apply (μ : ℝ) (p : ℝ × ℝ) : speedMap μ p = (μ * p.1, p.2) := rfl

theorem mapsTo_speedMap {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    MapsTo (speedMap μ) bandRect bandRect := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  exact ⟨⟨mul_nonneg h0 hx.1, mul_le_one₀ h1 hx.1 hx.2⟩, ht⟩

/-- A map of the rectangle whose two partial derivatives are `(a, c)` and `(b, d)` has injective
derivative when the determinant is not zero. -/
theorem injective_of_det_ne_zero {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0) : Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ he
  have hxy : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hxy, map_add, map_smul, map_smul] at he
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at e1 e2
  refine Prod.ext ?_ ?_
  · exact (mul_eq_zero.1 (by linear_combination (L (0, 1)).2 * e1 - (L (0, 1)).1 * e2 :
      x * ((L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2) = 0)).resolve_right h
  · exact (mul_eq_zero.1 (by linear_combination (L (1, 0)).1 * e2 - (L (1, 0)).2 * e1 :
      y * ((L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2) = 0)).resolve_right h

/-- A smooth function on an interval with nowhere vanishing derivative and larger value at the
right end increases. -/
theorem strictMonoOn_of_deriv_ne_zero {f f' : ℝ → ℝ} {a b : ℝ} (hab : f a < f b) (hle : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hne : ∀ x ∈ Icc a b, f' x ≠ 0) : StrictMonoOn f (Icc a b) := by
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousWithinAt
  have hinj : InjOn f (Icc a b) := by
    intro x hx y hy e
    wlog hxy : x < y generalizing x y
    · rcases (not_lt.1 hxy).eq_or_lt with h | h
      · exact h.symm
      · exact (this hy hx e.symm h).symm
    obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := f') hxy
      (hc.mono (Icc_subset_Icc hx.1 hy.2)) e fun z hz =>
      (hf z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt hz.1) (hz.2.trans_le hy.2))
    exact absurd hz' (hne z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩)
  exact hc.strictMonoOn_of_injOn_Icc hle hab.le hinj

/-- A map of the rectangle into itself that fixes the sides of each coordinate, increases along
the lengthwise lines and has injective derivative is a change of parameters. -/
theorem isRectReparam_of_sides {F : ℝ × ℝ → ℝ × ℝ} {F' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hF : ContDiffOn ℝ ∞ F bandRect)
    (hd : ∀ p ∈ bandRect, HasFDerivWithinAt F (F' p) bandRect p)
    (hinj : ∀ p ∈ bandRect, Injective (F' p))
    (hpos : ∀ p ∈ bandRect, 0 < (F' p (1, 0)).1)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, (F (0, t)).1 = 0) (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, (F (1, t)).1 = 1)
    (hside : ∀ x ∈ Icc (0 : ℝ) 1, (F (x, -1)).2 = -1 ∧ (F (x, 1)).2 = 1) :
    IsRectReparam F := by
  have hmem : ∀ {x t : ℝ}, x ∈ Icc (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 → (x, t) ∈ bandRect :=
    fun hx ht => ⟨hx, ht⟩
  -- the first coordinate increases along the lengthwise lines
  have hline : ∀ t ∈ Icc (-1 : ℝ) 1, StrictMonoOn (fun x => (F (x, t)).1) (Icc 0 1) := by
    intro t ht
    refine strictMonoOn_of_deriv_ne_zero (f' := fun x => (F' (x, t) (1, 0)).1)
      (by show (F (0, t)).1 < (F (1, t)).1; rw [h0 t ht, h1 t ht]; norm_num) zero_le_one
      (fun x hx => ?_) fun x hx => (hpos _ (hmem hx ht)).ne'
    have := (hd (x, t) (hmem hx ht)).comp_hasDerivWithinAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)).hasDerivWithinAt fun y hy => hmem hy ht
    exact hasFDerivAt_fst.comp_hasDerivWithinAt x this
  let Θ : ℝ × ℝ → ℝ × ℝ := fun p => ((F p).1, p.2)
  have hΘ : ContDiffOn ℝ ∞ Θ bandRect := hF.fst.prodMk contDiffOn_snd
  have hfst : ∀ p ∈ bandRect, (F p).1 ∈ Icc (0 : ℝ) 1 := fun ⟨x, t⟩ hp => by
    have hm := (hline t hp.2).monotoneOn
    have hl : (F (0, t)).1 ≤ (F (x, t)).1 := hm (left_mem_Icc.2 zero_le_one) hp.1 hp.1.1
    have hr : (F (x, t)).1 ≤ (F (1, t)).1 := hm hp.1 (right_mem_Icc.2 zero_le_one) hp.1.2
    exact ⟨(h0 t hp.2).symm.le.trans hl, hr.trans (h1 t hp.2).le⟩
  have hΘb : BijOn Θ bandRect bandRect := by
    refine ⟨fun p hp => ⟨hfst p hp, hp.2⟩, fun p hp q hq e => ?_, fun q hq => ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨x, t⟩ := p
      obtain ⟨y, s⟩ := q
      obtain rfl : t = s := e2
      exact Prod.ext ((hline t hp.2).injOn hp.1 hq.1 e1) rfl
    · have hc : ContinuousOn (fun x => (F (x, q.2)).1) (Icc 0 1) :=
        continuous_fst.comp_continuousOn (hF.continuousOn.comp (by fun_prop)
          fun x hx => hmem hx hq.2)
      obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one hc
        (show q.1 ∈ Icc (F (0, q.2)).1 (F (1, q.2)).1 by rw [h0 _ hq.2, h1 _ hq.2]; exact hq.1)
      exact ⟨(x, q.2), hmem hx hq.2, Prod.ext e rfl⟩
  have hΘd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ Θ bandRect p) := fun p hp => by
    have h : HasFDerivWithinAt Θ (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (F' p)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) bandRect p :=
      (hasFDerivAt_fst.comp_hasFDerivWithinAt p (hd p hp)).prodMk
        hasFDerivAt_snd.hasFDerivWithinAt
    rw [h.fderivWithin (uniqueDiffOn_bandRect p hp)]
    refine injective_of_det_ne_zero ?_
    simpa using (hpos p hp).ne'
  obtain ⟨Θ', hΘ', hΘ'm, hΘ'l, hΘ'r⟩ := exists_contDiffOn_rect_inverse hΘ hΘb hΘd
  -- the second coordinate, read in the first new one, increases across
  let H : ℝ × ℝ → ℝ := fun q => (F (Θ' q)).2
  have hFΘ : ∀ q ∈ bandRect, F (Θ' q) = (q.1, H q) := fun q hq => by
    have e : ((F (Θ' q)).1, (Θ' q).2) = q := hΘ'r q hq
    exact Prod.ext (congrArg Prod.fst e :) rfl
  have hΘ's : ∀ q ∈ bandRect, (Θ' q).2 = q.2 := fun q hq =>
    (congrArg Prod.snd (hΘ'r q hq) :)
  have hvert : ∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun t => H (y, t)) (Icc (-1) 1) := by
    intro y hy
    have he : ∀ s ∈ ({-1, 1} : Set ℝ), H (y, s) = s := by
      intro s hs
      have hs' : s ∈ Icc (-1 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
      have h2 := hΘ's _ (hmem hy hs')
      have h3 := hΘ'm (hmem hy hs')
      have e : Θ' (y, s) = ((Θ' (y, s)).1, s) := Prod.ext rfl h2
      simp only [H]
      rw [e]
      rcases hs with rfl | rfl
      · exact (hside _ h3.1).1
      · exact (hside _ h3.1).2
    refine strictMonoOn_of_deriv_ne_zero
      (f' := fun t => ((F' (Θ' (y, t))).comp (fderivWithin ℝ Θ' bandRect (y, t)) (0, 1)).2)
      (by rw [he _ (Or.inl rfl), he _ (Or.inr rfl)]; norm_num) (by norm_num) (fun t ht => ?_)
      fun t ht => ?_
    · have h2 : HasFDerivWithinAt (F ∘ Θ')
          ((F' (Θ' (y, t))).comp (fderivWithin ℝ Θ' bandRect (y, t))) bandRect (y, t) :=
        (hd _ (hΘ'm (hmem hy ht))).comp (y, t)
          ((hΘ' _ (hmem hy ht)).differentiableWithinAt (by simp)).hasFDerivWithinAt hΘ'm
      have h3 := h2.comp_hasDerivWithinAt t
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)).hasDerivWithinAt fun s hs => hmem hy hs
      exact hasFDerivAt_snd.comp_hasDerivWithinAt t h3
    · intro hzero
      have hI1 : Injective (fderivWithin ℝ Θ' bandRect (y, t)) :=
        injective_fderivWithin_of_leftInverse hΘ' hΘ hΘ'm hΘ'r (hmem hy ht)
      have hi : Injective ((F' (Θ' (y, t))).comp (fderivWithin ℝ Θ' bandRect (y, t))) :=
        (hinj _ (hΘ'm (hmem hy ht))).comp hI1
      have hfstz : (((F' (Θ' (y, t))).comp (fderivWithin ℝ Θ' bandRect (y, t))) (0, 1)).1 = 0 := by
        have h2 : HasFDerivWithinAt (F ∘ Θ')
            ((F' (Θ' (y, t))).comp (fderivWithin ℝ Θ' bandRect (y, t))) bandRect (y, t) :=
          (hd _ (hΘ'm (hmem hy ht))).comp (y, t)
            ((hΘ' _ (hmem hy ht)).differentiableWithinAt (by simp)).hasFDerivWithinAt hΘ'm
        have h3 : HasFDerivWithinAt (fun q : ℝ × ℝ => q.1)
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
              ((F' (Θ' (y, t))).comp (fderivWithin ℝ Θ' bandRect (y, t)))) bandRect (y, t) :=
          (hasFDerivAt_fst.comp_hasFDerivWithinAt _ h2).congr
            (fun q hq => by simp [hFΘ q hq]) (by simp [hFΘ _ (hmem hy ht)])
        have h4 := (uniqueDiffOn_bandRect _ (hmem hy ht)).eq h3 hasFDerivAt_fst.hasFDerivWithinAt
        simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h4
      have := hi ((Prod.ext hfstz hzero : _ = ((0 : ℝ), (0 : ℝ))).trans (map_zero _).symm)
      simp [Prod.ext_iff] at this
  have hsnd : ∀ q ∈ bandRect, H q ∈ Icc (-1 : ℝ) 1 := fun ⟨y, t⟩ hq => by
    have hm := (hvert y hq.1).monotoneOn
    have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have e1 : H (y, -1) = -1 := by
      have e := hΘ'm (hmem hq.1 hm1)
      simp only [H]
      rw [show Θ' (y, -1) = ((Θ' (y, -1)).1, -1) from Prod.ext rfl (hΘ's _ (hmem hq.1 hm1))]
      exact (hside _ e.1).1
    have e2 : H (y, 1) = 1 := by
      have e := hΘ'm (hmem hq.1 hp1)
      simp only [H]
      rw [show Θ' (y, 1) = ((Θ' (y, 1)).1, 1) from Prod.ext rfl (hΘ's _ (hmem hq.1 hp1))]
      exact (hside _ e.1).2
    exact ⟨e1.symm.le.trans (hm hm1 hq.2 hq.2.1), (hm hq.2 hp1 hq.2.2).trans e2.le⟩
  have hback : ∀ p ∈ bandRect, F p = ((Θ p).1, H (Θ p)) := fun p hp =>
    Prod.ext rfl (by simp only [H]; rw [hΘ'l p hp])
  refine ⟨hF, fun p hp => ?_, fun p hp q hq e => ?_, fun q hq => ?_, fun p hp => ?_,
    fun p hp => ?_, fun x hx s hs => ?_, fun x hx => ?_⟩
  · rw [hback p hp]
    exact ⟨hfst p hp, hsnd _ (hΘb.mapsTo hp)⟩
  · rw [hback p hp, hback q hq] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine hΘb.injOn hp hq (Prod.ext e1 ?_)
    have hp' := hΘb.mapsTo hp
    have hq' := hΘb.mapsTo hq
    have e3 : H ((Θ p).1, (Θ p).2) = H ((Θ p).1, (Θ q).2) := by
      rw [Prod.mk.eta, show ((Θ p).1, (Θ q).2) = Θ q from Prod.ext e1 rfl]
      exact e2
    exact (hvert _ hp'.1).injOn hp'.2 hq'.2 e3
  · have hc : ContinuousOn (fun t => H (q.1, t)) (Icc (-1 : ℝ) 1) :=
      continuous_snd.comp_continuousOn (hF.continuousOn.comp
        (hΘ'.continuousOn.comp (by fun_prop) fun t ht => hmem hq.1 ht)
        fun t ht => hΘ'm (hmem hq.1 ht))
    have e : H (q.1, -1) = -1 ∧ H (q.1, 1) = 1 := by
      have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      constructor
      · simp only [H]
        rw [show Θ' (q.1, -1) = ((Θ' (q.1, -1)).1, -1) from
          Prod.ext rfl (hΘ's _ (hmem hq.1 hm1))]
        exact (hside _ (hΘ'm (hmem hq.1 hm1)).1).1
      · simp only [H]
        rw [show Θ' (q.1, 1) = ((Θ' (q.1, 1)).1, 1) from Prod.ext rfl (hΘ's _ (hmem hq.1 hp1))]
        exact (hside _ (hΘ'm (hmem hq.1 hp1)).1).2
    obtain ⟨t, ht, et⟩ := intermediate_value_Icc (by norm_num) hc
      (show q.2 ∈ Icc (H (q.1, -1)) (H (q.1, 1)) by rw [e.1, e.2]; exact hq.2)
    exact ⟨Θ' (q.1, t), hΘ'm (hmem hq.1 ht), (hFΘ _ (hmem hq.1 ht)).trans (Prod.ext rfl et)⟩
  · rw [(hd p hp).fderivWithin (uniqueDiffOn_bandRect p hp)]
    exact hinj p hp
  · obtain ⟨x, t⟩ := p
    have hm := (hline t hp.2).injOn
    constructor
    · rintro (e | e)
      · exact Or.inl (hm hp.1 (left_mem_Icc.2 zero_le_one) (e.trans (h0 t hp.2).symm))
      · exact Or.inr (hm hp.1 (right_mem_Icc.2 zero_le_one) (e.trans (h1 t hp.2).symm))
    · rintro (rfl | rfl)
      · exact Or.inl (h0 t hp.2)
      · exact Or.inr (h1 t hp.2)
  · rcases hx with rfl | rfl
    · rw [h0 s hs, h0 0 (by norm_num)]
    · rw [h1 s hs, h1 0 (by norm_num)]
  · have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> norm_num
    intro s hs s' hs' hlt
    have e : (Θ (x, s)).1 = (Θ (x, s')).1 := by
      show (F (x, s)).1 = (F (x, s')).1
      rcases hx with rfl | rfl
      · rw [h0 s hs, h0 s' hs']
      · rw [h1 s hs, h1 s' hs']
    simp only [hback _ (hmem hx' hs), hback _ (hmem hx' hs')]
    rw [show Θ (x, s) = ((Θ (x, s)).1, s) from rfl, show Θ (x, s') = ((Θ (x, s)).1, s') from
      Prod.ext e.symm rfl]
    exact hvert _ (hΘb.mapsTo (hmem hx' hs)).1 hs hs' hlt

/-- The hypotheses on an embedding of the rectangle at an end: it is smooth and immersed, maps
the rectangle into itself, the end `x = 0` into itself and the long sides into themselves. -/
structure IsEndEmbedding (ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ ψ bandRect
  /-- The map goes into the rectangle. -/
  mapsTo : MapsTo ψ bandRect bandRect
  /-- The map is injective. -/
  injOn : InjOn ψ bandRect
  /-- The map is immersed. -/
  injective_fderivWithin : ∀ p ∈ bandRect, Injective (fderivWithin ℝ ψ bandRect p)
  /-- The end goes into the end. -/
  fst_zero : ∀ t ∈ Icc (-1 : ℝ) 1, (ψ (0, t)).1 = 0
  /-- The long sides go into themselves. -/
  side : ∀ x ∈ Icc (0 : ℝ) 1, (ψ (x, -1)).2 = -1 ∧ (ψ (x, 1)).2 = 1

/-- Near the end, the lengthwise derivative of the first coordinate and the transverse one of the
second are positive and the transverse derivative of the first is as small as one likes. -/
theorem IsEndEmbedding.exists_bounds (h : IsEndEmbedding ψ) :
    ∃ p₀ q₀ C : ℝ, 0 < p₀ ∧ 0 < q₀ ∧ 0 < C ∧
      (∀ p ∈ bandRect, ‖fderivWithin ℝ ψ bandRect p‖ ≤ C) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, q₀ ≤ (fderivWithin ℝ ψ bandRect (0, t) (0, 1)).2) ∧
      ∀ η, 0 < η → ∃ y ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc 0 y, ∀ t ∈ Icc (-1 : ℝ) 1,
        p₀ ≤ (fderivWithin ℝ ψ bandRect (x, t) (1, 0)).1 ∧
        q₀ ≤ (fderivWithin ℝ ψ bandRect (x, t) (0, 1)).2 ∧
        |(fderivWithin ℝ ψ bandRect (x, t) (0, 1)).1| ≤ η := by
  set B := fderivWithin ℝ ψ bandRect
  have hd : ∀ p ∈ bandRect, HasFDerivWithinAt ψ (B p) bandRect p := fun p hp =>
    ((h.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hB : ContinuousOn B bandRect :=
    h.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_bandRect (by simp)
  have hI : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ bandRect := fun t ht =>
    ⟨left_mem_Icc.2 zero_le_one, ht⟩
  -- along the end
  have hdt : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun s => ψ (0, s)) (B (0, t) (0, 1)) (Icc (-1) 1) t := fun t ht =>
    (hd _ (hmem t ht)).comp_hasDerivWithinAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt hmem
  have hz : ∀ t ∈ Icc (-1 : ℝ) 1, (B (0, t) (0, 1)).1 = 0 := fun t ht =>
    ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) t ht).eq_deriv _
      (hasFDerivAt_fst.comp_hasDerivWithinAt t (hdt t ht))
      ((hasDerivWithinAt_const t (Icc (-1 : ℝ) 1) (0 : ℝ)).congr (fun s hs => h.fst_zero s hs)
        (h.fst_zero t ht))
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, (B (0, t) (0, 1)).2 ≠ 0 := fun t ht e => by
    have := h.injective_fderivWithin _ (hmem t ht)
      ((Prod.ext (hz t ht) e : B (0, t) (0, 1) = 0).trans (map_zero _).symm)
    simp [Prod.ext_iff] at this
  have hd2 : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun s => (ψ (0, s)).2) (B (0, t) (0, 1)).2 (Icc (-1) 1) t := fun t ht =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hdt t ht)
  have hm : StrictMonoOn (fun s => (ψ (0, s)).2) (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_ne_zero (f' := fun t => (B (0, t) (0, 1)).2) ?_ (by norm_num)
      hd2 hne
    rw [(h.side 0 (left_mem_Icc.2 zero_le_one)).1, (h.side 0 (left_mem_Icc.2 zero_le_one)).2]
    norm_num
  have hqpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (B (0, t) (0, 1)).2 := fun t ht => by
    refine lt_of_le_of_ne ?_ (hne t ht).symm
    rw [← (hd2 t ht).derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) t ht)]
    exact hm.monotoneOn.derivWithin_nonneg
  -- across the end
  have hppos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < (B (0, t) (1, 0)).1 := fun t ht => by
    have hmx : MapsTo (fun x : ℝ => (x, t)) (Icc 0 1) bandRect := fun x hx =>
      show (x, t) ∈ bandRect from ⟨hx, ht⟩
    have hdx : HasDerivWithinAt (fun x => (ψ (x, t)).1) (B (0, t) (1, 0)).1 (Icc 0 1) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
        ((hd _ (hmem t ht)).comp_hasDerivWithinAt (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)).hasDerivWithinAt hmx)
    refine lt_of_le_of_ne ?_ fun e => ?_
    · rw [hasDerivWithinAt_iff_tendsto_slope] at hdx
      have hnb : (𝓝[Icc (0 : ℝ) 1 \ {0}] (0 : ℝ)).NeBot := by
        rw [Icc_sdiff_left]
        exact left_nhdsWithin_Ioc_neBot zero_lt_one
      refine ge_of_tendsto hdx (eventually_mem_nhdsWithin.mono fun x hx => ?_)
      rw [slope_def_field, h.fst_zero t ht, sub_zero, sub_zero]
      exact div_nonneg (h.mapsTo (show (x, t) ∈ bandRect from ⟨hx.1, ht⟩)).1.1 hx.1.1
    · have hk := h.injective_fderivWithin _ (hmem t ht)
        (a₁ := (B (0, t) (0, 1)).2 • ((1 : ℝ), (0 : ℝ)))
        (a₂ := (B (0, t) (1, 0)).2 • ((0 : ℝ), (1 : ℝ))) (by
          rw [map_smul, map_smul]
          refine Prod.ext ?_ ?_ <;> simp [B, ← e, hz t ht, mul_comm])
      simp [Prod.ext_iff, (hne t ht)] at hk
  have hne' : (Icc (-1 : ℝ) 1).Nonempty := nonempty_Icc.2 (by norm_num)
  have hcB : ∀ v : ℝ × ℝ, ContinuousOn (fun p => B p v) bandRect := fun v =>
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v).continuous.comp_continuousOn hB
  have hc0 : ∀ v : ℝ × ℝ, ContinuousOn (fun t => B (0, t) v) (Icc (-1 : ℝ) 1) := fun v =>
    (hcB v).comp (by fun_prop) hmem
  obtain ⟨tp, htp, htp'⟩ := hI.exists_isMinOn hne'
    (continuous_fst.comp_continuousOn (hc0 (1, 0)))
  obtain ⟨tq, htq, htq'⟩ := hI.exists_isMinOn hne'
    (continuous_snd.comp_continuousOn (hc0 (0, 1)))
  obtain ⟨C, hC⟩ := isCompact_bandRect.exists_bound_of_continuousOn hB
  have hp0 := hppos tp htp
  have hq0 := hqpos tq htq
  refine ⟨(B (0, tp) (1, 0)).1 / 2, (B (0, tq) (0, 1)).2 / 2, max C 1, by positivity,
    by positivity, lt_max_of_lt_right one_pos, fun p hp => (hC p hp).trans (le_max_left _ _),
    fun t ht => le_trans (half_le_self hq0.le) (htq' ht), fun η hη => ?_⟩
  have hu : ∀ v : ℝ × ℝ, UniformContinuousOn (fun p => B p v) bandRect := fun v =>
    isCompact_bandRect.uniformContinuousOn_of_continuous (hcB v)
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuousOn_iff.1 (hu (1, 0))
    ((B (0, tp) (1, 0)).1 / 2) (by positivity)
  obtain ⟨s, hs, hs'⟩ := Metric.uniformContinuousOn_iff.1 (hu (0, 1))
    (min η ((B (0, tq) (0, 1)).2 / 2)) (lt_min hη (by positivity))
  refine ⟨min 1 (min r s / 2), ⟨lt_min one_pos (half_pos (lt_min hr hs)), min_le_left _ _⟩,
    fun x hx t ht => ?_⟩
  have hxt : (x, t) ∈ bandRect := ⟨⟨hx.1, hx.2.trans (min_le_left _ _)⟩, ht⟩
  have hdist : dist (x, t) ((0 : ℝ), t) ≤ min r s / 2 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hx.1, max_eq_left hx.1]
    exact hx.2.trans (min_le_right _ _)
  have h1 : |(B (x, t) (1, 0)).1 - (B (0, t) (1, 0)).1| < (B (0, tp) (1, 0)).1 / 2 := by
    refine lt_of_le_of_lt ?_ (hr' _ hxt _ (hmem t ht)
      (hdist.trans_lt ((half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _))))
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have h2 := hs' _ hxt _ (hmem t ht)
    (hdist.trans_lt ((half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)))
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, hz t ht, sub_zero] at h2
  refine ⟨?_, ?_, (h2.1.trans_le (min_le_left _ _)).le⟩
  · have : (B (0, tp) (1, 0)).1 ≤ (B (0, t) (1, 0)).1 := htp' ht
    linarith [(abs_lt.1 h1).1]
  · have : (B (0, tq) (0, 1)).2 ≤ (B (0, t) (0, 1)).2 := htq' ht
    linarith [(abs_lt.1 (h2.2.trans_le (min_le_right _ _))).1]

/-- **The germ at the end.**  At a slow enough speed the embedding `ψ` is the germ at the end of
a change of parameters which is the identity beyond any given distance from the end, and whose
differential has positive diagonal and positive determinant. -/
theorem exists_isRectReparam_blend (h : IsEndEmbedding ψ) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ (F : ℝ × ℝ → ℝ × ℝ) (μ : ℝ), μ ∈ Ioc (0 : ℝ) 1 ∧ IsRectReparam F ∧
      (∀ p ∈ bandRect, p.1 ≤ δ / 4 → F p = ψ (μ * p.1, p.2)) ∧
      (∀ p ∈ bandRect, δ ≤ p.1 → F p = p) ∧
      ∀ p ∈ bandRect, 0 < (fderivWithin ℝ F bandRect p (1, 0)).1 ∧
        0 < (fderivWithin ℝ F bandRect p (0, 1)).2 ∧
        0 < (fderivWithin ℝ F bandRect p (1, 0)).1 * (fderivWithin ℝ F bandRect p (0, 1)).2 -
          (fderivWithin ℝ F bandRect p (0, 1)).1 * (fderivWithin ℝ F bandRect p (1, 0)).2 := by
  obtain ⟨hδ0, hδ1⟩ := hδ
  set B := fderivWithin ℝ ψ bandRect
  obtain ⟨p₀, q₀, C, hp0, hq0, hC, hB, hq0', hnear⟩ := h.exists_bounds
  let κ : ℝ → ℝ → ℝ := fun e x => Real.smoothTransition ((e - x) / (δ / 4))
  have hκd : ∀ e, ContDiff ℝ ∞ (κ e) := fun e =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hκa : ∀ e, Antitone (κ e) := fun e x y hxy =>
    Real.smoothTransition.monotone (by gcongr)
  have hκI : ∀ e x, κ e x ∈ Icc (0 : ℝ) 1 := fun e x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hκ1 : ∀ e x, x ≤ e - δ / 4 → κ e x = 1 := fun e x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))
  have hκ0 : ∀ e x, e ≤ x → κ e x = 0 := fun e x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  have hκh : ∀ e x, HasDerivAt (κ e) (deriv (κ e) x) x := fun e x =>
    ((hκd e).differentiable (by simp) x).hasDerivAt
  have hκ'0 : ∀ e x, deriv (κ e) x ≤ 0 := fun e x => (hκa e).deriv_nonpos
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((hκd (δ / 2)).continuous_deriv (by simp)).continuousOn
  -- the choice of the speed
  set K := max K₀ 0
  set η := min p₀ 1 * min q₀ 1 / (2 * (C * (K + 1)))
  have hK : 0 ≤ K := le_max_right _ _
  have hη : 0 < η := by positivity
  obtain ⟨y, ⟨hy0, hy1⟩, hy⟩ := hnear η hη
  set μ := min y (1 / max C 1)
  have hμ0 : 0 < μ := by positivity
  have hμy : μ ≤ y := min_le_left _ _
  have hμ1 : μ ≤ 1 := hμy.trans hy1
  have hμC : μ * C ≤ 1 := by
    calc μ * C ≤ 1 / max C 1 * max C 1 := by gcongr <;> simp [μ]
      _ = 1 := div_mul_cancel₀ 1 (by positivity)
  have hm : ∀ c, 0 ≤ c → c ≤ 1 → MapsTo (speedMap c) bandRect bandRect := fun c =>
    mapsTo_speedMap
  let F : ℝ × ℝ → ℝ × ℝ := fun p =>
    (κ (δ / 2) p.1 * (ψ (speedMap μ p)).1 + (1 - κ (δ / 2) p.1) * p.1,
      κ (δ / 2) p.1 * ((ψ (speedMap μ p)).2 - (ψ (speedMap 0 p)).2) +
        κ δ p.1 * (ψ (speedMap 0 p)).2 + (1 - κ δ p.1) * p.2)
  have hψc : ∀ c, 0 ≤ c → c ≤ 1 → ContDiffOn ℝ ∞ (fun p => ψ (speedMap c p)) bandRect :=
    fun c h0 h1 => h.contDiffOn.comp (speedMap c).contDiff.contDiffOn (hm c h0 h1)
  have hκc : ∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => κ e p.1) bandRect := fun e =>
    ((hκd e).comp contDiff_fst).contDiffOn
  have hF : ContDiffOn ℝ ∞ F bandRect :=
    (((hκc _).mul (hψc μ hμ0.le hμ1).fst).add
      ((contDiffOn_const.sub (hκc _)).mul contDiffOn_fst)).prodMk
    ((((hκc _).mul ((hψc μ hμ0.le hμ1).snd.sub (hψc 0 le_rfl zero_le_one).snd)).add
      ((hκc _).mul (hψc 0 le_rfl zero_le_one).snd)).add
      ((contDiffOn_const.sub (hκc _)).mul contDiffOn_snd))
  -- the partial derivatives
  have hval : ∀ p ∈ bandRect,
      (fderivWithin ℝ F bandRect p (1, 0)).1 = κ (δ / 2) p.1 * (μ * (B (speedMap μ p) (1, 0)).1) +
        (1 - κ (δ / 2) p.1) + deriv (κ (δ / 2)) p.1 * ((ψ (speedMap μ p)).1 - p.1) ∧
      (fderivWithin ℝ F bandRect p (0, 1)).1 = κ (δ / 2) p.1 * (B (speedMap μ p) (0, 1)).1 ∧
      (fderivWithin ℝ F bandRect p (1, 0)).2 =
        deriv (κ (δ / 2)) p.1 * ((ψ (speedMap μ p)).2 - (ψ (speedMap 0 p)).2) +
          κ (δ / 2) p.1 * (μ * (B (speedMap μ p) (1, 0)).2) +
          deriv (κ δ) p.1 * ((ψ (speedMap 0 p)).2 - p.2) ∧
      (fderivWithin ℝ F bandRect p (0, 1)).2 =
        κ (δ / 2) p.1 * (B (speedMap μ p) (0, 1)).2 +
          (κ δ p.1 - κ (δ / 2) p.1) * (B (speedMap 0 p) (0, 1)).2 + (1 - κ δ p.1) := by
    intro p hp
    have hu := uniqueDiffOn_bandRect p hp
    have hs : ∀ c, 0 ≤ c → c ≤ 1 → HasFDerivWithinAt (fun q => ψ (speedMap c q))
        ((B (speedMap c p)).comp (speedMap c)) bandRect p := fun c h0 h1 =>
      (((h.contDiffOn _ (hm c h0 h1 hp)).differentiableWithinAt (by simp)).hasFDerivWithinAt).comp
        p (speedMap c).hasFDerivWithinAt (hm c h0 h1)
    have hk : ∀ e, HasFDerivWithinAt (fun q : ℝ × ℝ => κ e q.1)
        (deriv (κ e) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) bandRect p := fun e =>
      (hκh e p.1).comp_hasFDerivWithinAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt
    have hs1 := fun c h0 h1 =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt p (hs c h0 h1)
    have hs2 := fun c h0 h1 =>
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt p (hs c h0 h1)
    have hd : HasFDerivWithinAt F _ bandRect p :=
      (((hk (δ / 2)).mul (hs1 μ hμ0.le hμ1)).add
        (((hk (δ / 2)).const_sub 1).mul
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivWithinAt)).prodMk
      ((((hk (δ / 2)).mul ((hs2 μ hμ0.le hμ1).sub (hs2 0 le_rfl zero_le_one))).add
        ((hk δ).mul (hs2 0 le_rfl zero_le_one))).add
        (((hk δ).const_sub 1).mul (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivWithinAt))
    rw [hd.fderivWithin hu]
    have e1 : ∀ q, B q (μ, 0) = μ • B q (1, 0) := fun q => by
      rw [← map_smul]
      simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e1, Prod.mk_zero_zero] <;> ring
  -- the bounds
  have hdist : ∀ p ∈ bandRect, |(ψ (speedMap μ p)).1| ≤ C * (μ * p.1) ∧
      |(ψ (speedMap μ p)).2 - (ψ (speedMap 0 p)).2| ≤ C * (μ * p.1) := by
    intro p hp
    have hb := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q hq => ((h.contDiffOn q hq).differentiableWithinAt (by simp)).hasFDerivWithinAt) hB
      (hm 0 le_rfl zero_le_one hp) (hm μ hμ0.le hμ1 hp)
    have e : ‖speedMap μ p - speedMap 0 p‖ = μ * p.1 := by
      simp [Prod.norm_def, abs_of_nonneg hμ0.le, abs_of_nonneg hp.1.1,
        mul_nonneg hμ0.le hp.1.1]
    rw [e] at hb
    have h0 : (ψ (speedMap 0 p)).1 = 0 := by simpa using h.fst_zero p.2 hp.2
    refine ⟨?_, (norm_snd_le _).trans hb⟩
    have := (norm_fst_le _).trans hb
    rwa [Prod.fst_sub, h0, sub_zero, Real.norm_eq_abs] at this
  have hkey : ∀ p ∈ bandRect, 0 < (fderivWithin ℝ F bandRect p (1, 0)).1 ∧
      0 < (fderivWithin ℝ F bandRect p (0, 1)).2 ∧
      0 < (fderivWithin ℝ F bandRect p (1, 0)).1 * (fderivWithin ℝ F bandRect p (0, 1)).2 -
        (fderivWithin ℝ F bandRect p (0, 1)).1 * (fderivWithin ℝ F bandRect p (1, 0)).2 := by
    intro p hp
    obtain ⟨v10, v01, w10, w01⟩ := hval p hp
    obtain ⟨d1, d2⟩ := hdist p hp
    have hx := hp.1
    have hμx : μ * p.1 ≤ μ := mul_le_of_le_one_right hμ0.le hx.2
    have hxy : μ * p.1 ∈ Icc 0 y := ⟨mul_nonneg hμ0.le hx.1, hμx.trans hμy⟩
    obtain ⟨a1, a2, a3⟩ := hy _ hxy _ hp.2
    have a4 := hq0' _ hp.2
    have a5 : |(B (speedMap μ p) (1, 0)).2| ≤ C := by
      refine (le_trans ?_ ((B (speedMap μ p)).le_opNorm_of_le (le_refl ‖((1 : ℝ), (0 : ℝ))‖))).trans
        (by simpa [Prod.norm_def] using hB _ (hm μ hμ0.le hμ1 hp))
      rw [Prod.norm_def]
      exact le_max_right _ _
    simp only [speedMap_apply, zero_mul] at v10 v01 w10 w01 d1 d2 a5
    set k := κ (δ / 2) p.1
    set l := κ δ p.1
    obtain ⟨hk0, hk1⟩ := hκI (δ / 2) p.1
    obtain ⟨-, hl1⟩ := hκI δ p.1
    have hkl : k ≤ l := by
      show Real.smoothTransition _ ≤ Real.smoothTransition _
      exact Real.smoothTransition.monotone (by gcongr; linarith)
    -- lengthwise
    have hA : μ * min p₀ 1 ≤ (fderivWithin ℝ F bandRect p (1, 0)).1 := by
      have h1 : 0 ≤ deriv (κ (δ / 2)) p.1 * ((ψ (μ * p.1, p.2)).1 - p.1) := by
        refine mul_nonneg_of_nonpos_of_nonpos (hκ'0 _ _) (sub_nonpos.2 ?_)
        calc (ψ (μ * p.1, p.2)).1 ≤ C * (μ * p.1) := (le_abs_self _).trans d1
          _ = μ * C * p.1 := by ring
          _ ≤ p.1 := mul_le_of_le_one_left hx.1 hμC
      have h2 : μ * min p₀ 1 ≤ μ * (B (μ * p.1, p.2) (1, 0)).1 :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans a1) hμ0.le
      have h3 : μ * min p₀ 1 ≤ 1 := mul_le_one₀ hμ1 (by positivity) (min_le_right _ _)
      rw [v10]
      nlinarith
    -- across
    have hD : min q₀ 1 ≤ (fderivWithin ℝ F bandRect p (0, 1)).2 := by
      rw [w01]
      have h1 : min q₀ 1 ≤ (B (μ * p.1, p.2) (0, 1)).2 := (min_le_left _ _).trans a2
      have h2 : min q₀ 1 ≤ (B (0, p.2) (0, 1)).2 := (min_le_left _ _).trans a4
      nlinarith [min_le_right q₀ 1]
    have hpos : 0 < (fderivWithin ℝ F bandRect p (1, 0)).1 := lt_of_lt_of_le (by positivity) hA
    refine ⟨hpos, lt_of_lt_of_le (by positivity) hD, ?_⟩
    have hprod : μ * (min p₀ 1 * min q₀ 1) ≤
        (fderivWithin ℝ F bandRect p (1, 0)).1 * (fderivWithin ℝ F bandRect p (0, 1)).2 :=
      le_of_eq_of_le (by ring) (mul_le_mul hA hD (by positivity) hpos.le)
    rcases le_or_gt (δ / 2) p.1 with hfar | hnr
    · have : k = 0 := hκ0 _ _ hfar
      rw [v01, this, zero_mul, zero_mul, sub_zero]
      exact lt_of_lt_of_le (by positivity) hprod
    · have hl : deriv (κ δ) p.1 = 0 := by
        have he : κ δ =ᶠ[𝓝 p.1] fun _ => (1 : ℝ) := Filter.mem_of_superset
          (Iio_mem_nhds (show p.1 < δ - δ / 4 by linarith)) fun x hx => hκ1 δ x hx.le
        rw [he.deriv_eq, deriv_const]
      have hc : |(fderivWithin ℝ F bandRect p (1, 0)).2| ≤ μ * (C * (K + 1)) := by
        rw [w10, hl, zero_mul, add_zero]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg hμ0.le]
        have h1 : |deriv (κ (δ / 2)) p.1| ≤ K := (hK₀ _ hx).trans (le_max_left _ _)
        calc _ ≤ K * (C * μ) + 1 * (μ * C) := by
              gcongr
              exact d2.trans (by gcongr)
          _ = μ * (C * (K + 1)) := by ring
      have hb : |(fderivWithin ℝ F bandRect p (0, 1)).1| ≤ η := by
        rw [v01, abs_mul, abs_of_nonneg hk0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans a3
      have hbc := (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul hb hc (abs_nonneg _) hη.le))
      have he : η * (μ * (C * (K + 1))) = μ * (min p₀ 1 * min q₀ 1) / 2 := by
        simp only [η]
        field_simp
      have : 0 < μ * (min p₀ 1 * min q₀ 1) := by positivity
      linarith
  refine ⟨F, μ, ⟨hμ0, hμ1⟩, isRectReparam_of_sides hF
    (fun p hp => ((hF p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt)
    (fun p hp => injective_of_det_ne_zero (hkey p hp).2.2.ne') (fun p hp => (hkey p hp).1)
    (fun t ht => ?_) (fun t _ => ?_)
    (fun x hx => ?_), fun p hp hle => ?_, fun p hp hge => ?_, hkey⟩
  · simp [F, h.fst_zero t ht]
  · simp [F, hκ0 (δ / 2) 1 (by linarith)]
  · obtain ⟨e1, e2⟩ := h.side (μ * x) ⟨mul_nonneg hμ0.le hx.1, mul_le_one₀ hμ1 hx.1 hx.2⟩
    obtain ⟨f1, f2⟩ := h.side 0 (left_mem_Icc.2 zero_le_one)
    constructor <;> simp [F, e1, e2, f1, f2] <;> ring
  · simp [F, hκ1 (δ / 2) p.1 (by linarith), hκ1 δ p.1 (by linarith)]
  · simp [F, hκ0 (δ / 2) p.1 (by linarith), hκ0 δ p.1 hge]

/-- An increasing diffeomorphism of the line stretches `(-∞, r]` linearly onto `(-∞, a]` and is
the identity from `b` on. -/
theorem exists_stretch {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr0 : 0 < r) (hr : r ≤ a) :
    ∃ g g' : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g' ∧ (∀ y, g' (g y) = y) ∧
      (∀ y, g (g' y) = y) ∧ StrictMono g ∧ StrictMono g' ∧ (∀ y ≤ r, g y = a / r * y) ∧
      (∀ y, b ≤ y → g y = y ∧ g' y = y) ∧ g 0 = 0 ∧ g' 0 = 0 := by
  let σ : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (b - a))
  let f : ℝ → ℝ := fun x => x * (σ x + (1 - σ x) * (r / a))
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hσm : Monotone σ := fun x y hxy => Real.smoothTransition.monotone (by gcongr)
  have hσ0 : ∀ x ≤ a, σ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hσ1 : ∀ x, b ≤ x → σ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul (hσ.add ((contDiff_const.sub hσ).mul contDiff_const))
  have hflow : ∀ x ≤ a, f x = x * (r / a) := fun x hx => by simp [f, hσ0 x hx]
  have hfhigh : ∀ x, b ≤ x → f x = x := fun x hx => by simp [f, hσ1 x hx]
  have hfd : ∀ x, 0 < deriv f x := fun x => by
    have hd := (hσ.differentiable (by simp) x).hasDerivAt
    have hd' : HasDerivAt f _ x :=
      (hasDerivAt_id x).mul (hd.add ((hd.const_sub 1).mul_const (r / a)))
    rw [hd'.deriv]
    have hrle : r / a ≤ 1 := (div_le_one ha).2 hr
    have hrpos : 0 < r / a := by positivity
    rcases lt_or_ge x a with hx | hx
    · have h0 : deriv σ x = 0 := by
        have he : σ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy => hσ0 y hy.le
        rw [he.deriv_eq, deriv_const]
      simp [h0, hσ0 x hx.le, hrpos]
    · have hI : σ x ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have h1 : 0 ≤ x * (deriv σ x * (1 - r / a)) :=
        mul_nonneg (by linarith) (mul_nonneg hσm.deriv_nonneg (by linarith))
      show 0 < 1 * _ + x * _
      nlinarith [hI.1, hI.2]
  have hmono : StrictMono f := strictMono_of_deriv_pos hfd
  have hsurj : Surjective f := by
    refine hf.continuous.surjective ?_ ?_
    · exact tendsto_id.congr' ((eventually_ge_atTop b).mono fun x hx => (hfhigh x hx).symm)
    · exact (tendsto_id.atBot_mul_const (by positivity : 0 < r / a)).congr'
        ((eventually_le_atBot a).mono fun x hx => (hflow x hx).symm)
  let e := (hmono.orderIsoOfSurjective f hsurj).toHomeomorph
  have hl : ∀ y, e.symm (f y) = y := e.symm_apply_apply
  have hr' : ∀ y, f (e.symm y) = y := e.apply_symm_apply
  refine ⟨e.symm, f, e.contDiff_symm_deriv (f' := deriv f) (fun t => (hfd t).ne')
      (fun t => (hf.differentiable (by simp) t).hasDerivAt) hf, hf, hr', hl,
    (hmono.orderIsoOfSurjective f hsurj).symm.strictMono, hmono, fun y hy => ?_,
    fun y hy => ⟨?_, hfhigh y hy⟩, ?_, by simp [f]⟩
  · have hle : a / r * y ≤ a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      gcongr
    rw [← hl (a / r * y), hflow _ hle]
    congr 1
    field_simp
  · conv_lhs => rw [← hfhigh y hy]
    exact hl y
  · conv_lhs => rw [show (0 : ℝ) = f 0 by simp [f]]
    exact hl 0

open Classical in
/-- The map `ψ ∘ (g × id) ∘ ψ⁻¹` on the image of `ψ`, the identity elsewhere. -/
def imageStretch (ψ : ℝ × ℝ → ℝ × ℝ) (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p ∈ ψ '' bandRect then
    ψ (g (invFunOn ψ bandRect p).1, (invFunOn ψ bandRect p).2) else p

theorem imageStretch_apply (h : IsEndEmbedding ψ) (g : ℝ → ℝ) {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    imageStretch ψ g (ψ q) = ψ (g q.1, q.2) := by
  rw [imageStretch, if_pos (mem_image_of_mem ψ hq), h.injOn.leftInvOn_invFunOn hq]

theorem imageStretch_of_notMem (g : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∉ ψ '' bandRect) :
    imageStretch ψ g p = p :=
  if_neg hp

/-- The inverse of an embedding of the rectangle is smooth on the image. -/
theorem IsEndEmbedding.contDiffOn_invFunOn (h : IsEndEmbedding ψ) :
    ContDiffOn ℝ ∞ (invFunOn ψ bandRect) (ψ '' bandRect) := by
  have hinv := h.injOn.leftInvOn_invFunOn
  have hc : ContinuousOn (invFunOn ψ bandRect) (ψ '' bandRect) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨ψ '' (bandRect ∩ t),
      ((isCompact_bandRect.inter_right ht).image_of_continuousOn
        (h.contDiffOn.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hpt, q, hq, rfl⟩
      rw [mem_preimage, hinv hq] at hpt
      exact ⟨mem_image_of_mem ψ ⟨hq, hpt⟩, mem_image_of_mem ψ hq⟩
    · rintro ⟨⟨q, ⟨hq, hqt⟩, rfl⟩, hp⟩
      exact ⟨by rw [mem_preimage, hinv hq]; exact hqt, hp⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨l, hl, hleft⟩ := exists_contMDiffAt_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
    h.contDiffOn.contMDiffOn hq
    (by rw [mfderivWithin_eq_fderivWithin]; exact h.injective_fderivWithin q hq)
  have htend : Tendsto (invFunOn ψ bandRect) (𝓝[ψ '' bandRect] ψ q) (𝓝[bandRect] q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun p ⟨q', hq', e⟩ => e ▸ (hinv hq').symm ▸ hq')
    have := hc (ψ q) (mem_image_of_mem ψ hq)
    rwa [ContinuousWithinAt, hinv hq] at this
  refine (contMDiffAt_iff_contDiffAt.1 hl).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [htend.eventually hleft, self_mem_nhdsWithin] with p hp hpm
    rw [invFunOn_eq hpm] at hp
    exact hp.symm
  · rw [hinv hq]
    exact (hleft.self_of_nhdsWithin hq).symm

variable (hfst : ∀ q ∈ bandRect, ((ψ q).1 = 0 ↔ q.1 = 0) ∧ (ψ q).1 < 1)

include hfst

/-- A stretch of the image of `ψ` that fixes what is beyond `b` is smooth, maps the rectangle
into itself and fixes the ends. -/
theorem imageStretch_spec (h : IsEndEmbedding ψ)
    (hopen : ∃ U, IsOpen U ∧ U ∩ bandRect = ψ '' (Ico 0 1 ×ˢ Icc (-1) 1)) {g : ℝ → ℝ} {b : ℝ}
    (hb : b < 1) (hg : ContDiff ℝ ∞ g) (hmono : Monotone g) (hg0 : g 0 = 0)
    (hgb : ∀ y, b ≤ y → g y = y) :
    ContDiffOn ℝ ∞ (imageStretch ψ g) bandRect ∧ MapsTo (imageStretch ψ g) bandRect bandRect ∧
      (∀ p ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) → imageStretch ψ g p = p) ∧
      ∀ p ∈ bandRect, p ∉ ψ '' (Ico 0 1 ×ˢ Icc (-1) 1) → imageStretch ψ g p = p := by
  have hg1 : g 1 = 1 := hgb 1 hb.le
  have hgI : MapsTo g (Icc 0 1) (Icc 0 1) := fun y hy =>
    ⟨hg0.symm.le.trans (hmono hy.1), (hmono hy.2).trans hg1.le⟩
  have hmg : MapsTo (fun q : ℝ × ℝ => (g q.1, q.2)) bandRect bandRect := fun q hq =>
    ⟨hgI hq.1, hq.2⟩
  have hmi : MapsTo (invFunOn ψ bandRect) (ψ '' bandRect) bandRect := fun p hp =>
    invFunOn_mem hp
  have hfix : ∀ p : ℝ × ℝ, (∀ q ∈ bandRect, ψ q = p → g q.1 = q.1) → imageStretch ψ g p = p := by
    intro p hp
    by_cases hpm : p ∈ ψ '' bandRect
    · obtain ⟨q, hq, rfl⟩ := hpm
      rw [imageStretch_apply h g hq, hp q hq rfl]
    · exact imageStretch_of_notMem g hpm
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hUe⟩ := hopen
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    by_cases hpU : p ∈ U
    · have hsub : bandRect ∩ U ⊆ ψ '' bandRect := by
        rw [inter_comm, hUe]
        exact image_mono (prod_mono Ico_subset_Icc_self Subset.rfl)
      refine ⟨U, hU, hpU, ((h.contDiffOn.comp ((hg.comp contDiff_fst).prodMk
        contDiff_snd).contDiffOn hmg).comp (h.contDiffOn_invFunOn.mono hsub)
          (hmi.mono_left hsub)).congr fun x hx => if_pos (hsub hx)⟩
    · refine ⟨(ψ '' (Icc 0 b ×ˢ Icc (-1) 1))ᶜ, ?_, fun hin => hpU ?_,
        contDiffOn_id.congr fun x hx => hfix x fun q hq e => ?_⟩
      · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
          (h.contDiffOn.continuousOn.mono (prod_mono (Icc_subset_Icc_right hb.le)
            Subset.rfl))).isClosed.isOpen_compl
      · exact (hUe.symm.subset (image_mono (prod_mono (Icc_subset_Ico_right hb) Subset.rfl) hin)).1
      · rcases le_total b q.1 with hq1 | hq1
        · exact hgb _ hq1
        · exact absurd ⟨q, ⟨⟨hq.1.1, hq1⟩, hq.2⟩, e⟩ hx.2
  · intro p hp
    by_cases hpm : p ∈ ψ '' bandRect
    · rw [imageStretch, if_pos hpm]
      exact h.mapsTo (hmg (hmi hpm))
    · rwa [imageStretch_of_notMem g hpm]
  · rintro p - hp
    refine hfix p fun q hq e => ?_
    subst e
    rcases hp with hp | hp
    · rw [(hfst q hq).1.1 hp, hg0]
    · exact absurd hp (hfst q hq).2.ne
  · intro p _ hp
    refine hfix p fun q hq e => ?_
    rcases hq.1.2.eq_or_lt with hq1 | hq1
    · rw [hq1, hg1]
    · exact absurd ⟨q, ⟨⟨hq.1.1, hq1⟩, hq.2⟩, e⟩ hp

/-- **The prescribed part.**  For every small enough `lam` some change of parameters is
`ψ (a x / lam, t)` for `x ≤ lam`, and it is the identity at the points at distance at least `δ`
from the end which are off the image of `ψ`. -/
theorem exists_isRectReparam_endGerm (h : IsEndEmbedding ψ)
    (hopen : ∃ U, IsOpen U ∧ U ∩ bandRect = ψ '' (Ico 0 1 ×ˢ Icc (-1) 1)) {a δ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ lam₀ > 0, ∀ lam ∈ Ioc (0 : ℝ) lam₀, ∃ Ψ : ℝ × ℝ → ℝ × ℝ, IsRectReparam Ψ ∧
      (∀ p ∈ bandRect, p.1 ≤ lam → Ψ p = ψ (a / lam * p.1, p.2)) ∧
      ∀ p ∈ bandRect, δ ≤ p.1 → p ∉ ψ '' (Ico 0 1 ×ˢ Icc (-1) 1) → Ψ p = p := by
  obtain ⟨F, μ, hμ, hF, hFψ, hFid, -⟩ := exists_isRectReparam_blend h hδ
  refine ⟨min (δ / 4) a, lt_min (by linarith [hδ.1]) ha.1, fun lam hlam => ?_⟩
  have hr0 : 0 < μ * lam := mul_pos hμ.1 hlam.1
  have hra : μ * lam ≤ a :=
    (mul_le_of_le_one_left hlam.1.le hμ.2).trans (hlam.2.trans (min_le_right _ _))
  obtain ⟨g, g', hg, hg', hg'g, hgg', hm, hm', hlin, hgid, hg0, hg'0⟩ :=
    exists_stretch (b := (a + 1) / 2) ha.1 (by linarith [ha.2]) hr0 hra
  have hb : (a + 1) / 2 < 1 := by linarith [ha.2]
  obtain ⟨hG, hGm, hGend, hGout⟩ :=
    imageStretch_spec hfst h hopen hb hg hm.monotone hg0 fun y hy => (hgid y hy).1
  obtain ⟨hG', hG'm, hG'end, -⟩ :=
    imageStretch_spec hfst h hopen hb hg' hm'.monotone hg'0 fun y hy => (hgid y hy).2
  set G := imageStretch ψ g
  set G' := imageStretch ψ g'
  have hinv : ∀ {u v : ℝ → ℝ}, (∀ y, u (v y) = y) → MapsTo v (Icc 0 1) (Icc 0 1) →
      ∀ p ∈ bandRect, imageStretch ψ u (imageStretch ψ v p) = p := by
    intro u v huv hv p hp
    by_cases hpm : p ∈ ψ '' bandRect
    · obtain ⟨q, hq, rfl⟩ := hpm
      rw [imageStretch_apply h v hq, imageStretch_apply h u (show (v q.1, q.2) ∈ bandRect from
        ⟨hv hq.1, hq.2⟩), huv]
    · rw [imageStretch_of_notMem v hpm, imageStretch_of_notMem u hpm]
  have hI : ∀ {u : ℝ → ℝ}, Monotone u → u 0 = 0 → (∀ y, (a + 1) / 2 ≤ y → u y = y) →
      MapsTo u (Icc 0 1) (Icc 0 1) := fun {u} hu h0 h1 y hy =>
    ⟨h0.symm.le.trans (hu hy.1), (hu hy.2).trans (h1 1 hb.le).le⟩
  have hG'G : ∀ p ∈ bandRect, G' (G p) = p :=
    hinv hg'g (hI hm.monotone hg0 fun y hy => (hgid y hy).1)
  have hGG' : ∀ p ∈ bandRect, G (G' p) = p :=
    hinv hgg' (hI hm'.monotone hg'0 fun y hy => (hgid y hy).2)
  have hGψ : ∀ q ∈ bandRect, G (ψ q) = ψ (g q.1, q.2) := fun q => imageStretch_apply h g
  -- the stretch moves no point to or from the ends
  have hends : ∀ p ∈ bandRect, ((G p).1 = 0 ∨ (G p).1 = 1) → G p = p := fun p hp he => by
    have e := hG'end _ (hGm hp) he
    rwa [hG'G p hp, eq_comm] at e
  refine ⟨G ∘ F, ⟨hG.comp hF.contDiffOn hF.mapsTo, hGm.comp hF.mapsTo,
    fun p hp q hq e => hF.injOn hp hq ?_, fun q hq => ?_, fun p hp => ?_, fun p hp => ?_,
    fun x hx s hs => ?_, fun x hx s hs s' hs' hlt => ?_⟩, fun p hp hle => ?_,
    fun p hp hge hout => ?_⟩
  · rw [← hG'G _ (hF.mapsTo hp), ← hG'G _ (hF.mapsTo hq)]
    exact congrArg G' e
  · obtain ⟨p, hp, e⟩ := hF.surjOn (hG'm hq)
    exact ⟨p, hp, by rw [comp_apply, e, hGG' q hq]⟩
  · have hu := uniqueDiffOn_bandRect p hp
    rw [fderivWithin_comp p ((hG _ (hF.mapsTo hp)).differentiableWithinAt (by simp))
      ((hF.contDiffOn p hp).differentiableWithinAt (by simp)) hF.mapsTo hu]
    exact (injective_fderivWithin_of_leftInverse hG hG' hGm hG'G (hF.mapsTo hp)).comp
      (hF.injective_fderivWithin p hp)
  · refine ⟨fun he => (hF.end_iff p hp).1 ?_, fun he => ?_⟩
    · rw [comp_apply] at he
      rwa [hends _ (hF.mapsTo hp) he] at he
    · rw [comp_apply, hGend _ (hF.mapsTo hp) ((hF.end_iff p hp).2 he)]
      exact (hF.end_iff p hp).2 he
  · have hmem : ∀ r ∈ Icc (-1 : ℝ) 1, (x, r) ∈ bandRect := fun r hr =>
      ⟨by rcases hx with rfl | rfl <;> simp, hr⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have he : ∀ r ∈ Icc (-1 : ℝ) 1, (F (x, r)).1 = 0 ∨ (F (x, r)).1 = 1 := fun r hr =>
      (hF.end_iff _ (hmem r hr)).2 hx
    simp only [comp_apply]
    rw [hGend _ (hF.mapsTo (hmem s hs)) (he s hs), hGend _ (hF.mapsTo (hmem 0 h0)) (he 0 h0)]
    exact hF.end_fst x hx s hs
  · have hmem : ∀ r ∈ Icc (-1 : ℝ) 1, (x, r) ∈ bandRect := fun r hr =>
      ⟨by rcases hx with rfl | rfl <;> simp, hr⟩
    simp only [comp_apply]
    rw [hGend _ (hF.mapsTo (hmem s hs)) ((hF.end_iff _ (hmem s hs)).2 hx),
      hGend _ (hF.mapsTo (hmem s' hs')) ((hF.end_iff _ (hmem s' hs')).2 hx)]
    exact hF.strictMonoOn x hx hs hs' hlt
  · have hq : (μ * p.1, p.2) ∈ bandRect :=
      ⟨⟨mul_nonneg hμ.1.le hp.1.1, mul_le_one₀ hμ.2 hp.1.1 hp.1.2⟩, hp.2⟩
    rw [comp_apply, hFψ p hp (hle.trans (hlam.2.trans (min_le_left _ _))), hGψ _ hq]
    congr 2
    rw [hlin _ (mul_le_mul_of_nonneg_left hle hμ.1.le)]
    have := hμ.1.ne'
    have := hlam.1.ne'
    field_simp
  · rw [comp_apply, hFid p hp hge, hGout p hp hout]

end RibbonSurgery

end Skein

end
