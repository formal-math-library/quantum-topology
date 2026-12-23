import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.SubBand

/-!
# Replacing one rectangle of a relative framed link, in end coordinates

A rectangle of a parametrised relative framed link is read from one of its ends by
`Skein.endGerm`.  Reading twice from the same end gives the rectangle back
(`Skein.endGerm_endGerm`), so a rectangle `B` given in the coordinates of an end can be put in
the place of the rectangle `a j`: the rectangle `Skein.endGerm B e`.

`Skein.IsRelLinkParam.update_endGerm` says that the result parametrises a relative framed link
with the same framed points, when `B` is smooth, immersed and injective on `[0, 1] × [-1, 1]`,
lies in the region and meets its boundary exactly in its two end lines, has the same two end
lines as the rectangle `a j` read from the end `e`, and misses the closed bands and the other
rectangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The change of coordinates of the rectangle `[0, 1] × [-1, 1]` which reads it from one of its
two ends: the identity in the first variable and the reflection of the second from the end
`s = 0`, the reflection `s ↦ 1 - s` of the first variable from the end `s = 1`. -/
def endFlip (e : Bool) (q : ℝ × ℝ) : ℝ × ℝ :=
  if e then (1 - q.1, q.2) else (q.1, -q.2)

omit [TopologicalSpace W] in
/-- A rectangle read from an end is the rectangle composed with the change of coordinates. -/
theorem endGerm_eq_comp_endFlip (a : ℝ × ℝ → W) (e : Bool) : endGerm a e = a ∘ endFlip e := by
  funext q
  cases e <;> rfl

/-- The change of coordinates of an end is an involution. -/
theorem endFlip_endFlip (e : Bool) (q : ℝ × ℝ) : endFlip e (endFlip e q) = q := by
  cases e
  · exact Prod.ext rfl (neg_neg q.2)
  · exact Prod.ext (sub_sub_cancel 1 q.1) rfl

omit [TopologicalSpace W] in
/-- Reading a rectangle twice from the same end gives the rectangle back. -/
theorem endGerm_endGerm (a : ℝ × ℝ → W) (e : Bool) : endGerm (endGerm a e) e = a := by
  funext q
  rw [endGerm_eq_comp_endFlip, endGerm_eq_comp_endFlip, Function.comp_apply,
    Function.comp_apply, endFlip_endFlip]

/-- The change of coordinates of an end maps the rectangle `[0, 1] × [-1, 1]` into itself. -/
theorem endFlip_mem {e : Bool} {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endFlip e q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  cases e
  · exact ⟨⟨h1, h2⟩, by change -1 ≤ -q.2; linarith, by change -q.2 ≤ 1; linarith⟩
  · exact ⟨⟨by change 0 ≤ 1 - q.1; linarith, by change 1 - q.1 ≤ 1; linarith⟩, h3, h4⟩

/-- The change of coordinates of an end maps the two end lines of the rectangle to its two end
lines. -/
theorem endFlip_fst_eq_iff (e : Bool) (q : ℝ × ℝ) :
    (endFlip e q).1 = 0 ∨ (endFlip e q).1 = 1 ↔ q.1 = 0 ∨ q.1 = 1 := by
  cases e
  · exact Iff.rfl
  · change 1 - q.1 = 0 ∨ 1 - q.1 = 1 ↔ q.1 = 0 ∨ q.1 = 1
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

/-- The change of coordinates of an end is smooth. -/
theorem contDiff_endFlip (e : Bool) : ContDiff ℝ ∞ (endFlip e) := by
  cases e
  · exact contDiff_fst.prodMk contDiff_snd.neg
  · exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- The derivative of the change of coordinates of an end within any set with unique
differentials is injective. -/
theorem injective_fderivWithin_endFlip (e : Bool) {D : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q) : Function.Injective (fderivWithin ℝ (endFlip e) D q) := by
  have hd : DifferentiableAt ℝ (endFlip e) q :=
    ((contDiff_endFlip e).differentiable (by simp)) q
  rw [hd.fderivWithin hD]
  -- the derivative of an involution is invertible
  have hcomp : fderiv ℝ (endFlip e ∘ endFlip e) q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have : endFlip e ∘ endFlip e = id := funext fun p => endFlip_endFlip e p
    rw [this]
    exact fderiv_id
  have hd' : DifferentiableAt ℝ (endFlip e) (endFlip e q) :=
    ((contDiff_endFlip e).differentiable (by simp)) _
  rw [fderiv_comp q hd' hd] at hcomp
  intro v w hvw
  have h1 := congrArg (fderiv ℝ (endFlip e) (endFlip e q)) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hcomp] at h1
  exact h1

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- **Replacing one rectangle, in end coordinates.**  Let `b`, `a` parametrise a relative framed
link, and let `B` be a map of the rectangle `[0, 1] × [-1, 1]` which is smooth, immersed and
injective there, lies in the region and meets its boundary exactly in its two end lines, has
the same two end lines as the rectangle `a j` read from its end `e`, and misses the closed
bands and the other rectangles.  Then the closed bands `b` and the rectangles `a`, with the
rectangle `a j` replaced by `B` read from the end `e`, parametrise a relative framed link with
the same framed points. -/
theorem IsRelLinkParam.update_endGerm {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) (e : Bool) {B : ℝ × ℝ → W}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ B (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (himm : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I B (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
    (hinj : InjOn B (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      B p ∈ N ∧ (B p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1))
    (hend : ∀ t ∈ Icc (-1 : ℝ) 1,
      B (0, t) = endGerm (a j) e (0, t) ∧ B (1, t) = endGerm (a j) e (1, t))
    (hb : ∀ i s t, |t| ≤ 1 → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b i (s, t) ≠ B p)
    (ha : ∀ j', j' ≠ j → ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j' p' ≠ B p) :
    IsRelLinkParam I N ξ b (Function.update a j (endGerm B e)) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : MapsTo (endFlip e) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun q hq => endFlip_mem hq
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- the new rectangle has the two end lines of the old one
  have hends : ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm B e (0, t) = a j (0, t) ∧ endGerm B e (1, t) = a j (1, t) := by
    intro t ht
    cases e
    · have h0 := hend (-t) (hneg t ht)
      constructor
      · change B (0, -t) = a j (0, t)
        rw [h0.1]
        change a j (0, - -t) = a j (0, t)
        rw [neg_neg]
      · change B (1, -t) = a j (1, t)
        rw [h0.2]
        change a j (1, - -t) = a j (1, t)
        rw [neg_neg]
    · have h0 := hend t ht
      constructor
      · change B (1 - 0, t) = a j (0, t)
        rw [sub_zero, h0.2]
        change a j (1 - 1, t) = a j (0, t)
        rw [sub_self]
      · change B (1 - 1, t) = a j (1, t)
        rw [sub_self, h0.1]
        change a j (1 - 0, t) = a j (1, t)
        rw [sub_zero]
  have hupd : Function.update a j (endGerm B e) j = B ∘ endFlip e := by
    rw [Function.update_self, endGerm_eq_comp_endFlip]
  have hne : ∀ j', j' ≠ j → Function.update a j (endGerm B e) j' = a j' :=
    fun j' hj' => Function.update_of_ne hj' _ _
  refine ⟨h1, h2, fun j' => ?_, fun j' p hp => ?_, fun j₁ j₂ p hp p' hp' heq => ?_,
    fun i j' s t ht p hp => ?_, fun j' p hp => ?_, fun j' => ?_, fun i => ?_⟩
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd]
      exact hsm.comp (contDiff_endFlip e).contMDiff.contMDiffOn hmaps
    · rw [hne j' hj']
      exact h3 j'
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd]
      exact KRel.injective_mfderivWithin_comp_of_within hsm hD hmaps hp
        (((contDiff_endFlip e).differentiable (by simp)) p).differentiableWithinAt
        (injective_fderivWithin_endFlip e (hD p hp)) (himm _ (hmaps hp))
    · rw [hne j' hj']
      exact h4 j' p hp
  · by_cases hj₁ : j₁ = j <;> by_cases hj₂ : j₂ = j
    · subst hj₁
      subst hj₂
      rw [hupd, Function.comp_apply, Function.comp_apply] at heq
      have h10 := hinj (hmaps hp) (hmaps hp') heq
      have h11 := congrArg (endFlip e) h10
      rw [endFlip_endFlip, endFlip_endFlip] at h11
      exact ⟨rfl, h11⟩
    · subst hj₁
      rw [hupd, hne j₂ hj₂, Function.comp_apply] at heq
      exact absurd heq.symm (ha j₂ hj₂ p' hp' _ (hmaps hp))
    · subst hj₂
      rw [hupd, hne j₁ hj₁, Function.comp_apply] at heq
      exact absurd heq (ha j₁ hj₁ p hp _ (hmaps hp'))
    · rw [hne j₁ hj₁, hne j₂ hj₂] at heq
      exact h5 j₁ j₂ p hp p' hp' heq
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd, Function.comp_apply]
      exact hb i s t ht _ (hmaps hp)
    · rw [hne j' hj']
      exact h6 i j' s t ht p hp
  · by_cases hj' : j' = j
    · subst hj'
      rw [hupd, Function.comp_apply]
      obtain ⟨h10, h11⟩ := hbd _ (hmaps hp)
      exact ⟨h10, h11.trans (endFlip_fst_eq_iff e p)⟩
    · rw [hne j' hj']
      exact h7 j' p hp
  · by_cases hj' : j' = j
    · subst hj'
      obtain ⟨i, i', hii⟩ := h8 j'
      refine ⟨i, i', fun t ht => ?_⟩
      rw [Function.update_self, (hends t ht).1, (hends t ht).2]
      exact hii t ht
    · rw [hne j' hj']
      exact h8 j'
  · obtain ⟨j', hj'⟩ := h9 i
    refine ⟨j', ?_⟩
    by_cases hjj : j' = j
    · subst hjj
      have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_lt_zero.le, zero_le_one⟩
      rw [Function.update_self, (hends 0 h00).1, (hends 0 h00).2]
      exact hj'
    · rw [hne j' hjj]
      exact hj'

end Skein
