/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.TangleBands
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Taking a stack of boundary tangles apart

The stack of two stated boundary tangles of a thickened surface `S × ℝ` puts the first at the
positive heights and the second at the negative heights (`Skein.StatedTangle.stack`).  This file
goes the other way: a stated tangle none of whose points has the height `0` is a stack, and the
two layers of a stack are determined by it.

## Main statements

* `Skein.Height.exists_contDiff_up_inverse`, `Skein.Height.exists_contDiff_down_inverse`: changes
  of heights, smooth with positive derivative on the whole line, which undo the two changes of
  heights of a stack away from the height `0`.
* `Skein.Height.mk_up_mem_layers`, `Skein.Height.mk_down_mem_layers`,
  `Skein.Height.layers_injective`, `Skein.Height.preimage_layers`: the points of the two layers
  of a stack of sets.
* `Skein.IsTangleParam.reindex`: some of the bands of a boundary tangle form a boundary tangle.
* `Skein.StatedTangle.exists_eq_stack`: a stated tangle without a point at height `0` is a
  stack.
* `Skein.StatedTangle.stack_injective`: the two layers of a stack determine it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Height

/-! ### Undoing the changes of heights of a stack -/


/-- The weight of the gluing: `0` up to `1 / 2`, `1` from `1` on. -/
private def glueWeight (x : ℝ) : ℝ := Real.smoothTransition (2 * x - 1)

private theorem contDiff_glueWeight : ContDiff ℝ ∞ glueWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem monotone_glueWeight : Monotone glueWeight :=
  Real.smoothTransition.monotone.comp fun x y h => by linarith

/-- The positive function glued from `exp (x - 1) / 4` on the left and the identity on the
right. -/
private def glue (x : ℝ) : ℝ := glueWeight x * x + (1 - glueWeight x) * (Real.exp (x - 1) / 4)

private theorem contDiff_glue : ContDiff ℝ ∞ glue :=
  (contDiff_glueWeight.mul contDiff_id).add
    ((contDiff_const.sub contDiff_glueWeight).mul
      ((Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).div_const _))

private theorem glue_of_one_le {x : ℝ} (hx : 1 ≤ x) : glue x = x := by
  have : glueWeight x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [glue, this]

private theorem glue_pos (x : ℝ) : 0 < glue x := by
  have h0 : 0 ≤ glueWeight x := Real.smoothTransition.nonneg _
  have h1 : glueWeight x ≤ 1 := Real.smoothTransition.le_one _
  have he : 0 < Real.exp (x - 1) / 4 := by positivity
  rcases le_or_gt x (1 / 2) with hx | hx
  · have : glueWeight x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [glue, this, he]
  · unfold glue
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using he
    · have : 0 < glueWeight x * x := mul_pos h (by linarith)
      have : 0 ≤ (1 - glueWeight x) * (Real.exp (x - 1) / 4) :=
        mul_nonneg (by linarith) he.le
      linarith

private theorem deriv_glue_pos (x : ℝ) : 0 < deriv glue x := by
  have hw : HasDerivAt glueWeight (deriv glueWeight x) x :=
    (contDiff_glueWeight.differentiable (by simp) x).hasDerivAt
  have hE : HasDerivAt (fun y : ℝ => Real.exp (y - 1) / 4) (Real.exp (x - 1) / 4) x := by
    have := ((hasDerivAt_id x).sub_const 1).exp.div_const 4
    simpa using this
  have hg : HasDerivAt glue (deriv glueWeight x * x + glueWeight x * 1 +
      ((0 - deriv glueWeight x) * (Real.exp (x - 1) / 4) +
        (1 - glueWeight x) * (Real.exp (x - 1) / 4))) x :=
    (hw.mul (hasDerivAt_id x)).add (((hasDerivAt_const x 1).sub hw).mul hE)
  rw [hg.deriv]
  have h0 : 0 ≤ glueWeight x := Real.smoothTransition.nonneg _
  have h1 : glueWeight x ≤ 1 := Real.smoothTransition.le_one _
  have he : 0 < Real.exp (x - 1) / 4 := by positivity
  have hd : 0 ≤ deriv glueWeight x := monotone_glueWeight.deriv_nonneg
  have key : 0 ≤ deriv glueWeight x * (x - Real.exp (x - 1) / 4) := by
    rcases lt_or_ge x (1 / 2) with hx | hx
    · have hev : glueWeight =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos (by have := mem_Iio.1 hy; linarith)
      rw [hev.deriv_eq]; simp
    rcases le_or_gt x 1 with hx1 | hx1
    · refine mul_nonneg hd ?_
      have : Real.exp (x - 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    · have hev : glueWeight =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        exact Real.smoothTransition.one_of_one_le (by have := mem_Ioi.1 hy; linarith)
      rw [hev.deriv_eq]; simp
  have h2 : 0 < glueWeight x + (1 - glueWeight x) * (Real.exp (x - 1) / 4) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using he
    · have : 0 ≤ (1 - glueWeight x) * (Real.exp (x - 1) / 4) :=
        mul_nonneg (by linarith) he.le
      linarith
  nlinarith [key, h2]

/-- For every positive level there is a change of heights, smooth with positive derivative,
which is the logarithm above that level. -/
theorem exists_contDiff_eq_log {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ ∀ t, ε ≤ t → g t = Real.log t := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => glue (t / ε) :=
    contDiff_glue.comp (contDiff_id.div_const ε)
  refine ⟨fun t => Real.log ε + Real.log (glue (t / ε)), ?_, fun t => ?_, fun t ht => ?_⟩
  · exact contDiff_const.add (ContDiff.log hc fun t => (glue_pos _).ne')
  · have hg : HasDerivAt glue (deriv glue (t / ε)) (t / ε) :=
      (contDiff_glue.differentiable (by simp) _).hasDerivAt
    have hdiv : HasDerivAt (fun y : ℝ => y / ε) (1 / ε) t := by
      simpa using (hasDerivAt_id t).div_const ε
    have hcomp : HasDerivAt (fun y : ℝ => glue (y / ε)) (deriv glue (t / ε) * (1 / ε)) t :=
      HasDerivAt.comp (h₂ := glue) t hg hdiv
    have h := (HasDerivAt.log hcomp (glue_pos _).ne').const_add (Real.log ε)
    rw [h.deriv]
    have h1 := deriv_glue_pos (t / ε)
    have h2 := glue_pos (t / ε)
    positivity
  · have h1 : 1 ≤ t / ε := (one_le_div hε).2 ht
    change Real.log ε + Real.log (glue (t / ε)) = Real.log t
    rw [glue_of_one_le h1, ← Real.log_mul hε.ne' (by positivity), mul_div_cancel₀ _ hε.ne']

/-- For every positive level there is a change of heights, smooth with positive derivative,
which undoes `Skein.Height.up` above that level. -/
theorem exists_contDiff_up_inverse {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ ∀ t, ε ≤ t → up (g t) = t := by
  obtain ⟨g, hg, hd, hlog⟩ := exists_contDiff_eq_log hε
  refine ⟨g, hg, hd, fun t ht => ?_⟩
  rw [hlog t ht, up, Real.exp_log (hε.trans_le ht)]

/-- For every positive level there is a change of heights, smooth with positive derivative,
which undoes `Skein.Height.down` below the opposite level. -/
theorem exists_contDiff_down_inverse {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ ∀ t, t ≤ -ε → down (g t) = t := by
  obtain ⟨g, hg, hd, hlog⟩ := exists_contDiff_eq_log hε
  refine ⟨fun t => -g (-t), (hg.comp contDiff_neg).neg, fun t => ?_, fun t ht => ?_⟩
  · have h1 : HasDerivAt g (deriv g (-t)) (-t) := (hg.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => -y) (-1) t := (hasDerivAt_id t).neg
    have h3 : HasDerivAt (fun y : ℝ => g (-y)) (deriv g (-t) * -1) t :=
      HasDerivAt.comp (h₂ := g) t h1 h2
    have h4 : HasDerivAt (fun y : ℝ => -g (-y)) (-(deriv g (-t) * -1)) t := h3.neg
    rw [h4.deriv]
    have := hd (-t)
    linarith
  · have h1 : ε ≤ -t := by linarith
    change down (-g (-t)) = t
    rw [hlog (-t) h1, down, neg_neg, Real.exp_log (hε.trans_le h1), neg_neg]

/-! ### The layers of a stack of sets -/

section Layers

variable {M N : Type*}

/-- A point lies in the image of a set under a change of heights exactly when the point over
the same base point at a height with the given image lies in the set. -/
theorem mem_image_prodMap_id {h : ℝ → ℝ} {A : Set (M × ℝ)} {p : M × ℝ} :
    p ∈ Prod.map (id : M → M) h '' A ↔ ∃ t, h t = p.2 ∧ (p.1, t) ∈ A := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, rfl, hq⟩
  · rintro ⟨t, ht, hA⟩
    exact ⟨(p.1, t), hA, Prod.ext rfl ht⟩

/-- The points of the upper layer of a stack. -/
theorem mk_up_mem_layers {A B : Set (M × ℝ)} {z : M} {t : ℝ} :
    (z, Height.up t) ∈ Prod.map (id : M → M) Height.up '' A ∪
      Prod.map (id : M → M) Height.down '' B ↔ (z, t) ∈ A := by
  rw [mem_union, mem_image_prodMap_id, mem_image_prodMap_id]
  constructor
  · rintro (⟨t', ht', hA⟩ | ⟨t', ht', -⟩)
    · rwa [← Height.injective_up ht']
    · exact absurd ht'.symm (Height.up_ne_down _ _)
  · exact fun h => Or.inl ⟨t, rfl, h⟩

/-- The points of the lower layer of a stack. -/
theorem mk_down_mem_layers {A B : Set (M × ℝ)} {z : M} {t : ℝ} :
    (z, Height.down t) ∈ Prod.map (id : M → M) Height.up '' A ∪
      Prod.map (id : M → M) Height.down '' B ↔ (z, t) ∈ B := by
  rw [mem_union, mem_image_prodMap_id, mem_image_prodMap_id]
  constructor
  · rintro (⟨t', ht', -⟩ | ⟨t', ht', hB⟩)
    · exact absurd ht' (Height.up_ne_down _ _)
    · rwa [← Height.injective_down ht']
  · exact fun h => Or.inr ⟨t, rfl, h⟩

/-- The two layers of a stack determine it. -/
theorem layers_injective {A A' B B' : Set (M × ℝ)}
    (h : Prod.map (id : M → M) Height.up '' A ∪ Prod.map (id : M → M) Height.down '' B =
      Prod.map (id : M → M) Height.up '' A' ∪ Prod.map (id : M → M) Height.down '' B') :
    A = A' ∧ B = B' := by
  constructor
  · ext ⟨z, t⟩
    rw [← mk_up_mem_layers (B := B), h, mk_up_mem_layers]
  · ext ⟨z, t⟩
    rw [← mk_down_mem_layers (A := A), h, mk_down_mem_layers]

/-- No point of a stack has the height `0`. -/
theorem snd_ne_zero_of_mem_layers {A B : Set (M × ℝ)} {p : M × ℝ}
    (hp : p ∈ Prod.map (id : M → M) Height.up '' A ∪ Prod.map (id : M → M) Height.down '' B) :
    p.2 ≠ 0 := by
  rcases hp with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
  · exact (Height.up_pos q.2).ne'
  · exact (Height.down_neg q.2).ne

/-- The preimage of a stack under a map of the base is the stack of the preimages. -/
theorem preimage_layers (j : N → M) (A B : Set (M × ℝ)) :
    Prod.map j (id : ℝ → ℝ) ⁻¹' (Prod.map (id : M → M) Height.up '' A ∪
        Prod.map (id : M → M) Height.down '' B) =
      Prod.map (id : N → N) Height.up '' (Prod.map j (id : ℝ → ℝ) ⁻¹' A) ∪
        Prod.map (id : N → N) Height.down '' (Prod.map j (id : ℝ → ℝ) ⁻¹' B) := by
  ext p
  simp only [mem_preimage, mem_union, mem_image_prodMap_id, Prod.map_fst, Prod.map_snd, id]
  rfl

end Layers

end Skein.Height

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-! ### Subfamilies of the bands of a tangle -/

section Reindex

variable {n m k k' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- Some of the annuli and some of the rectangles of a boundary tangle, listed without
repetition, form a boundary tangle. -/
theorem IsTangleParam.reindex (h : IsTangleParam I X c a) {e : Fin k → Fin n}
    (he : Function.Injective e) {e' : Fin k' → Fin m} (he' : Function.Injective e') :
    IsTangleParam I X (fun l => c (e l)) fun l => a (e' l) := by
  obtain ⟨⟨⟨b1, b2, b3, b4, b5⟩, h2, h3, h4, h5, h6⟩, h7, h8, h9⟩ := h
  have hsubc : bandSet (fun l => c (e l)) ⊆ bandSet c := by
    rintro x ⟨l, s, t, ht, rfl⟩
    exact ⟨e l, s, t, ht, rfl⟩
  have hsuba : arcBandSet (fun l => a (e' l)) ⊆ arcBandSet a := by
    intro x hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨e' l, hl⟩
  have hsub : bandSystemSet (fun l => c (e l)) (fun l => a (e' l)) ⊆ bandSystemSet c a :=
    union_subset_union hsubc hsuba
  refine ⟨⟨⟨fun l => b1 (e l), fun l => b2 (e l), fun l => b3 (e l),
    fun l l' s t s' t' ht ht' heq => ?_, fun l => b5 (e l)⟩, fun l => h2 (e' l),
    fun l => h3 (e' l), fun l l' p hp p' hp' heq => ?_, fun l => h5 (e' l),
    h6.mono hsubc hsuba⟩, fun l => h7 (e' l), fun l => h8 (e' l),
    fun p hp q hq => h9 p (hsub hp) q (hsub hq)⟩
  · obtain ⟨h1, hr⟩ := b4 (e l) (e l') s t s' t' ht ht' heq
    exact ⟨he h1, hr⟩
  · obtain ⟨h1, hr⟩ := h4 (e' l) (e' l') p hp p' hp' heq
    exact ⟨he' h1, hr⟩

/-- The indices with a given property can be listed without repetition. -/
theorem exists_enumeration_of_pred (P : Fin n → Prop) :
    ∃ (k : ℕ) (e : Fin k → Fin n), Function.Injective e ∧ (∀ l, P (e l)) ∧
      ∀ i, P i → ∃ l, e l = i := by
  classical
  let T := {i : Fin n // P i}
  refine ⟨Fintype.card T, fun l => ((Fintype.equivFin T).symm l).1, fun l l' h => ?_,
    fun l => ((Fintype.equivFin T).symm l).2, fun i hi => ⟨Fintype.equivFin T ⟨i, hi⟩, ?_⟩⟩
  · exact (Fintype.equivFin T).symm.injective (Subtype.ext h)
  · simp

end Reindex

/-! ### Taking a stack apart -/

section Unstack

/-- A connected set of the thickened surface without a point at height `0` lies above the
height `0` or below it. -/
theorem pos_or_neg_of_isPreconnected {A : Set (S × ℝ)} (hA : IsPreconnected A)
    (h0 : ∀ p ∈ A, p.2 ≠ 0) : (∀ p ∈ A, 0 < p.2) ∨ ∀ p ∈ A, p.2 < 0 := by
  have hu : IsOpen {p : S × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have hv : IsOpen {p : S × ℝ | p.2 < 0} := isOpen_lt continuous_snd continuous_const
  have hd : Disjoint {p : S × ℝ | 0 < p.2} {p : S × ℝ | p.2 < 0} :=
    Set.disjoint_left.2 fun p (hp : 0 < p.2) (hp' : p.2 < 0) => lt_asymm hp hp'
  have hcov : A ⊆ {p : S × ℝ | 0 < p.2} ∪ {p : S × ℝ | p.2 < 0} := fun p hp =>
    (lt_or_gt_of_ne (h0 p hp)).symm
  exact (hA.subset_or_subset hu hv hd hcov).imp (fun h p hp => h hp) fun h p hp => h hp

/-- **A stated tangle without a point at height `0` is a stack**: its bands above the height
`0` and its bands below it are two stated tangles moved to the positive and to the negative
heights. -/
theorem StatedTangle.exists_eq_stack (Q : StatedTangle I X L) (hQ : ∀ p ∈ Q.1.1, p.2 ≠ 0) :
    ∃ P₁ P₂ : StatedTangle I X L, Q = P₁.stack P₂ := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := Q.2
  -- a level below which no band comes close to the height `0`
  obtain ⟨ε, hε, hlev⟩ : ∃ ε > 0, ∀ p ∈ Q.1.1, ε ≤ |p.2| := by
    rcases Q.1.1.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := Q.isCompact.exists_isMinOn h
        (f := fun p : S × ℝ => |p.2|) continuous_snd.abs.continuousOn
      exact ⟨|p₀.2|, abs_pos.2 (hQ p₀ hp₀), fun p hp => isMinOn_iff.1 hmin p hp⟩
  obtain ⟨g₁, hg₁, hd₁, hinv₁⟩ := Height.exists_contDiff_up_inverse hε
  obtain ⟨g₂, hg₂, hd₂, hinv₂⟩ := Height.exists_contDiff_down_inverse hε
  have hcQ : ∀ i s t, |t| ≤ 1 → c i (s, t) ∈ Q.1.1 := fun i s t ht => by
    rw [hB]
    exact Or.inl ⟨i, s, t, ht, rfl⟩
  have haQ : ∀ j, ∀ p ∈ bandRect, a j p ∈ Q.1.1 := fun j p hp => by
    rw [hB]
    exact Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  -- every band lies above the height `0` or below it
  have hcsign : ∀ i, (∀ s t, |t| ≤ 1 → 0 < (c i (s, t)).2) ∨
      ∀ s t, |t| ≤ 1 → (c i (s, t)).2 < 0 := by
    intro i
    have hpre : IsPreconnected (c i '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (hpar.1.1.1 i).continuous.continuousOn
    have hmem : ∀ s t, |t| ≤ 1 → c i (s, t) ∈ c i '' (univ ×ˢ Icc (-1 : ℝ) 1) :=
      fun s t ht => ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    refine (pos_or_neg_of_isPreconnected hpre ?_).imp (fun h s t ht => h _ (hmem s t ht))
      fun h s t ht => h _ (hmem s t ht)
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact hQ _ (hcQ i s t (abs_le.2 ht))
  have hasign : ∀ j, (∀ p ∈ bandRect, 0 < (a j p).2) ∨ ∀ p ∈ bandRect, (a j p).2 < 0 := by
    intro j
    have hpre : IsPreconnected (a j '' bandRect) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hpar.1.2.1 j).continuousOn
    refine (pos_or_neg_of_isPreconnected hpre ?_).imp (fun h p hp => h _ ⟨p, hp, rfl⟩)
      fun h p hp => h _ ⟨p, hp, rfl⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hQ _ (haQ j p hp)
  obtain ⟨k₁, e₁, he₁, hpos, hsurj₁⟩ :=
    exists_enumeration_of_pred fun i => ∀ s t, |t| ≤ 1 → 0 < (c i (s, t)).2
  obtain ⟨k₂, e₂, he₂, hneg, hsurj₂⟩ :=
    exists_enumeration_of_pred fun i => ∀ s t, |t| ≤ 1 → (c i (s, t)).2 < 0
  obtain ⟨k₁', e₁', he₁', hpos', hsurj₁'⟩ :=
    exists_enumeration_of_pred fun j => ∀ p ∈ bandRect, 0 < (a j p).2
  obtain ⟨k₂', e₂', he₂', hneg', hsurj₂'⟩ :=
    exists_enumeration_of_pred fun j => ∀ p ∈ bandRect, (a j p).2 < 0
  -- the bands and the ends of the two subfamilies
  have hset₁ : bandSystemSet (fun l => c (e₁ l)) (fun l => a (e₁' l)) =
      Q.1.1 ∩ {p | 0 < p.2} := by
    ext x
    constructor
    · rintro (⟨l, s, t, ht, rfl⟩ | hx)
      · exact ⟨hcQ _ s t ht, hpos l s t ht⟩
      · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨haQ _ p hp, hpos' l p hp⟩
    · rintro ⟨hx, hx0⟩
      rw [hB] at hx
      rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
      · rcases hcsign i with h | h
        · obtain ⟨l, rfl⟩ := hsurj₁ i h
          exact Or.inl ⟨l, s, t, ht, rfl⟩
        · exact absurd hx0 (not_lt.2 (h s t ht).le)
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        rcases hasign j with h | h
        · obtain ⟨l, rfl⟩ := hsurj₁' j h
          exact Or.inr (mem_iUnion.2 ⟨l, p, hp, rfl⟩)
        · exact absurd hx0 (not_lt.2 (h p hp).le)
  have hset₂ : bandSystemSet (fun l => c (e₂ l)) (fun l => a (e₂' l)) =
      Q.1.1 ∩ {p | p.2 < 0} := by
    ext x
    constructor
    · rintro (⟨l, s, t, ht, rfl⟩ | hx)
      · exact ⟨hcQ _ s t ht, hneg l s t ht⟩
      · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hx
        exact ⟨haQ _ p hp, hneg' l p hp⟩
    · rintro ⟨hx, hx0⟩
      rw [hB] at hx
      rcases hx with ⟨i, s, t, ht, rfl⟩ | hx
      · rcases hcsign i with h | h
        · exact absurd hx0 (not_lt.2 (h s t ht).le)
        · obtain ⟨l, rfl⟩ := hsurj₂ i h
          exact Or.inl ⟨l, s, t, ht, rfl⟩
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        rcases hasign j with h | h
        · exact absurd hx0 (not_lt.2 (h p hp).le)
        · obtain ⟨l, rfl⟩ := hsurj₂' j h
          exact Or.inr (mem_iUnion.2 ⟨l, p, hp, rfl⟩)
  have h0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨le_rfl, zero_le_one⟩, hs⟩
  have h1 : ∀ s ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), s) ∈ bandRect := fun s hs =>
    ⟨⟨zero_le_one, le_rfl⟩, hs⟩
  have hends₁ : ∀ l, bandEnds (fun j => a (e₁' j)) (fun j => σ (e₁' j)) l =
      Q.1.2 l ∩ {p | 0 < p.2} := by
    intro l
    rw [he]
    ext x
    constructor
    · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
      · exact ⟨⟨e₁' j, s, hs, Or.inl ⟨hσ, rfl⟩⟩, hpos' j _ (h0 s hs)⟩
      · exact ⟨⟨e₁' j, s, hs, Or.inr ⟨hσ, rfl⟩⟩, hpos' j _ (h1 s hs)⟩
    · rintro ⟨⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩, hx0⟩
      · rcases hasign j with h | h
        · obtain ⟨j', rfl⟩ := hsurj₁' j h
          exact ⟨j', s, hs, Or.inl ⟨hσ, rfl⟩⟩
        · exact absurd hx0 (not_lt.2 (h _ (h0 s hs)).le)
      · rcases hasign j with h | h
        · obtain ⟨j', rfl⟩ := hsurj₁' j h
          exact ⟨j', s, hs, Or.inr ⟨hσ, rfl⟩⟩
        · exact absurd hx0 (not_lt.2 (h _ (h1 s hs)).le)
  have hends₂ : ∀ l, bandEnds (fun j => a (e₂' j)) (fun j => σ (e₂' j)) l =
      Q.1.2 l ∩ {p | p.2 < 0} := by
    intro l
    rw [he]
    ext x
    constructor
    · rintro ⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩
      · exact ⟨⟨e₂' j, s, hs, Or.inl ⟨hσ, rfl⟩⟩, hneg' j _ (h0 s hs)⟩
      · exact ⟨⟨e₂' j, s, hs, Or.inr ⟨hσ, rfl⟩⟩, hneg' j _ (h1 s hs)⟩
    · rintro ⟨⟨j, s, hs, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩, hx0⟩
      · rcases hasign j with h | h
        · exact absurd hx0 (not_lt.2 (h _ (h0 s hs)).le)
        · obtain ⟨j', rfl⟩ := hsurj₂' j h
          exact ⟨j', s, hs, Or.inl ⟨hσ, rfl⟩⟩
      · rcases hasign j with h | h
        · exact absurd hx0 (not_lt.2 (h _ (h1 s hs)).le)
        · obtain ⟨j', rfl⟩ := hsurj₂' j h
          exact ⟨j', s, hs, Or.inr ⟨hσ, rfl⟩⟩
  -- the two tangles
  let P₁ : StatedTangle I X L :=
    ⟨(Prod.map id g₁ '' (Q.1.1 ∩ {p | 0 < p.2}),
      fun l => Prod.map id g₁ '' (Q.1.2 l ∩ {p | 0 < p.2})),
      k₁, k₁', _, _, fun j => σ (e₁' j),
      TangleStack.isTangleParam_push (hpar.reindex he₁ he₁') hg₁ hd₁,
      by rw [TangleStack.bandSystemSet_comp, hset₁],
      by funext l; rw [TangleStack.bandEnds_comp, hends₁]⟩
  let P₂ : StatedTangle I X L :=
    ⟨(Prod.map id g₂ '' (Q.1.1 ∩ {p | p.2 < 0}),
      fun l => Prod.map id g₂ '' (Q.1.2 l ∩ {p | p.2 < 0})),
      k₂, k₂', _, _, fun j => σ (e₂' j),
      TangleStack.isTangleParam_push (hpar.reindex he₂ he₂') hg₂ hd₂,
      by rw [TangleStack.bandSystemSet_comp, hset₂],
      by funext l; rw [TangleStack.bandEnds_comp, hends₂]⟩
  have hendsQ : ∀ l, Q.1.2 l ⊆ Q.1.1 := by
    intro l x hx
    rw [he] at hx
    obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hx
    · exact haQ j _ (h0 s hs)
    · exact haQ j _ (h1 s hs)
  have hL₁ : ∀ A : Set (S × ℝ), A ⊆ Q.1.1 →
      Prod.map id Height.up '' (Prod.map id g₁ '' (A ∩ {p | 0 < p.2})) = A ∩ {p | 0 < p.2} := by
    intro A hA
    refine Set.LeftInvOn.image_image fun p hp => Prod.ext rfl (hinv₁ p.2 ?_)
    have := hlev p (hA hp.1)
    rwa [abs_of_pos hp.2] at this
  have hL₂ : ∀ A : Set (S × ℝ), A ⊆ Q.1.1 →
      Prod.map id Height.down '' (Prod.map id g₂ '' (A ∩ {p | p.2 < 0})) =
        A ∩ {p | p.2 < 0} := by
    intro A hA
    refine Set.LeftInvOn.image_image fun p hp => Prod.ext rfl (hinv₂ p.2 ?_)
    have := hlev p (hA hp.1)
    rw [abs_of_neg hp.2] at this
    linarith
  have hsplit : ∀ A : Set (S × ℝ), A ⊆ Q.1.1 → A = A ∩ {p | 0 < p.2} ∪ A ∩ {p | p.2 < 0} := by
    intro A hA
    ext p
    constructor
    · intro hp
      rcases lt_or_gt_of_ne (hQ p (hA hp)) with h | h
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  refine ⟨P₁, P₂, Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
  · change Q.1.1 = Prod.map id Height.up '' (Prod.map id g₁ '' (Q.1.1 ∩ {p | 0 < p.2})) ∪
      Prod.map id Height.down '' (Prod.map id g₂ '' (Q.1.1 ∩ {p | p.2 < 0}))
    rw [hL₁ _ subset_rfl, hL₂ _ subset_rfl]
    exact hsplit _ subset_rfl
  · change Q.1.2 l = Prod.map id Height.up '' (Prod.map id g₁ '' (Q.1.2 l ∩ {p | 0 < p.2})) ∪
      Prod.map id Height.down '' (Prod.map id g₂ '' (Q.1.2 l ∩ {p | p.2 < 0}))
    rw [hL₁ _ (hendsQ l), hL₂ _ (hendsQ l)]
    exact hsplit _ (hendsQ l)

end Unstack

/-! ### The layers of a stack of tangles -/

namespace StatedTangle

/-- The bands of a stack. -/
theorem stack_fst (T₁ T₂ : StatedTangle I X L) :
    (T₁.stack T₂).1.1 = Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' T₂.1.1 :=
  rfl

/-- The ends of a stack. -/
theorem stack_snd (T₁ T₂ : StatedTangle I X L) (l : L) :
    (T₁.stack T₂).1.2 l =
      Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' T₂.1.2 l :=
  rfl

/-- The two layers of a stack determine it. -/
theorem stack_injective {T₁ T₂ T₁' T₂' : StatedTangle I X L}
    (h : T₁.stack T₂ = T₁'.stack T₂') : T₁ = T₁' ∧ T₂ = T₂' := by
  have h1 : (T₁.stack T₂).1.1 = (T₁'.stack T₂').1.1 := by rw [h]
  have h2 : ∀ l, (T₁.stack T₂).1.2 l = (T₁'.stack T₂').1.2 l := fun l => by rw [h]
  exact ⟨Subtype.ext (Prod.ext (Height.layers_injective h1).1
      (funext fun l => (Height.layers_injective (h2 l)).1)),
    Subtype.ext (Prod.ext (Height.layers_injective h1).2
      (funext fun l => (Height.layers_injective (h2 l)).2))⟩

/-- The ends of a stated tangle are points of its bands. -/
theorem snd_subset_fst (T : StatedTangle I X L) (l : L) : T.1.2 l ⊆ T.1.1 := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  rw [hB, he]
  rintro x ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨⟨le_rfl, zero_le_one⟩, hs⟩, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨⟨zero_le_one, le_rfl⟩, hs⟩, rfl⟩)

/-- A stated tangle without bands is the empty tangle. -/
theorem eq_empty_of_fst_eq (T : StatedTangle I X L) (h : T.1.1 = ∅) : T = empty I X L :=
  Subtype.ext (Prod.ext h (funext fun l => subset_empty_iff.1 (h ▸ T.snd_subset_fst l)))

end StatedTangle

end Skein
