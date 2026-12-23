/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.RectTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two parametrisations of one rectangle of a boundary tangle

Let a rectangle `a j` of a boundary tangle and a rectangle `a' j'` of another one be the same
set.  The transition `θ = Skein.rectTransition (a' j') (a j)` between them is a smooth map of
the closed rectangle `[0, 1] × [-1, 1]` to itself with injective derivative
(`Skein.IsTangleParam.contDiffOn_rectTransition`,
`Skein.IsTangleParam.injective_fderivWithin_rectTransition`).  It maps the two ends `t = 0, 1` to
the two ends, upwards (`Skein.IsTangleParam.rectTransition_fst_eq_iff`,
`Skein.IsTangleParam.strictMonoOn_rectTransition_end`), the lower side `s = -1` to the lower side
and the upper side to the upper side (`Skein.IsTangleParam.rectTransition_side`): the ends are
vertical segments run through upwards in both parametrisations.  Near the lower side the lines
`s = const` of the first rectangle are graphs over the first variable of the second one, in one
direction (`Skein.IsTangleParam.exists_pos_forall_fderivWithin_rectTransition`,
`Skein.IsTangleParam.exists_sign_rectTransition`).
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

namespace IsTangleParam

/-- A rectangle of a boundary tangle is embedded. -/
theorem injOn_arc (h : IsTangleParam I X c a) (j : Fin m) : InjOn (a j) bandRect :=
  fun p hp q hq e => (h.1.2.2.2.1 j j p hp q hq e).2

section Pair

variable (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a') {j : Fin m} {j' : Fin m'}
  (hQ : a j '' bandRect = a' j' '' bandRect)

include h h' hQ

/-- The transition maps the ends of the first rectangle, and only them, to the ends of the
second. -/
theorem rectTransition_fst_eq_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    ((rectTransition (a' j') (a j) p).1 = 0 ∨ (rectTransition (a' j') (a j) p).1 = 1) ↔
      (p.1 = 0 ∨ p.1 = 1) := by
  rw [← h.1.2.2.2.2.1 j p hp, ← apply_rectTransition hQ.subset hp]
  exact (h'.1.2.2.2.2.1 j' _ (rectTransition_mem hQ.subset hp)).symm

variable [T2Space S]

/-- The transition is continuous on the rectangle. -/
theorem continuousOn_rectTransition :
    ContinuousOn (rectTransition (a' j') (a j)) bandRect :=
  Skein.continuousOn_rectTransition (h.1.2.1 j).continuousOn (h'.1.2.1 j').continuousOn
    (h'.injOn_arc j') hQ.subset

/-- The transition maps each end of the first rectangle into one end of the second. -/
theorem rectTransition_end_fst {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (rectTransition (a' j') (a j) (t, s)).1 = (rectTransition (a' j') (a j) (t, 0)).1 := by
  set θ := rectTransition (a' j') (a j) with hθ
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1, ((t, x) : ℝ × ℝ) ∈ bandRect := fun x hx => ⟨ht01, hx⟩
  have hval : ∀ x ∈ Icc (-1 : ℝ) 1, (θ (t, x)).1 = 0 ∨ (θ (t, x)).1 = 1 := fun x hx =>
    (rectTransition_fst_eq_iff h h' hQ (hmem x hx)).2 ht
  have hcont : ContinuousOn (fun x : ℝ => (θ (t, x)).1) (Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn ((continuousOn_rectTransition h h' hQ).comp
      (by fun_prop : Continuous fun x : ℝ => ((t, x) : ℝ × ℝ)).continuousOn hmem)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  by_contra hne
  have hsub : uIcc 0 s ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc h0 hs
  have hmid : (1 / 2 : ℝ) ∈ uIcc (θ (t, 0)).1 (θ (t, s)).1 := by
    rcases hval 0 h0 with h1 | h1 <;> rcases hval s hs with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · rw [h1, h2, mem_uIcc]
      norm_num
    · rw [h1, h2, mem_uIcc]
      norm_num
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨x, hx, hx2⟩ := intermediate_value_uIcc (hcont.mono hsub) hmid
  rcases hval x (hsub hx) with h1 | h1 <;>
  · simp only at hx2
    rw [h1] at hx2
    norm_num at hx2

/-- The transition runs through the ends upwards. -/
theorem strictMonoOn_rectTransition_end {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    StrictMonoOn (fun s => (rectTransition (a' j') (a j) (t, s)).2) (Icc (-1 : ℝ) 1) := by
  set θ := rectTransition (a' j') (a j) with hθ
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have ht' : (θ (t, 0)).1 ∈ ({0, 1} : Set ℝ) :=
    (rectTransition_fst_eq_iff h h' hQ (p := (t, 0)) ⟨ht01, h0⟩).2 ht
  have hrepr : ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (t, s) = a' j' ((θ (t, 0)).1, (θ (t, s)).2) := by
    intro s hs
    rw [← rectTransition_end_fst h h' hQ ht hs]
    exact (apply_rectTransition hQ.subset (p := (t, s)) ⟨ht01, hs⟩).symm
  intro s₁ hs₁ s₂ hs₂ hlt
  have h1 : (a j (t, s₁)).2 < (a j (t, s₂)).2 := h.2.2.1 j t ht hs₁ hs₂ hlt
  rw [hrepr s₁ hs₁, hrepr s₂ hs₂] at h1
  exact ((h'.2.2.1 j' _ ht').lt_iff_lt
    (rectTransition_mem hQ.subset (p := (t, s₁)) ⟨ht01, hs₁⟩).2
    (rectTransition_mem hQ.subset (p := (t, s₂)) ⟨ht01, hs₂⟩).2).1 h1

variable [IsManifold I ∞ S]

/-- **The transition is smooth on the closed rectangle.** -/
theorem contDiffOn_rectTransition :
    ContDiffOn ℝ ∞ (rectTransition (a' j') (a j)) bandRect :=
  Skein.contDiffOn_rectTransition (h.1.2.1 j) (h'.1.2.1 j') (h'.injOn_arc j') hQ.subset
    (h'.1.2.2.1 j')

/-- **The derivative of the transition is injective** at every point of the rectangle. -/
theorem injective_fderivWithin_rectTransition {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect p) :=
  Skein.injective_fderivWithin_rectTransition (h.1.2.1 j) (h'.1.2.1 j') (h'.injOn_arc j')
    hQ.subset (h'.1.2.2.1 j') hp (h.1.2.2.1 j p hp)

/-- The transition maps the points of the rectangle off the two sides `s = ± 1` to points off
the two sides. -/
theorem abs_rectTransition_snd_lt {p : ℝ × ℝ} (hp : p ∈ bandRect) (hp2 : |p.2| < 1) :
    |(rectTransition (a' j') (a j) p).2| < 1 := by
  set θ := rectTransition (a' j') (a j) with hθ
  by_cases hint : p.1 ∈ Ioo (0 : ℝ) 1
  · have hpi : p ∈ interior bandRect := by
      rw [interior_bandRect]
      exact ⟨hint, abs_lt.1 hp2⟩
    have h1 := rectTransition_mem_interior (h.1.2.1 j) (h'.1.2.1 j') (h'.injOn_arc j')
      hQ.subset (h'.1.2.2.1 j') hpi (h.1.2.2.1 j p hp)
    rw [interior_bandRect] at h1
    exact abs_lt.2 h1.2
  · have ht : p.1 ∈ ({0, 1} : Set ℝ) := by
      have h1 := hp.1
      rcases h1.1.eq_or_lt with h2 | h2
      · exact Or.inl h2.symm
      · rcases h1.2.eq_or_lt with h3 | h3
        · exact Or.inr h3
        · exact absurd ⟨h2, h3⟩ hint
    have hmono := strictMonoOn_rectTransition_end h h' hQ ht
    have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hlo := hmono hm1 hp.2 (abs_lt.1 hp2).1
    have hhi := hmono hp.2 h1' (abs_lt.1 hp2).2
    have hb1 := (rectTransition_mem hQ.subset (f := a j) (f' := a' j') (p := (p.1, -1))
      ⟨hp.1, hm1⟩).2
    have hb2 := (rectTransition_mem hQ.subset (f := a j) (f' := a' j') (p := (p.1, 1))
      ⟨hp.1, h1'⟩).2
    rw [abs_lt]
    simp only at hlo hhi
    exact ⟨lt_of_le_of_lt hb1.1 hlo, lt_of_lt_of_le hhi hb2.2⟩

end Pair

section Sides

variable [T2Space S] [IsManifold I ∞ S] (h : IsTangleParam I X c a)
  (h' : IsTangleParam I X c' a') {j : Fin m} {j' : Fin m'}
  (hQ : a j '' bandRect = a' j' '' bandRect)

include h h' hQ

/-- The transition maps the two sides `s = ± 1` of the first rectangle to the two sides of the
second. -/
theorem abs_rectTransition_snd_eq_one {p : ℝ × ℝ} (hp : p ∈ bandRect) (hp2 : |p.2| = 1) :
    |(rectTransition (a' j') (a j) p).2| = 1 := by
  have hq := rectTransition_mem hQ.subset (f := a j) (f' := a' j') hp
  by_contra hne
  have hlt : |(rectTransition (a' j') (a j) p).2| < 1 := lt_of_le_of_ne (abs_le.2 hq.2) hne
  have h1 := abs_rectTransition_snd_lt h' h hQ.symm hq hlt
  rw [rectTransition_rectTransition (h.injOn_arc j) hQ.subset hp, hp2] at h1
  exact lt_irrefl _ h1

/-- **The sides correspond.**  The transition maps the lower side of the first rectangle to the
lower side of the second, and the upper side to the upper side. -/
theorem rectTransition_side {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rectTransition (a' j') (a j) (t, -1)).2 = -1 ∧
      (rectTransition (a' j') (a j) (t, 1)).2 = 1 := by
  set θ := rectTransition (a' j') (a j) with hθ
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- along a side the second coordinate is constant
  have hconst : ∀ e : ℝ, |e| = 1 → ∀ x ∈ Icc (0 : ℝ) 1, (θ (x, e)).2 = (θ (0, e)).2 := by
    intro e he x hx
    have heI : e ∈ Icc (-1 : ℝ) 1 := abs_le.1 he.le
    have hmem : ∀ y ∈ Icc (0 : ℝ) 1, ((y, e) : ℝ × ℝ) ∈ bandRect := fun y hy => ⟨hy, heI⟩
    have hval : ∀ y ∈ Icc (0 : ℝ) 1, (θ (y, e)).2 = 1 ∨ (θ (y, e)).2 = -1 := fun y hy =>
      (abs_eq (by norm_num)).1 (abs_rectTransition_snd_eq_one h h' hQ (hmem y hy) he)
    have hcont : ContinuousOn (fun y : ℝ => (θ (y, e)).2) (Icc (0 : ℝ) 1) :=
      continuous_snd.comp_continuousOn ((continuousOn_rectTransition h h' hQ).comp
        (by fun_prop : Continuous fun y : ℝ => ((y, e) : ℝ × ℝ)).continuousOn hmem)
    by_contra hne
    have hsub : uIcc 0 x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc h00 hx
    have hmid : (0 : ℝ) ∈ uIcc (θ (0, e)).2 (θ (x, e)).2 := by
      rcases hval 0 h00 with h1 | h1 <;> rcases hval x hx with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · rw [h1, h2, mem_uIcc]
        norm_num
      · rw [h1, h2, mem_uIcc]
        norm_num
      · exact absurd (h2.trans h1.symm) hne
    obtain ⟨y, hy, hy2⟩ := intermediate_value_uIcc (hcont.mono hsub) hmid
    rcases hval y (hsub hy) with h1 | h1 <;>
    · simp only at hy2
      rw [h1] at hy2
      norm_num at hy2
  -- at the end `t = 0` the lower corner goes to the lower corner
  have hmono := strictMonoOn_rectTransition_end h h' hQ (t := 0) (Or.inl rfl)
  have hlt : (θ (0, -1)).2 < (θ (0, 1)).2 := hmono hm1 h1' (by norm_num)
  have hb1 := (rectTransition_mem hQ.subset (f := a j) (f' := a' j') (p := (0, -1))
    ⟨h00, hm1⟩).2
  have hb2 := (rectTransition_mem hQ.subset (f := a j) (f' := a' j') (p := (0, 1))
    ⟨h00, h1'⟩).2
  have hv1 : (θ (0, -1)).2 = 1 ∨ (θ (0, -1)).2 = -1 :=
    (abs_eq (by norm_num)).1 (abs_rectTransition_snd_eq_one h h' hQ (p := (0, -1))
      ⟨h00, hm1⟩ (by simp))
  have hv2 : (θ (0, 1)).2 = 1 ∨ (θ (0, 1)).2 = -1 :=
    (abs_eq (by norm_num)).1 (abs_rectTransition_snd_eq_one h h' hQ (p := (0, 1))
      ⟨h00, h1'⟩ (by simp))
  constructor
  · rw [hconst (-1) (by simp) t ht]
    rcases hv1 with h1 | h1
    · rw [h1] at hlt
      exact absurd hb2.2 (not_le.2 hlt)
    · exact h1
  · rw [hconst 1 (by simp) t ht]
    rcases hv2 with h1 | h1
    · exact h1
    · rw [h1] at hlt
      exact absurd hb1.1 (not_le.2 hlt)

/-- **The transition near the lower side.**  At the points of the rectangle near the lower side
the derivative of the transition is close to a triangular matrix with positive second diagonal
entry: the second coordinate of the transition increases across the rectangle, and the product
of the off-diagonal entries is smaller than the product of the diagonal entries. -/
theorem exists_pos_forall_fderivWithin_rectTransition :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) (-1 + δ),
      |(fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s) (0, 1)).1 *
          (fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s) (1, 0)).2| <
        |(fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s) (1, 0)).1 *
          (fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s) (0, 1)).2| ∧
      0 < (fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s) (0, 1)).2 := by
  set θ := rectTransition (a' j') (a j) with hθ
  set D := fderivWithin ℝ θ bandRect with hD
  have hθs : ContDiffOn ℝ ∞ θ bandRect := contDiffOn_rectTransition h h' hQ
  have hDc : ContinuousOn D bandRect :=
    hθs.continuousOn_fderivWithin uniqueDiffOn_bandRect (by simp)
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  -- the derivative at the points of the lower side
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, -1) (1, 0)).2 = 0 ∧ 0 < (D (t, -1) (0, 1)).2 ∧
      (D (t, -1) (1, 0)).1 ≠ 0 := by
    intro t ht
    have hp : ((t, -1) : ℝ × ℝ) ∈ bandRect := ⟨ht, hm1⟩
    have hθd : HasFDerivWithinAt θ (D (t, -1)) bandRect (t, -1) :=
      ((hθs _ hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hinj : Function.Injective (D (t, -1)) :=
      injective_fderivWithin_rectTransition h h' hQ hp
    -- along the side the second coordinate is constant
    have e1 : (D (t, -1) (1, 0)).2 = 0 := by
      have hγ : HasDerivWithinAt (fun x : ℝ => ((x, -1) : ℝ × ℝ)) (1, 0) (Icc (0 : ℝ) 1) t :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (-1 : ℝ))).hasDerivWithinAt
      have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun x : ℝ => ((x, -1) : ℝ × ℝ)) t hθd hγ (fun x hx => ⟨hx, hm1⟩)
      have hsnd : HasDerivWithinAt (fun x : ℝ => (θ (x, -1)).2) ((D (t, -1) (1, 0)).2)
          (Icc (0 : ℝ) 1) t :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt t hcomp
      have hconst : HasDerivWithinAt (fun x : ℝ => (θ (x, -1)).2) 0 (Icc (0 : ℝ) 1) t :=
        (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (-1 : ℝ)).congr
          (fun x hx => (rectTransition_side h h' hQ hx).1) (rectTransition_side h h' hQ ht).1
      exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ hsnd hconst
    -- across the side the second coordinate does not decrease
    have e2 : 0 ≤ (D (t, -1) (0, 1)).2 := by
      have hmin : IsLocalMinOn (fun q => (θ q).2) bandRect (t, -1) := by
        refine IsMinOn.localize (isMinOn_iff.2 fun q hq => ?_)
        rw [(rectTransition_side h h' hQ ht).1]
        exact (rectTransition_mem hQ.subset hq).2.1
      have hd2 : HasFDerivWithinAt (fun q => (θ q).2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (D (t, -1))) bandRect (t, -1) :=
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasFDerivWithinAt (t, -1) hθd
      have hcone : ((0 : ℝ), (1 : ℝ)) ∈ posTangentConeAt bandRect ((t, -1) : ℝ × ℝ) := by
        refine mem_posTangentConeAt_of_segment_subset (convex_bandRect.segment_subset hp ?_)
        show ((t, -1) : ℝ × ℝ) + (0, 1) ∈ bandRect
        exact ⟨by simpa using ht, by norm_num⟩
      exact hmin.hasFDerivWithinAt_nonneg hd2 hcone
    have e3 : (D (t, -1) (1, 0)).1 ≠ 0 := by
      intro h0
      have h1 : D (t, -1) (1, 0) = D (t, -1) 0 := by
        rw [map_zero]
        exact Prod.ext h0 e1
      have h2 := congrArg Prod.fst (hinj h1)
      simp at h2
    have e4 : (D (t, -1) (0, 1)).2 ≠ 0 := by
      intro h0
      set α := (D (t, -1) (1, 0)).1 with hα
      set β := (D (t, -1) (0, 1)).1 with hβ
      have h1 : D (t, -1) (-β, α) = D (t, -1) 0 := by
        have h2 : ((-β, α) : ℝ × ℝ) = α • ((0 : ℝ), (1 : ℝ)) - β • ((1 : ℝ), (0 : ℝ)) := by
          ext <;> simp
        rw [h2, map_sub, map_smul, map_smul, map_zero]
        ext
        · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
          rw [← hα, ← hβ]
          ring
        · simp [h0, e1]
      have h3 := congrArg Prod.snd (hinj h1)
      exact e3 h3
    exact ⟨e1, lt_of_le_of_ne e2 (Ne.symm e4), e3⟩
  -- the two inequalities hold on a relatively open subset of the rectangle
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q =>
    (|(D q (1, 0)).1 * (D q (0, 1)).2| - |(D q (0, 1)).1 * (D q (1, 0)).2|, (D q (0, 1)).2)
    with hΦ
  have hΦc : ContinuousOn Φ bandRect := by
    have h1 : ContinuousOn (fun q => D q (1, 0)) bandRect := hDc.clm_apply continuousOn_const
    have h2 : ContinuousOn (fun q => D q (0, 1)) bandRect := hDc.clm_apply continuousOn_const
    have h11 := continuous_fst.comp_continuousOn h1
    have h12 := continuous_snd.comp_continuousOn h1
    have h21 := continuous_fst.comp_continuousOn h2
    have h22 := continuous_snd.comp_continuousOn h2
    exact (((h11.mul h22).abs).sub ((h21.mul h12).abs)).prodMk h22
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hΦc (Ioi 0 ×ˢ Ioi 0) (isOpen_Ioi.prod isOpen_Ioi)
  have hsideO : Icc (0 : ℝ) 1 ×ˢ ({-1} : Set ℝ) ⊆ O := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    have h1 : ((t, -1) : ℝ × ℝ) ∈ Φ ⁻¹' (Ioi 0 ×ˢ Ioi 0) ∩ bandRect := by
      obtain ⟨e1, e2, e3⟩ := hside t ht
      refine ⟨⟨?_, e2⟩, ht, hm1⟩
      show 0 < |(D (t, -1) (1, 0)).1 * (D (t, -1) (0, 1)).2| -
        |(D (t, -1) (0, 1)).1 * (D (t, -1) (1, 0)).2|
      rw [e1, mul_zero, abs_zero, sub_zero]
      exact abs_pos.2 (mul_ne_zero e3 e2.ne')
    rw [hOeq] at h1
    exact h1.1
  obtain ⟨U, V, -, hV, hsU, htV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hsideO
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV (-1) (htV rfl)
  refine ⟨min (ε / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, ?_⟩
  intro t ht s hs
  have hs1 : s ≤ -1 + ε / 2 := hs.2.trans (by linarith [min_le_left (ε / 2) 1])
  have hs2 : s ≤ -1 + 1 := hs.2.trans (by linarith [min_le_right (ε / 2) 1])
  have hsV : s ∈ V := by
    refine hεV ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1]
  have hmem : ((t, s) : ℝ × ℝ) ∈ O ∩ bandRect :=
    ⟨hUV ⟨hsU ht, hsV⟩, ht, hs.1, by linarith⟩
  rw [← hOeq] at hmem
  obtain ⟨⟨h1, h2⟩, -⟩ := hmem
  exact ⟨sub_pos.1 h1, h2⟩

/-- **The direction of the transition.**  If the first coordinate of the transition has nonzero
derivative along a line `s = const` of the first rectangle, this line goes from the end `t = 0`
to the end `t = 1` of the second rectangle with increasing first coordinate, or from the end
`t = 1` to the end `t = 0` with decreasing first coordinate. -/
theorem exists_sign_rectTransition {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1,
      (fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s₀) (1, 0)).1 ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        0 < ε * (fderivWithin ℝ (rectTransition (a' j') (a j)) bandRect (t, s₀) (1, 0)).1) ∧
      (rectTransition (a' j') (a j) (0, s₀)).1 = (1 - ε) / 2 ∧
      (rectTransition (a' j') (a j) (1, s₀)).1 = (1 + ε) / 2 := by
  set θ := rectTransition (a' j') (a j) with hθ
  set D := fderivWithin ℝ θ bandRect with hD
  have hθs : ContDiffOn ℝ ∞ θ bandRect := contDiffOn_rectTransition h h' hQ
  have hDc : ContinuousOn D bandRect :=
    hθs.continuousOn_fderivWithin uniqueDiffOn_bandRect (by simp)
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ((x, s₀) : ℝ × ℝ) ∈ bandRect := fun x hx => ⟨hx, hs₀⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set α : ℝ → ℝ := fun t => (D (t, s₀) (1, 0)).1 with hα
  have hαc : ContinuousOn α (Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (((hDc.clm_apply continuousOn_const).comp
      (by fun_prop : Continuous fun x : ℝ => ((x, s₀) : ℝ × ℝ)).continuousOn hmem))
  -- the first coordinate along the line
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ => (θ (x, s₀)).1) (α t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hθd : HasFDerivWithinAt θ (D (t, s₀)) bandRect (t, s₀) :=
      ((hθs _ (hmem t ht)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hγ : HasDerivWithinAt (fun x : ℝ => ((x, s₀) : ℝ × ℝ)) (1, 0) (Icc (0 : ℝ) 1) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t s₀)).hasDerivWithinAt
    have hcomp := HasFDerivWithinAt.comp_hasDerivWithinAt
      (f := fun x : ℝ => ((x, s₀) : ℝ × ℝ)) t hθd hγ hmem
    exact (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivWithinAt t hcomp
  have hcont : ContinuousOn (fun x : ℝ => (θ (x, s₀)).1) (Icc (0 : ℝ) 1) := fun t ht =>
    (hder t ht).continuousWithinAt
  have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv (fun x : ℝ => (θ (x, s₀)).1) t = α t := by
    intro t ht
    exact ((hder t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)).deriv
  have hends0 : (θ (0, s₀)).1 = 0 ∨ (θ (0, s₀)).1 = 1 :=
    (rectTransition_fst_eq_iff h h' hQ (hmem 0 h00)).2 (Or.inl rfl)
  have hends1 : (θ (1, s₀)).1 = 0 ∨ (θ (1, s₀)).1 = 1 :=
    (rectTransition_fst_eq_iff h h' hQ (hmem 1 h11)).2 (Or.inr rfl)
  -- the derivative has a constant sign
  have hsign : ∀ t ∈ Icc (0 : ℝ) 1, 0 < α 0 * α t := by
    intro t ht
    by_contra hneg
    have h1 : α 0 * α t < 0 :=
      lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero (hne 0 h00) (hne t ht))
    have hmid : (0 : ℝ) ∈ uIcc (α 0) (α t) := by
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne (hne 0 h00) with h2 | h2
      · exact Or.inl ⟨h2.le, (pos_of_mul_neg_right h1 h2.le).le⟩
      · exact Or.inr ⟨(neg_of_mul_neg_right h1 h2.le).le, h2.le⟩
    obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc
      (hαc.mono (uIcc_subset_Icc h00 ht)) hmid
    exact hne x (uIcc_subset_Icc h00 ht hx) hx0
  rcases lt_or_gt_of_ne (hne 0 h00) with hneg | hpos
  · -- decreasing
    have hα : ∀ t ∈ Icc (0 : ℝ) 1, α t < 0 := fun t ht =>
      neg_of_mul_pos_right (hsign t ht) hneg.le
    have hanti : StrictAntiOn (fun x : ℝ => (θ (x, s₀)).1) (Icc (0 : ℝ) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont fun t ht => by
        rw [hderiv t ht]
        exact hα t (interior_subset ht)
    have hlt := hanti h00 h11 zero_lt_one
    simp only at hlt
    refine ⟨-1, Or.inr rfl, fun t ht => by linarith [hα t ht], ?_, ?_⟩
    · rcases hends0 with h1 | h1
      · rcases hends1 with h2 | h2 <;> rw [h1, h2] at hlt <;> norm_num at hlt
      · rw [h1]
        norm_num
    · rcases hends1 with h2 | h2
      · rw [h2]
        norm_num
      · rcases hends0 with h1 | h1 <;> rw [h1, h2] at hlt <;> norm_num at hlt
  · -- increasing
    have hα : ∀ t ∈ Icc (0 : ℝ) 1, 0 < α t := fun t ht =>
      pos_of_mul_pos_right (hsign t ht) hpos.le
    have hmono : StrictMonoOn (fun x : ℝ => (θ (x, s₀)).1) (Icc (0 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun t ht => by
        rw [hderiv t ht]
        exact hα t (interior_subset ht)
    have hlt := hmono h00 h11 zero_lt_one
    simp only at hlt
    refine ⟨1, Or.inl rfl, fun t ht => by linarith [hα t ht], ?_, ?_⟩
    · rcases hends0 with h1 | h1
      · rw [h1]
        norm_num
      · rcases hends1 with h2 | h2 <;> rw [h1, h2] at hlt <;> norm_num at hlt
    · rcases hends1 with h2 | h2
      · rcases hends0 with h1 | h1 <;> rw [h1, h2] at hlt <;> norm_num at hlt
      · rw [h2]
        norm_num

end Sides

end IsTangleParam

end Skein
