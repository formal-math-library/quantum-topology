/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps

/-!
# Concatenation of families of germs of tangles and of ambient families

Two smooth one-parameter families, the second beginning where the first ends, are run through
one after the other by one smooth family: the first on `[0, 1/2]`, the second on `[1/2, 1]`,
each slowed down to a halt near the middle by the smooth step `Skein.Fibred.step`.

## Main results

* `Skein.KRel.timeConcat`: the concatenation of two families indexed by the time.
* `Skein.KRel.IsTangleGermFamily.trans`: concatenation of two families of germs of tangles.
* `Skein.KRel.exists_diffeomorph_family_trans`: concatenation of two smooth families of
  diffeomorphisms of the thickened surface which start at the identity: first the one, then
  the other after the end of the first.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Concatenation in the time -/

/-- Two families indexed by the time run one after the other: the first, slowed down by the
smooth step, on the times up to `1/2`, and the second, slowed down likewise, after `1/2`. -/
def timeConcat {α : Type*} (F G : ℝ → α) (u : ℝ) : α :=
  if u ≤ 1 / 2 then F (Fibred.step (2 * u)) else G (Fibred.step (2 * u - 1))

section TimeConcat

variable {α : Type*} {F G : ℝ → α}

/-- Up to the time `1/2` the concatenation is the first family, slowed down. -/
theorem timeConcat_of_le {u : ℝ} (hu : u ≤ 1 / 2) :
    timeConcat F G u = F (Fibred.step (2 * u)) :=
  if_pos hu

/-- After the time `1/2` the concatenation is the second family, slowed down. -/
theorem timeConcat_of_not_le {u : ℝ} (hu : ¬u ≤ 1 / 2) :
    timeConcat F G u = G (Fibred.step (2 * u - 1)) :=
  if_neg hu

/-- If the first family ends where the second begins, the concatenation is the first family,
slowed down, at all times before `5/8`. -/
theorem timeConcat_of_lt (h : F 1 = G 0) {u : ℝ} (hu : u < 5 / 8) :
    timeConcat F G u = F (Fibred.step (2 * u)) := by
  by_cases hu' : u ≤ 1 / 2
  · exact timeConcat_of_le hu'
  · rw [timeConcat_of_not_le hu', Fibred.step_eq_zero (by linarith),
      Fibred.step_eq_one (by linarith [not_le.1 hu']), h]

/-- If the first family ends where the second begins, the concatenation is the second family,
slowed down, at all times after `3/8`. -/
theorem timeConcat_of_gt (h : F 1 = G 0) {u : ℝ} (hu : 3 / 8 < u) :
    timeConcat F G u = G (Fibred.step (2 * u - 1)) := by
  by_cases hu' : u ≤ 1 / 2
  · rw [timeConcat_of_le hu', Fibred.step_eq_one (by linarith),
      Fibred.step_eq_zero (by linarith), h]
  · exact timeConcat_of_not_le hu'

variable (F G) in
/-- The concatenation begins where the first family begins. -/
@[simp]
theorem timeConcat_zero : timeConcat F G 0 = F 0 := by
  rw [timeConcat_of_le (by norm_num), Fibred.step_eq_zero (by norm_num)]

variable (F G) in
/-- The concatenation ends where the second family ends. -/
@[simp]
theorem timeConcat_one : timeConcat F G 1 = G 1 := by
  rw [timeConcat_of_not_le (by norm_num), Fibred.step_eq_one (by norm_num)]

end TimeConcat

/-! ### Families of germs of tangles -/

/-- **Concatenation of families of germs of tangles.**  Two families of germs of tangles, the
second beginning where the first ends, are run through one after the other by one family of
germs of tangles: the first on the times up to `1/2` and the second after `1/2`, both slowed
down by the smooth step, as for `Skein.Fibred.IsCoreFamily.trans`.  Every member of the new
family is a member of one of the two given families. -/
theorem IsTangleGermFamily.trans {X : Set S} {n m : ℕ}
    {C C' : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A A' : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGermFamily I X C A) (h' : IsTangleGermFamily I X C' A') (hC : C 1 = C' 0)
    (hA : A 1 = A' 0) :
    ∃ (C'' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A'' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C'' A'' ∧ C'' 0 = C 0 ∧ A'' 0 = A 0 ∧ C'' 1 = C' 1 ∧ A'' 1 = A' 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (∃ u' ∈ Icc (0 : ℝ) 1, C'' u = C u' ∧ A'' u = A u') ∨
        ∃ u' ∈ Icc (0 : ℝ) 1, C'' u = C' u' ∧ A'' u = A' u' := by
  have h1 := h.comp (τ := fun u => Fibred.step (2 * u))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have h2 := h'.comp (τ := fun u => Fibred.step (2 * u - 1))
    (Fibred.contDiff_step.comp (by fun_prop)) fun u _ => Fibred.step_mem_Icc _
  have hlt : ∀ q : ℝ × ℝ × ℝ, q.1 < 5 / 8 → {p : ℝ × ℝ × ℝ | p.1 < 5 / 8} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_fst continuous_const).mem_nhds hq
  have hgt : ∀ q : ℝ × ℝ × ℝ, 3 / 8 < q.1 → {p : ℝ × ℝ × ℝ | 3 / 8 < p.1} ∈ 𝓝 q := fun q hq =>
    (isOpen_lt continuous_const continuous_fst).mem_nhds hq
  refine ⟨timeConcat C C', timeConcat A A', ⟨fun i q => ?_, fun j q hq => ?_, fun u _ => ?_⟩,
    timeConcat_zero C C', timeConcat_zero A A', timeConcat_one C C', timeConcat_one A A',
    fun u _ => ?_⟩
  · -- the closed components: near every time the family is one of two smooth families
    rcases lt_or_ge q.1 (5 / 8) with hq | hq
    · refine (h1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hlt q hq] with p hp
      rw [timeConcat_of_lt hC hp]
    · refine (h2.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [hgt q (by linarith)] with p hp
      rw [timeConcat_of_gt hC hp]
  · -- the arcs, on the strip
    rcases lt_or_ge q.1 (5 / 8) with hq' | hq'
    · refine (h1.2.1 j q hq).congr_of_eventuallyEq ?_ (by rw [timeConcat_of_lt hA hq'])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hlt q hq')] with p hp
      rw [timeConcat_of_lt hA hp]
    · refine (h2.2.1 j q hq).congr_of_eventuallyEq ?_
        (by rw [timeConcat_of_gt hA (by linarith)])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hgt q (by linarith))] with p hp
      rw [timeConcat_of_gt hA hp]
  · -- every member is a germ of a tangle
    by_cases hu : u ≤ 1 / 2
    · rw [timeConcat_of_le hu, timeConcat_of_le hu]
      exact h.2.2 _ (Fibred.step_mem_Icc _)
    · rw [timeConcat_of_not_le hu, timeConcat_of_not_le hu]
      exact h'.2.2 _ (Fibred.step_mem_Icc _)
  · by_cases hu : u ≤ 1 / 2
    · exact Or.inl ⟨_, Fibred.step_mem_Icc _, timeConcat_of_le hu, timeConcat_of_le hu⟩
    · exact Or.inr ⟨_, Fibred.step_mem_Icc _, timeConcat_of_not_le hu, timeConcat_of_not_le hu⟩

/-! ### Families of diffeomorphisms -/

/-- **Concatenation of ambient families.**  Two smooth families of diffeomorphisms of the
thickened surface starting at the identity are run through one after the other by one smooth
family: first `Ψ`, then `Φ` after the end of `Ψ`, both slowed down by the smooth step.  The new
family starts at the identity, ends at `Φ 1 ∘ Ψ 1`, and each of its members is a member of `Ψ`
or a member of `Φ` after `Ψ 1`. -/
theorem exists_diffeomorph_family_trans
    {Ψ Φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Φ q.1 q.2)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΦ0 : ∀ x, Φ 0 x = x) :
    ∃ Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ξ q.1 q.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ x, Ξ 1 x = Φ 1 (Ψ 1 x)) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, (∃ v' ∈ Icc (0 : ℝ) 1, ∀ x, Ξ v x = Ψ v' x) ∨
        ∃ v' ∈ Icc (0 : ℝ) 1, ∀ x, Ξ v x = Φ v' (Ψ 1 x) := by
  have hs1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => Fibred.step (2 * q.1) :=
    (Fibred.contDiff_step.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => 2 * u)).contMDiff.comp
      contMDiff_fst
  have hs2 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => Fibred.step (2 * q.1 - 1) :=
    (Fibred.contDiff_step.comp
      (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => 2 * u - 1)).contMDiff.comp contMDiff_fst
  have hin : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ (Fibred.step (2 * q.1)) q.2 :=
    hΨ.comp (hs1.prodMk contMDiff_snd)
  refine ⟨fun v => (Ψ (Fibred.step (2 * v))).trans (Φ (Fibred.step (2 * v - 1))),
    hΦ.comp (hs2.prodMk hin), fun x => ?_, fun x => ?_, fun v _ => ?_⟩
  · simp only [Diffeomorph.coe_trans, comp_apply]
    rw [Fibred.step_eq_zero (t := 2 * 0) (by norm_num),
      Fibred.step_eq_zero (t := 2 * 0 - 1) (by norm_num), hΨ0, hΦ0]
  · simp only [Diffeomorph.coe_trans, comp_apply]
    rw [Fibred.step_eq_one (t := 2 * 1) (by norm_num),
      Fibred.step_eq_one (t := 2 * 1 - 1) (by norm_num)]
  · by_cases hv : v ≤ 1 / 2
    · refine Or.inl ⟨_, Fibred.step_mem_Icc (2 * v), fun x => ?_⟩
      simp only [Diffeomorph.coe_trans, comp_apply]
      rw [Fibred.step_eq_zero (t := 2 * v - 1) (by linarith), hΦ0]
    · refine Or.inr ⟨_, Fibred.step_mem_Icc (2 * v - 1), fun x => ?_⟩
      simp only [Diffeomorph.coe_trans, comp_apply]
      rw [Fibred.step_eq_one (t := 2 * v) (by linarith [not_le.1 hv])]

end Skein.KRel
