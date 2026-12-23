/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.StackMaps

/-!
# The seam of a stack

Two relative links of the cylinder whose framed points lie on the lines `x = 0`, `y = ±1` are
put into the two half-size copies of the cylinder.  The copies meet along the axis `x = y = 0`,
where the lower line of the upper copy is the upper line of the lower one.  If the lower framed
points of the first link are, moved up and reversed, the upper framed points of the second, and
conversely, and if the framed points of each family are embedded and pairwise disjoint, then the
two copies of the links meet the middle plane `y = 0` in the same set.

## Main results

* `IsRelLinkParam.exists_end_of_notMem_interior`: a point of a relative link of the cylinder
  outside the interior of the cylinder lies on a framed point, which is continuous.
* `apply_one_eq_of_abs_eq_one`: a continuous arc on the two lines stays on one of them.
* `IsRelLinkParam.apply_mem_arcSet`: embedded, pairwise disjoint framed points lie on the link.
* `stackUp_image_inter_eq`: the seam of a stack.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

variable {k : ℕ} {ξ : Fin k → ℝ → E3} {n m : ℕ} {b : Fin n → ℝ × ℝ → E3}
  {a : Fin m → ℝ × ℝ → E3}

/-- A point of a relative link of the cylinder that is no interior point of the cylinder lies on
a framed point, an end of a rectangle of the link; this framed point is continuous. -/
theorem _root_.Skein.IsRelLinkParam.exists_end_of_notMem_interior
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {p : E3} (hpL : p ∈ bandSet b ∪ arcSet a)
    (hpi : p ∉ interior cyl) :
    ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, ξ i t = p ∧ ContinuousOn (ξ i) (Icc (-1 : ℝ) 1) := by
  obtain ⟨-, hbN, hsm, -, -, -, haN, hends, -⟩ := hp
  rcases hpL with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
  · exact absurd (hbN i s t ht) hpi
  · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    have hmem := haN j (s, t) ⟨⟨hs0, hs1⟩, ht'⟩
    have hb : a j (s, t) ∈ regionBoundary 𝓘(ℝ, E3) cyl := Or.inl ⟨subset_closure hmem.1, hpi⟩
    obtain ⟨i, i', hii'⟩ := hends j
    have hcont : ContinuousOn (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := (hsm j).continuousOn
    rcases hmem.2.1 hb with h0 | h1
    · obtain rfl : s = 0 := h0
      refine ⟨i, -t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ((hii' t ht').1).symm, ?_⟩
      have hc : ContinuousOn (fun t' : ℝ => a j (0, -t')) (Icc (-1 : ℝ) 1) :=
        hcont.comp (by fun_prop : Continuous fun t' : ℝ => ((0 : ℝ), -t')).continuousOn
          fun t' ht' => ⟨⟨le_rfl, zero_le_one⟩, by linarith [ht'.2], by linarith [ht'.1]⟩
      refine hc.congr fun t' ht' => ?_
      have := (hii' (-t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).1
      rw [neg_neg] at this
      exact this.symm
    · obtain rfl : s = 1 := h1
      refine ⟨i', t, ht', ((hii' t ht').2).symm, ?_⟩
      have hc : ContinuousOn (fun t' : ℝ => a j (1, t')) (Icc (-1 : ℝ) 1) :=
        hcont.comp (by fun_prop : Continuous fun t' : ℝ => ((1 : ℝ), t')).continuousOn
          fun t' ht' => ⟨⟨zero_le_one, le_rfl⟩, ht'⟩
      exact hc.congr fun t' ht' => ((hii' t' ht').2).symm

/-- A continuous arc on the two lines `y = 1` and `y = -1` stays on one of them. -/
theorem apply_one_eq_of_abs_eq_one {f : ℝ → E3} (hc : ContinuousOn f (Icc (-1 : ℝ) 1))
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, |f t 1| = 1) {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) : f t 1 = f t' 1 := by
  have hc1 : ContinuousOn (fun t => f t 1) (Icc (-1 : ℝ) 1) :=
    ((contDiff_coord 1).continuous).comp_continuousOn hc
  exact isPreconnected_Icc.constant_of_mapsTo (T := ({1, -1} : Set ℝ))
    (Set.toFinite _).isDiscrete hc1 (fun s hs => by
      rcases (abs_eq zero_le_one).1 (h s hs) with h | h
      · exact Or.inl h
      · exact Or.inr h) ht ht'

/-- Framed points that are embedded and pairwise disjoint lie on every relative link with these
framed points: each is an end of a rectangle of the link. -/
theorem _root_.Skein.IsRelLinkParam.apply_mem_arcSet (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ i t = ξ j t' → i = j ∧ t = t')
    (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ξ i t ∈ arcSet a := by
  obtain ⟨-, -, -, -, -, -, -, hends, hall⟩ := hp
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, hj | hj⟩ := hall i
  · obtain ⟨i₁, i₂, hi⟩ := hends j
    have e : i₁ = i := by
      have := (hi 0 h0).1
      rw [neg_zero, hj] at this
      exact ((hinj i i₁ 0 h0 0 h0 this).1).symm
    subst e
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := (hi (-t) ht').1
    rw [neg_neg] at this
    exact ⟨j, 0, -t, le_rfl, zero_le_one, abs_le.2 ht', this⟩
  · obtain ⟨i₁, i₂, hi⟩ := hends j
    have e : i₂ = i := by
      have := (hi 0 h0).2
      rw [hj] at this
      exact ((hinj i i₂ 0 h0 0 h0 this).1).symm
    subst e
    exact ⟨j, 1, t, zero_le_one, le_rfl, abs_le.2 ht, (hi t ht).2⟩

variable {k₁ k₂ : ℕ} {ξ₁ : Fin k₁ → ℝ → E3} {ξ₂ : Fin k₂ → ℝ → E3} {L₁ L₂ : Set E3}

/-- The upper copy of the first link meets the middle plane inside the lower copy of the second:
a point of the first link on the lower line lies on a lower framed point, whose partner among
the upper framed points of the second family lies on the second link. -/
theorem stackUp_image_inter_subset
    (hx₁ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 0 = 0 ∧ |ξ₁ i t 1| = 1)
    (hinj₂ : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      ξ₂ i t = ξ₂ j t' → i = j ∧ t = t')
    (hlow : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 1 = -1) →
      ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t = !₂[0, 1, ξ₁ i (-t) 2])
    (h₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ₁ L₁) (h₂ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ₂ L₂) :
    stackUp '' L₁ ∩ {p | p 1 = 0} ⊆ stackDown '' L₂ ∩ {p | p 1 = 0} := by
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ := h₁
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, rfl⟩ := h₂
  rintro q ⟨⟨p, hpL, rfl⟩, hq⟩
  have hp1 : p 1 = -1 := by
    have : stackUp p 1 = 0 := hq
    rw [stackUp_apply_one] at this
    linarith
  have hpi : p ∉ interior cyl := fun h => by
    have := sq_add_sq_lt_one_of_mem_interior_cyl h
    rw [hp1] at this
    nlinarith [sq_nonneg (p 0)]
  obtain ⟨i, t, ht, rfl, hc⟩ := hp₁.exists_end_of_notMem_interior hpL hpi
  have hline : ∀ t' ∈ Icc (-1 : ℝ) 1, ξ₁ i t' 1 = -1 := fun t' ht' =>
    (apply_one_eq_of_abs_eq_one hc (fun s hs => (hx₁ i s hs).2) ht' ht).trans hp1
  obtain ⟨j, hj⟩ := hlow i hline
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨ξ₂ j (-t), Or.inr (hp₂.apply_mem_arcSet hinj₂ j ht'), ?_⟩, hq⟩
  rw [hj (-t) ht', neg_neg]
  exact ext3 (by simp [(hx₁ i t ht).1]) (by simp [hp1]) (by simp)

/-- The lower copy of the second link meets the middle plane inside the upper copy of the
first. -/
theorem stackDown_image_inter_subset
    (hx₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ i t 0 = 0 ∧ |ξ₂ i t 1| = 1)
    (hinj₁ : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      ξ₁ i t = ξ₁ j t' → i = j ∧ t = t')
    (hupp : ∀ j, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t 1 = 1) →
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t = !₂[0, -1, ξ₂ j (-t) 2])
    (h₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ₁ L₁) (h₂ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ₂ L₂) :
    stackDown '' L₂ ∩ {p | p 1 = 0} ⊆ stackUp '' L₁ ∩ {p | p 1 = 0} := by
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ := h₁
  obtain ⟨n₂, m₂, b₂, a₂, hp₂, rfl⟩ := h₂
  rintro q ⟨⟨p, hpL, rfl⟩, hq⟩
  have hp1 : p 1 = 1 := by
    have : stackDown p 1 = 0 := hq
    rw [stackDown_apply_one] at this
    linarith
  have hpi : p ∉ interior cyl := fun h => by
    have := sq_add_sq_lt_one_of_mem_interior_cyl h
    rw [hp1] at this
    nlinarith [sq_nonneg (p 0)]
  obtain ⟨j, t, ht, rfl, hc⟩ := hp₂.exists_end_of_notMem_interior hpL hpi
  have hline : ∀ t' ∈ Icc (-1 : ℝ) 1, ξ₂ j t' 1 = 1 := fun t' ht' =>
    (apply_one_eq_of_abs_eq_one hc (fun s hs => (hx₂ j s hs).2) ht' ht).trans hp1
  obtain ⟨i, hi⟩ := hupp j hline
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨ξ₁ i (-t), Or.inr (hp₁.apply_mem_arcSet hinj₁ i ht'), ?_⟩, hq⟩
  rw [hi (-t) ht', neg_neg]
  exact ext3 (by simp [(hx₂ j t ht).1]) (by simp [hp1]) (by simp)

/-- **The seam of a stack.**  Let the framed points of two relative links of the cylinder lie
on the lines `x = 0`, `y = ±1` and be embedded and pairwise disjoint in each family.  If every
lower framed point of the first family is, moved up and reversed, an upper framed point of the
second, and conversely, then the upper copy of the first link and the lower copy of the second
meet the middle plane `y = 0` in the same set. -/
theorem stackUp_image_inter_eq
    (hx₁ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 0 = 0 ∧ |ξ₁ i t 1| = 1)
    (hx₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ i t 0 = 0 ∧ |ξ₂ i t 1| = 1)
    (hinj₁ : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      ξ₁ i t = ξ₁ j t' → i = j ∧ t = t')
    (hinj₂ : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      ξ₂ i t = ξ₂ j t' → i = j ∧ t = t')
    (hlow : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t 1 = -1) →
      ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t = !₂[0, 1, ξ₁ i (-t) 2])
    (hupp : ∀ j, (∀ t ∈ Icc (-1 : ℝ) 1, ξ₂ j t 1 = 1) →
      ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ₁ i t = !₂[0, -1, ξ₂ j (-t) 2])
    (h₁ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ₁ L₁) (h₂ : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ₂ L₂) :
    stackUp '' L₁ ∩ {p | p 1 = 0} = stackDown '' L₂ ∩ {p | p 1 = 0} :=
  (stackUp_image_inter_subset hx₁ hinj₂ hlow h₁ h₂).antisymm
    (stackDown_image_inter_subset hx₂ hinj₁ hupp h₁ h₂)

end RelKauffmanCylinder

end Skein
