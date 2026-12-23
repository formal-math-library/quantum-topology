/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.VerticalArcOrder
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Vertical bands over pairwise disjoint arcs: the heights up to isotopy

A family of vertical bands over pairwise disjoint regular arcs of a surface which is a boundary
tangle keeps its isotopy class when the heights and the half-width are changed, as long as the
new heights put the ends over every connected component of the end locus in the same order: the
heights and the half-widths are interpolated along a straight line.

## Main results

* `Skein.IsTangleParam.two_mul_lt_abs_sub_of_verticalBand`: two different ends over one component
  of the end locus have heights further apart than the width of the bands.
* `Skein.isotopicB_ofParam_verticalBand_of_order`: the stated tangle of the bands depends, up to
  isotopy, only on the orders of the heights of the ends.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {m : ℕ} {γ : Fin m → ℝ → S}

/-- Two different ends of a family of vertical bands which is a boundary tangle, over one
connected component of the end locus, have heights further apart than the width of the bands. -/
theorem IsTangleParam.two_mul_lt_abs_sub_of_verticalBand {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η j) ρ)
    {p q : Fin m × Bool} (hpq : p ≠ q)
    (hcomp : connectedComponentIn X (γ p.1 (endParam p.2)) =
      connectedComponentIn X (γ q.1 (endParam q.2))) :
    2 * ρ < |η p.1 (endParam p.2) - η q.1 (endParam q.2)| := by
  by_contra hle
  rw [not_lt, abs_le] at hle
  obtain ⟨s, hs, s', hs', e⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, ∃ s' ∈ Icc (-1 : ℝ) 1,
      η p.1 (endParam p.2) + ρ * s = η q.1 (endParam q.2) + ρ * s' := by
    refine ⟨(η q.1 (endParam q.2) - η p.1 (endParam p.2)) / (2 * ρ), ⟨?_, ?_⟩,
      (η p.1 (endParam p.2) - η q.1 (endParam q.2)) / (2 * ρ), ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      linarith [hle.2]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hle.1]
    · rw [le_div_iff₀ (by positivity)]
      linarith [hle.1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [hle.2]
    · field_simp
      ring
  have hmem : ∀ (x : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      verticalBand (γ x.1) (η x.1) ρ (endParam x.2, s) ∈
        bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => verticalBand (γ j) (η j) ρ) :=
    fun x s hs => Or.inr (mem_iUnion.2 ⟨x.1, _, endParam_mem_bandRect x.2 hs, rfl⟩)
  have hb : ∀ (x : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      verticalBand (γ x.1) (η x.1) ρ (endParam x.2, s) ∈
        (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    fun x s hs => (h.1.2.2.2.2.1 x.1 _ (endParam_mem_bandRect x.2 hs)).2 (endParam_mem x.2)
  have heq := h.2.2.2 _ (hmem p s hs) _ (hmem q s' hs') (hb p s hs) (hb q s' hs') hcomp e
  obtain ⟨h1, h2⟩ := h.1.2.2.2.1 p.1 q.1 _ (endParam_mem_bandRect p.2 hs) _
    (endParam_mem_bandRect q.2 hs') heq
  exact hpq (Prod.ext h1 (endParam_injective (congrArg Prod.fst h2)))

/-- The arcs of a family of vertical bands which is a boundary tangle meet the boundary of the
surface exactly at their two ends. -/
theorem IsTangleParam.verticalBand_mem_boundary_iff {η : Fin m → ℝ → ℝ} {ρ : ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η j) ρ)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1 := by
  have h1 := h.1.2.2.2.2.1 j (t, 0) ⟨ht, by norm_num, by norm_num⟩
  rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
  exact ⟨fun hm => h1.1 ⟨hm, mem_univ _⟩, fun ht' => (h1.2 ht').1⟩

/-- The ends of the arcs of a family of vertical bands which is a boundary tangle lie in the
end locus. -/
theorem IsTangleParam.verticalBand_end_mem {η : Fin m → ℝ → ℝ} {ρ : ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η j) ρ)
    (p : Fin m × Bool) : γ p.1 (endParam p.2) ∈ X :=
  (h.2.1 p.1 _ (endParam_mem p.2) 0 ⟨by norm_num, by norm_num⟩).1

/-- **Vertical bands over pairwise disjoint arcs form a boundary tangle** as soon as the heights
of two different ends over one connected component of the end locus are further apart than the
width of the bands.  The arcs are regular, pairwise disjoint, and meet the boundary exactly at
their ends, which lie in the end locus. -/
theorem isTangleParam_verticalBand_of_ends {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX : ∀ p : Fin m × Bool, γ p.1 (endParam p.2) ∈ X)
    (hgap : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn X (γ p.1 (endParam p.2)) =
        connectedComponentIn X (γ q.1 (endParam q.2)) →
      2 * ρ < |η p.1 (endParam p.2) - η q.1 (endParam q.2)|) :
    IsTangleParam I X (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η j) ρ := by
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ e : Bool, endParam e = t := by
    rintro t (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  refine isTangleParam_verticalArcs (r := fun _ => ρ) (isBandFamily_fin_zero _ _) ?_ hγ hγ' hη
    (fun _ => hρ) (fun j j' t ht t' ht' e => Or.inl (hinj j j' t ht t' ht' e)) hbd
    (fun j => ⟨hX (j, false), hX (j, true)⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' e
    obtain ⟨b, rfl⟩ := hend t ht
    obtain ⟨b', rfl⟩ := hend t' ht'
    by_cases hne : (j, b) = (j', b')
    · exact Or.inl ⟨congrArg Prod.fst hne, congrArg endParam (congrArg Prod.snd hne)⟩
    · right
      have := hgap (j, b) (j', b') hne e
      linarith

/-- **The stated tangle of vertical bands over pairwise disjoint arcs depends only on the orders
of the heights of the ends.**  Two families of vertical bands over the same pairwise disjoint
regular arcs which are boundary tangles, with heights which put the ends over every connected
component of the end locus in the same order, give isotopic stated tangles, for every state. -/
theorem isotopicB_ofParam_verticalBand_of_order {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0) fun j => verticalBand (γ j) (η' j) ρ')
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn X (γ p.1 (endParam p.2)) =
        connectedComponentIn X (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' p.1 (endParam p.2) < η' q.1 (endParam q.2)))
    (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) := by
  have hcomb : ∀ (u x x' y y' : ℝ), (1 - u) * x + u * x' - ((1 - u) * y + u * y') =
      (1 - u) * (x - y) + u * (x' - y') := fun u x x' y y' => by ring
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun j => verticalBand (γ j) (fun t => (1 - u) * η j t + u * η' j t)
        ((1 - u) * ρ + u * ρ')) := by
    intro u hu
    have hpos : 0 < (1 - u) * ρ + u * ρ' := by
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hρ
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hρ.le) (mul_pos hu0 hρ')
    refine isTangleParam_verticalBand_of_ends hpos hγ hγ'
      (fun j => (contDiffOn_const.mul (hη j)).add (contDiffOn_const.mul (hη' j))) hinj
      (fun j t ht => h.verticalBand_mem_boundary_iff j ht) h.verticalBand_end_mem ?_
    intro p q hpq e
    have h1 := h.two_mul_lt_abs_sub_of_verticalBand hρ hpq e
    have h2 := h'.two_mul_lt_abs_sub_of_verticalBand hρ' hpq e
    have hsign : 0 < (η p.1 (endParam p.2) - η q.1 (endParam q.2)) *
        (η' p.1 (endParam p.2) - η' q.1 (endParam q.2)) := by
      rcases lt_trichotomy (η p.1 (endParam p.2)) (η q.1 (endParam q.2)) with hlt | heq | hgt
      · have := (hord p q e).1 hlt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [heq, sub_self, abs_zero] at h1
        linarith
      · have := (hord q p e.symm).1 hgt
        exact mul_pos (by linarith) (by linarith)
    have := two_mul_lt_abs_convex hu h1 h2 hsign
    rw [hcomb]
    exact this
  refine ⟨0, m, fun _ i => i.elim0,
    fun u j => verticalBand (γ j) (fun t => (1 - u) * η j t + u * η' j t) ((1 - u) * ρ + u * ρ'),
    σ, ⟨fun i => i.elim0, fun j => ?_⟩, hfam, ?_, ?_⟩
  · have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
      fun p hp => hp.2.1
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => γ j p.2.1)
        (univ ×ˢ bandRect) :=
      (hγ j).comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hsub
    have hη1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η j p.2.1) (univ ×ˢ bandRect) :=
      (hη j).comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hη2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η' j p.2.1) (univ ×ˢ bandRect) :=
      (hη' j).comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * η j p.2.1 + p.1 * η' j p.2.1 + ((1 - p.1) * ρ + p.1 * ρ') * p.2.2)
        (univ ×ˢ bandRect) := by
      have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.1) := by fun_prop
      have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := by fun_prop
      have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((1 - p.1) * ρ + p.1 * ρ') * p.2.2) := by
        fun_prop
      exact ((ha.contDiffOn.mul hη1).add (hb.contDiffOn.mul hη2)).add hc.contDiffOn
    exact hfst.prodMk hsnd.contMDiffOn
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl

end Skein
