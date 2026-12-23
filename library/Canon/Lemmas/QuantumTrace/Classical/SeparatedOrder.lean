/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights

/-!
# Vertical bands over arcs which may cross: separated families

A family of vertical bands over arcs of a surface is *separated* when every arc is simple and two
different arcs which meet are wholly separated in height: every height of one of them is lower
than every height of the other by more than the width of the bands.  Such a family is a boundary
tangle as soon as its ends over every component of the end locus are at heights further apart
than the width, and, as for pairwise disjoint arcs
(`Canon/Lemmas/QuantumTrace/Lead/ArcHeights.lean`), its isotopy class depends only on the orders
of the ends over the components of the end locus and on which of two meeting arcs is the lower
one: the heights and the half-widths are interpolated along a straight line.

## Main definitions and results

* `Skein.IsSeparatedArcs γ η ρ below`: the bands over the arcs `γ` with the heights `η` and the
  half-width `ρ` are separated, the arc `j` lying wholly below the arc `j'` when `below j j'`.
* `Skein.IsSeparatedArcs.isTangleParam`: a separated family is a boundary tangle.
* `Skein.isotopicB_ofParam_verticalBand_of_isSeparatedArcs`: the stated tangle of a separated
  family depends, up to isotopy, only on the orders of the heights of the ends and on the
  relation `below`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-- The vertical bands over the arcs `γ`, with the heights `η` and the half-width `ρ`, are
*separated* along the relation `below`: every arc is simple, two different arcs which meet are
related by `below` in one of the two directions, and if `below j j'` then the arc `j` lies
wholly below the arc `j'`, every height of `j` being lower than every height of `j'` by more
than the width of the bands. -/
structure IsSeparatedArcs {S : Type*} {m : ℕ} (γ : Fin m → ℝ → S) (η : Fin m → ℝ → ℝ) (ρ : ℝ)
    (below : Fin m → Fin m → Prop) : Prop where
  injOn : ∀ j, InjOn (γ j) (Icc 0 1)
  below_or_below : ∀ j j', j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    γ j t = γ j' t' → below j j' ∨ below j' j
  add_lt : ∀ j j', below j j' → ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
    η j u + 2 * ρ < η j' u'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {m : ℕ} {γ : Fin m → ℝ → S}

/-- **A separated family of vertical bands is a boundary tangle** as soon as the heights of two
different ends over one connected component of the end locus are further apart than the width of
the bands.  The arcs are regular and meet the boundary exactly at their ends, which lie in the
end locus; they may cross each other, two arcs which meet being wholly separated in height. -/
theorem IsSeparatedArcs.isTangleParam {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    {below : Fin m → Fin m → Prop} (hsep : IsSeparatedArcs γ η ρ below)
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
    (fun _ => hρ) ?_ hbd (fun j => ⟨hX (j, false), hX (j, true)⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j j' t ht t' ht' e
    by_cases hj : j = j'
    · subst hj
      exact Or.inl ⟨rfl, hsep.injOn j ht ht' e⟩
    · right
      rcases hsep.below_or_below j j' hj t ht t' ht' e with hb | hb
      · have := hsep.add_lt j j' hb t ht t' ht'
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      · have := hsep.add_lt j' j hb t' ht' t ht
        rw [abs_of_pos (by linarith)]
        linarith
  · intro j j' t ht t' ht' e
    obtain ⟨b, rfl⟩ := hend t ht
    obtain ⟨b', rfl⟩ := hend t' ht'
    by_cases hne : (j, b) = (j', b')
    · exact Or.inl ⟨congrArg Prod.fst hne, congrArg endParam (congrArg Prod.snd hne)⟩
    · right
      have := hgap (j, b) (j', b') hne e
      linarith

/-- **The stated tangle of a separated family of vertical bands depends only on the orders of
the heights.**  Two families of vertical bands over the same regular arcs which are boundary
tangles, both separated along the same relation `below`, with heights which put the ends over
every connected component of the end locus in the same order, give isotopic stated tangles, for
every state. -/
theorem isotopicB_ofParam_verticalBand_of_isSeparatedArcs {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    {below : Fin m → Fin m → Prop}
    (hsep : IsSeparatedArcs γ η ρ below) (hsep' : IsSeparatedArcs γ η' ρ' below)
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
    refine IsSeparatedArcs.isTangleParam (below := below) hpos hγ hγ'
      (fun j => (contDiffOn_const.mul (hη j)).add (contDiffOn_const.mul (hη' j)))
      ⟨hsep.injOn, hsep.below_or_below, ?_⟩
      (fun j t ht => h.verticalBand_mem_boundary_iff j ht) h.verticalBand_end_mem ?_
    · intro j j' hb t ht t' ht'
      have h1 := hsep.add_lt j j' hb t ht t' ht'
      have h2 := hsep'.add_lt j j' hb t ht t' ht'
      have h3 : 0 ≤ 1 - u := by linarith [hu.2]
      nlinarith [mul_le_mul_of_nonneg_left h1.le h3, mul_le_mul_of_nonneg_left h2.le hu.1,
        mul_nonneg h3 (sub_nonneg.2 h1.le), mul_nonneg hu.1 (sub_nonneg.2 h2.le)]
    · intro p q hpq e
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
