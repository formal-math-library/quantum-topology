/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.Skein.TangleUnstack
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Surface.NormalCurve

/-!
# Vertical bands over disjoint closed curves and arcs: the heights up to isotopy

A system of pairwise disjoint simple closed curves and regular simple arcs of a surface carries
a boundary tangle of vertical bands for all periodic heights on the curves and all heights on
the arcs which keep the ends over each connected component of the boundary further apart than
the width of the bands.  The isotopy class of this tangle depends only on the orders of the
heights of the ends: the heights and the half-widths are interpolated along a straight line.
This extends `Skein.isotopicB_ofParam_verticalBand_of_order` to systems with closed curves.

## Main definitions

* `Skein.IsLoopArcSystem δ α`: disjoint simple closed curves and arcs.

## Main statements

* `Skein.IsLoopArcSystem.isTangleParam`: the vertical bands form a boundary tangle.
* `Skein.IsLoopArcSystem.isotopicB`: the tangle depends only on the orders of the ends.
-/

open scoped Manifold ContDiff
open Set Surface

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n m : ℕ}

/-- The closed curves `δ i` and the arcs `α j`, read on `[0, 1]`, are smooth, regular, simple and
pairwise disjoint, the closed curves lie in the interior and the arcs meet the boundary exactly
at their two ends. -/
structure IsLoopArcSystem (δ : Fin n → ℝ → S) (α : Fin m → ℝ → S) : Prop where
  /-- The closed curves form a curve system. -/
  isCurveSystem : IsCurveSystem δ
  /-- The arcs are smooth. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α j) (Icc 0 1)
  /-- The arcs are regular. -/
  mfderivWithin_ne_zero : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (α j) (Icc 0 1) t ≠ 0
  /-- The arcs meet the boundary exactly at their ends. -/
  mem_boundary_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    (α j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1)
  /-- The arcs are simple and pairwise disjoint. -/
  eq_imp : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    α j t = α j' t' → j = j' ∧ t = t'
  /-- The arcs miss the closed curves. -/
  ne_curve : ∀ j i s, ∀ t ∈ Icc (0 : ℝ) 1, α j t ≠ δ i s

variable {δ : Fin n → ℝ → S} {α : Fin m → ℝ → S}

namespace IsLoopArcSystem

/-- The end of an arc lies on the boundary. -/
theorem end_mem (hS : IsLoopArcSystem δ α) (p : Fin m × Bool) :
    α p.1 (endParam p.2) ∈ (𝓡∂ 2).boundary S := by
  refine (hS.mem_boundary_iff p.1 _ ?_).2 (endParam_mem p.2)
  cases p.2 <;> simp [endParam]

/-- **The vertical bands over a system of curves and arcs form a boundary tangle**, when the
heights of two different ends over one component of the boundary are further apart than the
width of the bands. -/
theorem isTangleParam (hS : IsLoopArcSystem δ α) {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hζ : ∀ i, ContDiff ℝ ∞ (ζ i)) (hζp : ∀ i, Function.Periodic (ζ i) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (hgap : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary S) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (α q.1 (endParam q.2)) →
      2 * ρ < |η p.1 (endParam p.2) - η q.1 (endParam q.2)|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      fun j => verticalBand (α j) (η j) ρ := by
  have hc := hS.isCurveSystem
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ e : Bool, endParam e = t := by
    rintro t (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  refine isTangleParam_verticalArcs (r := fun _ => ρ)
    (isBandFamily_verticalBand (r := fun _ => ρ) (fun _ => hρ) hc.contMDiff hζ hc.periodic hζp
      hc.mfderiv_ne_zero (fun i i' t t' e => Or.inl (hc.eq_imp i i' t t' e)) hc.isInteriorPoint)
    ?_ hS.contMDiffOn hS.mfderivWithin_ne_zero hη (fun _ => hρ)
    (fun j j' t ht t' ht' e => Or.inl (hS.eq_imp j j' t ht t' ht' e)) hS.mem_boundary_iff
    (fun j => ⟨(hS.mem_boundary_iff j 0 (by simp)).2 (Or.inl rfl),
      (hS.mem_boundary_iff j 1 (by simp)).2 (Or.inr rfl)⟩) ?_
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, s, t, -, rfl⟩ := hp
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hp'
    exact hS.ne_curve j i s q.1 hq.1 (congrArg Prod.fst e)
  · intro j j' t ht t' ht' e
    obtain ⟨b, rfl⟩ := hend t ht
    obtain ⟨b', rfl⟩ := hend t' ht'
    by_cases hne : (j, b) = (j', b')
    · exact Or.inl ⟨congrArg Prod.fst hne, congrArg endParam (congrArg Prod.snd hne)⟩
    · right
      have := hgap (j, b) (j', b') hne e
      linarith

variable {L : Type*}

/-- **The heights of a system of curves and arcs can be changed, keeping the orders of the
ends.**  Two boundary tangles of vertical bands over the same closed curves and arcs, whose
heights put the ends over every connected component of the boundary in the same order, are
isotopic for every choice of labels. -/
theorem isotopicB (hS : IsLoopArcSystem δ α) {ζ ζ' : Fin n → ℝ → ℝ} {η η' : Fin m → ℝ → ℝ}
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hζ : ∀ i, ContDiff ℝ ∞ (ζ i))
    (hζp : ∀ i, Function.Periodic (ζ i) 1) (hζ' : ∀ i, ContDiff ℝ ∞ (ζ' i))
    (hζp' : ∀ i, Function.Periodic (ζ' i) 1) (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ i) ρ)
      fun j => verticalBand (α j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i => verticalBand (δ i) (ζ' i) ρ')
      fun j => verticalBand (α j) (η' j) ρ')
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (α p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (α q.1 (endParam q.2)) →
      η p.1 (endParam p.2) < η q.1 (endParam q.2) →
        η' p.1 (endParam p.2) < η' q.1 (endParam q.2))
    (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) := by
  have hc := hS.isCurveSystem
  have harcs : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η j) ρ := by
    have h0 := h.reindex (e := (Fin.elim0 : Fin 0 → Fin n)) (fun i => i.elim0)
      (e' := id) Function.injective_id
    rwa [show (fun l : Fin 0 => verticalBand (δ l.elim0) (ζ l.elim0) ρ) =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  have harcs' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (α j) (η' j) ρ' := by
    have h0 := h'.reindex (e := (Fin.elim0 : Fin 0 → Fin n)) (fun i => i.elim0)
      (e' := id) Function.injective_id
    rwa [show (fun l : Fin 0 => verticalBand (δ l.elim0) (ζ' l.elim0) ρ') =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S)
      (fun i => verticalBand (δ i) (fun t => (1 - u) * ζ i t + u * ζ' i t)
        ((1 - u) * ρ + u * ρ'))
      fun j => verticalBand (α j) (fun t => (1 - u) * η j t + u * η' j t)
        ((1 - u) * ρ + u * ρ') := by
    intro u hu
    have hpos : 0 < (1 - u) * ρ + u * ρ' := by
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hρ
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hρ.le) (mul_pos hu0 hρ')
    refine hS.isTangleParam hpos
      (fun i => (contDiff_const.mul (hζ i)).add (contDiff_const.mul (hζ' i)))
      (fun i t => by simp only [hζp i t, hζp' i t])
      (fun j => (contDiffOn_const.mul (hη j)).add (contDiffOn_const.mul (hη' j))) ?_
    intro p q hpq e
    have h1 := harcs.two_mul_lt_abs_sub_of_verticalBand hρ hpq e
    have h2 := harcs'.two_mul_lt_abs_sub_of_verticalBand hρ' hpq e
    have hsign : 0 < (η p.1 (endParam p.2) - η q.1 (endParam q.2)) *
        (η' p.1 (endParam p.2) - η' q.1 (endParam q.2)) := by
      rcases lt_trichotomy (η p.1 (endParam p.2)) (η q.1 (endParam q.2)) with hlt | heq | hgt
      · have := hord p q e hlt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [heq, sub_self, abs_zero] at h1
        linarith
      · have := hord q p e.symm hgt
        exact mul_pos (by linarith) (by linarith)
    have hconv := two_mul_lt_abs_convex hu h1 h2 hsign
    rw [show (1 - u) * η p.1 (endParam p.2) + u * η' p.1 (endParam p.2) -
        ((1 - u) * η q.1 (endParam q.2) + u * η' q.1 (endParam q.2)) =
      (1 - u) * (η p.1 (endParam p.2) - η q.1 (endParam q.2)) +
        u * (η' p.1 (endParam p.2) - η' q.1 (endParam q.2)) by ring]
    exact hconv
  refine ⟨n, m, fun u i => verticalBand (δ i) (fun t => (1 - u) * ζ i t + u * ζ' i t)
      ((1 - u) * ρ + u * ρ'),
    fun u j => verticalBand (α j) (fun t => (1 - u) * η j t + u * η' j t)
      ((1 - u) * ρ + u * ρ'), σ, ⟨fun i => ?_, fun j => ?_⟩, hfam, ?_, ?_⟩
  · refine contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => δ i q.2)
      ((hc.contMDiff i).comp (contMDiff_iff_contDiff.2 contDiff_snd))
      (h := fun q : ℝ × ℝ => (1 - q.1) * ζ i q.2 + q.1 * ζ' i q.2) ?_
      (r := fun u => (1 - u) * ρ + u * ρ') (by fun_prop)
    exact ((contDiff_const.sub contDiff_fst).mul ((hζ i).comp contDiff_snd)).add
      (contDiff_fst.mul ((hζ' i).comp contDiff_snd))
  · have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
      fun p hp => hp.2.1
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ × ℝ => α j p.2.1)
        (univ ×ˢ bandRect) :=
      (hS.contMDiffOn j).comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hsub
    have hη1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η j p.2.1) (univ ×ˢ bandRect) :=
      (hη j).comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hη2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η' j p.2.1) (univ ×ˢ bandRect) :=
      (hη' j).comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * η j p.2.1 + p.1 * η' j p.2.1 + ((1 - p.1) * ρ + p.1 * ρ') * p.2.2)
        (univ ×ˢ bandRect) := by
      have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.1) := by fun_prop
      have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := by fun_prop
      have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((1 - p.1) * ρ + p.1 * ρ') * p.2.2) := by
        fun_prop
      exact ((ha.contDiffOn.mul hη1).add (hb.contDiffOn.mul hη2)).add hr.contDiffOn
    exact hfst.prodMk hsnd.contMDiffOn
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl

end IsLoopArcSystem

end Skein
