/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.SeparatedStack

/-!
# A separated vertical arc whose ends are the highest is a left factor

In a separated family of vertical bands over arcs of a surface
(`Skein.IsSeparatedArcs`), let the arc `j₀` have no arc above it along the relation `below`, and
let each of its two ends be higher than every end of another arc over the same boundary
component.  Then the class of the family in the stated skein algebra is the product of the
class of the band of `j₀` alone and the class of the family of the other bands, for any
parameter and any states: the arc `j₀` is raised by a constant until it lies wholly above the
others, which changes neither the relation `below` nor the order of the ends over any boundary
component (`Skein.isotopicB_ofParam_verticalBand_of_isSeparatedArcs`), and is then split off
(`Skein.StatedSkein.mk_verticalBand_eq_mul_of_forall_lt`).

## Main statements

* `Skein.StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs_of_forall_end_lt`: the product
  formula.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A separated arc whose ends are the highest is a left factor.**  Let the vertical bands of
half-width `ρ > 0` over the regular arcs `γ j`, with the smooth heights `η j`, be a stated
tangle of the surface `S`, separated along the relation `below`.  Let no arc be above the arc
`j₀` along `below`, and let each end of `j₀` be higher than every end of another arc over the
same boundary component.  Then, for any states `σ`, the class of the family in the stated skein
algebra is the product of the class of the band of `j₀` alone and the class of the family of
the other bands, each with its own heights, half-width and states. -/
theorem StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs_of_forall_end_lt
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ}
    {γ : Fin (m + 1) → ℝ → S} {η : Fin (m + 1) → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    {below : Fin (m + 1) → Fin (m + 1) → Prop} (hsep : IsSeparatedArcs γ η ρ below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (σ : Fin (m + 1) → Bool → ℤˣ) (j₀ : Fin (m + 1)) (htop : ∀ j, ¬below j₀ j)
    (hends : ∀ (e : Bool) (q : Fin (m + 1) × Bool), q.1 ≠ j₀ →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ j₀ (endParam e)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      η q.1 (endParam q.2) < η j₀ (endParam e)) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam
        (h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => j₀)
          fun i i' _ => Subsingleton.elim i i') fun _ : Fin 1 => σ j₀) *
      StatedSkein.mk o R r (StatedTangle.ofParam
        (h.reindex (e := id) Function.injective_id (Fin.succAbove_right_injective (p := j₀)))
        fun j : Fin m => σ (j₀.succAbove j)) := by
  classical
  -- a bound for all the heights
  have hbd : ∀ j, ∃ B, ∀ τ ∈ Icc (0 : ℝ) 1, ‖η j τ‖ ≤ B := fun j =>
    isCompact_Icc.exists_bound_of_continuousOn (hη j).continuousOn
  choose B hB using hbd
  set M : ℝ := ∑ j, |B j| with hM
  have hBM : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, |η j τ| ≤ M := fun j τ hτ =>
    ((hB j τ hτ).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  -- the arc `j₀` is raised by the constant `C`
  set C : ℝ := 2 * M + 2 * ρ + 1 with hC
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hBM j₀ 0 ⟨le_rfl, zero_le_one⟩)
  have hC0 : 0 < C := by positivity
  set c : Fin (m + 1) → ℝ := fun j => if j = j₀ then C else 0 with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    simp only [hc]
    split_ifs
    · exact hC0.le
    · exact le_rfl
  have hcj₀ : c j₀ = C := if_pos rfl
  have hcne : ∀ j, j ≠ j₀ → c j = 0 := fun j hj => if_neg hj
  set η' : Fin (m + 1) → ℝ → ℝ := fun j τ => η j τ + c j with hη'def
  have hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1) := fun j => (hη j).add contDiffOn_const
  have hsep' : IsSeparatedArcs γ η' ρ below := by
    refine ⟨hsep.injOn, hsep.below_or_below, fun j j' hb u hu u' hu' => ?_⟩
    have h1 := hsep.add_lt j j' hb u hu u' hu'
    have hj : j ≠ j₀ := fun e => htop j' (e ▸ hb)
    simp only [hη'def, hcne j hj]
    linarith [hc0 j']
  have hgap : ∀ p q : Fin (m + 1) × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      2 * ρ < |η' p.1 (endParam p.2) - η' q.1 (endParam q.2)| ∧
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' p.1 (endParam p.2) < η' q.1 (endParam q.2)) := by
    intro p q hpq e
    have h1 := h.two_mul_lt_abs_sub_of_verticalBand hρ hpq e
    simp only [hη'def]
    by_cases hp : p.1 = j₀ <;> by_cases hq : q.1 = j₀
    · rw [hp, hq]
      rw [hp, hq] at h1
      exact ⟨by rwa [add_sub_add_right_eq_sub], by rw [add_lt_add_iff_right]⟩
    · have h2 := hends p.2 q hq (hp ▸ e)
      rw [← hp] at h2
      rw [abs_of_pos (by linarith)] at h1
      rw [hp, hcj₀, hcne q.1 hq, ← hp]
      exact ⟨by rw [abs_of_pos (by linarith)]; linarith,
        ⟨fun h3 => absurd h3 (by linarith), fun h3 => absurd h3 (by linarith)⟩⟩
    · have h2 := hends q.2 p hp (hq ▸ e.symm)
      rw [← hq] at h2
      rw [abs_sub_comm, abs_of_pos (by linarith)] at h1
      rw [hq, hcj₀, hcne p.1 hp, ← hq]
      exact ⟨by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith,
        ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
    · rw [hcne p.1 hp, hcne q.1 hq]
      simpa using h1
  have h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ :=
    hsep'.isTangleParam hρ hγ hγ' hη' (fun j t ht => h.verticalBand_mem_boundary_iff j ht)
      h.verticalBand_end_mem fun p q hpq e => (hgap p q hpq e).1
  -- the raised family is isotopic to the given one
  have hiso : StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
      StatedSkein.mk o R r (StatedTangle.ofParam h' σ) := by
    refine StatedSkein.mk_eq_of_isotopic
      (isotopicB_ofParam_verticalBand_of_isSeparatedArcs hρ hρ hγ hγ' hη hη' hsep hsep' h h'
        (fun p q e => ?_) σ)
    by_cases hpq : p = q
    · subst hpq
      simp
    · exact (hgap p q hpq e).2
  -- the raised arc lies wholly above the others: it is split off
  have hsplit := StatedSkein.mk_verticalBand_eq_mul_of_forall_lt o R r hρ
    (fun j => (hη' j).continuousOn) h' σ j₀ (fun j hj τ hτ τ' hτ' => by
      have h1 := abs_le.1 (hBM j τ hτ)
      have h2 := abs_le.1 (hBM j₀ τ' hτ')
      simp only [hη'def, hcne j hj, hcj₀]
      linarith)
  rw [hiso, hsplit]
  congr 1
  · -- the arc `j₀` alone is lowered back
    have hone : ∀ η₁ : ℝ → ℝ, IsSeparatedArcs (fun _ : Fin 1 => γ j₀) (fun _ => η₁) ρ
        fun _ _ => False := fun η₁ =>
      ⟨fun _ => hsep.injOn j₀, fun j j' hne => absurd (Subsingleton.elim j j') hne,
        fun _ _ hb => hb.elim⟩
    exact StatedSkein.mk_eq_of_isotopic
      (isotopicB_ofParam_verticalBand_of_isSeparatedArcs (γ := fun _ : Fin 1 => γ j₀)
        (η := fun _ => η' j₀) (η' := fun _ => η j₀) hρ hρ (fun _ => hγ j₀) (fun _ => hγ' j₀)
        (fun _ => hη' j₀) (fun _ => hη j₀) (hone _) (hone _)
        (h'.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => j₀)
          fun i i' _ => Subsingleton.elim i i')
        (h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => j₀)
          fun i i' _ => Subsingleton.elim i i')
        (fun p q _ => by simp only [hη'def, add_lt_add_iff_right]) fun _ => σ j₀)
  · -- the other arcs have not moved
    have key : ∀ (a a' : Fin m → ℝ × ℝ → S × ℝ) (_ : a = a')
        (ha : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun l : Fin 0 => (id l).elim0) a)
        (ha' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun l : Fin 0 => (id l).elim0) a'),
        StatedTangle.ofParam ha (fun j : Fin m => σ (j₀.succAbove j)) =
          StatedTangle.ofParam ha' fun j : Fin m => σ (j₀.succAbove j) := by
      rintro a _ rfl _ _
      rfl
    refine congrArg _ (key _ _ (funext fun j => ?_) _ _)
    have : η' (j₀.succAbove j) = η (j₀.succAbove j) := by
      funext τ
      simp only [hη'def, hcne _ (Fin.succAbove_ne j₀ j), add_zero]
    rw [this]

end Skein
