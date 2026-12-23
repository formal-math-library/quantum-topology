/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.SeparatedOrder
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TangleUnstack

/-!
# Raising an arc of a separated family of vertical arcs

A separated family of vertical bands over arcs of a surface (`Skein.IsSeparatedArcs`) stays
separated when the heights of an arc with no arc above it are raised.  This file collects what
the peeling of such an arc off the family
(`Canon/Lemmas/QuantumTrace/Classical/Peel.lean`) needs about this move.

## Main definitions and results

* `Skein.order_of_raise`: the orders of the ends after one end is raised just above the next
  one of its boundary component.
* `Skein.endBump`: the affine function which is `1` at one end of an arc and `0` at the other.
* `Skein.IsSeparatedArcs.update_add`: raising an arc with no arc above it keeps the family
  separated.
* `Skein.StatedSkein.mk_single_eq_and_mk_succAbove_eq`: the class of one arc alone, and of the
  others without it, for two separated families which differ only in the heights of that arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Raising one end past the next one: the orders -/

/-- **The orders after raising one end past the next one.**  Let `H` give pairwise distinct
heights, more than `2 * ρ` apart, to the points of every class of `κ`, let `c` be the point
which follows `a` in its class, and let `H'` agree with `H` except at `a`, which it puts at
`H c + ρ`.  Then `H'` orders every class as `H` does after the exchange of `a` and `c`, its
values in a class are more than `ρ / 2` apart, and `a` keeps its position with respect to the
points other than `c`. -/
theorem order_of_raise {P K : Type*} [DecidableEq P] (κ : P → K) {H H' : P → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {a c : P} (hac : κ c = κ a) (hlt : H a < H c)
    (hgap : ∀ p q, p ≠ q → κ p = κ q → 2 * ρ < |H p - H q|)
    (hcons : ∀ d, κ d = κ a → ¬(H a < H d ∧ H d < H c))
    (hH' : ∀ p, p ≠ a → H' p = H p) (hH'a : H' a = H c + ρ) :
    (∀ p q, κ p = κ q → (H p < H q ↔ H' (Equiv.swap a c p) < H' (Equiv.swap a c q))) ∧
      (∀ p q, p ≠ q → κ p = κ q → 2 * (ρ / 4) < |H' p - H' q|) ∧
      ∀ p, κ p = κ a → p ≠ a → p ≠ c → ((H a < H p ↔ H' a < H' p) ∧ (H p < H a ↔ H' p < H' a)) := by
  have hca : c ≠ a := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hg : ∀ p q, p ≠ q → κ p = κ q → H p + 2 * ρ < H q ∨ H q + 2 * ρ < H p := by
    intro p q hpq hκ
    rcases lt_abs.1 (hgap p q hpq hκ) with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hH'c : H' c = H c := hH' c hca
  -- a point of the class other than `a` and `c` lies below `a` or above `c`
  have hout : ∀ p, κ p = κ a → p ≠ a → p ≠ c → H p + 2 * ρ < H a ∨ H c + 2 * ρ < H p := by
    intro p hp hpa hpc
    rcases hg p a hpa hp with h | h
    · exact Or.inl h
    · rcases hg p c hpc (hp.trans hac.symm) with h' | h'
      · exact absurd ⟨by linarith, by linarith⟩ (hcons p hp)
      · exact Or.inr h'
  refine ⟨fun p q hpq => ?_, fun p q hpq hκ => ?_, fun p hp hpa hpc => ?_⟩
  · by_cases hpa : p = a
    · subst hpa
      rw [Equiv.swap_apply_left, hH'c]
      by_cases hqa : q = p
      · subst hqa
        rw [Equiv.swap_apply_left, hH'c]
        exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · by_cases hqc : q = c
        · subst hqc
          rw [Equiv.swap_apply_right, hH'a]
          exact ⟨fun _ => by linarith, fun _ => hlt⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hqa hqc, hH' q hqa]
          rcases hout q hpq.symm hqa hqc with h | h
          · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · by_cases hpc : p = c
      · subst hpc
        rw [Equiv.swap_apply_right, hH'a]
        by_cases hqa : q = a
        · subst hqa
          rw [Equiv.swap_apply_left, hH'c]
          exact ⟨fun h' => by linarith, fun h' => by linarith⟩
        · by_cases hqc : q = p
          · subst hqc
            rw [Equiv.swap_apply_right, hH'a]
            exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hqa hqc, hH' q hqa]
            rcases hout q (hpq.symm.trans hac) hqa hqc with h | h
            · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
            · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hpa hpc, hH' p hpa]
        by_cases hqa : q = a
        · subst hqa
          rw [Equiv.swap_apply_left, hH'c]
          rcases hout p hpq hpa hpc with h | h
          · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
          · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
        · by_cases hqc : q = c
          · subst hqc
            rw [Equiv.swap_apply_right, hH'a]
            rcases hout p (hpq.trans hac) hpa hpc with h | h
            · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
            · exact ⟨fun h' => by linarith, fun h' => by linarith⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hqa hqc, hH' q hqa]
  · -- the new heights are apart
    have key : ∀ q, q ≠ a → κ q = κ a → ρ / 2 < |H' a - H' q| := by
      intro q hqa hq
      rw [hH'a, hH' q hqa]
      by_cases hqc : q = c
      · subst hqc
        rw [show H q + ρ - H q = ρ by ring, abs_of_pos hρ]
        linarith
      · rcases hout q hq hqa hqc with h | h
        · exact lt_abs.2 (Or.inl (by linarith))
        · exact lt_abs.2 (Or.inr (by linarith))
    have e : 2 * (ρ / 4) = ρ / 2 := by ring
    rw [e]
    by_cases hpa : p = a
    · subst hpa
      exact key q (Ne.symm hpq) hκ.symm
    · by_cases hqa : q = a
      · subst hqa
        rw [abs_sub_comm]
        exact key p hpa hκ
      · rw [hH' p hpa, hH' q hqa]
        have := hgap p q hpq hκ
        linarith
  · rw [hH'a, hH' p hpa]
    rcases hout p hp hpa hpc with h | h
    · exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
        ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
    · exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩⟩

/-! ### Raising the heights of an arc with nothing above it -/

/-- The affine function which is `1` at the end `e` of an arc and `0` at its other end. -/
def endBump (e : Bool) (t : ℝ) : ℝ :=
  bif e then t else 1 - t

/-- The bump of an end is `1` at that end. -/
theorem endBump_endParam (e : Bool) : endBump e (endParam e) = 1 := by
  cases e <;> simp [endBump, endParam]

/-- The bump of an end vanishes at the other end. -/
theorem endBump_endParam_not (e : Bool) : endBump e (endParam (!e)) = 0 := by
  cases e <;> simp [endBump, endParam]

/-- The bump of an end is nonnegative along the arc. -/
theorem endBump_nonneg (e : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ endBump e t := by
  cases e
  · exact sub_nonneg.2 ht.2
  · exact ht.1

/-- The bump of an end is smooth. -/
theorem contDiff_endBump (e : Bool) : ContDiff ℝ ∞ (endBump e) := by
  cases e
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

section Update

variable {S : Type*} {m : ℕ} {γ : Fin m → ℝ → S} {η : Fin m → ℝ → ℝ} {ρ : ℝ}
  {below : Fin m → Fin m → Prop}

/-- Raising the heights of an arc with no arc above it keeps a family separated along the same
relation, for the same or a smaller width. -/
theorem IsSeparatedArcs.update_add (hsep : IsSeparatedArcs γ η ρ below) {j₀ : Fin m}
    (htop : ∀ j, ¬below j₀ j) {φ : ℝ → ℝ} (hφ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t) {ρ' : ℝ}
    (hρ' : ρ' ≤ ρ) :
    IsSeparatedArcs γ (Function.update η j₀ fun t => η j₀ t + φ t) ρ' below := by
  refine ⟨hsep.injOn, hsep.below_or_below, fun j j' hb u hu u' hu' => ?_⟩
  have hj : j ≠ j₀ := fun e => htop j' (e ▸ hb)
  rw [Function.update_of_ne hj]
  have h1 := hsep.add_lt j j' hb u hu u' hu'
  by_cases hj' : j' = j₀
  · subst hj'
    rw [Function.update_self]
    linarith [hφ u' hu']
  · rw [Function.update_of_ne hj']
    linarith

/-- Raised heights are smooth. -/
theorem contDiffOn_update_add (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (j₀ : Fin m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin m) :
    ContDiffOn ℝ ∞ (Function.update η j₀ (fun t => η j₀ t + φ t) j) (Icc 0 1) := by
  by_cases hj : j = j₀
  · subst hj
    rw [Function.update_self]
    exact (hη j).add hφ.contDiffOn
  · rw [Function.update_of_ne hj]
    exact hη j

end Update

section Peel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

variable {m : ℕ} {γ : Fin (m + 1) → ℝ → S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The arc `j` of a family of vertical bands which is a boundary tangle is a boundary
tangle. -/
theorem IsTangleParam.verticalBand_single {η : Fin (m + 1) → ℝ → ℝ} {ρ : ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ) (j : Fin (m + 1)) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun _ : Fin 1 => verticalBand (γ j) (η j) ρ :=
  h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => j)
    fun i i' _ => Subsingleton.elim i i'

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The arcs other than `j₀` of a family of vertical bands which is a boundary tangle form a
boundary tangle. -/
theorem IsTangleParam.verticalBand_succAbove {η : Fin (m + 1) → ℝ → ℝ} {ρ : ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ) (j₀ : Fin (m + 1)) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j : Fin m => verticalBand (γ (j₀.succAbove j)) (η (j₀.succAbove j)) ρ :=
  h.reindex (e := id) Function.injective_id (Fin.succAbove_right_injective (p := j₀))

/-- **The factors do not see the heights of the other arcs.**  Let two families of vertical
bands over the same arcs be separated along the same relation, with the same heights on the
arcs other than `j₀` and heights on `j₀` which order its two ends in the same way.  Then the
arc `j₀` alone has the same class for both, and so have the other arcs. -/
theorem StatedSkein.mk_single_eq_and_mk_succAbove_eq (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (r : Rˣ) {η η' : Fin (m + 1) → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    {below : Fin (m + 1) → Fin (m + 1) → Prop} (hsep : IsSeparatedArcs γ η ρ below)
    (hsep' : IsSeparatedArcs γ η' ρ' below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin (m + 1) → Bool → ℤˣ) (j₀ : Fin (m + 1)) (hrest : ∀ j, j ≠ j₀ → η' j = η j)
    (hown : ∀ e e' : Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ j₀ (endParam e)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ j₀ (endParam e')) →
      (η j₀ (endParam e) < η j₀ (endParam e') ↔ η' j₀ (endParam e) < η' j₀ (endParam e'))) :
    StatedSkein.mk o R r (StatedTangle.ofParam (h.verticalBand_single j₀) fun _ => σ j₀) =
        StatedSkein.mk o R r (StatedTangle.ofParam (h'.verticalBand_single j₀) fun _ => σ j₀) ∧
      StatedSkein.mk o R r (StatedTangle.ofParam (h.verticalBand_succAbove j₀)
          fun j => σ (j₀.succAbove j)) =
        StatedSkein.mk o R r (StatedTangle.ofParam (h'.verticalBand_succAbove j₀)
          fun j => σ (j₀.succAbove j)) := by
  -- a subfamily of a separated family is separated
  have hsub : ∀ {k : ℕ} {e : Fin k → Fin (m + 1)}, Function.Injective e →
      ∀ {ζ : Fin (m + 1) → ℝ → ℝ} {δ : ℝ}, IsSeparatedArcs γ ζ δ below →
        IsSeparatedArcs (fun i => γ (e i)) (fun i => ζ (e i)) δ fun i i' => below (e i) (e i') :=
    fun he _ _ hs => ⟨fun i => hs.injOn _, fun i i' hii' => hs.below_or_below _ _ (he.ne hii'),
      fun i i' => hs.add_lt _ _⟩
  constructor
  · refine StatedSkein.mk_eq_of_isotopic ?_
    have he : Function.Injective fun _ : Fin 1 => j₀ := fun i i' _ => Subsingleton.elim i i'
    exact isotopicB_ofParam_verticalBand_of_isSeparatedArcs hρ hρ' (fun _ => hγ j₀)
      (fun _ => hγ' j₀) (fun _ => hη j₀) (fun _ => hη' j₀) (hsub he hsep) (hsub he hsep')
      (h.verticalBand_single j₀) (h'.verticalBand_single j₀) (fun p q hpq => hown p.2 q.2 hpq) _
  · refine StatedSkein.mk_eq_of_isotopic ?_
    have he : Function.Injective j₀.succAbove := Fin.succAbove_right_injective
    refine isotopicB_ofParam_verticalBand_of_isSeparatedArcs hρ hρ' (fun j => hγ _)
      (fun j => hγ' _) (fun j => hη _) (fun j => hη' _) (hsub he hsep) (hsub he hsep')
      (h.verticalBand_succAbove j₀) (h'.verticalBand_succAbove j₀) (fun p q _ => ?_) _
    rw [hrest _ (Fin.succAbove_ne j₀ p.1), hrest _ (Fin.succAbove_ne j₀ q.1)]

end Peel

end Skein
