/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.Peel

/-!
# A separated family of vertical arcs at `r² = 1`: the product of its arcs

Let a family of vertical bands over regular arcs of a smooth triangle, with ends transversal to
the boundary, be a stated tangle which is separated (`Skein.IsSeparatedArcs`): the arcs are
simple and may cross each other, two arcs which meet being wholly separated in height.  If
`r² = 1`, every multiplicative map from the stated skein algebra to a commutative monoid sends
the class of the family to the product of its values on the classes of the single arcs, each
with its own heights and states.

The arc whose first end is the highest has no arc above it, so it is a left factor
(`Skein.StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs`); the other arcs form a
separated family with one arc fewer.

## Main statement

* `Skein.StatedSkein.map_mk_verticalBand_eq_prod_of_isSeparatedArcs`: the value of a
  multiplicative map into a commutative monoid on a separated family is the product of its
  values on the arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **At `r² = 1` a separated family of vertical arcs in a triangle is the product of its
arcs.**  Let a family of vertical bands over regular arcs of a smooth triangle, with ends
transversal to the boundary, be a stated tangle which is separated along a relation `below`.
If `r² = 1`, a multiplicative map `Φ` from the stated skein algebra to a commutative monoid
sends the class of the family to the product over the arcs `j` of the values of `Φ` on the
class of the arc `j` alone, with its own heights and states. -/
theorem StatedSkein.map_mk_verticalBand_eq_prod_of_isSeparatedArcs [T2Space S]
    {F E : Type*} [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    (R : Type*) [CommRing R] (r : Rˣ) (hr : r ^ 2 = 1) {m : ℕ} {γ : Fin m → ℝ → S}
    {η : Fin m → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1))
    {below : Fin m → Fin m → Prop} (hsep : IsSeparatedArcs γ η ρ below)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (htr : ∀ p : Fin m × Bool, IsTransverseEnd (γ p.1) (endParam p.2))
    (σ : Fin m → Bool → ℤˣ) {C : Type*} [CommMonoid C] (Φ : StatedSkein o R r →* C) :
    Φ (StatedSkein.mk o R r (StatedTangle.ofParam h σ)) =
      ∏ j, Φ (StatedSkein.mk o R r (StatedTangle.ofParam
        (h.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => j)
          fun i i' _ => Subsingleton.elim i i') fun _ : Fin 1 => σ j)) := by
  induction m with
  | zero =>
    have h1 : StatedSkein.mk o R r (StatedTangle.ofParam h σ) = 1 := by
      rw [StatedSkein.one_def]
      congr 1
      refine StatedTangle.eq_empty_of_fst_eq_empty ?_
      change bandSystemSet _ _ = ∅
      rw [bandSystemSet_elim0]
      exact eq_empty_of_forall_notMem fun p hp => (mem_iUnion.1 hp).elim fun j _ => j.elim0
    rw [h1, map_one, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    -- the arc with the highest first end has no arc above it
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => η j 0
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have htop : ∀ j, ¬below j₀ j := fun j hb => by
      have := hsep.add_lt j₀ j hb 0 h0 0 h0
      linarith [hj₀ j]
    rw [StatedSkein.mk_verticalBand_eq_mul_of_isSeparatedArcs hlam f hf R r hr hρ hγ hγ' hη hsep
      h htr σ j₀ htop, map_mul, Fin.prod_univ_succAbove _ j₀]
    congr 1
    exact ih (fun j => hγ _) (fun j => hγ' _) (fun j => hη _)
      (hsep.comp Fin.succAbove_right_injective) (h.verticalBand_succAbove j₀)
      (fun p => htr (j₀.succAbove p.1, p.2)) fun j => σ (j₀.succAbove j)

end Skein
