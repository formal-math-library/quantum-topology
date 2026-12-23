/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapExchange
import Canon.Lemmas.QuantumTrace.Lead.SwapChart

/-!
# The exchange of two consecutive ends of vertical arcs in a triangle

Let a family of vertical bands over pairwise disjoint regular arcs of a smooth triangle be a
stated tangle, and let `a`, `b` be two of its ends which lie on one boundary component, are
transversal to the boundary, are consecutive in height and carry the same state.  Then the class
of the stated tangle in the stated skein module is `r²` or `r⁻²` times the class of the stated
tangle over the same arcs with any heights which order the ends as the given ones do after the
exchange of `a` and `b`.

The two ends have a swap chart (`Skein.exists_isSwapChart`), with one of them at the boundary
point `(0, -1)` and the other at `(0, 1)`; the exchange in a swap chart
(`Skein.StatedSkein.mk_verticalBand_exchange_of_isSwapChart`) gives the factor `r⁻²` when the
lower end is at `(0, -1)`, and, read backwards, the factor `r²` otherwise.

## Main statements

* `Skein.StatedSkein.mk_verticalBand_exchange`: the exchange.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- **The exchange of two consecutive ends with equal states.**  Let `γ` be pairwise disjoint regular arcs of a smooth triangle, and let the
vertical bands over them with the heights `η` and the half-width `ρ`, and with the heights `η'`
and the half-width `ρ'`, be stated tangles.  Let `a`, `b` be two ends on one boundary component,
transversal to the boundary, with the same state, `a` below `b` for `η` with no end of that
component between them, and let `η'` order the ends of every boundary component as `η` does
after the exchange of `a` and `b`.  Then the class of the first stated tangle is `r²` or `r⁻²`
times the class of the second. -/
theorem StatedSkein.mk_verticalBand_exchange {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    {F E : Type*} [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f))
    (R : Type*) [CommRing R] (r : Rˣ) {m : ℕ}
    {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) ρ)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) ρ')
    (σ : Fin m → Bool → ℤˣ) {a b : Fin m × Bool} (hab : a ≠ b)
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2))
    (hlt : η a.1 (endParam a.2) < η b.1 (endParam b.2))
    (hcons : ∀ c : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) →
      ¬(η a.1 (endParam a.2) < η c.1 (endParam c.2) ∧
        η c.1 (endParam c.2) < η b.1 (endParam b.2)))
    (hord : ∀ p q : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
      (η p.1 (endParam p.2) < η q.1 (endParam q.2) ↔
        η' (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2) <
          η' (Equiv.swap a b q).1 (endParam (Equiv.swap a b q).2)))
    (hσ : σ a.1 a.2 = σ b.1 b.2) :
    StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ) ∨
      StatedSkein.mk o R r (StatedTangle.ofParam h σ) =
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h' σ) := by
  -- the arcs meet the boundary exactly at their ends
  have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) := by
    intro j t ht
    have h1 := h.1.2.2.2.2.1 j (t, 0) ⟨ht, by norm_num, by norm_num⟩
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
    exact ⟨fun hm => h1.1 ⟨hm, mem_univ _⟩, fun ht' => (h1.2 ht').1⟩
  -- the exchange of `a` and `b`
  have hsw : ∀ p : Fin m × Bool,
      connectedComponentIn ((𝓡∂ 2).boundary S)
          (γ (Equiv.swap a b p).1 (endParam (Equiv.swap a b p).2)) =
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) := by
    intro p
    by_cases hpa : p = a
    · rw [hpa, Equiv.swap_apply_left, hcomp]
    · by_cases hpb : p = b
      · rw [hpb, Equiv.swap_apply_right, hcomp]
      · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb]
  obtain ⟨ψ, ca, cb, hψ | hψ⟩ := exists_isSwapChart hlam f hf hγ hinj hbd hab hcomp hta htb
  · exact Or.inr (StatedSkein.mk_verticalBand_exchange_of_isSwapChart o R r hρ hρ' hγ hγ' hη hη'
      hinj h h' σ hab hψ hlt hcons hord hσ)
  · left
    -- the second tangle has `b` below `a`, consecutive, and the first orders the ends as the
    -- second does after the exchange
    have hlt' : η' b.1 (endParam b.2) < η' a.1 (endParam a.2) := by
      have := (hord a b hcomp).1 hlt
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    have hord' : ∀ p q : Fin m × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ p.1 (endParam p.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ q.1 (endParam q.2)) →
        (η' p.1 (endParam p.2) < η' q.1 (endParam q.2) ↔
          η (Equiv.swap b a p).1 (endParam (Equiv.swap b a p).2) <
            η (Equiv.swap b a q).1 (endParam (Equiv.swap b a q).2)) := by
      intro p q hpq
      have := hord (Equiv.swap a b p) (Equiv.swap a b q) ((hsw p).trans (hpq.trans (hsw q).symm))
      rw [Equiv.swap_apply_self, Equiv.swap_apply_self] at this
      rw [Equiv.swap_comm b a]
      exact this.symm
    have hcons' : ∀ c : Fin m × Bool,
        connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)) →
        ¬(η' b.1 (endParam b.2) < η' c.1 (endParam c.2) ∧
          η' c.1 (endParam c.2) < η' a.1 (endParam a.2)) := by
      rintro c hc ⟨h1, h2⟩
      have hca : connectedComponentIn ((𝓡∂ 2).boundary S) (γ c.1 (endParam c.2)) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) := hc.trans hcomp.symm
      have e1 := (hord' b c hc.symm).1 h1
      have e2 := (hord' c a hca).1 h2
      rw [Equiv.swap_apply_left] at e1
      rw [Equiv.swap_apply_right] at e2
      have hcb : c ≠ b := fun e => by rw [e] at h1; exact lt_irrefl _ h1
      have hcaa : c ≠ a := fun e => by rw [e] at h2; exact lt_irrefl _ h2
      rw [Equiv.swap_apply_of_ne_of_ne hcb hcaa] at e1 e2
      exact hcons c hca ⟨e1, e2⟩
    have key := StatedSkein.mk_verticalBand_exchange_of_isSwapChart o R r hρ' hρ hγ hγ' hη' hη
      hinj h' h σ hab.symm hψ hlt' hcons' hord' hσ.symm
    rw [key, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

end Skein
