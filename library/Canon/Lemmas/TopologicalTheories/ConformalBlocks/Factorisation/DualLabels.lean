/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Existence

/-!
# The labels of sewing elements

The sewing element of degree zero is a non-zero invariant of the top levels of the two modules.  So
one top level is dual to the other, and only a label and its dual have sewing elements.

## Main results

* `FarTopology.ConformalBlocks.exists_isSewingElements_iff`: two labels have sewing elements exactly
  when they are dual.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- A non-zero invariant of the top levels of two integrable modules makes their highest weights
dual. -/
theorem eq_rev_of_mem_diagInvariants {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
    {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm} {M M' : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] {ρ : LevelModule hκ hκs (K : ℂ) M}
    {ρ' : LevelModule hκ hκs (K : ℂ) M'} {a a' : Fin (n + 1) → ℕ} {v : M} {v' : M'}
    (htr : ∀ X Y : sl (Fin (n + 2)) ℂ, κ X Y = (X.1 * Y.1).trace) (h : IsIntegrableModule ρ a v)
    (h' : IsIntegrableModule ρ' a' v') {z : topSpace ρ ⊗[ℂ] topSpace ρ'} (hz : z ≠ 0)
    (hi : z ∈ diagInvariants (topPairAction ρ ρ')) : a' = fun i => a i.rev := by
  have := finite_topSpace htr h
  have := finite_topSpace htr h'
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_diagInvariants_equiv_pi (A := topPairAction ρ ρ')
  obtain ⟨b, hb⟩ : s.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun h0 => hz ?_
    subst h0
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨z, hi⟩) (e 0)))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((hs b).1 hb)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_of_raised_pair htr h h'
    (mem_dualPairSpace.1 hw).1 (mem_dualPairSpace.1 hw).2)
  obtain ⟨rfl, h₂⟩ := IsPairWeight.unique (highest_tmul_ne_zero h h')
    (highest_tmul_mem_raised h h').2
    (mem_dualPairSpace.1 ((Submodule.smul_mem_iff _ (left_ne_zero_of_smul hw0)).1 hw)).2
  exact h₂

/-- **Two labels have sewing elements exactly when they are dual.** -/
theorem exists_isSewingElements_iff {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {a b : LevelLabel hN K} :
    (∃ γ, IsSewingElements hN a.weight b.weight γ) ↔ b = ModularFunctor.LabelSet.dual a := by
  refine ⟨?_, fun h => h ▸ exists_isSewingElements hN a⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨c, hc⟩ := (labelEquiv n K).surjective a.weight
  obtain ⟨c', hc'⟩ := (labelEquiv n K).surjective b.weight
  have hd : (ModularFunctor.LabelSet.dual a).weight = labelEquiv n K c.rev :=
    Subtype.ext <| (congrArg dualWeight (congrArg Subtype.val hc)).symm.trans
      (labelEquiv_rev_coe c).symm
  suffices h : (∃ γ, IsSewingElements hN (labelEquiv n K c) (labelEquiv n K c') γ) → c' = c.rev by
    intro hγ
    rw [← hc, ← hc'] at hγ
    exact (hc'.symm.trans (congrArg _ (h hγ))).trans hd.symm
  rintro ⟨γ, hneg, hne, -, hS⟩
  obtain ⟨z, hz, hzi⟩ := exists_invariant_topInclusion (isSmoothModule_slRep hN _)
    (isSmoothModule_slRep hN _) hneg fun m d x => hS m d x
  exact Subtype.ext (eq_rev_of_mem_diagInvariants (fun _ _ => rfl) (isIntegrableModule_slRep hN c)
    (isIntegrableModule_slRep hN c') (fun h0 => hne (by rw [hz, h0, map_zero])) hzi)

end FarTopology.ConformalBlocks

end
