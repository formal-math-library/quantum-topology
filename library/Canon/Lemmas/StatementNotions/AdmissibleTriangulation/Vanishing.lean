/-
Closed functions on the edges of an admissible triangulation vanish.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.FlagCollapse

/-!
# Closed functions on the edges of an admissible triangulation

If the space of a triangulation without its vertices has no second homology, then the dual surface
of a closed function on the edges bounds, and so does its image in a triangle modulo its boundary.
There the surface is the triangle, as often as the function says.

## Main results

* `StatementNotions.IsAdmissibleTriangulation.eq_zero`: an integral function on the edges of an
  admissible triangulation that adds up on every side and vanishes on the boundary is zero.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp QuantumTeichmuller Set SingularSubdivision
  StatementNotions.TriangulatedSpace TuraevViro

namespace StatementNotions

/-- Every edge of a tetrahedron is the edge of a flag. -/
theorem exists_flagEdge_eq (s : TetEdge) : ∃ i k, flagEdge i k = s := by
  revert s
  decide

/-- Cycles of a space without homology bound. -/
theorem exists_sbdry_eq_of_isZero {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (h : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y))) {z : SChain Y (n + 1)} (hz : sbdry Y n z = 0) :
    ∃ b, sbdry Y (n + 1) b = z := by
  have h0 := ModuleCat.subsingleton_of_isZero <| h.of_iso <|
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).app (TopCat.of Y)
  have h1 : Subsingleton ((singularChainComplexB ℤ ↥(univ : Set Y)).homology (n + 1)) :=
    (singularHomologyLinearEquivOfHomotopyEquiv _ (n + 1)
      (Homeomorph.Set.univ Y).toHomotopyEquiv).toEquiv.subsingleton
  have h2 : Subsingleton (relativeHomology ℤ (univ : Set Y) ∅ (subset_univ _) (n + 1)) :=
    (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (subset_univ _) (n + 1)).2.subsingleton
  obtain ⟨b, e, h, he⟩ := (relativeClass_eq_zero_iff (B := ∅) z (by simp [hz])).1
    (Subsingleton.elim _ _)
  have h3 : e = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun τ hτ =>
    (range_nonempty τ).not_subset_empty (he τ hτ)
  exact ⟨b, by rw [h, h3, add_zero]⟩

/-- **Closed functions on the edges of an admissible triangulation vanish.** -/
theorem IsAdmissibleTriangulation.eq_zero {X : OrderedTriangulation}
    (h : IsAdmissibleTriangulation X) {w : X.Edge → ℤ} (hw : IsRelativeCocycle X w) : w = 0 := by
  obtain ⟨b, hb⟩ := exists_sbdry_eq_of_isZero h (sbdry_dualSurface hw)
  obtain ⟨q, hq, hK⟩ := exists_eq_zero_of_smul_eq_sbdry_add.{0} 1
  funext e
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨i, k, rfl⟩ := exists_flagEdge_eq s
  classical
  let c : X.Tet × Fin 4 × Fin 3 → ℤ := fun p =>
    (X.sign p.1 : ℤ) * (-1) ^ (p.2.1 + p.2.2 : ℕ) * w (X.edge p.1 (flagEdge p.2.1 p.2.2))
  let τ : X.Tet × Fin 4 × Fin 3 → C(Splx 2, CollapsedTriangle) := fun p =>
    (flagCollapse t i k).comp (flagSimplex p.1 p.2.1 p.2.2)
  have hpush : ∑ p, c p • single (τ p) 1 = sbdry _ 2 (push (flagCollapse t i k) 3 b) := by
    rw [← push_sbdry, hb, dualSurface]
    simp only [map_sum, map_zsmul, push_single, Fintype.sum_prod_type, c, τ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (t, i, k)), ← eq_sub_iff_add_eq,
    sub_eq_add_neg, show τ (t, i, k) = collapse from flagCollapse_comp_flagSimplex t i k] at hpush
  have h0 : c (t, i, k) = 0 := by
    refine hK collapse collapse_surjective (fun _ _ => eq_of_collapse_eq) _ _ _ (fun σ hσ hσq => ?_)
      hpush
    rw [support_neg] at hσ
    obtain ⟨p, hp, hσp⟩ := Finset.mem_biUnion.1 (support_finsetSum hσ)
    obtain rfl := Finset.mem_singleton.1 (support_single_subset (support_smul hσp))
    obtain ⟨h1, h2, h3⟩ := eq_of_collapse_mem_range hq hσq
    exact Finset.ne_of_mem_erase hp (Prod.ext h1 (Prod.ext h2 h3))
  exact (mul_eq_zero.1 h0).resolve_left
    (mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))

end StatementNotions
