import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.HomClasses
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SlabEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightUnit
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.UnitSlab

/-!
# The bordism of an element does not change along paths

Along a path of elements whose ends stay products with the ranges of two embeddings, the slabs in
the time of the unit interval form a family which is compact and constant near its two ends. So the
members are diffeomorphic fixing those bands, and the bordisms whose straight slabs they are, are
equivalent.

## Main results

* `Canon.Bordism.isEquivalent_of_isEdgeIn`.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {M N : ClosedManifold d}

/-- Elements joined by a path with ends in the products are slabs of equivalent bordisms only. -/
theorem isEquivalent_of_isEdgeIn {W W' : UnorientedBordism M N}
    {σ τ : (((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) _⦋1⦌) _⦋0⦌}
    {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ}
    (h : SimplicialSpace.IsEdgeIn (endThickenings a b) σ τ)
    (hW : IsStraightSlab σ W a b) (hW' : IsStraightSlab τ W' a b) : W.IsEquivalent W' := by
  obtain ⟨r, hr⟩ := h
  let v : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 1).len := r.edge
  obtain ⟨R, δ, hδ, hR, hS, hc, hA, hB⟩ := exists_unitSlab v
    (g₀ := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    (g₁ := stepMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (A := range a) (B := range b) (hr 0) rfl rfl (hr 1) rfl rfl
  let σ' : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len := σ
  let τ' : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len := τ
  have hσ : σ' = v.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ (1 : Fin 2)) :=
    r.src_eq.symm
  have hτ : τ' = v.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ (0 : Fin 2)) :=
    r.tgt_eq.symm
  -- a member of the slab over the path, in coordinates which suffice for the path
  have hend : ∀ {V : UnorientedBordism M N}
      {ρ : BordismFamilyOfDim (d + 1) 1 1 (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len} (i : Fin 2),
      ρ = v.reindex some (fun _ ↦ OrderHom.id) (SimplexCategory.δ i) → IsStraightSlab ρ V a b →
      ∃ η ι, IsStraight V a b 0 1 η ι ∧ IsImmersedIn V R ι ∧
        ∀ e : (Fin R → ℝ) × (Fin 1 → ℝ), (extendByZero e.1, e.2 0) ∈ range ι ↔
          e.2 0 ∈ Icc (0 : ℝ) 1 ∧ (e, TopologicalSimplex.map (SimplexCategory.δ i)
            (stdSimplex.vertex 0 : TopologicalSimplex (SimplexCategory.mk 0).len)) ∈
              unitSlab v R := by
    intro V ρ i hρ hV
    obtain ⟨η, ι, hι, hi, hrange⟩ := exists_isStraight_unitSlab hV (R := R) fun p hp ↦ by
      rw [hρ] at hp
      exact hR _ ((v.mem_reindex_part_iff _).1 hp)
    refine ⟨η, ι, hι, hi, fun e ↦ (hrange e).trans ?_⟩
    rw [hρ, unitSlab_reindex]
    exact Iff.rfl
  obtain ⟨η, ι, hι, hi, hrange⟩ := hend 1 hσ hW
  obtain ⟨η', ι', hι', hi', hrange'⟩ := hend 0 hτ hW'
  refine isEquivalent_of_areSlabDiffeomorphic hι hι' hi hi' hrange hrange'
    (hS.areSlabDiffeomorphic hc hδ ?_ _ _)
  rintro e s t (he | he) hes
  exacts [(hA (e, t) he).2 ((hA (e, s) he).1 hes), (hB (e, t) he).2 ((hB (e, s) he).1 hes)]

end Canon.Bordism
