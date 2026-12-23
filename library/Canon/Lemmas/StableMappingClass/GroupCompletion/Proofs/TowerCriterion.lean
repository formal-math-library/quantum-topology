import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Contractible
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.HomotopyFibre
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.TowerFibres

/-!
# Group completion along a tower

For a tower in degree zero of a bisimplicial set with unique extensions by edges, such as the
nerves of a simplicial category, the fibres of the chains ending in the tower are the colimits
`colim_i Hom(A, b_i)`. If they include into their parts over simplices and the edges act on them
by isomorphisms in homology, each has the homology of the loop space of the diagonal.

## Main results

* `StableMappingClass.GroupCompletion.Tower.exists_isHomologyIso_loops`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet (baseChange.complex)
open HigherCat CobordismProgram.Descent CobordismProgram.Bisimplicial

noncomputable section

namespace StableMappingClass.GroupCompletion.Tower

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (T : Tower Z) (hZ : HasExtensions Z)

/-- **Group completion along a tower.** Over a field, let the fibre over each vertex of a simplex
of vertices include into the part over it by an isomorphism in homology and let each edge map the
lifts to the fibre over its source by one. Then each nonempty fibre maps by an isomorphism in
homology to the loop space of the diagonal, computed in a weakly equivalent Kan complex. -/
theorem exists_isHomologyIso_loops {k : Type u} [Field k]
    (hbase : ∀ (n : ℕ) (σ : Δ[n] ⟶ Z.obj (op ⦋0⦌)) (v : Fin (n + 1)), IsHomologyIso k
      (reindex (a := σ) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[n]) rfl
        ((T.forget hZ).app (op ⦋0⦌))))
    (hedge : ∀ f : Δ[0] ⟶ Z.obj (op ⦋1⦌), IsHomologyIso k
      (pairMap (q := (T.forget hZ).app _) (q' := (T.forget hZ).app _)
        ((T.total hZ).map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op)
        ((T.forget hZ).naturality _) f))
    (e : Δ[0] ⟶ (T.total hZ).obj (op ⦋0⦌)) {X' : SSet.{u}} [SSet.KanComplex X']
    {j : diag.obj Z ⟶ X'} (hj : IsWeakEquivalence j) :
    ∃ ζ : (baseChange.complex (e ≫ (T.forget hZ).app (op ⦋0⦌))
        ((T.forget hZ).app (op ⦋0⦌)) : SSet.{u}) ⟶
        hoPullback ((e ≫ (T.forget hZ).app (op ⦋0⦌)) ≫ vertexToDiag Z ≫ j)
          ((e ≫ (T.forget hZ).app (op ⦋0⦌)) ≫ vertexToDiag Z ≫ j),
      IsHomologyIso k ζ :=
  exists_isHomologyIso_hoPullback (T.liftsUniquely_forget hZ)
    (fun n σ v => (isHomologyTrivial_over_iff _ σ v).2 (hbase n σ v)) hedge
    (T.isWeakEquivalence_diag_total hZ) e hj

end StableMappingClass.GroupCompletion.Tower
