/-
The realisation of the opposite of a simplicial set.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The realisation of the opposite simplicial set

A simplicial set and its opposite, with the vertices of every simplex in the opposite order, have
the same realisation.

* `SSet.toSSetOpIso`: the singular simplicial set of a space is its own opposite.
* `SSet.toTopOpIso`: the realisations of a simplicial set and its opposite are homeomorphic.
-/

noncomputable section

open CategoryTheory Opposite

universe u

namespace SimplexCategory

/-- Reversing the vertices twice changes nothing. -/
theorem map_rev_map_rev {n : ℕ} (x : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map Fin.rev (stdSimplex.map Fin.rev x) = x := by
  rw [stdSimplex.map_comp_apply, Fin.rev_involutive.comp_self, stdSimplex.map_id_apply]

/-- Maps of simplices and the reversal of vertices. -/
theorem map_rev_map {m n : SimplexCategory} (f : m ⟶ n) (x : stdSimplex ℝ (Fin (m.len + 1))) :
    stdSimplex.map Fin.rev (stdSimplex.map (rev.map f).toOrderHom x) =
      stdSimplex.map f.toOrderHom (stdSimplex.map Fin.rev x) := by
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 1
  funext i
  exact Fin.rev_rev _

/-- A topological simplex with its vertices in the opposite order. -/
def revToTop₀Iso : rev ⋙ toTop₀ ≅ toTop₀ :=
  NatIso.ofComponents (fun n =>
    { hom := TopCat.ofHom ⟨_, stdSimplex.continuous_map (Fin.rev : Fin (n.len + 1) → _)⟩
      inv := TopCat.ofHom ⟨_, stdSimplex.continuous_map (Fin.rev : Fin (n.len + 1) → _)⟩
      hom_inv_id := by
        ext x : 1
        exact map_rev_map_rev _
      inv_hom_id := by
        ext x : 1
        exact map_rev_map_rev _ })
    fun {m n} f => by
      ext x : 1
      exact map_rev_map f _

/-- A topological simplex with its vertices in the opposite order. -/
def revToTopIso : rev ⋙ toTop.{u} ≅ toTop.{u} :=
  Functor.isoWhiskerRight revToTop₀Iso TopCat.uliftFunctor

end SimplexCategory

namespace SSet

/-- Maps out of topological simplices, read backwards. -/
theorem revToTopIso_inv_comp {Y : TopCat.{u}} {m n : SimplexCategory} (f : n ⟶ m)
    (x : SimplexCategory.toTop.obj m ⟶ Y) :
    SimplexCategory.revToTopIso.inv.app n ≫
        (SimplexCategory.toTop.map (SimplexCategory.rev.map f) ≫ x) ≫ 𝟙 Y =
      SimplexCategory.toTop.map f ≫ SimplexCategory.revToTopIso.inv.app m ≫ x ≫ 𝟙 Y := by
  have h := SimplexCategory.revToTopIso.{u}.inv.naturality f
  exact (congrArg (· ≫ x ≫ 𝟙 Y) h).symm

/-- The singular simplices of a space, read backwards. -/
def toSSetOpIso : TopCat.toSSet.{u} ⋙ opFunctor ≅ TopCat.toSSet :=
  NatIso.ofComponents (fun Y => NatIso.ofComponents (fun n => Equiv.toIso
    (Equiv.ulift.trans (((SimplexCategory.revToTopIso.app n.unop).homCongr (Iso.refl Y)).trans
      Equiv.ulift.symm))) fun {m n} f => by
        ext x
        exact ULift.ext _ _ (revToTopIso_inv_comp f.unop _)) fun {Y Z} f => by
        ext n x
        refine ULift.ext _ _ ?_
        change _ ≫ (x.down ≫ f) ≫ 𝟙 Z = (_ ≫ x.down ≫ 𝟙 Y) ≫ f
        simp

/-- **The realisation does not depend on the order in which simplices are read.** -/
def toTopOpIso : opFunctor ⋙ toTop.{u} ≅ toTop :=
  Adjunction.leftAdjointUniq (opEquivalence.toAdjunction.comp sSetTopAdj)
    (sSetTopAdj.ofNatIsoRight toSSetOpIso.symm)

end SSet
