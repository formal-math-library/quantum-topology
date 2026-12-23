import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Choices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TruncationAdjunction

/-!
# Composite algebras of choices

The families of algebras of choices are composite at every restriction as soon as they are
composite for bordisms with one label over a point.

## Main results

* `Canon.Bordism.PreChoice.isCompositeAlgebra_atVertex_of_one`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

open MultiSimplex

variable {n : ℕ}

namespace MultiSimplex

/-- A map to an extension by `[0]` factors through forgetting the last index. -/
theorem eq_toSnocZero_comp_snocZero_map {v : MultiSimplex (n + 1)} {k : MultiSimplex n}
    (g : v ⟶ (snocZero n).obj k) :
    g = toSnocZero v ≫
      (snocZero n).map (fun i ↦ g i.castSucc ≫ eqToHom (snocZero_obj_castSucc k i)) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    exact hom_eq_of_len_zero (by rw [snocZero_obj_last]) _ _
  | cast i =>
    have h := Functor.congr_hom (show snocZero n ⋙ Pi.eval _ i.castSucc =
        Pi.eval (fun _ : Fin n ↦ SimplexCategory) i by
      rw [snocZero, Functor.pi'_eval, Fin.lastCases_castSucc])
      (show (firstIndices n).obj v ⟶ k from
        fun i ↦ g i.castSucc ≫ eqToHom (snocZero_obj_castSucc k i))
    simp only [Functor.comp_map, Pi.eval_map] at h
    simp only [Pi.comp_apply, toSnocZero, Fin.lastCases_castSucc, h]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]

end MultiSimplex

namespace Bordism

variable {S : SymmetricMonoidalQuasicategory.{u}} {V : PieceValues n S} {m : SegalGamma}
  {k : MultiSimplex n} {a : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- The algebras of all choices are composite at every restriction when those over one label and a
point, degenerate in the last index, are composite. -/
theorem PreChoice.isCompositeAlgebra_atVertex_of_one
    (hone : ∀ (v : MultiSimplex (n + 1))
      (b : StructuredFamily (framingStructure n) 1 (fun i ↦ ((firstIndices n).obj v i).len) ⦋0⦌)
      (P : PreChoice (m := SegalGamma.mk 1) (k := (firstIndices n).obj v) (a := ⦋0⦌) V b)
      (r : Fin ((v (Fin.last n)).len + 1)),
      IsCompositeAlgebra ((P.toFamily.transport (𝟙 _) (toSnocZero v) (𝟙 _)).atVertex r 0))
    (P : PreChoice V b) ⦃m' : SegalGamma⦄ (f : m ⟶ m') ⦃v : MultiSimplex (n + 1)⦄
    (g : v ⟶ (snocZero n).obj k) (i : Fin ((v (Fin.last n)).len + 1)) (r : Fin (a.len + 1)) :
    IsCompositeAlgebra ((P.toFamily.transport ((S.gridDiagram n).map f) g (𝟙 a)).atVertex i r) := by
  refine SymmetricMonoidalQuasicategory.isCompositeAlgebra_of_proj fun β ↦ ?_
  let φ := f ≫ SegalGamma.proj m'.card β
  let g₀ : (firstIndices n).obj v ⟶ k :=
    fun i ↦ g i.castSucc ≫ eqToHom (snocZero_obj_castSucc k i)
  let δ := SimplexCategory.const ⦋0⦌ a r
  refine Eq.mp (congrArg IsCompositeAlgebra ?_)
    (hone v _ (P.reindex φ g₀ δ _ rfl) i)
  show ((P.toFamily.transport ((S.gridDiagram n).map φ) ((snocZero n).map g₀) δ).transport
      (𝟙 _) (toSnocZero v) (𝟙 _)).atVertex i 0 =
    (P.toFamily.transport ((S.gridDiagram n).map f ≫
      (S.gridDiagram n).map (SegalGamma.proj m'.card β)) g (𝟙 a)).atVertex i r
  rw [NerveSection.transport_transport, ← eq_toSnocZero_comp_snocZero_map g,
    IsMoritaFamily.atVertex_transport _ _ _ (𝟙 ⦋0⦌ ≫ δ), Category.comp_id, Category.id_comp,
    ← Functor.map_comp]
  rfl

end Bordism

end Canon
