import Canon.Other.Proofs.HigherCategory.Morita.Category
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CellTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveEquivalence

/-!
# The `E_n`-monoidal quasicategory of a symmetric monoidal one

The diagram `[k] ↦ C(⟨1⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩)` of a symmetric monoidal quasicategory satisfies
the Segal conditions: the inclusion of a unit cell is sent to the projection at that cell.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

namespace SymmetricMonoidalQuasicategory

variable (C : SymmetricMonoidalQuasicategory.{u}) {n : ℕ}

open MultiSimplex in
/-- The inclusion of a unit cell goes to the projection at that cell. -/
theorem gridDiagram_map_cellMap {k : MultiSimplex n} (c : Cell k) :
    ((C.gridDiagram n).obj (SegalGamma.mk 1)).map (cellMap c).op ≫
        C.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n))) =
      C.diagram.map (SegalGamma.proj _ (tupleEquiv k c)) := by
  refine (C.diagram.map_comp _ _).symm.trans (congrArg C.diagram.map ?_)
  refine SegalGamma.Hom.ext (funext fun β ↦ ?_)
  obtain ⟨d, rfl⟩ := (tupleEquiv k).surjective β
  have hsome : ∀ {N : ℕ} (h : N = 1) (x : Fin N),
      ((eqToHom (congrArg SegalGamma.mk h) : SegalGamma.mk N ⟶ SegalGamma.mk 1)).toFun x =
        some 0 := by
    rintro N rfl x
    exact congrArg some (Subsingleton.elim _ _)
  let f := (SegalGamma.smash.map (X := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (k i).len)))
    (Y := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (one n i).len)))
    (𝟙 _, (SegalGamma.ofSimplices n).map (cellMap c).op)).toFun (tupleEquiv k d)
  change f.bind _ = if tupleEquiv k d = tupleEquiv k c then some 0 else none
  let e : Cell (one n) := fun _ ↦ (0 : Fin 1)
  by_cases h : d = c
  · have hf : f = some (tupleEquiv (one n) e) :=
      (gridMap_eq_some_iff _ _ _).2 fun i ↦ (covers_cellMap_iff c i _ _).2 (congrFun h i)
    rw [hf, if_pos (congrArg _ h)]
    exact hsome (card_one n) _
  · rw [if_neg fun h' ↦ h ((tupleEquiv k).injective h')]
    rcases hf : f with _ | b
    · rfl
    obtain ⟨b, rfl⟩ := (tupleEquiv (one n)).surjective b
    exact absurd (funext fun i ↦
      (covers_cellMap_iff c i _ _).1 ((gridMap_eq_some_iff _ _ _).1 hf i)) h

open MultiSimplex in
/-- The underlying `E_n`-monoidal quasicategory of a symmetric monoidal one. -/
noncomputable def underlyingEn (n : ℕ) : EnMonoidalQuasicategory.{u} n where
  diagram := (C.gridDiagram n).obj (SegalGamma.mk 1)
  isQuasicategory _ := C.isQuasicategory _
  segal k := by
    let X := fun _ : Fin (1 * ∏ i, (k i).len) ↦ C.diagram.obj (SegalGamma.mk 1)
    let e := C.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n)).symm)
    let r := Pi.lift fun c : Cell k ↦ Pi.π X (tupleEquiv k c) ≫ e
    have he : C.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n))) ≫ e = 𝟙 _ := by
      rw [← C.diagram.map_comp, eqToHom_trans, eqToHom_refl, C.diagram.map_id]
    have : IsIso r := by
      refine ⟨Pi.lift fun β ↦ Pi.π _ ((tupleEquiv k).symm β) ≫
        C.diagram.map (eqToHom (congrArg SegalGamma.mk (card_one n))), ?_, ?_⟩
      · refine Pi.hom_ext _ _ fun β ↦ ?_
        obtain ⟨c, rfl⟩ := (tupleEquiv k).surjective β
        simp only [Category.assoc, Pi.lift_π, Category.id_comp, Equiv.symm_apply_apply, r]
        rw [← Category.assoc, Pi.lift_π, Category.assoc, ← C.diagram.map_comp, eqToHom_trans,
          eqToHom_refl, C.diagram.map_id, Category.comp_id]
      · refine Pi.hom_ext _ _ fun c ↦ ?_
        simp only [Category.assoc, Pi.lift_π, Category.id_comp, r]
        rw [← Category.assoc, Pi.lift_π, Category.assoc, he, Category.comp_id,
          Equiv.symm_apply_apply]
    have key := (C.segal (1 * ∏ i, (k i).len)).comp_isIso r
    refine Eq.subst (motive := fun f ↦ SSet.IsCategoricalEquivalence_o f) ?_ key
    refine Pi.hom_ext _ _ fun c ↦ ?_
    rw [Category.assoc, Pi.lift_π, ← Category.assoc,
      Pi.lift_π (fun β ↦ C.diagram.map (SegalGamma.proj _ β))]
    refine Eq.trans ?_ (Pi.lift_π
      (fun c' ↦ ((C.gridDiagram n).obj (SegalGamma.mk 1)).map (cellMap c').op) c).symm
    refine (congrArg (· ≫ e) (C.gridDiagram_map_cellMap c).symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))

end SymmetricMonoidalQuasicategory

end Canon
