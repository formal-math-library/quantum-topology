import Canon.Lemmas.Tangle.Higher.TowerSquares
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Cones

/-!
# The shifted sequences of framed tangles over framed bordisms

For every `m` the framed tangles in `ℝ^(m+j) × ℝ^k`, read at the multi-indices with `j` entries
`⦋1⦌` after the first `m`, form a sequence in `j` under stabilisation, together with their
units.  The maps to framed bordisms make a cocone from it to the pointed `E_m`-monoidal structure
under the `Γ`-object of framed bordisms.

## Main definitions

* `HigherTangle.Bridge.insertIndexIter m k j`: putting in `j` entries `⦋1⦌`.
* `HigherTangle.Bridge.tangSequence m k`: the sequence.
* `HigherTangle.Bridge.tangSequenceCocone m k`: the cocone.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

namespace HigherTangle.Bridge

open HigherBord HigherCat

variable (m k : ℕ)

/-- Putting `j` entries `⦋1⦌` after the first `m` entries of a multi-index. -/
def insertIndexIter :
    ∀ j, (Fin (m + k) → SimplexCategory) ⥤ (Fin (m + j + k) → SimplexCategory)
  | 0 => 𝟭 _
  | j + 1 => insertIndexIter j ⋙ insertIndex (m + j) k

/-- Putting in entries `⦋1⦌` does not change the pointed structure under a functor out of `Γ`. -/
theorem prod_insertIndexIter_comp_pointed (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    ∀ j, (𝟭 (Fin 2)).prod (insertIndexIter m k j).op ⋙ underlyingEm.pointed (m + j) C =
      underlyingEm.pointed m C
  | 0 => rfl
  | j + 1 =>
    (congrArg ((𝟭 (Fin 2)).prod (insertIndexIter m k j).op ⋙ ·)
      (prod_insertIndex_comp_pointed (m + j) C)).trans (prod_insertIndexIter_comp_pointed C j)

/-- The tangles in `ℝ^(m+j) × ℝ^k` with their units, at the multi-indices with `j` entries `⦋1⦌`
put in. -/
noncomputable abbrev tangStage (j : ℕ) : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (𝟭 (Fin 2)).prod (insertIndexIter m k j).op ⋙ arrowFunctor (Tang.empty 0 (m + j) k)

/-- Stabilisation from one stage to the next. -/
noncomputable def tangStageMap (j : ℕ) : tangStage m k j ⟶ tangStage m k (j + 1) :=
  Functor.whiskerLeft ((𝟭 (Fin 2)).prod (insertIndexIter m k j).op)
    (Tang.stabilisationPointed (m + j) k)

/-- The sequence of the framed tangles with their units in growing codimension, seen from
`ℝ^m × ℝ^k`. -/
noncomputable def tangSequence :
    ℕ ⥤ (Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :=
  Functor.ofSequence (tangStageMap m k)

/-- The map of a stage to the pointed structure of framed bordisms. -/
noncomputable def tangStageToBord (j : ℕ) :
    tangStage m k j ⟶ underlyingEm.pointed m (PBordFrGamma k k) :=
  Functor.whiskerLeft ((𝟭 (Fin 2)).prod (insertIndexIter m k j).op)
      (Tang.toBordPointed (m + j) k) ≫
    eqToHom (prod_insertIndexIter_comp_pointed m k (PBordFrGamma k k) j)

/-- A commutative triangle over a restriction stays one after restricting once more. -/
theorem whiskerLeft_comp_whiskerLeft_eqToHom {D E E' S : Type*} [Category D] [Category E]
    [Category E'] [Category S] (Φ : D ⥤ E) (Ψ : E ⥤ E') {F H₀ : E ⥤ S} {G H : E' ⥤ S}
    {H₁ : D ⥤ S} {α : F ⟶ Ψ ⋙ G} {β : G ⟶ H} {β₀ : F ⟶ H₀} {e : Ψ ⋙ H = H₀}
    (h : α ≫ Functor.whiskerLeft Ψ β ≫ eqToHom e = β₀) (e₁ : Φ ⋙ H₀ = H₁)
    (e₂ : (Φ ⋙ Ψ) ⋙ H = H₁) :
    Functor.whiskerLeft Φ α ≫ Functor.whiskerLeft (Φ ⋙ Ψ) β ≫ eqToHom e₂ =
      Functor.whiskerLeft Φ β₀ ≫ eqToHom e₁ := by
  subst h e e₁
  ext X
  simp

/-- The maps of the stages to framed bordisms commute with stabilisation. -/
theorem tangStageMap_comp_tangStageToBord (j : ℕ) :
    tangStageMap m k j ≫ tangStageToBord m k (j + 1) = tangStageToBord m k j :=
  whiskerLeft_comp_whiskerLeft_eqToHom ((𝟭 (Fin 2)).prod (insertIndexIter m k j).op)
    ((𝟭 (Fin 2)).prod (insertIndex (m + j) k).op)
    (Tang.stabilisationPointed_comp_toBordPointed (m + j) k) _ _

/-- The cocone of the maps to framed bordisms under the sequence of framed tangles. -/
noncomputable def tangSequenceCocone : Cocone (tangSequence m k) where
  pt := underlyingEm.pointed m (PBordFrGamma k k)
  ι := NatTrans.ofSequence (tangStageToBord m k) fun j => by
    simp only [tangSequence, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (tangStageMap_comp_tangStageToBord m k j).trans (Category.comp_id _).symm

/-- The cocone on the stage `j` at a level. -/
theorem tangSequenceCocone_app (j : ℕ) (X : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    ((tangSequenceCocone m k).ι.app j).app X =
      (Tang.toBordPointed (m + j) k).app
          (((𝟭 (Fin 2)).prod (insertIndexIter m k j).op).obj X) ≫
        eqToHom (Functor.congr_obj
          (prod_insertIndexIter_comp_pointed m k (PBordFrGamma k k) j) X) := by
  change (tangStageToBord m k j).app X = _
  rw [tangStageToBord, NatTrans.comp_app, eqToHom_app]
  rfl

end HigherTangle.Bridge
