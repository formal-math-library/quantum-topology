import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularPostcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection

/-!
# The Segal condition in the first directions

If the levels of composite algebras restrict to the levels of algebras over cellular maps by trivial
fibrations and compatible algebras over the two halves of a cut of the cellular maps glue, the
spaces of composite algebras form Segal spaces in each of the first directions.

## Main results

* `Canon.isSegalSpace_moritaUple_castSucc`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon.MultiSimplex (IsInert CellularOver cellularOver cellularPostcomp)
open Canon.SimplicialSpace (frontIncl backIncl)

universe u

namespace Canon

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

open MultiSimplicialSpace (directionFunctor)

/-- A map taking successive vertices to successive vertices varies one index by an inert map. -/
theorem MultiSimplex.isInert_directionFunctor_map (i : Fin n) (k : MultiSimplex n)
    {a b : SimplexCategory}
    (θ : a ⟶ b) (hθ : ∀ t : Fin a.len,
      (θ.toOrderHom t.succ : ℕ) = (θ.toOrderHom t.castSucc : ℕ) + 1) :
    IsInert ((directionFunctor i k).map θ) := by
  have key : ∀ (c : SimplexCategory) (G : SimplexCategory ⥤ SimplexCategory),
      G = 𝟭 SimplexCategory ∨ G = (Functor.const SimplexCategory).obj c →
        ∀ t : Fin (G.obj a).len,
          ((G.map θ).toOrderHom t.succ : ℕ) = ((G.map θ).toOrderHom t.castSucc : ℕ) + 1 := by
    rintro c G (rfl | rfl) t
    · exact hθ t
    · rfl
  intro j
  refine key (k j) (if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k j)) ?_
  by_cases h : j = i
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

/-- The front inclusion varies one index by an inert map. -/
theorem MultiSimplex.isInert_frontIncl (i : Fin n) (k : MultiSimplex n) (m l : ℕ) :
    IsInert ((directionFunctor i k).map (frontIncl m l)) :=
  isInert_directionFunctor_map i k _ fun _ ↦ rfl

/-- The back inclusion varies one index by an inert map. -/
theorem MultiSimplex.isInert_backIncl (i : Fin n) (k : MultiSimplex n) (m l : ℕ) :
    IsInert ((directionFunctor i k).map (backIncl m l)) :=
  isInert_directionFunctor_map i k _ fun t ↦ (Nat.add_assoc m t.val 1).symm

/-- A vertex varies one index by an inert map. -/
theorem MultiSimplex.isInert_const (i : Fin n) (k : MultiSimplex n) (b : SimplexCategory)
    (v : Fin (b.len + 1)) : IsInert ((directionFunctor i k).map (SimplexCategory.const ⦋0⦌ b v)) :=
  isInert_directionFunctor_map i k _ fun t ↦ t.elim0

variable (F) in
/-- Compatible families of algebras over the cellular maps into the two halves of a cut glue
relative to boundaries. -/
def HasCellularGluing : Prop :=
  ∀ (i : Fin n) (k : MultiSimplex n) (b : SimplexCategory) (m l q : ℕ)
    (s : (∂Δ[q] : SSet.{u}) ⟶ (cellularLevels F ((directionFunctor i k).obj ⦋m + l⦌)).obj (op b))
    (a : Δ[q] ⟶ (cellularLevels F ((directionFunctor i k).obj ⦋m⦌)).obj (op b))
    (c : Δ[q] ⟶ (cellularLevels F ((directionFunctor i k).obj ⦋l⦌)).obj (op b)),
    s ≫ cellularRestrict F _ (MultiSimplex.isInert_frontIncl i k m l) (𝟙 b) =
        (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex).ι ≫ a →
      s ≫ cellularRestrict F _ (MultiSimplex.isInert_backIncl i k m l) (𝟙 b) =
        (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex).ι ≫ c →
      a ≫ cellularRestrict F _ (MultiSimplex.isInert_const i k ⦋m⦌ (Fin.last m)) (𝟙 b) =
        c ≫ cellularRestrict F _ (MultiSimplex.isInert_const i k ⦋l⦌ 0) (𝟙 b) →
        ∃ t : Δ[q] ⟶ (cellularLevels F ((directionFunctor i k).obj ⦋m + l⦌)).obj (op b),
          (∂Δ[q] : (Δ[q] : SSet.{u}).Subcomplex).ι ≫ t = s ∧
            t ≫ cellularRestrict F _ (MultiSimplex.isInert_frontIncl i k m l) (𝟙 b) = a ∧
              t ≫ cellularRestrict F _ (MultiSimplex.isInert_backIncl i k m l) (𝟙 b) = c

theorem firstIndices_direction (i : Fin n) (k : MultiSimplex (n + 1)) (a : SimplexCategory) :
    (MultiSimplex.firstIndices n).obj ((directionFunctor i.castSucc k).obj a) =
      (directionFunctor i ((MultiSimplex.firstIndices n).obj k)).obj a :=
  funext fun j ↦ Functor.congr_obj
    (if_congr (Fin.castSucc_inj (a := j) (b := i)) rfl rfl) a

theorem last_direction (i : Fin n) (k : MultiSimplex (n + 1)) (a : SimplexCategory) :
    (directionFunctor i.castSucc k).obj a (Fin.last n) = k (Fin.last n) :=
  Functor.congr_obj (if_neg (Fin.castSucc_ne_last i).symm) a

/-- A level in one of the first directions, sent to the algebras over cellular maps. -/
noncomputable def directionToCellular (C : EnMonoidalQuasicategory.{u} n) (i : Fin n)
    (k : MultiSimplex (n + 1)) (a : SimplexCategory) :
    (C.moritaUple.direction i.castSucc k).obj (op a) ⟶
      (cellularLevels C.diagram ((directionFunctor i ((MultiSimplex.firstIndices
          n).obj k)).obj a)).obj
        (op (k (Fin.last n))) :=
  (moritaLevelIso C ((directionFunctor i.castSucc k).obj a)).hom ≫
    (levelCast (firstIndices_direction i k a) (last_direction i k a)).hom ≫
      (levelToCellular C.diagram _).app _

/-- Inert maps of the varying index commute with the maps to the cellular levels. -/
theorem directionToCellular_naturality (C : EnMonoidalQuasicategory.{u} n) (i : Fin n)
    (k : MultiSimplex (n + 1)) {a a' : SimplexCategory} (θ : a' ⟶ a)
    (hθ : IsInert ((directionFunctor i ((MultiSimplex.firstIndices n).obj k)).map θ)) :
    (C.moritaUple.direction i.castSucc k).map θ.op ≫ directionToCellular C i k a' =
      directionToCellular C i k a ≫ cellularRestrict C.diagram _ hθ (𝟙 (k (Fin.last n))) := by
  have hh : (MultiSimplex.firstIndices n).map ((directionFunctor i.castSucc k).map θ) =
      eqToHom (firstIndices_direction i k a') ≫
        (directionFunctor i ((MultiSimplex.firstIndices n).obj k)).map θ ≫
          eqToHom (firstIndices_direction i k a).symm := funext fun j ↦ by
    refine (Functor.congr_hom (if_congr (Fin.castSucc_inj (a := j) (b := i)) rfl rfl) θ).trans ?_
    exact congrArg₂
      (fun u v ↦ u ≫ ((directionFunctor i ((MultiSimplex.firstIndices n).obj k)).map θ) j ≫ v)
      (Functor.eqToHom_proj (firstIndices_direction i k a') j).symm
      (Functor.eqToHom_proj (firstIndices_direction i k a).symm j).symm
  have hη : (directionFunctor i.castSucc k).map θ (Fin.last n) = eqToHom (last_direction i k a') ≫
      𝟙 (k (Fin.last n)) ≫ eqToHom (last_direction i k a).symm :=
    Functor.congr_hom (if_neg (Fin.castSucc_ne_last i).symm) θ
  have e₁ := moritaUple_map_moritaLevelIso C ((directionFunctor i.castSucc k).map θ)
  have e₂ := levelRestrict_cast (F := C.diagram) (firstIndices_direction i k a)
    (firstIndices_direction i k a') (last_direction i k a) (last_direction i k a') _ _ _ _ hh hη
  unfold directionToCellular
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂))).trans ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (levelRestrict_levelToCellular _ hθ _)))).trans ?_
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- If levels restrict to cellular levels by trivial fibrations and cellular levels glue, the
spaces of composite algebras form Segal spaces in the first directions. -/
theorem isSegalSpace_moritaUple_castSucc (C : EnMonoidalQuasicategory.{u} n)
    (hlift : ∀ (k : MultiSimplex n) (b : SimplexCategory),
      (MorphismProperty.monomorphisms SSet.{u}).rlp ((levelToCellular C.diagram k).app (op b)))
    (hglue : HasCellularGluing C.diagram) (i : Fin n) (k : MultiSimplex (n + 1)) :
    (C.moritaUple.direction i.castSucc k).IsSegalSpace := by
  refine ⟨fun a ↦ kanComplex_moritaUple C ((directionFunctor i.castSucc k).obj
      a.unop), fun m l ↦ ?_⟩
  let k₀ := (MultiSimplex.firstIndices n).obj k
  let b := k (Fin.last n)
  have hC := C.isQuasicategory
  have : ∀ a, SSet.KanComplex ((C.moritaUple.direction i.castSucc k).obj (op a)) :=
    fun a ↦ kanComplex_moritaUple C ((directionFunctor i.castSucc k).obj a)
  have : ∀ a, SSet.KanComplex
      ((cellularLevels C.diagram ((directionFunctor i k₀).obj a)).obj (op b)) :=
    fun a ↦ kanComplex_cellularLevels hC _ _
  have hlast := MultiSimplex.isInert_const i k₀ ⦋m⦌ (Fin.last m)
  have := mono_nerveMap_cellularPostcomp hlast b
  have : Fibration (cellularRestrict C.diagram _ hlast (𝟙 b)) :=
    fibration_cellularRestrict hC _ hlast _
  have hw : cellularRestrict C.diagram _ (MultiSimplex.isInert_frontIncl i k₀ m l) (𝟙 b) ≫
        cellularRestrict C.diagram _ hlast (𝟙 b) =
      cellularRestrict C.diagram _ (MultiSimplex.isInert_backIncl i k₀ m l) (𝟙 b) ≫
        cellularRestrict C.diagram _ (MultiSimplex.isInert_const i k₀ ⦋l⦌ 0) (𝟙 b) :=
    (cellularRestrict_comp _ _ _ _ _ (MultiSimplex.isInert_directionFunctor_map i k₀
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ frontIncl m l) fun t ↦ t.elim0)
      ((directionFunctor i k₀).map_comp _ _)).trans
    (cellularRestrict_comp _ _ _ _ _ _ ((congrArg (directionFunctor i k₀).map
      (SimplicialSpace.frontIncl_comp_last m l)).trans ((directionFunctor i k₀).map_comp _ _))).symm
  have he : ∀ a, IsWeakEquivalence (directionToCellular C i k a) := fun a ↦
    (@IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)).comp
      ((@IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)).comp
        (IsWeakEquivalence.of_rlp (hlift _ _)))
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (w' := hw)
    (directionToCellular_naturality C i k _ _) (directionToCellular_naturality C i k _ _)
    (directionToCellular_naturality C i k _ _) (directionToCellular_naturality C i k _ _)
    (he _) (he _) (he _) (he _)).2
      (isHomotopyPullback_of_exists_lift hw fun q ↦ hglue i k₀ b m l q)

end Canon
