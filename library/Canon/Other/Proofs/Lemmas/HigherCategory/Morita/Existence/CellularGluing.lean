import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.CellularSquare
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.SegalInner

/-!
# Algebras over the halves of a cut glue

When one index varies, the front and back inclusions are the two sides of a cut of the cellular
maps, so in a monoidal quasicategory compatible families of algebras over the two halves glue.

## Main results

* `Canon.EnMonoidalQuasicategory.hasCellularGluing`
-/

open CategoryTheory Opposite Simplicial
open Canon.SimplicialSpace (frontIncl backIncl)

universe u

namespace Canon

open MultiSimplex
open MultiSimplicialSpace (directionFunctor)

variable {n : ℕ}

/-- A map with a given image varies one index by a map onto the corresponding set. -/
theorem MultiSimplex.isSide_directionFunctor_map (i : Fin n) (k : MultiSimplex n)
    {a b : SimplexCategory}
    (θ : a ⟶ b) (v : Fin (b.len + 1))
    (J : ∀ {c : SimplexCategory}, Fin (c.len + 1) → Set (Fin (c.len + 1)))
    (hθ : Set.range θ.toOrderHom = J v) :
    IsSide i (J (((directionFunctor i k).map (SimplexCategory.const ⦋0⦌ b v) i).toOrderHom 0))
      ((directionFunctor i k).map θ) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have key : ∀ G : SimplexCategory ⥤ SimplexCategory, G = 𝟭 SimplexCategory →
        Set.range (G.map θ).toOrderHom =
          J ((G.map (SimplexCategory.const ⦋0⦌ b v)).toOrderHom 0) := by
      rintro G rfl
      exact hθ
    exact key (if i = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k i)) (if_pos rfl)
  · have key : ∀ G : SimplexCategory ⥤ SimplexCategory,
        G = (Functor.const SimplexCategory).obj (k j) →
          Function.Surjective (G.map θ).toOrderHom := by
      rintro G rfl
      exact Function.surjective_id
    exact key (if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k j)) (if_neg hj)

/-- Compatible families of algebras over the two halves of a cut glue in a monoidal
quasicategory. -/
theorem EnMonoidalQuasicategory.hasCellularGluing (C : EnMonoidalQuasicategory.{u} n) :
    HasCellularGluing C.diagram := by
  intro i k b m l q s a c hsa hsc hac
  let v : Fin (⦋m + l⦌.len + 1) := ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m l)⟩
  have hF : Set.range (frontIncl m l).toOrderHom = Set.Iic v := by
    refine Set.ext fun x ↦ ⟨?_, fun (h : x.val ≤ m) ↦ ⟨⟨x.val, Nat.lt_succ_of_le h⟩, rfl⟩⟩
    rintro ⟨t, rfl⟩
    exact Nat.le_of_lt_succ t.isLt
  have hB : Set.range (backIncl m l).toOrderHom = Set.Ici v := by
    refine Set.ext fun x ↦ ⟨?_, fun (h : m ≤ x.val) ↦ ⟨⟨x.val - m, ?_⟩,
      Fin.ext (Nat.add_sub_cancel' h)⟩⟩
    · rintro ⟨t, rfl⟩
      exact Nat.le_add_right m t.val
    · have : x.val < m + l + 1 := x.isLt
      show x.val - m < l + 1
      omega
  have h₀ : Set.range (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ frontIncl m l).toOrderHom =
      Set.Iic v ∩ Set.Ici v := by
    refine Set.ext fun x ↦ ⟨?_, fun h ↦ ⟨0, le_antisymm h.2 h.1⟩⟩
    rintro ⟨t, rfl⟩
    exact ⟨le_refl v, le_refl v⟩
  have hw : (directionFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) ≫
      (directionFunctor i k).map (frontIncl m l) =
        (directionFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0) ≫
          (directionFunctor i k).map (backIncl m l) :=
    ((directionFunctor i k).map_comp _ _).symm.trans
      ((congrArg (directionFunctor i k).map (SimplicialSpace.frontIncl_comp_last m l)).trans
        ((directionFunctor i k).map_comp _ _))
  exact C.exists_lift_cellularSquare (isInert_frontIncl i k m l) (isInert_backIncl i k m l)
    (isInert_const i k ⦋m⦌ (Fin.last m)) (isInert_const i k ⦋l⦌ 0)
    (isSide_directionFunctor_map i k _ v Set.Iic hF) (isSide_directionFunctor_map
        i k _ v Set.Ici hB)
    (((directionFunctor i k).map_comp _ _) ▸
      isSide_directionFunctor_map i k _ v (fun x ↦ Set.Iic x ∩ Set.Ici x) h₀)
    hw s a c hsa hsc hac

end Canon
