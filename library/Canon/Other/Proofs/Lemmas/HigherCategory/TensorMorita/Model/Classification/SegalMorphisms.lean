import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHomSecond
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibreEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.RelativeVertices

/-!
# Morphisms in Segal lines along the second direction

In an injectively fibrant multi-simplicial space of Segal lines along the second direction an edge
between morphisms is an equivalence as soon as it is one among all vertices along that direction.
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace Canon.MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ}

variable {X : MultiSimplicialSpace.{u} (n + 2)} (hX : IsInjectivelyFibrant X)
  (hS : IsSegalAlong 1 X) (x y : X.Object)

include hX hS

/-- An edge between morphisms is an equivalence when it is one among the vertices along the second
direction. -/
theorem preimage_core_secondVertices_le (k : (MultiSimplex (n + 1))ᵒᵖ) :
    (SSet.core ((directionVertices 1 X).obj (op ((cons (n + 1)).obj (⦋1⦌, k.unop))))).preimage
      ((secondVertices X x y).app k) ≤ SSet.core _ := by
  have := quasicategory_directionVertices (isSegalAlong_hom hX (j := 0) hS x y) k
  have : SSet.Quasicategory (SimplicialSpace.levelVertices (laterLine 0 k.unop X ⦋1⦌)) :=
    quasicategory_directionVertices hS (op ((cons (n + 1)).obj (⦋1⦌, k.unop)))
  let j : (directionVertices 0 (Hom x y)).obj k ⟶
      SimplicialSpace.levelVertices (laterLine 0 k.unop X ⦋1⦌) := (secondVertices X x y).app k
  have : Mono j := by
    have : ∀ a, Mono (j.app a) := fun a ↦
      (mono_iff_injective _).2 (secondVertices_app_injective x y k a)
    exact NatTrans.mono_of_mono_app _
  let L := laterLine 0 k.unop X ⦋0⦌
  have pb := (IsPullback.of_hasPullback (SimplicialSpace.isTerminalPoint.from L)
    (SimplicialSpace.isTerminalPoint.from L)).map
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
  let F := SimplicialSpace.levelVerticesMap (endsMap 0 k.unop X)
  let o := (SimplicialSpace.levelVerticesMap (objectsPoint (j := 0) (k := k.unop) x y)).app
    (op ⦋0⦌) PUnit.unit
  have hconst : ∀ {S T : SSet.{u}} (v : T _⦋0⦌) (s : S _⦋0⦌),
      (SSet.const (X := S) v).app (op ⦋0⦌) s = v := fun {_ T} v _ ↦
    (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ T.map f.op v) (Subsingleton.elim _ _)).trans
      (T.map_id_apply _ v)
  have hF : ∀ {W : SSet.{u}}
      (u : W ⟶ SimplicialSpace.levelVertices (laterLine 0 k.unop X ⦋1⦌)),
      u ≫ F = SSet.const o ↔ ∀ i : Fin 2, u ≫ endVertices X i k =
        SSet.const (X := W) (objectVertex 1 (![y, x] i)
          (op ((cons (n + 1)).obj (⦋0⦌, k.unop)))) := by
    intro W u
    have h₁ : F ≫ SimplicialSpace.levelVerticesMap (pullback.fst _ _) = endVertices X 1 k :=
      (Functor.whiskerRight_comp _ _ _).symm.trans
        (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_fst _ _ _))
    have h₀ : F ≫ SimplicialSpace.levelVerticesMap (pullback.snd _ _) = endVertices X 0 k :=
      (Functor.whiskerRight_comp _ _ _).symm.trans
        (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_snd _ _ _))
    have ox : (SimplicialSpace.levelVerticesMap (pullback.fst _ _ : endsBase 0 k.unop X ⟶ L)).app
        (op ⦋0⦌) o = objectVertex 1 x (op ((cons (n + 1)).obj (⦋0⦌, k.unop))) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (pullback.lift_fst (f := SimplicialSpace.isTerminalPoint.from L)
          (g := SimplicialSpace.isTerminalPoint.from L) (objectPoint x) (objectPoint y)
          (SimplicialSpace.isTerminalPoint.hom_ext _ _)) (op ⦋0⦌)) (op ⦋0⦌)) PUnit.unit
        |>.trans (hconst _ _)
    have oy : (SimplicialSpace.levelVerticesMap (pullback.snd _ _ : endsBase 0 k.unop X ⟶ L)).app
        (op ⦋0⦌) o = objectVertex 1 y (op ((cons (n + 1)).obj (⦋0⦌, k.unop))) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (pullback.lift_snd (f := SimplicialSpace.isTerminalPoint.from L)
          (g := SimplicialSpace.isTerminalPoint.from L) (objectPoint x) (objectPoint y)
          (SimplicialSpace.isTerminalPoint.hom_ext _ _)) (op ⦋0⦌)) (op ⦋0⦌)) PUnit.unit
        |>.trans (hconst _ _)
    rw [Fin.forall_fin_two]
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hy, hx⟩ ↦ pb.hom_ext ?_ ?_⟩
    · refine (congrArg (u ≫ ·) h₀.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const oy)
    · refine (congrArg (u ≫ ·) h₁.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_))
      exact (SSet.const_comp _ _).trans (congrArg SSet.const ox)
    · refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) h₁).trans (hx.trans ?_))
      exact (congrArg SSet.const ox.symm).trans (SSet.const_comp _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) h₀).trans (hy.trans ?_))
      exact (congrArg SSet.const oy.symm).trans (SSet.const_comp _ _).symm
  exact SSet.preimage_core_le_of_fibre
    ((SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
      (isInjectiveFibration_endsMap 0 k.unop hX)).hasEquivalenceHornLifts_levelVerticesMap
        (isDiscretelyFibrant_direction hX 1 _) (isDiscretelyFibrant_endsBase hX)
        (hS.isSegalSpace _) (isSegalSpace_endsBase hX (hS.isSegalSpace _)))
    (j := j) ((hF j).2 fun i ↦ secondVertices_endVertices x y i k)
    fun u hu ↦ exists_secondVertices_lift x y k u ((hF u).1 hu)

end Canon.MultiSimplicialSpace
