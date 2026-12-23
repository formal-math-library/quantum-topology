/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ChainRows
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AdjointPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AlgebraFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TensorColimits

/-!
# Pairs of points of an algebra

An algebra among presentable infinity-categories is a diagram of them.  Over the triangles of the
last direction it has the pairs of points, and their composites preserve small colimits in each
point.

## Main results

* `Supplements.PointedMorita.values_algebra`: the diagram of an algebra.
* `Supplements.PrLModel.exists_pairing`: pairs of points and their composites.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat SSet

noncomputable section

namespace InfinityCat.NDelta

variable {n : ℕ} {I' I : Fin n → SimplexCategory}

/-- A map of shapes, as an edge. -/
abbrev shapeEdge (f : I' ⟶ I) : Edge (NDelta.pt.{u} I) (NDelta.pt.{u} I') :=
  nerve.edgeMk (show DeltaN.of.{u} I' ⟶ DeltaN.of I from f).op

/-- The edge of a cell, for a shape equal to the corolla. -/
theorem cut_shapeEdge_of_cell (hI : I' = fun _ => ⦋1⦌) (f : I' ⟶ I) (c : DeltaN.Cell I)
    (hf : ∀ k (x : Fin ((I' k).len + 1)), ((f k).toOrderHom x : ℕ) = c k + x) :
    (NDelta.cut.{u} n).app _ (shapeEdge f).edge =
      (NFin.rho (DeltaN.numCells I) (DeltaN.cellEquiv I c)).edge := by
  subst hI
  obtain rfl : f = fun k => SimplexCategory.mkOfSucc (c k) := by
    funext k
    ext x : 3
    refine Fin.ext ((hf k x).trans ?_)
    revert x
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  exact cut_cellEdge_edge I c

/-- The edge of an active map, for a shape equal to the corolla. -/
theorem cut_shapeEdge_of_isActive (hI : I' = fun _ => ⦋1⦌) (f : I' ⟶ I)
    (hf : DeltaN.IsActive (show DeltaN.of.{u} I' ⟶ DeltaN.of I from f)) :
    (NDelta.cut.{u} n).app _ (shapeEdge f).edge = (NFin.fold (DeltaN.numCells I)).edge := by
  subst hI
  have key : ∀ (m : ℕ) (_ : m = 1) (g : FinPtd.of.{u} (DeltaN.numCells I) ⟶ FinPtd.of m),
      (∀ i, g i ≠ none) → ComposableArrows.mk₁ g = (NFin.fold (DeltaN.numCells I)).edge := by
    rintro m rfl g hg
    refine congrArg ComposableArrows.mk₁ (funext fun i => ?_)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg i)
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact (nerveMap_app_mk₁ (DeltaN.cut.{u} n) (show DeltaN.of.{u} (fun _ : Fin n => ⦋1⦌) ⟶
    DeltaN.of I from f).op).trans (key _ (DeltaN.numCells_corolla.{u} n) _
      (DeltaN.cut_map_ne_none_of_isActive hf))

end InfinityCat.NDelta

namespace Supplements

/-- **The diagram of an algebra** lies over the cut functor, and inert maps give coCartesian
edges. -/
theorem PointedMorita.values_algebra {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}
    (P : PointedMorita q w n) (h : IsPointing q w) (hn : 1 ≤ n) (x : P.pointedFold.core _⦋0⦌) :
    (lift (SSet.const x) (𝟙 _) ≫ P.values) ≫ q = NDelta.cut n ∧ ∀ e, NDelta.IsInertEdge e →
      IsCoCartesianEdge q ((lift (SSet.const x) (𝟙 _) ≫ P.values).app _ e) := by
  obtain ⟨g, -, hg⟩ := P.exists_core_algebras h hn
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, h.isSymmetricMonoidal⟩
  have e : lift (SSet.const x) (𝟙 _) ≫ P.values = (homVertexEquiv _ V).symm (g.app _ x).1.1 := by
    refine Eq.trans ?_ (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((InfinityCat.core _).ι ≫ (algebraSections C n).ι) (g.app _ x)).symm
    have e' : lift (SSet.const (g.app _ x)) (𝟙 (NDelta.{u} n)) ≫ (β_ _ _).hom =
        lift (𝟙 _) (SSet.const (g.app _ x)) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [← hg, lift_whiskerRight_assoc, SSet.const_comp, ← e', Category.assoc]
  rw [e]
  exact sectionsWith_vertex (m := NDelta.cut n) (P := fun A =>
    ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge q (A.app _ e)) (g.app _ x).1

/-- The shapes of the edges of the last direction. -/
theorem lastShape_one : (lastShape 2).obj ⦋1⦌ = fun _ => ⦋1⦌ :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The sides of the triangles of the last direction. -/
abbrev triangleSide (i j : Fin 3) : (lastShape 2).obj ⦋1⦌ ⟶ (lastShape 2).obj ⦋2⦌ :=
  (lastShape 2).map (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left)

/-- The short sides of the triangles pick out the cells. -/
theorem sideShape_apply (i : Fin 2) (k : Fin 2) (x : Fin (((lastShape 2).obj ⦋1⦌ k).len + 1)) :
    ((triangleSide i.castSucc i.succ k).toOrderHom x : ℕ) =
      ((Fin.cons (0 : Fin 1) (Fin.cons i finZeroElim) :
        DeltaN.Cell ((lastShape 2).obj ⦋2⦌)) k : ℕ) + x := by
  revert k x
  refine Fin.forall_fin_two.2 ⟨fun x => (Nat.zero_add _).symm, fun (x : Fin 2) => ?_⟩
  fin_cases i <;> fin_cases x <;> rfl

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}}

/-- **Pairs of points of an algebra**: a fixed second point gives a functor to the pairs, and the
composite preserves small colimits, with opposite arrows. -/
theorem PrLModel.exists_pairing (hT : IsOpposite T) {A : NDelta.{1} 2 ⟶ S.V}
    (hA : A ≫ S.proj = NDelta.cut 2)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge S.proj (A.app _ e)) {v₁ v₂ : S.V _⦋0⦌}
    {f : Fin 3 → Fin 3 → Edge v₂ v₁}
    (hf : ∀ i j, (f i j).edge = A.app _ (NDelta.shapeEdge (triangleSide i j)).edge)
    (g : Fin 3 → Fin 3 → ((fibre (S.pointsProj T) v₂ : SSet.{1}) ⟶ fibre (S.pointsProj T) v₁))
    (hg : ∀ i j, IsAssociatedFunctor (S.pointsProj T) (f i j) (g i j))
    (y : (fibre (S.pointsProj T) v₁ : SSet.{1}) _⦋0⦌) :
    ∃ P : (fibre (S.pointsProj T) v₁ : SSet.{1}) ⟶ fibre (S.pointsProj T) v₂,
      AreNaturallyEquivalent (P ≫ g 0 1) (𝟙 _) ∧
        AreNaturallyEquivalent (P ≫ g 1 2) (SSet.const y) ∧
          PreservesSmallColimits.{0} (SSet.opFunctor.map (P ≫ g 0 2)) := by
  let I := (lastShape 2).obj ⦋2⦌
  have hA₀ (e) : S.proj.app _ (A.app _ e) = (NDelta.cut 2).app (op ⦋1⦌) e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hA _) e
  have hN : DeltaN.numCells I = 2 := rfl
  have hρ (i : Fin 2) : S.proj.app _ (f i.castSucc i.succ).edge = (NFin.rho 2 i).edge ∧
      IsCoCartesianEdge S.proj (f i.castSucc i.succ).edge := by
    let c : DeltaN.Cell I := Fin.cons (0 : Fin 1) (Fin.cons i finZeroElim)
    have hs := sideShape_apply i
    rw [hf]
    refine ⟨(hA₀ _).trans ((NDelta.cut_shapeEdge_of_cell lastShape_one _ c hs).trans ?_),
      hA' _ fun k x => ?_⟩
    · have key : ∀ (m : ℕ) (_ : m = 2) (j : Fin m), (j : ℕ) = i →
          (NFin.rho.{1} m j).edge = (NFin.rho 2 i).edge := by
        rintro m rfl j hj
        rw [Fin.ext hj]
      refine key _ hN _ ?_
      fin_cases i <;> rfl
    · exact (hs k x).trans (congrArg (· + (x : ℕ)) (hs k 0).symm)
  have hfold : S.proj.app _ (f 0 2).edge = (NFin.fold 2).edge := by
    rw [hf]
    exact (hA₀ _).trans (NDelta.cut_shapeEdge_of_isActive lastShape_one _
      (Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
  obtain ⟨L, h₁, h₂, h₃⟩ := S.exists_insertion hT (y := fun _ : Fin 2 => v₁)
    (e := fun i : Fin 2 => f i.castSucc i.succ) hρ hfold (F := fun i : Fin 2 => g i.castSucc i.succ)
    (fun _ => hg _ _) (hg 0 2) 0 fun _ => y
  exact ⟨L, h₁, h₂ 1 one_ne_zero, h₃⟩

end Supplements

end
