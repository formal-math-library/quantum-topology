import Canon.Other.Proofs.HigherCategory.SegalSpace.ClosedCellLoop
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.PathExistence

/-!
# Closed cells are loops at the unit

Over connected spaces at `⟨0⟩` every closed cell of a diagram of Kan complexes is moved to a loop at
the unit: its faces are units, and a path joins them to the given one.

## Main results

* `Canon.GammaSpace.IsClosedCell.exists_isLoopOfClosedCell`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.GammaSpace

open MultiSimplicialSpace MultiSimplex

variable {n : ℕ} {A : GammaSpace.{u} n}

/-- A restriction of a closed cell along a map constant in a direction is unchanged by passing
through `⟨0⟩`. -/
theorem IsClosedCell.map_eq_of_collapse
    {c : (A.obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌} (hc : A.IsClosedCell c)
    {q : MultiSimplex n} (g : q ⟶ ones n) (i : Fin n) (t : Fin 2)
    (hg : g i = SimplexCategory.const _ _ t) :
    ((A.levels.map (X := SegalGamma.mk 0) (Y := SegalGamma.mk 1) ⟨Fin.elim0⟩).app (op q)).app
        (op ⦋0⦌) (((A.levels.map (X := SegalGamma.mk 1) (Y := SegalGamma.mk 0) ⟨fun _ ↦ none⟩).app
          (op q)).app (op ⦋0⦌) (((A.level 1).map g.op).app (op ⦋0⦌) c)) =
      ((A.level 1).map g.op).app (op ⦋0⦌) c := by
  let ins := A.levels.map (X := SegalGamma.mk 0) (Y := SegalGamma.mk 1) ⟨Fin.elim0⟩
  let out := A.levels.map (X := SegalGamma.mk 1) (Y := SegalGamma.mk 0) ⟨fun _ ↦ none⟩
  have hio : ins ≫ out = 𝟙 _ := by
    change A.levels.map _ ≫ A.levels.map _ = _
    rw [← Functor.map_comp, ← A.levels.map_id]
    exact congrArg _ (SegalGamma.Hom.ext (funext fun a ↦ a.elim0))
  have ht : g ≫ collapseAt i t = g := funext fun l ↦ by
    rw [Pi.comp_apply, collapseAt]
    by_cases h : l = i
    · subst h; rw [if_pos rfl, hg]; rfl
    · rw [if_neg h, Category.comp_id]
  obtain ⟨x, hx⟩ := mem_closedCells_iff.1 hc i t
  have hf : ((A.level 1).map g.op).app (op ⦋0⦌) c =
      (ins.app (op q)).app (op ⦋0⦌)
        (((A.levels.obj (SegalGamma.mk 0)).map g.op).app (op ⦋0⦌) x) := by
    refine (congrArg (fun r ↦ ((A.level 1).map (Quiver.Hom.op r)).app (op ⦋0⦌) c) ht).symm.trans ?_
    rw [op_comp, Functor.map_comp]
    refine (congrArg (((A.level 1).map g.op).app (op ⦋0⦌)) hx.symm).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ins.naturality g.op) (op ⦋0⦌)) x).symm
  rw [hf]
  exact congrArg ((ins.app (op q)).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hio (op q)) (op ⦋0⦌)) _)

/-- Over connected spaces at `⟨0⟩` a closed cell of Kan complexes is moved to a loop at the
unit. -/
theorem IsClosedCell.exists_isLoopOfClosedCell
    {c : (A.obj (SegalGamma.mk 1, op fun _ ↦ ⦋1⦌)) _⦋0⦌} (hc : A.IsClosedCell c)
    (hA : ∀ p, SSet.KanComplex (A.obj p))
    (h₀ : ∀ v, Subsingleton (SSet.π₀ (A.obj (SegalGamma.mk 0, v))))
    (e : (A.extend.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    ∃ b, IsLoopOfClosedCell A e c b := by
  let a : MultiSimplex (n + 1) := (innerIncl fun _ : Fin n ↦ ⦋1⦌).obj fun _ : Fin 1 ↦ ⦋0⦌
  let w : (A.extend.obj (SegalGamma.mk 1, op a)) _⦋0⦌ := ((A.level 1).map (eqToHom
    (firstIndices_innerIncl_ones fun _ ↦ ⦋0⦌)).op).app (op ⦋0⦌) c
  have : SSet.KanComplex (A.extend.obj (SegalGamma.mk 0, op a)) :=
    hA (SegalGamma.mk 0, op ((firstIndices n).obj a))
  have : Subsingleton (SSet.π₀ (A.extend.obj (SegalGamma.mk 0, op a))) :=
    h₀ (op ((firstIndices n).obj a))
  obtain ⟨g⟩ := nonempty_edge_of_π₀_mk_eq (X := A.extend.obj (SegalGamma.mk 0, op a))
    (a := ((A.extend.levels.map (X := SegalGamma.mk 1) (Y := SegalGamma.mk 0)
      ⟨fun _ ↦ none⟩).app (op a)).app (op ⦋0⦌) w)
    (b := ((A.extend.levels.obj (SegalGamma.mk 0)).map (MultiSimplex.toZero a).op).app (op ⦋0⦌) e)
    (Subsingleton.elim _ _)
  refine exists_isLoopAlong (k := n) (n := 1) (InjectiveReplacement.unit A.extend)
    (InjectiveReplacement.isInjectivelyFibrant fun p ↦ hA _) g.edge g.src_eq g.tgt_eq ?_
  rintro p f ⟨i, t, hf⟩
  let q : (firstIndices n).obj p ⟶ ones n :=
    (firstIndices n).map f ≫ eqToHom (firstIndices_innerIncl_ones fun _ ↦ ⦋0⦌)
  have hq : q i = SimplexCategory.const _ _ ((eqToHom (congrFun
      (firstIndices_innerIncl_ones (n := n) fun _ ↦ ⦋0⦌) i)).toOrderHom t) := by
    change f (Fin.castAdd 1 i) ≫ eqToHom (firstIndices_innerIncl_ones fun _ ↦ ⦋0⦌) i = _
    rw [hf, Functor.eqToHom_proj]
    rfl
  have hw : ((A.level 1).map q.op).app (op ⦋0⦌) c =
      ((A.extend.levels.obj (SegalGamma.mk 1)).map f.op).app (op ⦋0⦌) w := by
    change ((A.level 1).map (_ ≫ _).op).app (op ⦋0⦌) c = _
    rw [op_comp, Functor.map_comp]
    rfl
  refine hw.symm.trans ((hc.map_eq_of_collapse q i _ hq).symm.trans
    (congrArg (((A.extend.levels.map (X := SegalGamma.mk 0) (Y := SegalGamma.mk 1)
      ⟨Fin.elim0⟩).app (op p)).app (op ⦋0⦌)) ?_))
  refine (congrArg (((A.extend.levels.map (X := SegalGamma.mk 1) (Y := SegalGamma.mk 0)
      ⟨fun _ ↦ none⟩).app (op p)).app (op ⦋0⦌)) hw).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((A.extend.levels.map (X := SegalGamma.mk 1)
    (Y := SegalGamma.mk 0) ⟨fun _ ↦ none⟩).naturality f.op) (op ⦋0⦌)) w

end Canon.GammaSpace
