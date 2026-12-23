import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Divisible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.NextLevel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.DelayedSystem
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear

/-!
# Divisible transition maps of Weil systems

The restriction from the charts of the next level gives the transition maps of a Weil system. If it
is divisible by a scalar, then so is the map from the system to the delayed system.

## Main definitions and results

* `WebsterWilliamson.levelDelay β`: the map from a Weil system to the delayed system.
* `WebsterWilliamson.toDelaySystem_eq_smul`: the divisibility.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {M : WeilSheaf S F R}
  (β : ((nextLevel S F).sheafPushforwardContinuous _ _ _).obj M ⟶ M)

theorem levelMap_chartConj (p : LisseEtale S F) (m : ℕ) :
    Chart.levelMap (p.chartConj m) (le_refl (m + 1)) = p.chartConj (m + 1) :=
  Chart.Hom.ext (Chart.algHom_levelMap _ _) (Chart.power_levelMap _ _)
    (Chart.translation_levelMap _ _)

/-- The map from the sections on the chart of the next level. -/
def nextApp (p : LisseEtale S F) (m : ℕ) :
    M.obj.obj (op (p.toChart (m + 1))) ⟶ M.obj.obj (op (p.toChart m)) :=
  β.hom.app (op (p.toChart m))

theorem map_chartMap_comp_nextApp {p q : LisseEtale S F} (f : p ⟶ q) {i j : ℕ} (h : i ≤ j) :
    M.obj.map (chartMap f (Nat.succ_le_succ h)).op ≫ nextApp β p i =
      nextApp β q j ≫ M.obj.map (chartMap f h).op := by
  rw [← levelMap_chartMap f h (Nat.succ_le_succ h)]
  exact β.hom.naturality (chartMap f h).op

theorem map_chartConj_comp_nextApp (p : LisseEtale S F) (i : ℕ) :
    M.obj.map (p.chartConj (i + 1)).op ≫ nextApp β p i =
      nextApp β _ i ≫ M.obj.map (p.chartConj i).op := by
  rw [← levelMap_chartConj p i]
  exact β.hom.naturality (p.chartConj i).op

theorem raise_toChart (p : LisseEtale S F) (m : ℕ) :
    (p.toChart m).raise m.le_succ = chartMap (𝟙 p) m.le_succ :=
  (congrArg (Chart.levelMap · m.le_succ) ((charts S F m).map_id p).symm).trans
    (levelMap_chartMap (𝟙 p) (le_refl m) m.le_succ)

/-- The map between the members of a Weil system that a map `β` from the charts of the next level
gives. -/
def levelApp (m : ℕ) : levelSheaf M (m + 1) ⟶ levelSheaf M m :=
  ObjectProperty.homMk
    { app p := nextApp β p.unop m
      naturality _ _ f := map_chartMap_comp_nextApp β f.unop (le_refl m) }

/-- The map from a Weil system to the delayed system that a map `β` from the charts of the next
level gives. -/
def levelDelay : (toSystem S F R).obj M ⟶ (delaySystem S F R).obj ((toSystem S F R).obj M) :=
  ObjectProperty.homMk
    { f := delay.lift (levelApp β) fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        map_chartMap_comp_nextApp β (𝟙 p.unop) m.le_succ))
      h := delay.hom_ext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        (map_chartConj_comp_nextApp β p.unop m).symm)) }

variable {β}

theorem toDelaySystem_eq_smul {r : R} (h : transition (toNextLevel S F) M = r • β) :
    (toDelaySystem S F R).app ((toSystem S F R).obj M) = r • levelDelay β := by
  refine ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun m ↦
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))))
  have h₁ : M.obj.map ((p.unop.toChart m).raise m.le_succ).op =
      r • β.hom.app (op (p.unop.toChart m)) := congr(($h).hom.app (op (p.unop.toChart m)))
  rw [raise_toChart] at h₁
  exact h₁

end WebsterWilliamson
