import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages

/-!
# Simplices of the stages of an infinite loop space

A family of loops of one stage over the standard simplex gives a simplex of the infinite loop
space; it does not change under suspension, and every simplex is one.

## Main definitions

* `StableMappingClass.stageSimplex`: the simplex of a family of loops of one stage.
* `StableMappingClass.stageUp`, `StableMappingClass.suspendTwice`: repeated suspensions.
-/

open CategoryTheory Limits Opposite CobordismProgram

noncomputable section

namespace StableMappingClass

/-- Repeated suspensions. -/
def stageUp (E : SequentialSpectrum.{0}) (r : ℕ) : ∀ j, C(loopStage E r, loopStage E (r + j))
  | 0 => ContinuousMap.id _
  | j + 1 => (loopStageSucc E (r + j)).hom.comp (stageUp E r j)

open Simplicial

variable {E : SequentialSpectrum.{0}} {q n : ℕ}

/-- A family of loops of one stage as a simplex of that stage. -/
abbrev singSimplex (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    ((loopSystem E).obj q).obj (op ⦋n⦌) :=
  ((loopStage E q).toSSetObjEquiv (op ⦋n⦌)).symm f

/-- A map of spaces composes the family. -/
theorem toSSet_map_symm {Y Z : TopCat.{0}} (g : Y ⟶ Z)
    (f : C(stdSimplex ℝ (Fin (n + 1)), Y)) :
    (TopCat.toSSet.map g).app (op ⦋n⦌) ((Y.toSSetObjEquiv (op ⦋n⦌)).symm f) =
      (Z.toSSetObjEquiv (op ⦋n⦌)).symm (g.hom.comp f) :=
  (Z.toSSetObjEquiv (op ⦋n⦌)).eq_symm_apply.2 rfl

/-- A transition of the stages composes the family with the suspension. -/
theorem loopSystem_map_singSimplex (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    ((loopSystem E).map (homOfLE q.le_succ)).app (op ⦋n⦌) (singSimplex f) =
      singSimplex ((loopStageSucc E q).hom.comp f) := by
  rw [SphereGamma.loopSystem_map_succ]
  exact toSSet_map_symm _ f

/-- The simplex of the infinite loop space of a family of loops of one stage. -/
def stageSimplex (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    (infiniteLoop.obj E) _⦋n⦌ :=
  (colimit.ι (loopSystem E) q).app (op ⦋n⦌) (singSimplex f)

/-- Suspension does not change the simplex. -/
theorem stageSimplex_succ (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    stageSimplex ((loopStageSucc E q).hom.comp f) = stageSimplex f := by
  rw [stageSimplex, ← loopSystem_map_singSimplex, ← NatTrans.comp_app_apply, colimit.w]
  rfl

/-- Every simplex comes from a stage. -/
theorem exists_stageSimplex_eq (z : (infiniteLoop.obj E) _⦋n⦌) :
    ∃ (q : ℕ) (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)), stageSimplex f = z := by
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop z
  exact ⟨q, (loopStage E q).toSSetObjEquiv (op ⦋n⦌) x,
    congrArg ((colimit.ι (loopSystem E) q).app (op ⦋n⦌)) (Equiv.symm_apply_apply _ x)⟩

/-- A simplex that comes from a stage comes from all later ones. -/
theorem exists_stageSimplex_eq_of_le {r : ℕ} (h : q ≤ r)
    (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    ∃ g : C(stdSimplex ℝ (Fin (n + 1)), loopStage E r), stageSimplex g = stageSimplex f := by
  induction r, h using Nat.le_induction with
  | base => exact ⟨f, rfl⟩
  | succ r _ ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨_, (stageSimplex_succ g).trans hg⟩

/-- Repeated suspensions do not change the simplex. -/
theorem stageSimplex_stageUp (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) (j : ℕ) :
    stageSimplex ((stageUp E q j).comp f) = stageSimplex f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg stageSimplex (ContinuousMap.comp_assoc _ _ f)).trans
      ((stageSimplex_succ _).trans ih)

/-- Repeated suspensions keep the constant loop. -/
theorem stageUp_const (r j : ℕ) : stageUp E r j GenLoop.const = GenLoop.const := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (E.suspendLoop (r + j) (r + j)) ih).trans
      (E.suspendLoop_const (r + j) (r + j))

/-- The transitions of the stages are the repeated suspensions. -/
theorem loopSystem_map_stageUp (r j : ℕ) : (loopSystem E).map (homOfLE (r.le_add_right j)) =
    TopCat.toSSet.map (TopCat.ofHom (stageUp E r j)) := by
  induction j with
  | zero => exact ((loopSystem E).map_id r).trans (TopCat.toSSet.map_id (loopStage E r)).symm
  | succ j ih =>
    rw [show homOfLE (r.le_add_right (j + 1)) =
        homOfLE (r.le_add_right j) ≫ homOfLE (r + j).le_succ from Subsingleton.elim _ _,
      Functor.map_comp, ih, SphereGamma.loopSystem_map_succ]
    exact (TopCat.toSSet.map_comp _ _).symm

/-- Two suspensions. -/
def suspendTwice (E : SequentialSpectrum.{0}) (q : ℕ) :
    C(loopStage E q, loopStage E (q + 2)) :=
  (loopStageSucc E (q + 1)).hom.comp (loopStageSucc E q).hom

/-- Two suspensions do not change the simplex. -/
theorem stageSimplex_suspendTwice (f : C(stdSimplex ℝ (Fin (n + 1)), loopStage E q)) :
    stageSimplex ((suspendTwice E q).comp f) = stageSimplex f := by
  rw [suspendTwice, ContinuousMap.comp_assoc, stageSimplex_succ (q := q + 1),
    stageSimplex_succ (q := q)]

/-- The constant loops give the same simplices at all stages. -/
theorem stageSimplex_const (q n : ℕ) :
    stageSimplex (n := n) (ContinuousMap.const _ (GenLoop.const : loopStage E q)) =
      stageSimplex (n := n) (ContinuousMap.const _ (GenLoop.const : loopStage E 0)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [← ih, ← stageSimplex_succ (q := q)]
    exact congrArg stageSimplex (ContinuousMap.ext fun _ => (E.suspendLoop_const q q).symm)

/-- The vertex of the constant loops. -/
def baseVertex (E : SequentialSpectrum.{0}) : (infiniteLoop.obj E) _⦋0⦌ :=
  stageSimplex (ContinuousMap.const _ (GenLoop.const : loopStage E 0))

/-- The degenerate simplices at the base vertex are those of the constant loops. -/
theorem map_baseVertex (q n : ℕ) :
    (infiniteLoop.obj E).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (baseVertex E) =
      stageSimplex (ContinuousMap.const _ (GenLoop.const : loopStage E q)) := by
  rw [stageSimplex_const q n]
  exact (NatTrans.naturality_apply (colimit.ι (loopSystem E) 0)
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
    (singSimplex (ContinuousMap.const _ (GenLoop.const : loopStage E 0)))).symm

end StableMappingClass
