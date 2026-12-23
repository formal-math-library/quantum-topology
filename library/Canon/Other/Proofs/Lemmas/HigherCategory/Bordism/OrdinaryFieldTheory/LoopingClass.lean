import Canon.Other.Proofs.HigherCategory.Bordism.OrdinaryFieldTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopingEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.PairClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal

/-!
# The class between the loop of a looping and a loop given by a path

Bordisms in one direction map to the loops of a receiver `B` of all bordisms by their strict
loops. Let `v` be the looping of `w`. A path through cells over the unit from the image of `w` to a
loop, as in `IsLoopAlong`, and the path from `w` to the strict loop of `v` give a class of paths
from the image of `v` to the loop, hence an isomorphism in the homotopy category.

## Main definitions

* `Canon.Bordism.receivedLoopingMap`: the map of bordisms in one direction to the loops in `B`.
* `Canon.Bordism.loopingClass`, `Canon.Bordism.loopingIso`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

noncomputable section

namespace Canon

namespace GammaSpace

variable {n : ℕ} {A : GammaSpace.{0} n}

/-- The spaces at `⟨0⟩` of a symmetric monoidal Segal space are contractible. -/
theorem IsSymmetricMonoidalNFoldSegalSpace.isWeakEquivalence_from_zero
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) (p : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (A.obj (SegalGamma.mk 0, p))) := by
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (∏ᶜ fun _ : Fin 0 ↦ (A.level 1).obj p)) :=
    ⟨Pi.lift fun i : Fin 0 ↦ i.elim0, Pi.hom_ext _ _ fun i ↦ i.elim0,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  show IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((A.level 0).obj p))
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
    (A.segalMap 0 p ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
  exact (hA.segal 0 p).comp (.of_isIso _)

/-- So are those of its fibrant replacement. -/
theorem IsSymmetricMonoidalNFoldSegalSpace.isWeakEquivalence_from_zero_replacement
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) (p : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      ((InjectiveReplacement.obj A).obj (SegalGamma.mk 0, p))) :=
  have hK : ∀ q, SSet.KanComplex (A.obj q) := fun q ↦ (hA.isNFold q.1.card).isKan q.2
  (hA.of_levelwise (InjectiveReplacement.isLevelwiseWeakEquivalence_unit A)
    (IsInjectivelyFibrant.kanComplex_obj
      (InjectiveReplacement.isInjectivelyFibrant hK))).isWeakEquivalence_from_zero p

/-- The fibrant replacement of a symmetric monoidal Segal space is injectively fibrant. -/
theorem IsSymmetricMonoidalNFoldSegalSpace.isInjectivelyFibrant_replacement
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) :
    IsInjectivelyFibrant (InjectiveReplacement.obj A) :=
  InjectiveReplacement.isInjectivelyFibrant fun q ↦ (hA.isNFold q.1.card).isKan q.2

end GammaSpace

namespace Bordism

open GammaSpace

variable {d : ℕ} {B : GammaSpace.{0} (d + 1)} (η : PBord (d + 1) ⟶ B)
  (e : ((PBord (d + 1)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)

/-- The bordisms in one direction as loops in a receiver of all bordisms. -/
abbrev receivedLoopingMap : PBordOfDim (d + 1) 1 ⟶ symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) :=
  loopingPrismMap d 1 e ≫ symmetricMonoidalLoopsMap (k := d) (n := 1) η e

variable {m : SegalGamma} {j : MultiSimplex 1}
  {v : ((PBordOfDim (d + 1) 1).obj (m, op j)) _⦋0⦌}
  {w : ((PBord (d + 1)).obj ((innerIndex d 1).obj (m, op j))) _⦋0⦌}

/-- The image in the receiver of the path from a family to the strict loop of its looping. -/
abbrev receivedLoopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    ((InjectiveReplacement.obj B).obj ((innerIndex d 1).obj (m, op j))) _⦋1⦌ :=
  ((InjectiveReplacement.map η).app _).app (op ⦋1⦌) (loopingEdge e h)

/-- It starts at the constant family on the image of the family. -/
theorem δ_one_receivedLoopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    SimplicialObject.δ ((InjectiveReplacement.obj B).obj ((innerIndex d 1).obj (m, op j))) 1
        (receivedLoopingEdge η e h) =
      ((η ≫ InjectiveReplacement.unit B).app _).app (op ⦋0⦌) w :=
  ((NatTrans.naturality_apply ((InjectiveReplacement.map η).app _) _ _).symm.trans
    (congrArg _ (δ_one_loopingEdge e h))).trans (InjectiveReplacement.map_unit_apply η _ w)

/-- It ends at the loop of the looping. -/
theorem δ_zero_receivedLoopingEdge (h : IsLoopingOf v (BordismFamily.toOfDim w)) :
    SimplicialObject.δ ((InjectiveReplacement.obj B).obj ((innerIndex d 1).obj (m, op j))) 0
        (receivedLoopingEdge η e h) =
      (((receivedLoopingMap η e).app (m, op j)).app (op ⦋0⦌) v).1 :=
  (NatTrans.naturality_apply ((InjectiveReplacement.map η).app _) _ _).symm.trans
    (congrArg _ (δ_zero_loopingEdge e h))

/-- The edge commutes with maps of finite pointed sets and of the inner direction. -/
theorem map_receivedLoopingEdge {m' : SegalGamma} {j' : MultiSimplex 1}
    (u : ((m, op j) : SegalGamma × (MultiSimplex 1)ᵒᵖ) ⟶ (m', op j'))
    {v' : ((PBordOfDim (d + 1) 1).obj (m', op j')) _⦋0⦌}
    {w' : ((PBord (d + 1)).obj ((innerIndex d 1).obj (m', op j'))) _⦋0⦌}
    (h : IsLoopingOf v (BordismFamily.toOfDim w)) (h' : IsLoopingOf v' (BordismFamily.toOfDim w'))
    (hv : ((PBordOfDim (d + 1) 1).map u).app (op ⦋0⦌) v = v')
    (hw : ((PBord (d + 1)).map ((innerIndex d 1).map u)).app (op ⦋0⦌) w = w') :
    ((InjectiveReplacement.obj B).map ((innerIndex d 1).map u)).app (op ⦋1⦌)
        (receivedLoopingEdge η e h) = receivedLoopingEdge η e h' :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((InjectiveReplacement.map η).naturality ((innerIndex d 1).map u)) _) _).symm.trans
      (congrArg (((InjectiveReplacement.map η).app _).app _) (map_loopingEdge e u h h' hv hw))

/-- The loops of the fibrant replacement of a receiver at the image of `e`. -/
abbrev receivedLoops (m : SegalGamma) (j : MultiSimplex 1) :
    (loopCell (k := d) (n := 1) (InjectiveReplacement.obj B) m j).Subcomplex :=
  unitLoops (k := d) (n := 1) (InjectiveReplacement.obj B)
    (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)) m j

variable (hB : B.IsSymmetricMonoidalNFoldSegalSpace)
  [SSet.KanComplex (receivedLoops η e m j : SSet.{0})]
  {σ : (receivedLoops η e m j : SSet.{0}) _⦋0⦌}
  {H : ((InjectiveReplacement.obj B).obj ((innerIndex d 1).obj (m, op j))) _⦋1⦌}

/-- The class of paths from the loop of a looping to a loop given by a path. -/
def loopingClass (h : IsLoopingOf v (BordismFamily.toOfDim w))
    (s : IsLoopAlong (k := d) (n := 1) (η ≫ InjectiveReplacement.unit B) e w σ H) :
    PathGroupoid.vertex (show (receivedLoops η e m j : SSet.{0}) _⦋0⦌ from
      ((receivedLoopingMap η e).app (m, op j)).app (op ⦋0⦌) v) ⟶ PathGroupoid.vertex σ :=
  loopClass (B := InjectiveReplacement.obj B) (m := m) (j := j)
    hB.isInjectivelyFibrant_replacement hB.isWeakEquivalence_from_zero_replacement
    (δ_one_receivedLoopingEdge η e h) (δ_zero_receivedLoopingEdge η e h)
    (isOverUnit_loopingEdge e η h) s.1 s.2.1 (isOverUnit_of_isLoopAlong s)

omit [SSet.KanComplex (receivedLoops η e m j : SSet.{0})] in
/-- The isomorphism in the homotopy category of loops from the image of a looping to a loop given
by a path. -/
def loopingIso {v : ((PBordOfDim (d + 1) 1).obj (SegalGamma.mk 1, op lineVertex)) _⦋0⦌}
    {w : ((PBord (d + 1)).obj ((innerIndex d 1).obj (SegalGamma.mk 1, op lineVertex))) _⦋0⦌}
    {σ : (receivedLoops η e (SegalGamma.mk 1) lineVertex : SSet.{0}) _⦋0⦌}
    {H : ((InjectiveReplacement.obj B).obj
      ((innerIndex d 1).obj (SegalGamma.mk 1, op lineVertex))) _⦋1⦌}
    (h : IsLoopingOf v (BordismFamily.toOfDim w))
    (s : IsLoopAlong (k := d) (n := 1) (η ≫ InjectiveReplacement.unit B) e w σ H) :
    (show GammaSpace.HomotopyCategory (symmetricMonoidalLoops (k := d) (n := 1) B
        ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e))
          (isSymmetricMonoidal_symmetricMonoidalLoops hB _) from
      ⟨((receivedLoopingMap η e).app (SegalGamma.mk 1, op lineVertex)).app (op ⦋0⦌) v⟩) ≅
      (show GammaSpace.HomotopyCategory (symmetricMonoidalLoops (k := d) (n := 1) B
          ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e))
            (isSymmetricMonoidal_symmetricMonoidalLoops hB _) from ⟨σ⟩) :=
  let hΛ := isSymmetricMonoidal_symmetricMonoidalLoops (k := d) hB
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)
  haveI := kanComplex_loops (k := d) (n := 1) hB.isInjectivelyFibrant_replacement
    (replacedPoint ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e))
    (SegalGamma.mk 1) lineVertex
  haveI : ∀ a, SSet.KanComplex (((symmetricMonoidalLoops (k := d) (n := 1) B
    ((η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e)).segalSpaces.obj
      (SegalGamma.mk 1)).obj a) := (hΛ.isSegalSpace_segalSpaces _).isKan
  (SimplicialSpace.HomotopyCategory.ofPaths
    (hΛ.isSegalSpace_segalSpaces (SegalGamma.mk 1))).mapIso
    (@asIso _ _ _ _ (loopingClass η e hB h s) (IsGroupoid.all_isIso _))

end Bordism

end Canon
