import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.ChainPlane
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ForcedSquares
import Canon.TangleGeneral.Targets.Proofs.Truncation
import Canon.TangleGeneral.Values.Proofs.PlaneAdjoints

/-!
# Units in planes of chains

The 1-morphisms in the plane of chains of a target with duals are, up to paths, those of the target,
so they have all adjoints.  Hence two cancelling configurations in the plane of a symmetric monoidal
threefold simplicial space force the unit of an adjunction in every theory.

## Main results

* `Supplements.isAdjointable_chainPlane`
* `Supplements.isUnitSquare_chainPlane`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart CobordismSingularities
open FusionFieldTheory (fixLast fixLastMap fixLast_zero)
open TangleGeneral.Values

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The edges of the plane of chains of a target with duals are adjointable.** -/
theorem isAdjointable_chainPlane (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (q : SimplexCategory)
    (e : levelPoint (NUpleSimplicialSpace.cells 1 (chainPlane q ⋙ Local.model C)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (chainPlane q ⋙ Local.model C)) e := by
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have hA : AdmitsAdjoints 1 (((fixLast ⦋0⦌).obj C).obj (1 : ℕ)) := by
    rw [fixLast_zero]
    exact TangleGeneral.admitsAdjoints_truncation Nat.one_lt_two (hD.2 1 one_pos (by decide))
  let G : C ⟶ Functor.curry.obj (Local.model C) := Functor.currying.unitIso.hom.app C ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hG : ∀ m K, IsWeakEquivalence ((G.app m).app K) := fun m K =>
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, K)))
  let s : q ⟶ ⦋0⦌ := q.const ⦋0⦌ 0
  let F : ((fixLast ⦋0⦌).obj C).obj (1 : ℕ) ⟶ chainPlane q ⋙ Local.model C :=
    (((fixLast ⦋0⦌).map G).app (1 : ℕ)) ≫
      ((fixLastMap s).app (Functor.curry.obj (Local.model C))).app (1 : ℕ)
  have hF : IsWeakEquivalence (((cellsMap 1 F).app (op ⦋1⦌)).app (op ⦋0⦌)) :=
    (hG _ _).comp (CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := (1 : Fin 3))
      (fun k => (hM.2 (1 : ℕ)).1.2 1 k)
      ((FusionFieldTheory.appendIndexMap (n := 2) s).app ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))
      (fun m hm => match m, hm with
        | 0, _ => IsIso.id (⦋1⦌ : SimplexCategory)) rfl rfl)
  obtain ⟨u, hu⟩ := hF.bijective_mapπ₀.2 (SSet.π₀.mk e)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  rw [SSet.mapπ₀_mk] at hu
  exact (isAdjointable_mapPoint hA (isPlane_chainPlane hC q).complete F t).congr hu

/-- The plane of the first two directions, with `q` in the last one and one label. -/
abbrev labelPlane (q : SimplexCategory) (T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    SimplicialObject (SimplicialObject SSet.{0}) :=
  NUpleSimplicialSpace.cells 1 (((fixLast q).obj T).obj (1 : ℕ))

/-- The map of planes of a theory. -/
abbrev labelPlaneMap (q : SimplexCategory) {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (f : T ⟶ Functor.curry.obj (Local.model C)) :
    labelPlane q T ⟶ NUpleSimplicialSpace.cells 1 (chainPlane q ⋙ Local.model C) :=
  cellsMap 1 (((fixLast q).map f).app (1 : ℕ))

/-- **Two configurations force the unit of an adjunction** in every theory with values in a target
with duals. -/
theorem isUnitSquare_chainPlane (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (q : SimplexCategory) {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (f : T ⟶ Functor.curry.obj (Local.model C)) {z z' : levelPoint (labelPlane q T) 3}
    {U V U' V' : ((labelPlane q T _⦋2⦌) _⦋1⦌) _⦋0⦌} {s s' : ((labelPlane q T _⦋1⦌) _⦋2⦌) _⦋0⦌}
    (h : IsConfiguration 1 2 2 0 z U V s) (h' : IsConfiguration 2 1 0 2 z' U' V' s')
    (hj : AreCornersJoined ((((labelPlane q T).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U')
      ((((labelPlane q T).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf _ z' 0 1 2) (triangleOf _ z 1 2 3)) :
    IsUnitSquare (isPlane_chainPlane hC q).isSegalSpace_row
      (isPlane_chainPlane hC q).isSegalSpace_column
      ((((labelPlaneMap q f).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((((labelPlane q T).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U))
      (mapPoint (labelPlaneMap q f) (triangleOf _ z 1 2 3)) :=
  isUnitSquare_of_configurations _ _
    (fun j => (isPlane_chainPlane hC q).rlp_map_column (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
      (Function.injective_of_subsingleton (α := Fin 1) _))
    (isPlane_chainPlane hC q).isCompleteSegalSpace_row (isAdjointable_chainPlane hC hD q)
    (labelPlaneMap q f) h h' hj

end Supplements
