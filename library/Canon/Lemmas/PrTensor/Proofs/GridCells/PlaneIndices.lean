import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.InverseCells
import Canon.Lemmas.PrTensor.Proofs.GridAlgebras.Reading
import Canon.Lemmas.PrTensor.Proofs.GridCells.PlaneValues
import Canon.Lemmas.PrTensor.Proofs.GridReadings.OneColour
import Canon.Lemmas.PrTensor.Proofs.PlaneReadings.Equivalence

/-!
# Diagrams of planes and Segal diagrams

The diagram of the families of categories of a plane has the same maps of indices as every Segal
diagram of the grids, and it is read by the plane.  So every Segal diagram is equivalent to the
diagram of a plane.

## Main definitions and results

* `PrTensor.planePlaces`: the places of the pairs of chains.
* `PrTensor.planeValuesReading`: the reading of the diagram of a plane.
* `PrTensor.IsSegalDiagram.exists_planeValues`: every Segal diagram is equivalent to one of these.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Opposite Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation (Diagrams)
open Supplements (HasInverse)

namespace PrTensor

variable {k : Type u} [Field k] {I : Fin 2 → SimplexCategory}

/-- The places of the pairs of chains. -/
abbrev planePlaces (I : Fin 2 → SimplexCategory) :
    NDelta.over.{u + 2} I ⟶ nerve (GridPlace.{u + 2} 1 (I 0).len (I 1).len) :=
  colourPlaces (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) I

/-- The map of indices of a smash product with a pointed set of one point is that of the other
factor. -/
theorem map_unitBox_smash {S S' : Fin 2 → SimplexCategory} (g : DeltaN.of.{u} S' ⟶ DeltaN.of S)
    {A : FinPtd.{u}} (hA : A.card = 1) (i : Fin (A.card * DeltaN.numCells S)) :
    (FinPtd.smash.map (X := (A, (DeltaN.cut 2).obj (op (DeltaN.of S))))
      (Y := (A, (DeltaN.cut 2).obj (op (DeltaN.of S')))) (𝟙 A, (DeltaN.cut 2).map g.op) i).map
        (unitBox ((congrArg (· * DeltaN.numCells S') hA).trans (Nat.one_mul _))) =
      DeltaN.cutCell g
        (unitBox ((congrArg (· * DeltaN.numCells S) hA).trans (Nat.one_mul _)) i) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨x, rfl⟩ := (DeltaN.cellEquiv S).surjective b
  have ha : (a : ℕ) = 0 := by omega
  have h {T : Fin 2 → SimplexCategory} (y : DeltaN.Cell T) :
      unitBox ((congrArg (· * DeltaN.numCells T) hA).trans (Nat.one_mul _))
        (finProdFinEquiv (a, DeltaN.cellEquiv T y)) = y := by
    refine (Equiv.symm_apply_eq (DeltaN.cellEquiv T)).2 (Fin.ext ?_)
    refine (finProdFinEquiv_apply_val _).trans ?_
    rw [ha, mul_zero, add_zero]
  rw [h]
  change ((some (finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv S x))).1).bind fun s =>
    ((DeltaN.cutCell g ((DeltaN.cellEquiv S).symm
      (finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv S x))).2)).map
        (DeltaN.cellEquiv S')).map fun t => finProdFinEquiv (s, t)).map _ = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Option.bind_some, Option.map_map,
    Option.map_map]
  exact (congrArg (fun f => Option.map f _) (funext h)).trans (congrFun Option.map_id _)

/-- The maps of indices of the diagram of a plane. -/
theorem index_planeValues (A : PlaneData k (I 0) (I 1)) {s s' : (NDelta.over.{u + 2} I) _⦋0⦌}
    (e : Edge s s') : ((planeValues (planePlaces I) A).as.map e).index = FinPtd.smash.map
      (X := (FinPtd.ofGamma.obj (1 : ℕ), (DeltaN.cut 2).obj (op (DeltaN.of (gridShape s)))))
      (Y := (FinPtd.ofGamma.obj (1 : ℕ), (DeltaN.cut 2).obj (op (DeltaN.of (gridShape s')))))
        (𝟙 _, (DeltaN.cut 2).map (gridHom e).op) := by
  have h := homEquiv_map_nerveMap
    (CategoryTheory.Prod.sectR (Under.mk (𝟙 (FinPtd.ofGamma.{u + 2}.obj (1 : ℕ)))) _ ⋙
      placeFunctor (FinPtd.ofGamma.obj (1 : ℕ)) I) e
  have h' := congrArg (fun u => GridPlace.Hom.boxMap u) h
  exact (PrOp2.Chart.realization (GridPlace.arrow (GridHom.id (GridData.ofPlane A))
    (edgePlace (𝟙 _) e))).index_eq.trans h'

/-- The diagram of a plane has the same maps of indices as every Segal diagram. -/
theorem IsSegalDiagram.sameIndices_planeValues {X : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}
    (hX : IsSegalDiagram X.as) (A : PlaneData k (I 0) (I 1)) :
    SameIndices X (planeValues (planePlaces I) A) :=
  sameIndices_of_unitBox (hY := fun _ => Nat.one_mul _) hX.index_eq fun e i =>
    (congrArg (fun f => Option.map (unitBox (Nat.one_mul _)) (f i)) (index_planeValues A e)).trans
      (map_unitBox_smash (gridHom e) rfl i)

/-- The diagram of a plane is read by the plane. -/
def planeValuesReading (A : PlaneData k (I 0) (I 1)) :
    PlaneReading A (planeValues (planePlaces I) A).as :=
  planeReading (𝟙 (FinPtd.ofGamma.obj (1 : ℕ))) (GridData.ofPlane A)

/-- Every Segal diagram is equivalent to the diagram of a plane. -/
theorem IsSegalDiagram.exists_planeValues {X : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}
    (hX : IsSegalDiagram X.as) :
    ∃ (A : PlaneData k (I 0) (I 1)) (ψ : X ⟶ planeValues (planePlaces I) A), KeepsIndices ψ ∧
      ∀ s, HasInverse (ψ.app s) := by
  obtain ⟨ρ⟩ := hX.nonempty_planeReading
  obtain ⟨ψ, ψ', hψ, -, ⟨η⟩, ⟨ε⟩⟩ := ρ.exists_equivalence (planeValuesReading _)
    (hX.sameIndices_planeValues _)
  exact ⟨_, ψ, hψ, fun s => ⟨ψ'.app s, ⟨Diagrams.isoApp η s⟩, ⟨Diagrams.isoApp ε s⟩⟩⟩

end PrTensor
