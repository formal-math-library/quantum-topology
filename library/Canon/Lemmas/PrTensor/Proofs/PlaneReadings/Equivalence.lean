/-
Diagrams of finite families of locally presentable categories that are read by the same plane.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Reading
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Readings

/-!
# Diagrams that are read by the same plane

Two diagrams of the grids in `[a] × [b]` in the finite families of locally presentable linear
categories that are read by the same plane are equivalent.

## Main results

* `PrTensor.IsSegalDiagram.sameIndices`: Segal diagrams have the same maps of indices.
* `PrTensor.PlaneReading.exists_equivalence`: diagrams that are read by the same plane are
  equivalent.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability (isCocontinuousLinear_inv)
open ComparisonTheorems.TCPresentation (Diagrams)

namespace PrTensor

variable {k : Type u} [Field k]

section Indices

variable {n : ℕ} {I : Fin n → SimplexCategory}
  {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}

/-- Two diagrams of the same shape have the same maps of indices if these are the maps of the unit
boxes. -/
theorem sameIndices_of_unitBox
    {hX : ∀ s : (NDelta.over.{u + 2} I) _⦋0⦌, (X.as.obj s).size = DeltaN.numCells (gridShape s)}
    {hY : ∀ s : (NDelta.over.{u + 2} I) _⦋0⦌, (Y.as.obj s).size = DeltaN.numCells (gridShape s)}
    (h : ∀ {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') (i : Fin (X.as.obj s).size),
      ((X.as.map e).index i).map (unitBox (hX s')) =
        DeltaN.cutCell (gridHom e) (unitBox (hX s) i))
    (h' : ∀ {s s' : (NDelta.over.{u + 2} I) _⦋0⦌} (e : Edge s s') (i : Fin (Y.as.obj s).size),
      ((Y.as.map e).index i).map (unitBox (hY s')) =
        DeltaN.cutCell (gridHom e) (unitBox (hY s) i)) : SameIndices X Y := fun s s' e i j hi => by
  have hij : unitBox (hX s) i = unitBox (hY s) j :=
    congrArg (DeltaN.cellEquiv _).symm (Fin.ext hi)
  have hb {m m' : ℕ} {S : Fin n → SimplexCategory} (h : m = DeltaN.numCells S)
      (h' : m' = DeltaN.numCells S) {a : Option (Fin m)} {b : Option (Fin m')}
      (e : a.map (unitBox h) = b.map (unitBox h')) : a.map Fin.val = b.map Fin.val := by
    subst h h'
    exact congrArg _ (Option.map_injective (unitBox rfl).injective e)
  exact hb (hX s') (hY s') ((h e i).trans ((congrArg _ hij).trans (h' e j).symm))

/-- Two Segal diagrams of the same shape have the same maps of indices. -/
theorem IsSegalDiagram.sameIndices (hX : IsSegalDiagram X.as) (hY : IsSegalDiagram Y.as) :
    SameIndices X Y :=
  sameIndices_of_unitBox hX.index_eq hY.index_eq

end Indices

variable {I : Fin 2 → SimplexCategory}
  {A : BraidedDualizability.BrTensModel.PlaneData k (I 0) (I 1)}
  {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}

/-- Diagrams that are read by the same plane are related by a transformation that carries the spines
of points in one to those in the other. -/
theorem PlaneReading.exists_transfer (ρ : PlaneReading A X.as) (ρ' : PlaneReading A Y.as)
    (h : SameIndices X Y) :
    ∃ σ : X ⟶ Y, KeepsIndices σ ∧ Nonempty ((readFunctor ρ.trans).obj σ ≅ ρ'.trans) := by
  have hs (s : (NDelta.over.{u + 2} I) _⦋0⦌) : (Y.as.obj s).size = (X.as.obj s).size :=
    (ρ'.size_eq s).trans (ρ.size_eq s).symm
  have := ρ.isEquivalence_cell
  refine exists_readFunctor_obj_iso ρ.trans ρ.isEquivalence_spine h hs
    (fun s j => (ρ.cell s (Fin.cast (hs s) j)).inv ⋙ ρ'.cell s j)
    (fun s j => (isCocontinuousLinear_inv (ρ.isCocontinuousLinear_cell s _)).comp k
      (ρ'.isCocontinuousLinear_cell s j)) _ fun s j => ?_
  exact Functor.isoWhiskerLeft (unitCell _ _) (Functor.isoWhiskerRight
    (ρ.cell s (Fin.cast (hs s) j)).asEquivalence.unitIso.symm (ρ'.cell s j))

/-- **Diagrams that are read by the same plane are equivalent**, by transformations that keep the
indices. -/
theorem PlaneReading.exists_equivalence (ρ : PlaneReading A X.as) (ρ' : PlaneReading A Y.as)
    (h : SameIndices X Y) : ∃ (σ : X ⟶ Y) (τ : Y ⟶ X),
      KeepsIndices σ ∧ KeepsIndices τ ∧ Nonempty (σ ≫ τ ≅ 𝟙 X) ∧ Nonempty (τ ≫ σ ≅ 𝟙 Y) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ := ρ.exists_transfer ρ' h
  obtain ⟨τ, hτ, ⟨e'⟩⟩ := ρ'.exists_transfer ρ fun _ _ a i j hij => (h a j i hij.symm).symm
  exact ⟨σ, τ, hσ, hτ, nonempty_iso_id_of_transfers ρ.isEquivalence_spine hσ hτ e e',
    nonempty_iso_id_of_transfers ρ'.isEquivalence_spine hτ hσ e' e⟩

end PrTensor
