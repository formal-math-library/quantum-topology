/-
Every Segal diagram of finite families of locally presentable categories on the chains of an
interval is written by a collage.
-/
import Canon.Lemmas.BraidedDualizability.FreeRelativeProduct
import Canon.Lemmas.PrTensor.Proofs.LineAlgebras.Codes
import Canon.Lemmas.PrTensor.Proofs.LineAlgebras.Transformation
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Algebra

/-!
# Segal diagrams of chains are written by collages

The categories of a Segal diagram on the chains of elements of `[N]` at the chains of two elements
are the categories of cells of a collage on `[N]`, and the diagram is written by this collage.

## Main results

* `PrTensor.IsSegalDiagram.nonempty_pointReading`: every Segal diagram of chains is written by a
  collage.
-/

noncomputable section

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open BraidedDualizability (isCocontinuousLinear_inv)
open BraidedDualizability.TensModel (Collage CollagePoint)
open ComparisonTheorems.TCPresentation (CatTrans chain chainShape chainVertex)

namespace PrTensor.IsSegalDiagram

universe u

variable {k : Type u} [Field k] {N r : ℕ} {X : Diagram (chainShape.{u + 2} N) (PrOp2.{u} k)}
  (hX : IsSegalDiagram X)

/-- The collage of a Segal diagram of chains. -/
abbrev collage : Collage k (Fin (N + 1)) :=
  hX.lineCodes.collage (isCoherent_totalDiagram X)

/-- The objects of the products of families as points of the collage. -/
abbrev toPoints : CatTrans (totalDiagram X) (pointDiagram hX.collage) :=
  hX.lineCodes.trans (isCoherent_totalDiagram X)

/-- The members of the family at a chain are equivalent to the categories of cells over the
steps. -/
theorem exists_point_cell_iso (x : Fin (r + 1) →o Fin (N + 1))
    (i : Fin (X.obj (chainVertex x)).size) :
    ∃ F : (X.obj (chainVertex x)).cat i ⥤ (hX.collage.restrict x).Cell
        (Fin.cast (hX.size_chainVertex x) i).castSucc (Fin.cast (hX.size_chainVertex x) i).succ
          Fin.castSucc_lt_succ.le,
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
        Nonempty (hX.lineCodes.toPoint (isCoherent_totalDiagram X) x ⋙
          CollagePoint.cellFunctor (hX.collage.restrict x) _ _ _ ≅
            Pi.eval (fun i => ((X.obj (chainVertex x)).cat i : Type (u + 1))) i ⋙ F) := by
  obtain ⟨F, hF, hF', ⟨α⟩⟩ := hX.exists_step_iso x (Fin.cast (hX.size_chainVertex x) i)
  exact ⟨F, hF, hF', ⟨hX.lineCodes.toPointCellIso (isCoherent_totalDiagram X) x _ ≪≫ α⟩⟩

/-- The family at a chain is recovered, after a functor to the points of the collage over the chain,
from the cells over the steps. -/
def IsRecovered (s : (chainShape.{u + 2} N) _⦋0⦌)
    (F : (totalDiagram X).obj s ⥤ (pointDiagram hX.collage).obj s) : Prop :=
  ∃ c : ∀ i : Fin (X.obj s).size, (hX.collage.restrict (chain s)).Cell
      (Fin.cast (hX.size_eq_chainLength s) i).castSucc (Fin.cast (hX.size_eq_chainLength s) i).succ
        Fin.castSucc_lt_succ.le ⥤ (X.obj s).cat i,
    (∀ i, (c i).IsEquivalence ∧ IsCocontinuousLinear k (c i)) ∧
      Nonempty (F ⋙ Functor.pi' (fun i =>
        CollagePoint.cellFunctor (hX.collage.restrict (chain s)) _ _ _ ⋙ c i) ≅
          𝟭 ((totalDiagram X).obj s))

/-- The family at a chain is recovered from the cells of its points over the steps. -/
theorem isRecovered_toPoint (x : Fin (r + 1) →o Fin (N + 1)) :
    hX.IsRecovered (chainVertex x) (hX.lineCodes.toPoint (isCoherent_totalDiagram X) x) := by
  choose F hF hF' α using hX.exists_point_cell_iso x
  have h (i) : (F i).inv.IsEquivalence ∧ IsCocontinuousLinear k (F i).inv :=
    ⟨Functor.isEquivalence_inv _, isCocontinuousLinear_inv (hF' i)⟩
  have β (i) : F i ⋙ (F i).inv ≅ 𝟭 _ := (F i).asEquivalence.unitIso.symm
  exact ⟨_, h, ⟨NatIso.pi' fun i => Functor.isoWhiskerRight (α i).some (F i).inv ≪≫
    Functor.isoWhiskerLeft (Pi.eval (fun i => ((X.obj (chainVertex x)).cat i : Type (u + 1))) i)
      (β i)⟩⟩

/-- A Segal diagram of the chains of elements of `[N]` is written by a collage. -/
theorem nonempty_pointReading : Nonempty (PointReading hX.collage X) := by
  choose c hc κ using hX.lineCodes.trans_app (isCoherent_totalDiagram X) (p := hX.IsRecovered)
    fun s => hX.isRecovered_toPoint (chain s)
  let ρ : CellReading hX.collage X :=
    { size_eq := hX.size_eq_chainLength
      cell := c
      isCocontinuousLinear_cell := fun s i => (hc s i).2
      isEquivalence_cell := fun s i => (hc s i).1 }
  have κ' (s) : hX.toPoints.app s ⋙ ρ.spine s ≅ 𝟭 ((totalDiagram X).obj s) := (κ s).some
  have h (s) : (hX.toPoints.app s).IsEquivalence :=
    have := ρ.isEquivalence_spine s
    have := Functor.isEquivalence_of_iso (κ' s).symm
    Functor.isEquivalence_of_comp_right _ (ρ.spine s)
  let δ := hX.toPoints.descend (CatTrans.refl (totalDiagram X)) ρ.spine κ'
  exact ⟨{ ρ with restrictIso := δ.naturality, restrictIso_comp := δ.naturality_comp }⟩

end PrTensor.IsSegalDiagram
