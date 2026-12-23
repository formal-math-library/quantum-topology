/-
The Segal diagrams on the chains of one and of two elements are written by presentable tensor
categories and by their bimodule categories.
-/
import Canon.Lemmas.PrTensor.Proofs.LineAlgebras.Reading
import Canon.Lemmas.PrTensor.Proofs.LineReadings.ChainTrans
import Canon.PrTensor.Presentation.Proofs.Model.BimoduleExistence
import Canon.PrTensor.Presentation.Proofs.Model.CellExistence
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeLift

/-!
# Segal diagrams are written by tensor categories and bimodule categories

A diagram that is written by a collage is written by every equivalent collage.  Every collage on a
point is equivalent to that of a presentable tensor category, and every one on an edge to that of a
bimodule category.  So the Segal diagrams on the chains of elements of `[0]` and of `[1]` are
written by these.

## Main results

* `PrTensor.IsSegalDiagram.exists_tensorReading`, `PrTensor.IsSegalDiagram.exists_bimoduleReading`
-/

universe w

noncomputable section

open CategoryTheory Simplicial SSet BraidedDualizability.TensModel Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatTrans chain chainShape)

namespace PrTensor

variable {k : Type w} [Field k]

section Precomp

variable {N : ℕ} {B B' : Collage k (Fin (N + 1))} {X : Diagram (chainShape.{w + 2} N) (PrOp2.{w} k)}

/-- A diagram that is written by a collage is written by every equivalent one. -/
def PointReading.precomp (ρ : PointReading B' X) (G : CollageHom B B')
    (hG : ∀ i j h, (G.app i j h).IsEquivalence) : PointReading B X :=
  let Ψ : CatTrans (pointDiagram B) (totalDiagram X) :=
    (pointTransFunctor.obj ((PointTrans.ofHom B B').obj G)).comp ρ.trans
  { size_eq := ρ.size_eq
    cell := fun s i => (G.restrict (chain s)).app _ _ _ ⋙ ρ.cell s i
    isCocontinuousLinear_cell := fun s i =>
      have h := (G.restrict (chain s)).cocontinuous (Fin.cast (ρ.size_eq s) i).castSucc
        (Fin.cast (ρ.size_eq s) i).succ Fin.castSucc_lt_succ.le
      IsCocontinuousLinear.comp k ⟨h.additive, h.linear, h.preservesColimits⟩
        (ρ.isCocontinuousLinear_cell s i)
    isEquivalence_cell := fun s i =>
      have : ((G.restrict (chain s)).app (Fin.cast (ρ.size_eq s) i).castSucc
          (Fin.cast (ρ.size_eq s) i).succ Fin.castSucc_lt_succ.le).IsEquivalence := hG _ _ _
      have := ρ.isEquivalence_cell s i
      Functor.isEquivalence_trans _ _
    restrictIso := Ψ.naturality
    restrictIso_comp := Ψ.naturality_comp }

/-- A diagram that is written by a collage is written by every one to which this one maps by an
equivalence. -/
theorem PointReading.nonempty_of_hom (ρ : PointReading B X) (G : CollageHom B B')
    (hG : ∀ i j h, (G.app i j h).IsEquivalence) : Nonempty (PointReading B' X) :=
  ⟨ρ.precomp G.inverse fun i j h => Functor.isEquivalence_inv (G.app i j h)⟩

end Precomp

namespace IsSegalDiagram

/-- Every Segal diagram on the chains of elements of `[0]` is written by a presentable tensor
category. -/
theorem exists_tensorReading {X : Diagram (chainShape.{w + 2} 0) (PrOp2.{w} k)}
    (hX : IsSegalDiagram X) :
    ∃ C : Canon.TensorCat.{w, w, w + 1} k, Nonempty (PointReading (TensorCat.collage C) X) := by
  obtain ⟨ρ⟩ := hX.nonempty_pointReading
  obtain ⟨C, ⟨G⟩⟩ := exists_collageHom_point hX.collage
  refine ⟨C, ρ.nonempty_of_hom G fun i j h => ?_⟩
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  exact G.isEquivalence i

/-- Every Segal diagram on the chains of elements of `[1]` is written by a bimodule category between
presentable tensor categories. -/
theorem exists_bimoduleReading {X : Diagram (chainShape.{w + 2} 1) (PrOp2.{w} k)}
    (hX : IsSegalDiagram X) :
    ∃ (C D : Canon.TensorCat.{w, w, w + 1} k) (M : Canon.TensorCatBimodule C D),
      Nonempty (PointReading (TensorCatBimodule.collage M) X) := by
  obtain ⟨ρ⟩ := hX.nonempty_pointReading
  choose S G using fun i => exists_collageHom_point
    (Collage.restrict hX.collage (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom)
  obtain ⟨E, F, hF, hE⟩ := Collage.exists_lift_edge hX.collage (fun i => TensorCat.collage (S i))
    fun i => (G i).some
  obtain ⟨M, H, hH, -⟩ := exists_collageHom_edge E (hE 0).1 (hE 1).1
  refine ⟨S 0, S 1, M, ρ.nonempty_of_hom (F.comp H) fun i j h => ?_⟩
  have := hF i j h
  have := hH i j h
  exact inferInstanceAs (F.app i j h ⋙ H.app i j h).IsEquivalence

end IsSegalDiagram

end PrTensor
