/-
Transformations between diagrams of finite families of locally presentable categories that are
written by collages.
-/
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Algebra
import Canon.Lemmas.PrTensor.Proofs.LineReadings.ChainTrans
import Canon.Lemmas.PrTensor.Proofs.LineReadings.HomOfPoints
import Canon.Lemmas.PrTensor.Proofs.LineReadings.IconOfPoints
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Readings

/-!
# Transformations between diagrams that are written by collages

Let `X` and `Y` be diagrams of finite families of locally presentable categories that are written by
the collages `B` and `B'`.  The transformations from `X` to `Y` that keep the indices and are
equivalences at the chains with one value are the morphisms of collages from `B` to `B'`, and their
modifications are the icons.

## Main definitions and results

* `PrTensor.writeFunctor`: the morphisms of collages as transformations from the points of the first
  collage to the second diagram; it is fully faithful.
* `PrTensor.PointReading.exists_writeFunctor_obj_iso`: every transformation of diagrams that keeps
  the indices and is an equivalence at the chains with one value is written by a morphism of
  collages.
* `PrTensor.PointReading.exists_equivalence`: diagrams that are written by the same collage are
  equivalent.
-/

universe w

open CategoryTheory Simplicial SSet
open BraidedDualizability (isCocontinuousLinear_inv)
open BraidedDualizability.TensModel
open ComparisonTheorems.TCPresentation (CatTrans Diagrams chainPair chainShape chainVertex)

namespace PrTensor

variable {k : Type w} [Field k] {N : ℕ} {B B' : Collage k (Fin (N + 1))}
  {X Y : Diagrams (chainShape.{w + 2} N) (PrOp2.{w} k)}

/-- The transformation of the diagrams of points of a morphism of collages. -/
abbrev collageTrans : CollageHom B B' ⥤ CatTrans (pointDiagram.{w + 2} B) (pointDiagram B') :=
  PointTrans.ofHom B B' ⋙ pointTransFunctor

/-- The morphisms of collages, applied to points and followed by the spines of points. -/
abbrev writeFunctor (ρ' : PointReading B' Y.as) :
    CollageHom B B' ⥤ CatTrans (pointDiagram.{w + 2} B) (totalDiagram Y.as) :=
  collageTrans ⋙ CatTrans.postcomp ρ'.trans

instance (ρ' : PointReading B' Y.as) : (writeFunctor (B := B) ρ').Faithful :=
  have := CatTrans.faithful_postcomp (A := pointDiagram B) ρ'.trans ρ'.isEquivalence_spine
  have := (PointTrans.fullyFaithfulOfHom (B := B) (B' := B')).faithful
  inferInstance

instance (ρ' : PointReading B' Y.as) : (writeFunctor (B := B) ρ').Full :=
  have := CatTrans.full_postcomp (A := pointDiagram B) ρ'.trans ρ'.isEquivalence_spine
  have := (PointTrans.fullyFaithfulOfHom (B := B) (B' := B')).full
  inferInstance

namespace PointReading

/-- Every transformation that keeps the indices and is an equivalence at the chains with one value
is written by a morphism of collages. -/
theorem exists_writeFunctor_obj_iso (ρ : PointReading B X.as) (ρ' : PointReading B' Y.as)
    {σ : X ⟶ Y} (hσ : KeepsIndices σ)
    (h : ∀ i, (σ.app (chainVertex (chainPair (le_refl i)))).functor.IsEquivalence) :
    ∃ G : CollageHom B B', Nonempty ((readFunctor ρ.trans).obj σ ≅ (writeFunctor ρ').obj G) := by
  have hρ : ∀ s, (ρ.trans.app s).IsEquivalence := ρ.isEquivalence_spine
  have hρ' : ∀ s, (ρ'.trans.app s).IsEquivalence := ρ'.isEquivalence_spine
  obtain ⟨φ, ⟨e⟩⟩ := CatTrans.exists_comp_iso ρ'.trans hρ' ((readFunctor ρ.trans).obj σ)
  have key {i j : Fin (N + 1)} (hij : i ≤ j) :
      ∃ F : B.Cell i j hij ⥤ B'.Cell i j hij, Canon.IsCocontinuousLinear k F ∧
        Nonempty (φ.app (chainVertex (chainPair hij)) ⋙
            CollagePoint.cellFunctor (B'.restrict (chainPair hij)) 0 1 zero_le_one ≅
          CollagePoint.cellFunctor (B.restrict (chainPair hij)) 0 1 zero_le_one ⋙ F) := by
    let s : (chainShape.{w + 2} N) _⦋0⦌ := chainVertex (chainPair hij)
    let i₀ : Fin (X.as.obj s).size := Fin.cast (ρ.size_eq s).symm (0 : Fin 1)
    let j₀ : Fin (Y.as.obj s).size := Fin.cast (ρ'.size_eq s).symm (0 : Fin 1)
    let a : B.Cell i j hij ⥤ (X.as.obj s).cat i₀ := ρ.cell s i₀
    let b : B'.Cell i j hij ⥤ (Y.as.obj s).cat j₀ := ρ'.cell s j₀
    let c : (pointDiagram.{w + 2} B).obj s ⥤ B.Cell i j hij :=
      CollagePoint.cellFunctor (B.restrict (chainPair hij)) 0 1 zero_le_one
    let d : (pointDiagram.{w + 2} B').obj s ⥤ B'.Cell i j hij :=
      CollagePoint.cellFunctor (B'.restrict (chainPair hij)) 0 1 zero_le_one
    have : b.IsEquivalence := ρ'.isEquivalence_cell s j₀
    have ha : IsCocontinuousLinear k a := ρ.isCocontinuousLinear_cell s i₀
    have hb : IsCocontinuousLinear k b := ρ'.isCocontinuousLinear_cell s j₀
    obtain ⟨F, hF, hF'⟩ := exists_onCells e hσ (i := i₀) (j := j₀) rfl ha (c := c) rfl hb (d := d)
      rfl
    exact ⟨F, ⟨hF.1, hF.2.1, hF.2.2⟩, hF'⟩
  obtain ⟨G, ⟨e'⟩⟩ := (ofCatTrans φ).exists_iso_ofHom (fun i j hij => key hij)
    fun i => isEquivalence_app e (h i)
  exact ⟨G, ⟨e.symm ≪≫ (CatTrans.postcomp ρ'.trans).mapIso
    ((ofCatTransIso φ).symm ≪≫ pointTransFunctor.mapIso e')⟩⟩

variable (ρ : PointReading B X.as) (ρ' : PointReading B Y.as) (h : SameIndices X Y)

include ρ ρ' h

/-- Diagrams that are written by the same collage are related by a transformation that carries the
spines of points in one to those in the other. -/
theorem exists_transfer :
    ∃ σ : X ⟶ Y, KeepsIndices σ ∧ Nonempty ((readFunctor ρ.trans).obj σ ≅ ρ'.trans) := by
  have hs (s : (chainShape.{w + 2} N) _⦋0⦌) : (Y.as.obj s).size = (X.as.obj s).size :=
    (ρ'.size_eq s).trans (ρ.size_eq s).symm
  have := ρ.isEquivalence_cell
  refine exists_readFunctor_obj_iso ρ.trans ρ.isEquivalence_spine h hs
    (fun s j => (ρ.cell s (Fin.cast (hs s) j)).inv ⋙ ρ'.cell s j)
    (fun s j => (isCocontinuousLinear_inv (ρ.isCocontinuousLinear_cell s _)).comp k
      (ρ'.isCocontinuousLinear_cell s j)) _ fun s j => ?_
  exact Functor.isoWhiskerLeft (CollagePoint.cellFunctor _ _ _ _) (Functor.isoWhiskerRight
    (ρ.cell s (Fin.cast (hs s) j)).asEquivalence.unitIso.symm (ρ'.cell s j))

/-- **Diagrams that are written by the same collage are equivalent**, by transformations that keep
the indices. -/
theorem exists_equivalence : ∃ (σ : X ⟶ Y) (τ : Y ⟶ X),
    KeepsIndices σ ∧ KeepsIndices τ ∧ Nonempty (σ ≫ τ ≅ 𝟙 X) ∧ Nonempty (τ ≫ σ ≅ 𝟙 Y) := by
  obtain ⟨σ, hσ, ⟨e⟩⟩ := ρ.exists_transfer ρ' h
  obtain ⟨τ, hτ, ⟨e'⟩⟩ := ρ'.exists_transfer ρ fun _ _ a i j hij => (h a j i hij.symm).symm
  exact ⟨σ, τ, hσ, hτ, nonempty_iso_id_of_transfers ρ.isEquivalence_spine hσ hτ e e',
    nonempty_iso_id_of_transfers ρ'.isEquivalence_spine hτ hσ e' e⟩

end PointReading

end PrTensor
