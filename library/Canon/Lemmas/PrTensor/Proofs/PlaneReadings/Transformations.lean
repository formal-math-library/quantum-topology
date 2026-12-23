/-
Transformations between diagrams of finite families of locally presentable categories that are
written by planes.
-/
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.HomOfPoints
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.IconOfPoints
import Canon.Lemmas.PrTensor.Proofs.PlaneReadings.GridTrans
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Readings

/-!
# Transformations between diagrams that are read by planes

Let `X` and `Y` be diagrams of the grids in `[a] × [b]` in the finite families of locally
presentable categories that are read by the planes `A` and `B`.  The transformations from `X` to `Y`
that keep the indices and are equivalences at the grids with a constant chain are the morphisms of
planes from `A` to `B`, and their modifications are the icons.

## Main definitions and results

* `PrTensor.PlaneReading.writeFunctor`: the morphisms of planes as transformations from the points
  of the first plane to the second diagram; it is fully faithful.
* `PrTensor.PlaneReading.exists_writeFunctor_obj_iso`: every transformation of diagrams that keeps
  the indices and is an equivalence at the grids with a constant chain is written by a morphism of
  planes.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation (CatTrans Diagrams chainPair)

namespace PrTensor

variable {k : Type u} [Field k] {I : Fin 2 → SimplexCategory} {A B : PlaneData k (I 0) (I 1)}
  {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)}

/-- The transformation of the diagrams of points of a morphism of planes. -/
abbrev planeHomTrans : PlaneHom A B ⥤ CatTrans (gridDiagram A) (gridDiagram B) :=
  PlaneTrans.ofHom A B ⋙ gridTransFunctor

namespace PlaneReading

/-- The morphisms of planes, applied to points and followed by the spines of points. -/
abbrev writeFunctor (ρ' : PlaneReading B Y.as) :
    PlaneHom A B ⥤ CatTrans (gridDiagram A) (totalDiagram Y.as) :=
  planeHomTrans ⋙ CatTrans.postcomp ρ'.trans

instance (ρ' : PlaneReading B Y.as) : (writeFunctor (A := A) ρ').Faithful :=
  have := CatTrans.faithful_postcomp (A := gridDiagram A) ρ'.trans ρ'.isEquivalence_spine
  have := (PlaneTrans.fullyFaithfulOfHom A B).faithful
  inferInstance

instance (ρ' : PlaneReading B Y.as) : (writeFunctor (A := A) ρ').Full :=
  have := CatTrans.full_postcomp (A := gridDiagram A) ρ'.trans ρ'.isEquivalence_spine
  have := (PlaneTrans.fullyFaithfulOfHom A B).full
  inferInstance

/-- A functor between the categories at the unit boxes of a grid of one box is one between the
categories at that box. -/
theorem exists_onBox {φ : PlaneTrans A B} {i j : Fin ((I 0).len + 1)} (h : i ≤ j)
    {p q : Fin ((I 1).len + 1)} (g : p ≤ q) (c d : DeltaN.Cell (pairShape 1 1))
    (H : ∃ F : UnitCell (S := pairShape 1 1) (A.restrict (chainPair h) (chainPair g)) c ⥤
        UnitCell (S := pairShape 1 1) (B.restrict (chainPair h) (chainPair g)) d,
      IsCocontinuousLinear k F ∧ Nonempty (φ.functor (chainPair h) (chainPair g) ⋙
          unitCell (S := pairShape 1 1) (B.restrict (chainPair h) (chainPair g)) d ≅
        unitCell (S := pairShape 1 1) (A.restrict (chainPair h) (chainPair g)) c ⋙ F)) :
    ∃ F : A.Cell i j h p q g ⥤ B.Cell i j h p q g, Canon.IsCocontinuousLinear k F ∧
      Nonempty (φ.functor (chainPair h) (chainPair g) ⋙ boxFunctor
          (B.restrict (chainPair h) (chainPair g)) 0 1 zero_le_one 0 1 zero_le_one ≅
        boxFunctor (A.restrict (chainPair h) (chainPair g)) 0 1 zero_le_one 0 1 zero_le_one ⋙
          F) := by
  have e (c : DeltaN.Cell (pairShape 1 1)) :
      c = Fin.cons (0 : Fin 1) (Fin.cons (0 : Fin 1) finZeroElim) :=
    funext fun i => by fin_cases i <;> exact Subsingleton.elim (α := Fin 1) _ _
  obtain rfl := e c
  obtain rfl := e d
  obtain ⟨F, hF, e⟩ := H
  exact ⟨F, ⟨hF.1, hF.2.1, hF.2.2⟩, e⟩

/-- Every transformation that keeps the indices and is an equivalence at the grids with a constant
chain is written by a morphism of planes. -/
theorem exists_writeFunctor_obj_iso (ρ : PlaneReading A X.as) (ρ' : PlaneReading B Y.as)
    {σ : X ⟶ Y} (hσ : KeepsIndices σ)
    (h : ∀ s, (∃ i, ∀ a b, gridChain s i a = gridChain s i b) → (σ.app s).functor.IsEquivalence) :
    ∃ G : PlaneHom A B, Nonempty ((readFunctor ρ.trans).obj σ ≅ (writeFunctor ρ').obj G) := by
  have hρ : ∀ s, (ρ.trans.app s).IsEquivalence := ρ.isEquivalence_spine
  have hρ' : ∀ s, (ρ'.trans.app s).IsEquivalence := ρ'.isEquivalence_spine
  obtain ⟨φ, ⟨e⟩⟩ := CatTrans.exists_comp_iso ρ'.trans hρ' ((readFunctor ρ.trans).obj σ)
  have key {i j : Fin ((I 0).len + 1)} (hij : i ≤ j) {p q : Fin ((I 1).len + 1)} (hpq : p ≤ q) :
      ∃ F : A.Cell i j hij p q hpq ⥤ B.Cell i j hij p q hpq, Canon.IsCocontinuousLinear k F ∧
        Nonempty ((ofGridTrans φ).functor (chainPair hij) (chainPair hpq) ⋙ boxFunctor
            (B.restrict (chainPair hij) (chainPair hpq)) 0 1 zero_le_one 0 1 zero_le_one ≅
          boxFunctor (A.restrict (chainPair hij) (chainPair hpq)) 0 1 zero_le_one 0 1
            zero_le_one ⋙ F) := by
    let s : (NDelta.over.{u + 2} I) _⦋0⦌ := pairVertex (chainPair hij) (chainPair hpq)
    let i₀ : Fin (X.as.obj s).size := Fin.cast (ρ.size_eq s).symm (0 : Fin 1)
    let j₀ : Fin (Y.as.obj s).size := Fin.cast (ρ'.size_eq s).symm (0 : Fin 1)
    let c := unitBox (ρ.size_eq s) i₀
    let d := unitBox (ρ'.size_eq s) j₀
    have := ρ'.isEquivalence_cell s j₀
    have H := exists_onCells e hσ (i := i₀) (j := j₀) rfl
      (c := unitCell (S := gridShape s) (A.restrict (gridChain s 0) (gridChain s 1)) c)
      (a := ρ.cell s i₀) (ρ.isCocontinuousLinear_cell s i₀) rfl
      (d := unitCell (S := gridShape s) (B.restrict (gridChain s 0) (gridChain s 1)) d)
      (b := ρ'.cell s j₀) (ρ'.isCocontinuousLinear_cell s j₀) rfl
    exact exists_onBox hij hpq c d H
  have hc {Q : Type} [Preorder Q] (a : Q) (i j : Fin 2) :
      chainPair (le_refl a) i = chainPair (le_refl a) j := by
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨G, ⟨e'⟩⟩ := (ofGridTrans φ).exists_iso_ofHom key
    (fun i {p q} hpq => isEquivalence_app e
      (h (pairVertex (chainPair (le_refl i)) (chainPair hpq)) ⟨0, hc i⟩))
    fun {i j} hij p => isEquivalence_app e
      (h (pairVertex (chainPair hij) (chainPair (le_refl p))) ⟨1, hc p⟩)
  exact ⟨G, ⟨e.symm ≪≫ (CatTrans.postcomp ρ'.trans).mapIso
    ((ofGridTransIso φ).symm ≪≫ gridTransFunctor.mapIso e')⟩⟩

end PlaneReading

end PrTensor
