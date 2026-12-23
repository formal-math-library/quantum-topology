/-
The dot of a circle slides through a strand.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.ElementaryRelations
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.TransformMoves
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.AdjointTransforms

/-!
# The dot of a circle slides through a strand

Let natural morphisms be carried by the transforms of the crossings, as dots are.  A circle at `i`
beside a strand and the circle at `i + 1` on the other side of it differ by the pitchforks at the
two ends and by crossings, which the second move of Reidemeister cancels.  So the dots of the two
circles, pushed through their cups, are isomorphic arrows.  No scalar and no triangle is needed.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_bubbleArrow_slide`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The transforms of inverse crossings undo each other on arrows of bounded coherent objects. -/
theorem nonempty_crossingTransform_inverse {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)
    (i : Fin (n + 1)) (x y o : Bool) (f : Arrow (DerivedCategory (chartDiagram hn₂ 2 w).Modules))
    (hl : isBoundedCoherent _ f.left) (hr : isBoundedCoherent _ f.right) :
    Nonempty ((kernelTransform w (crossingKernel w hn₂ (crossingType x y o) i)).mapArrow.obj
        ((kernelTransform w (crossingKernel w hn₂ (crossingType y x (!o)) i)).mapArrow.obj f) ≅
      f) := by
  let _ := wordOrder (n + 2)
  obtain ⟨e⟩ := nonempty_crossingKernel_reidemeisterTwo hn hn₂ i x y o
  let u : (isBoundedCoherent (chartDiagram hn₂ 2 w)).ι ⋙
      (kernelTransform w (crossingKernel w hn₂ (crossingType y x (!o)) i) ⋙
        kernelTransform w (crossingKernel w hn₂ (crossingType x y o) i)) ≅
      (isBoundedCoherent (chartDiagram hn₂ 2 w)).ι :=
    (kernelTransformCompIso w _ _).symm ≪≫
      Functor.isoWhiskerLeft _ ((fourierMukai _ _).mapIso e) ≪≫
      fourierMukaiDiagonalSheafIso hn₂ 2 w
  exact ⟨((Functor.mapArrowFunctor _ _).mapIso u).app
    (Arrow.mk ((isBoundedCoherent _).homMk (X := ⟨_, hl⟩) (Y := ⟨_, hr⟩) f.hom))⟩

variable {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) {i : ℕ} (hi : i < n)
  {S : DerivedCategory (chartDiagram hn₂ 2 w).Modules ⥤
    DerivedCategory (chartDiagram hn₂ 2 w).Modules}
  (θ : ℕ → (𝟭 (DerivedCategory (chartDiagram hn₂ 2 w).Modules) ⟶ S))
  (hS : ∀ A, isBoundedCoherent _ A → isBoundedCoherent _ (S.obj A))
  {X : DerivedCategory (chartDiagram hn 2 w).Modules} (hX : isBoundedCoherent _ X)

include hi hS hX in
/-- **The dot of a circle slides through a strand**, for dots carried by the crossings. -/
theorem nonempty_bubbleArrow_slide
    (h : ∀ A, isBoundedCoherent _ A →
      Nonempty ((kernelTransform w (crossingKernel w hn₂ (crossingType false false false)
          ⟨i + 1, by omega⟩)).mapArrow.obj (Arrow.mk ((θ i).app A)) ≅
        Arrow.mk ((θ i).app ((kernelTransform w (crossingKernel w hn₂
          (crossingType false false false) ⟨i + 1, by omega⟩)).obj A))) ∧
      Nonempty ((kernelTransform w (crossingKernel w hn₂ (crossingType true false true)
          ⟨i, by omega⟩)).mapArrow.obj (Arrow.mk ((θ (i + 1)).app A)) ≅
        Arrow.mk ((θ i).app ((kernelTransform w (crossingKernel w hn₂
          (crossingType true false true) ⟨i, by omega⟩)).obj A)))) :
    Nonempty
      ((cupTransform w hn₂ hn ⟨i, by omega⟩).mapArrow.obj
          (Arrow.mk ((θ i).app ((capTransform w hn hn₂ ⟨i, by omega⟩).obj X))) ≅
        (cupTransform w hn₂ hn ⟨i + 1, by omega⟩).mapArrow.obj
          (Arrow.mk ((θ (i + 1)).app ((capTransform w hn hn₂ ⟨i + 1, by omega⟩).obj X)))) := by
  let p : Fin (n + 1) := ⟨i, by omega⟩
  let q : Fin (n + 1) := ⟨i + 1, by omega⟩
  let T (l : Fin 4) (j : Fin (n + 1)) := kernelTransform w (crossingKernel w hn₂ l j)
  let U := cupTransform w hn₂ hn
  let A := (capTransform w hn hn₂ p).obj X
  let B := (capTransform w hn hn₂ q).obj X
  let f := Arrow.mk ((θ i).app A)
  let g := Arrow.mk ((θ (i + 1)).app B)
  have hA : isBoundedCoherent _ A := isBoundedCoherent_capTransform w hn hn₂ p hX
  have hB : isBoundedCoherent _ B := isBoundedCoherent_capTransform w hn hn₂ q hX
  obtain ⟨fork⟩ := nonempty_kernelTransform_comp_iso w
    (nonempty_crossingKernel_pitchfork (w := w) hi hn hn₂ false false false).1
  obtain ⟨forkCup⟩ := nonempty_kernelTransform_comp_iso w
    (nonempty_crossingKernel_pitchfork (w := w) hi hn hn₂ false true false).2
  obtain ⟨cf⟩ := (h A hA).1
  obtain ⟨cg⟩ := (h B hB).2
  obtain ⟨vf⟩ := nonempty_crossingTransform_inverse w hn hn₂ q false false true f hA (hS A hA)
  obtain ⟨vg⟩ := nonempty_crossingTransform_inverse w hn hn₂ p false true false g hB (hS B hB)
  -- the crossing at `i + 1` on the circle at `i` is that at `i` on the circle at `i + 1`
  let e : (T (crossingType false false false) q).obj A ≅
      (T (crossingType true false true) p).obj B :=
    fork.app X
  let m : (T (crossingType false false false) q).mapArrow.obj f ≅
      (T (crossingType true false true) p).mapArrow.obj g :=
    cf ≪≫ Arrow.isoMk' ((θ i).app _) ((θ i).app _) e (S.mapIso e) ((θ i).naturality e.hom) ≪≫
      cg.symm
  exact ⟨((U p).mapArrow.mapIso vf).symm ≪≫
    (((Functor.mapArrowFunctor _ _).mapIso forkCup).app
      ((T (crossingType false false false) q).mapArrow.obj f)).symm ≪≫
    (U q).mapArrow.mapIso ((T (crossingType false true false) p).mapArrow.mapIso m ≪≫ vg)⟩

end KernelCalculus.CautisKamnitzer

end
