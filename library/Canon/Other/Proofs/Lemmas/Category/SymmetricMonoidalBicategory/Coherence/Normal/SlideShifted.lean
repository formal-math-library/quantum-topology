import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowMoves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ShiftedPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ShiftedSlide

/-!
# The slide of an exchange past a layer is robust

Both sides of the slide are paths with at most one elbow, named by shifted layers that are equal
along its cell. Hence the slide is compatible with reduction with any letters in front.

## Main results

* `PairNormal.isRobust_slide`: the slide past an exchange or elbow layer is robust.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A conjugate of a square along cells on its sides. -/
theorem slide_conj {B : Type u} [Bicategory.{w, v} B] {p₀ p t t' : B} {S₀ : p ⟶ p₀}
    {S₃ : t ⟶ t'} {X Y Y₁ Z : p ⟶ t} {X' Y' Y₁' Z' : p₀ ⟶ t'} {Z₁ : p₀ ⟶ t'}
    {W' W : p ⟶ t'} (P : S₀ ≫ Z' ≅ W') (Q : Z ≫ S₃ ≅ W) (A : Z' ≫ 𝟙 t' ≅ Z₁) (u' : X' ≅ Y')
    (k' : Y' ≅ Y₁') (l' : Y₁' ≅ Z') (u : X ≅ Y) (k : Y ≅ Y₁) (l : Y₁ ≅ Z)
    (σ : S₀ ≫ Y' ≅ Y ≫ S₃) (σ' : S₀ ≫ X' ≅ X ≫ S₃)
    (h : S₀ ◁ u'.hom ≫ σ.hom = σ'.hom ≫ u.hom ▷ S₃) :
    (P.symm ≪≫ whiskerRightIso (Iso.refl S₀) Z' ≪≫ whiskerLeftIso S₀ (((ρ_ Z').symm ≪≫ A) ≪≫
        A.symm ≪≫ whiskerRightIso ((u' ≪≫ k') ≪≫ l').symm (𝟙 t') ≪≫
          whiskerLeftIso X' (Iso.refl (𝟙 t')))).symm ≪≫
      (P.symm ≪≫ whiskerLeftIso S₀ (l'.symm ≪≫ k'.symm) ≪≫ σ ≪≫
        whiskerRightIso (k ≪≫ l) S₃ ≪≫ Q) ≪≫
      (Q.symm ≪≫ whiskerRightIso ((u ≪≫ k) ≪≫ l).symm S₃ ≪≫ whiskerLeftIso X (ρ_ S₃).symm) =
      whiskerLeftIso S₀ (ρ_ X') ≪≫ σ' ≪≫ whiskerLeftIso X (ρ_ S₃).symm := by
  ext
  simp [reassoc_of% h]

variable {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)} {L L' : List O}
variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- The slide of an exchange past any layer is compatible with reduction under letters in front. -/
theorem PairNormal.isRobust_slide (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hev : SlideTwiceEv obj e) (hcoev : SlideTwiceCoev obj c) (x y : O)
    (f : Layer (ElbowLayer a b) L L') :
    PairNormal.IsRobust φ ((Move.slide x y f).eval obj (ElbowLayer.eval obj e c)) := by
  have hp := IsShiftedPath.cons (IsExchangeLayer.swap (obj := obj) (e := e) (c := c) x y L)
    ((IsShiftedPath.layer (obj := obj) (e := e) (c := c) (Layer.cons y (Layer.cons x f))
      (IsExchangePath.nil _)).move
      (ShiftedEq.appendId ((f.shifted.cons x).cons y)))
  have hq := IsShiftedPath.layer (obj := obj) (e := e) (c := c) (Layer.cons x (Layer.cons y f))
    (isExchangePath_path (.swap x y L'))
  convert isRobust_of_shiftedEq H hφ hab hp hq (ShiftedEq.slide hev hcoev x y f.shifted) using 1
  have hn := swapHeadNat_natural (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj y))) (f.shiftedIso obj e c).hom
  simp only [Layer.shiftedIso, tensorIso_refl_trans, Move.eval, SwapWord.pathIso]
  refine (slide_conj _ _ _ _ _ _ _ _ _ _ _ ?_).symm
  simp only [BicatSquare.IsNatural] at hn
  dsimp only [Iso.symm_hom]
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact hn.symm

end Canon.SymmetricMonoidalBicategoryData
