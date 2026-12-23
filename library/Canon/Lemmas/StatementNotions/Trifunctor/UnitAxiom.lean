/-
The axioms of a trifunctor at single strings of arrows.
-/
import Canon.StatementNotions.Trifunctor

/-!
# The axioms of a trifunctor at single strings

* `StatementNotions.Trifunctor.hta1_iff_forall`, `StatementNotions.Trifunctor.hta2_iff_forall`: the
  axioms (HTA1) and (HTA2) as equations of pastings for each string, without the images of the
  pentagonator and the middle unit cell of the source, which are identities.
-/

universe w v u w' v' u' u₀ uO

open CategoryTheory Bicategory Opposite CobordismLurie AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.Trifunctor

theorem mapAut_refl {A : Type*} [Bicategory A] {B : Type*} [Bicategory B] (F : A ⥤ᵖ B) (x : A) :
    mapAut F (Iso.refl (𝟙 x)) = Iso.refl _ := by
  ext
  change (F.mapId x).inv ≫ F.map₂ (𝟙 (𝟙 x)) ≫ (F.mapId x).hom = 𝟙 _
  simp

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} {O : Type uO}
  {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}} {hD : IsSegal D} {obj : O → 𝒯.Obj}
  {hom : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (_ : i ≤ j),
    D.obj (op s) ⥤ᵖ 𝒯.Hom (obj (s.vert i)) (obj (s.vert j))}
  {χ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
    Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk))}
  {ι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
    Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i))}
  {ω : ∀ (s : LabelledSimplex O) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) (τ : D.obj (op s)), AssocCell ((χ s ij jk).hom.app τ)
      ((χ s (ij.trans jk) kl).hom.app τ) ((χ s jk kl).hom.app τ)
      ((χ s ij (jk.trans kl)).hom.app τ)}
  {γ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
    LeftCell ((ι s i).hom.app τ) ((χ s (le_refl i) ij).hom.app τ)}
  {δ : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
    RightCell ((ι s j).hom.app τ) ((χ s ij (le_refl j)).hom.app τ)}

theorem hta1_iff_forall : HTA1 hD hom χ ω ↔
    ∀ (s : LabelledSimplex O) {i j k l m : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
      (lm : l ≤ m) (τ : D.obj (op s)),
      hta1Left (ω s ij jk kl τ) (ω s ij (jk.trans kl) lm τ) (ω s jk kl lm τ) =
        hta1Right (ω s ij jk (kl.trans lm) τ) (ω s (ij.trans jk) kl lm τ) (Iso.refl _) := by
  simp only [HTA1, mapAut_refl]

theorem hta2_iff_forall : HTA2 hD hom χ ι ω γ δ ↔
    ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (τ : D.obj (op s)), hta2Left ((χ s ij jk).hom.app τ) (γ s jk τ) =
        hta2Right (ω s ij (le_refl j) jk τ) (δ s ij τ) (Iso.refl _) := by
  simp only [HTA2, mapAut_refl]

end StatementNotions.Trifunctor
