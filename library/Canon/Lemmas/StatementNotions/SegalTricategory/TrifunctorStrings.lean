/-
The strings of arrows of a trifunctor.
-/
import Canon.Lemmas.Bicategory.TriangleCancel
import Canon.Lemmas.StatementNotions.SegalTricategory.Algebraic
import Canon.Lemmas.StatementNotions.SegalTricategory.StringAxioms
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction

/-!
# The strings of arrows of a trifunctor

A trifunctor sends a string of its source to a string of arrows of the target. The two axioms of a
trifunctor say that the pentagonator and the middle unit cells of the target lie over these strings.

* `StatementNotions.Trifunctor.string`: the strings of arrows.
* `StatementNotions.Trifunctor.pentagonatorOver`, `StatementNotions.Trifunctor.middleUnitOver`: the
  cells of the target lie over them.
-/

universe w v u u₀ w' v' u' uO

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

namespace ArrowString

open Trifunctor

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}
  (S : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor v) {i j k l m : Fin (n + 1)}
  (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)

/-- The axiom (HTA1) at a string of four arrows says that the pentagonator lies over it. -/
theorem pentagonator_over_id
    (h : hta1Left (S.ω ij jk kl) (S.ω ij (jk.trans kl) lm) (S.ω jk kl lm) =
      hta1Right (S.ω ij jk (kl.trans lm)) (S.ω (ij.trans jk) kl lm) (Iso.refl _)) :
    TriangleComm (S.leftPath ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _))
      (S.rightPath ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _))
      (𝒯.pentagonator (S.arr i j ij) (S.arr j k jk) (S.arr k l kl) (S.arr l m lm)).hom := by
  have h₁ : TriangleComm (y := 𝟙 _) (compTri (S.rightPath ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _))
      (compTri (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (λ_ (𝟙 _))
          (tensorTri (S.χ jk (kl.trans lm)) (λ_ (𝟙 _)) (compositeTri (S.χ kl lm))))
        (compTri (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (λ_ (𝟙 _))
          (compositeTri (S.χ jk (kl.trans lm))))
        (compositeTri (S.χ ij (jk.trans (kl.trans lm)))))))
      (compTri (compTri (tensorTri (S.χ (ij.trans (jk.trans kl)) lm)
          (tensorTri (S.χ (ij.trans jk) kl) (compositeTri (S.χ ij jk)) (λ_ (𝟙 _))) (λ_ (𝟙 _)))
        (tensorTri (S.χ (ij.trans (jk.trans kl)) lm) (compositeTri (S.χ (ij.trans jk) kl))
          (λ_ (𝟙 _)))) (compositeTri (S.χ (ij.trans (jk.trans kl)) lm)))
      (hta1Right (S.ω ij jk (kl.trans lm)) (S.ω (ij.trans jk) kl lm) (Iso.refl _)) := by
    unfold hta1Right
    exact lies_over _ _ _
  rw [← h] at h₁
  refine TriangleComm.inv (t := (𝒯.pentagonator _ _ _ _).symm) (TriangleComm.of_whiskerRight
    (TriangleComm.of_comp h₁ ?_))
  exact lies_over _ _ _

variable {A : 𝒯.Hom (v i) (v j)} {B : 𝒯.Hom (v j) (v k)} {C : 𝒯.Hom (v k) (v l)}
  {D : 𝒯.Hom (v l) (v m)} (x : A ⟶ S.arr i j ij) (y : B ⟶ S.arr j k jk) (z : C ⟶ S.arr k l kl)
  (w : D ⟶ S.arr l m lm)

/-- If the axiom (HTA1) holds at a string of four arrows, the pentagonator lies over it. -/
theorem pentagonator_over
    (h : hta1Left (S.ω ij jk kl) (S.ω ij (jk.trans kl) lm) (S.ω jk kl lm) =
      hta1Right (S.ω ij jk (kl.trans lm)) (S.ω (ij.trans jk) kl lm) (Iso.refl _)) :
    TriangleComm (S.leftPath ij jk kl lm x y z w) (S.rightPath ij jk kl lm x y z w)
      (𝒯.pentagonator A B C D).hom := by
  have hπ := S.pentagonator_over_id ij jk kl lm h
  have h₁ : TriangleComm (compTri (tensorTri (S.χ (ij.trans (jk.trans kl)) lm)
        (tensorTri (S.χ (ij.trans jk) kl) (tensorTri (S.χ ij jk) (ρ_ x) (ρ_ y)) (ρ_ z)) (ρ_ w))
          (S.leftPath ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)))
      (compTri (S.rightPath ij jk kl lm x y z w) (tensorTri (S.χ ij (jk.trans (kl.trans lm))) (ρ_ x)
        (tensorTri (S.χ jk (kl.trans lm)) (ρ_ y) (tensorTri (S.χ kl lm) (ρ_ z) (ρ_ w)))))
      (compHom 𝒯.comp (compHom 𝒯.comp (compHom 𝒯.comp x y) z) w ◁ (𝒯.pentagonator _ _ _ _).hom ≫
        (pasteNat (assocNat 𝒯.associator (compHom 𝒯.comp x y) z w)
          (assocNat 𝒯.associator x y (compHom 𝒯.comp z w))).hom) :=
    lies_over _ _ _
  rw [𝒯.pentagonator_naturality] at h₁
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (lies_over _ _ _))

/-- The axiom (HTA2) at a string of two arrows says that the middle unit cell lies over it. -/
theorem middleUnit_over_id
    (h : hta2Left (S.χ ij jk) (S.γ jk) = hta2Right (S.ω ij le_rfl jk) (S.δ ij) (Iso.refl _)) :
    TriangleComm (compTri (S.assoc ij le_rfl jk (𝟙 _) (S.ι j) (𝟙 _))
        (tensorTri (S.χ ij jk) (λ_ (𝟙 _)) (leftTri 𝒯.leftUnitor (S.γ jk) (𝟙 _))))
      (tensorTri (S.χ ij jk) (rightTri 𝒯.rightUnitor (S.δ ij) (𝟙 _)) (λ_ (𝟙 _)))
      (𝒯.middleUnit (S.arr i j ij) (S.arr j k jk)).hom := by
  have h₁ : TriangleComm (y := 𝟙 _) (compTri (S.assoc ij le_rfl jk (𝟙 _) (S.ι j) (𝟙 _))
      (compTri (compTri (tensorTri (S.χ ij jk) (λ_ (𝟙 _)) (tensorTri (S.χ le_rfl jk) (ρ_ (S.ι j))
          (λ_ (𝟙 _)))) (tensorTri (S.χ ij jk) (λ_ (𝟙 _)) (compositeTri (S.χ le_rfl jk))))
        (compositeTri (S.χ ij jk))))
      (compTri (tensorTri (S.χ ij jk) (rightTri 𝒯.rightUnitor (S.δ ij) (𝟙 _)) (λ_ (𝟙 _)))
        (compositeTri (S.χ ij jk)))
      (hta2Right (S.ω ij le_rfl jk) (S.δ ij) (Iso.refl _)) := by
    unfold hta2Right
    exact lies_over _ _ _
  rw [← h] at h₁
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left
    (TriangleComm.of_comp_left h₁ (lies_over _ _ _)) (lies_over _ _ _))

/-- If the axiom (HTA2) holds at a string of two arrows, the middle unit cell lies over it. -/
theorem middleUnit_over
    (h : hta2Left (S.χ ij jk) (S.γ jk) = hta2Right (S.ω ij le_rfl jk) (S.δ ij) (Iso.refl _)) :
    TriangleComm (S.middleSource ij jk x y) (S.middleTarget ij jk x y) (𝒯.middleUnit A B).hom := by
  have hμ := S.middleUnit_over_id ij jk h
  have h₁ : TriangleComm (compTri (tensorTri (S.χ ij jk) (tensorTri (S.χ ij le_rfl)
        (ρ_ x) (unitTri (S.ι j))) (ρ_ y)) (S.middleSource ij jk (𝟙 _) (𝟙 _)))
      (compTri (S.middleTarget ij jk x y) (tensorTri (S.χ ij jk) (ρ_ x) (ρ_ y)))
      (compHom 𝒯.comp (compHom 𝒯.comp x (idHom 𝒯.id (v j))) y ◁ (𝒯.middleUnit _ _).hom ≫
        (compNat 𝒯.comp (rNat 𝒯.rightUnitor x) (idNat y)).hom) :=
    lies_over _ _ _
  rw [𝒯.middleUnit_naturality] at h₁
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (lies_over _ _ _))

end ArrowString

end StatementNotions.SegalTricategory

namespace StatementNotions.Trifunctor

open Opposite CobordismLurie SegalTricategory

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w', v', u'}}
  {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} (T : Trifunctor D 𝒯) (s : LabelledSimplex O)
  (τ : D.obj (op s))

/-- The string of arrows of the target that a trifunctor assigns to a string of the source. -/
def string : ArrowString 𝒯.associator 𝒯.leftUnitor 𝒯.rightUnitor (T.obj ∘ s.vert) where
  arr _ _ ij := (T.hom s ij).obj τ
  χ ij jk := (T.χ s ij jk).hom.app τ
  isEquivalence_χ ij jk := isEquivalence_hom_app (T.χ s ij jk) τ
  ι i := (T.ι s i).hom.app τ
  isEquivalence_ι i := isEquivalence_hom_app (T.ι s i) τ
  ω ij jk kl := T.ω s ij jk kl τ
  γ ij := T.γ s ij τ
  δ ij := T.δ s ij τ

/-- The pentagonator of the target lies over the strings of a trifunctor. -/
theorem pentagonatorOver : (T.string s τ).PentagonatorOver 𝒯.pentagonator :=
  fun ij jk kl lm _ _ _ _ x y z w => (T.string s τ).pentagonator_over ij jk kl lm x y z w
    (hta1_iff_forall.1 T.hta1 s ij jk kl lm τ)

/-- The middle unit cells of the target lie over the strings of a trifunctor. -/
theorem middleUnitOver : (T.string s τ).MiddleUnitOver 𝒯.middleUnit :=
  fun ij jk _ _ x y => (T.string s τ).middleUnit_over ij jk x y (hta2_iff_forall.1 T.hta2 s ij jk τ)

end StatementNotions.Trifunctor
