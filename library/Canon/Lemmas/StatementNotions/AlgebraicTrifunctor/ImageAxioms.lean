/-
The cells of the target of a trifunctor over the images of strings.
-/
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Axioms
import Canon.Lemmas.StatementNotions.SegalNerve.UnitCells

/-!
# The cells of the target of a trifunctor over the images of strings

If the cells of a trifunctor lie over a string at some ends, then they do so at all ends. If the
cells of the source lie over it as well, then those of the target do so, by the axioms (HTA1) and
(HTA2).

* `StatementNotions.AlgebraicTrifunctor.Comparison.assoc_of_ends`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.left_of_ends`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.right_of_ends`: the choice of the ends.
* `StatementNotions.AlgebraicTrifunctor.Comparison.pentagonatorOver`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.middleUnitOver`: the cells of the target.
-/

universe w v u x w' v' u' x'

noncomputable section

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicTrifunctor.Comparison

open SegalTricategory

variable {S : AlgebraicTricategory.{w, v, u, x}} {T : AlgebraicTricategory.{w', v', u', x'}}
  {obj : S.Obj → T.Obj} {F : ∀ a b, S.Hom a b ⥤ᵖ T.Hom (obj a) (obj b)} {χ : CompComparison F}
  {ι : UnitComparison F} {n : ℕ} {v : Fin (n + 1) → S.Obj}
  {σ : ArrowString S.associator S.leftUnitor S.rightUnitor v}
  {τ : ArrowString T.associator T.leftUnitor T.rightUnitor fun i => obj (v i)}
  (c : Comparison χ ι σ τ)

section Ends

variable {i j k l : Fin (n + 1)} {ij : i ≤ j} {jk : j ≤ k} {kl : k ≤ l} {A A' : S.Hom (v i) (v j)}
  {B B' : S.Hom (v j) (v k)} {C C' : S.Hom (v k) (v l)} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'}
  {p : A' ⟶ σ.arr i j ij} {q : B' ⟶ σ.arr j k jk} {r : C' ⟶ σ.arr k l kl} {x : A ⟶ σ.arr i j ij}
  {y : B ⟶ σ.arr j k jk} {z : C ⟶ σ.arr k l kl}

/-- The cells `ω` lie over a string at all ends if they do so at one. -/
theorem assoc_of_ends
    {ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d), AssocCell χ f g h}
    (hω : AssocNatural @ω) (n₁ : f ≫ p ≅ x) (n₂ : g ≫ q ≅ y) (n₃ : h ≫ r ≅ z)
    (H : TriangleComm (c.assocStart ij jk kl p q r) (c.assocEnd ij jk kl p q r) (ω A' B' C').hom) :
    TriangleComm (c.assocStart ij jk kl x y z) (c.assocEnd ij jk kl x y z) (ω A B C).hom := by
  have h₁ := (congrArg (TriangleComm (compTri (tensorTri (τ.χ (ij.trans jk) kl) (tensorTri
      (τ.χ ij jk) ((F _ _).mapTri n₁ (c.app ij)) ((F _ _).mapTri n₂ (c.app jk)))
        ((F _ _).mapTri n₃ (c.app kl))) _) (compTri _ ((F _ _).mapTri (tensorTri
          (σ.χ ij (jk.trans kl)) n₁ (tensorTri (σ.χ jk kl) n₂ n₃)) (c.app _)))) (hω f g h)).mp
    (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

/-- The cells `γ` lie over a string at all ends if they do so at one. -/
theorem left_of_ends {γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f} (hγ : LeftNatural @γ)
    (n₁ : f ≫ p ≅ x)
    (H : TriangleComm (leftTri T.leftUnitor (τ.γ ij) (c.img ij p)) (c.leftEnd ij p) (γ A').hom) :
    TriangleComm (leftTri T.leftUnitor (τ.γ ij) (c.img ij x)) (c.leftEnd ij x) (γ A).hom := by
  have h₁ := (congrArg (TriangleComm (compTri (tensorTri (τ.χ le_rfl ij) (unitTri (τ.ι i))
      ((F _ _).mapTri n₁ (c.app ij))) _) (compTri _ ((F _ _).mapTri n₁ (c.app ij)))) (hγ f)).mp
    (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

/-- The cells `δ` lie over a string at all ends if they do so at one. -/
theorem right_of_ends {δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f} (hδ : RightNatural @δ)
    (n₁ : f ≫ p ≅ x)
    (H : TriangleComm (c.rightStart ij p) (rightTri T.rightUnitor (τ.δ ij) (c.img ij p))
      (δ A').hom) :
    TriangleComm (c.rightStart ij x) (rightTri T.rightUnitor (τ.δ ij) (c.img ij x)) (δ A).hom := by
  have h₁ := (congrArg (TriangleComm (compTri (tensorTri (τ.χ ij le_rfl)
      ((F _ _).mapTri n₁ (c.app ij)) (unitTri (τ.ι j))) _) (compTri _ ((F _ _).mapTri n₁
        (c.app ij)))) (hδ f)).mp (over _ _ _)
  exact TriangleComm.of_whiskerRight (TriangleComm.of_comp_left h₁ (over _ _ _))

end Ends

variable {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) (lm : l ≤ m)
  {A : S.Hom (v i) (v j)} {B : S.Hom (v j) (v k)} {C : S.Hom (v k) (v l)} {D : S.Hom (v l) (v m)}
  (x : A ⟶ σ.arr i j ij) (y : B ⟶ σ.arr j k jk) (z : C ⟶ σ.arr k l kl) (w : D ⟶ σ.arr l m lm)
  {ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d), AssocCell χ f g h}
  (hω : c.AssocOver @ω)

include hω in
/-- If (HTA1) holds, the pentagonator of the target lies over the images of strings. -/
theorem pentagon_over (hσ : σ.PentagonatorOver S.pentagonator)
    (h : hta1Left ω A B C D = hta1Right ω A B C D) :
    TriangleComm (τ.leftPath ij jk kl lm (c.img ij x) (c.img jk y) (c.img kl z) (c.img lm w))
      (τ.rightPath ij jk kl lm (c.img ij x) (c.img jk y) (c.img kl z) (c.img lm w))
      (T.pentagonator ((F _ _).obj A) ((F _ _).obj B) ((F _ _).obj C) ((F _ _).obj D)).hom := by
  have h₁ := c.hta1Right_over ij jk kl lm x y z w hω hσ
  rw [← h, hta1Left] at h₁
  simp only [bicategoricalComp, BicategoricalCoherence.iso, ← Category.assoc,
    Category.comp_id] at h₁
  unfold AssocOver at hω
  exact TriangleComm.of_whiskerRight (m := compTri
      (tensorTri (τ.χ ij (jk.trans (kl.trans lm))) (λ_ (c.img ij x))
        (tensorTri (τ.χ jk (kl.trans lm)) (λ_ (c.img jk y)) (c.comp kl lm z w)))
      (compTri (tensorTri (τ.χ ij (jk.trans (kl.trans lm))) (λ_ (c.img ij x))
          (c.comp jk (kl.trans lm) y (σ.fold kl lm z w)))
        (c.comp ij (jk.trans (kl.trans lm)) x (σ.fold jk (kl.trans lm) y (σ.fold kl lm z w)))))
    (TriangleComm.of_comp_left (TriangleComm.of_comp h₁ (over _ _ _)) (over _ _ _))

include hω in
/-- If (HTA2) holds, the middle unit cells of the target lie over the images of strings. -/
theorem middle_over {γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f} (hγ : c.LeftOver @γ)
    {δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f} (hδ : c.RightOver @δ)
    (hσ : σ.MiddleUnitOver S.middleUnit) (h : hta2Left ω γ δ A B = hta2Right χ A B) :
    TriangleComm (τ.middleSource ij jk (c.img ij x) (c.img jk y))
      (τ.middleTarget ij jk (c.img ij x) (c.img jk y))
      (T.middleUnit ((F _ _).obj A) ((F _ _).obj B)).hom := by
  have h₁ := c.hta2Right_over ij jk x y hσ
  rw [← h, hta2Left, μFig] at h₁
  simp only [bicategoricalComp, BicategoricalCoherence.iso, ← Category.assoc,
    Category.comp_id] at h₁
  have hδ' := fun {i j : Fin (n + 1)} (ij : i ≤ j) {A : S.Hom (v i) (v j)} (x : A ⟶ σ.arr i j ij) =>
    c.δFig_over ij x hδ
  unfold AssocOver at hω
  unfold LeftOver at hγ
  have h₂ := TriangleComm.of_whiskerRight
    (n := compTri (tensorTri (τ.χ ij jk) (rInvTri T (τ.δ ij) (c.img ij x)) (λ_ (c.img jk y)))
      (compTri (τ.assoc ij le_rfl jk (c.img ij x) (τ.ι j) (c.img jk y))
        (tensorTri (τ.χ ij jk) (λ_ (c.img ij x))
          (leftTri T.leftUnitor (τ.γ jk) (c.img jk y)))))
    (n' := λ_ _) (m := c.comp ij jk x y)
    (TriangleComm.of_comp_left (TriangleComm.of_comp h₁ (over _ _ _)) (over _ _ _))
  exact TriangleComm.of_whiskerLeft (isEquivalence_compHom T.comp
      ⟨rApp T.rightUnitor ((F _ _).obj A), ⟨(rCounitIso T _).symm⟩, ⟨rUnitIso T _⟩⟩
      (IsEquivalence.id ((F _ _).obj B)))
    (TriangleComm.of_comp (n' := compTri _ (τ.middleTarget ij jk (c.img ij x) (c.img jk y))) h₂
      (over _ _ _))

variable (hc : ∀ {i j : Fin (n + 1)} (ij : i ≤ j), Bicategory.IsEquivalence (c.app ij))

/-- The end of the image of an identity is an equivalence. -/
theorem isEquivalence_img_id (h : Bicategory.IsEquivalence (c.app ij)) :
    Bicategory.IsEquivalence (c.img ij (𝟙 (σ.arr i j ij))) :=
  c.isEquivalence_img ij (.id _) h

include hc hω in
/-- The pentagonator of the target lies over the image of a string. -/
theorem pentagonatorOver (hσ : σ.PentagonatorOver S.pentagonator) (h : HTA1 @ω) :
    τ.PentagonatorOver T.pentagonator :=
  fun ij jk kl lm _ _ _ _ x y z w => Pentagon.of_isEquivalence (c.isEquivalence_img_id ij (hc ij))
    (c.isEquivalence_img_id jk (hc jk)) (c.isEquivalence_img_id kl (hc kl))
    (c.isEquivalence_img_id lm (hc lm)) (c.pentagon_over ij jk kl lm (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) hω hσ
      (h _ _ _ _)) x y z w

include hc hω in
/-- The middle unit cells of the target lie over the image of a string. -/
theorem middleUnitOver {γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f}
    (hγ : c.LeftOver @γ) {δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f}
    (hδ : c.RightOver @δ) (hσ : σ.MiddleUnitOver S.middleUnit) (h : HTA2 @ω @γ @δ) :
    τ.MiddleUnitOver T.middleUnit :=
  fun ij jk _ _ x y => MiddleOver.of_isEquivalence (c.isEquivalence_img_id ij (hc ij))
    (c.isEquivalence_img_id jk (hc jk)) (c.middle_over ij jk (𝟙 _) (𝟙 _) hω hγ hδ hσ (h _ _)) x y

end StatementNotions.AlgebraicTrifunctor.Comparison
