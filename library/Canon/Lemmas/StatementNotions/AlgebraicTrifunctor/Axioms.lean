/-
The axioms of a trifunctor from strings of arrows.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.StatementNotions.AlgebraicTrifunctor.Comparison

/-!
# The axioms of a trifunctor from strings of arrows

Let the cells `ω`, `γ` and `δ` lie over strings of arrows. Then they satisfy the axioms of a
trifunctor.

* `StatementNotions.AlgebraicTrifunctor.Comparison.assoc_naturality`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.left_naturality`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.right_naturality`: the cells are modifications.
* `StatementNotions.AlgebraicTrifunctor.Comparison.hta1Left_over`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.hta1Right_over`: the sides of (HTA1).
* `StatementNotions.AlgebraicTrifunctor.Comparison.hta2Left_over`,
  `StatementNotions.AlgebraicTrifunctor.Comparison.hta2Right_over`: the sides of (HTA2).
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
  (c : Comparison χ ι σ τ) {i j k l m : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
  (lm : l ≤ m)

/-- The end of the image of an equivalence is an equivalence. -/
theorem isEquivalence_img {A : S.Hom (v i) (v j)} {x : A ⟶ σ.arr i j ij}
    (hx : Bicategory.IsEquivalence x) (hc : Bicategory.IsEquivalence (c.app ij)) :
    Bicategory.IsEquivalence (c.img ij x) :=
  (SymBicatGeneral.isEquivalence_pseudofunctor_map (F (v i) (v j)) hx).comp hc

section Naturality

variable {A A' : S.Hom (v i) (v j)} {B B' : S.Hom (v j) (v k)} {C C' : S.Hom (v k) (v l)}
  {x : A' ⟶ σ.arr i j ij} {y : B' ⟶ σ.arr j k jk} {z : C' ⟶ σ.arr k l kl}
  (hc : ∀ {i j : Fin (n + 1)} (ij : i ≤ j), Bicategory.IsEquivalence (c.app ij))
  (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y)
  (hz : Bicategory.IsEquivalence z)

include hc hx hy hz in
/-- The cells `ω` form a modification. -/
theorem assoc_naturality
    {ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d), AssocCell χ f g h}
    (hω : c.AssocOver @ω) (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    compHom T.comp (compHom T.comp ((F _ _).map f) ((F _ _).map g)) ((F _ _).map h) ◁
          (ω A' B' C').hom ≫
        (pasteNat (assocNat T.associator ((F _ _).map f) ((F _ _).map g) ((F _ _).map h))
          (pasteNat (compNat T.comp (idNat ((F _ _).map f)) (χNat χ g h))
            (χNat χ f (compHom S.comp g h)))).hom =
      (pasteNat (compNat T.comp (χNat χ f g) (idNat ((F _ _).map h)))
          (pasteNat (χNat χ (compHom S.comp f g) h)
            ((F _ _).mapSquare (assocNat S.associator f g h)))).hom ≫
        (ω A B C).hom ▷ (F _ _).map (compHom S.comp f (compHom S.comp g h)) := by
  unfold AssocOver at hω
  exact TriangleComm.unique (n := compTri (tensorTri (τ.χ (ij.trans jk) kl) (tensorTri (τ.χ ij jk)
      ((F _ _).mapTri (Iso.refl (f ≫ x)) (c.app ij)) ((F _ _).mapTri (Iso.refl (g ≫ y)) (c.app jk)))
        ((F _ _).mapTri (Iso.refl (h ≫ z)) (c.app kl))) (c.assocStart ij jk kl x y z))
    (n' := compTri (c.assocEnd ij jk kl (f ≫ x) (g ≫ y) (h ≫ z)) ((F _ _).mapTri
      (tensorTri (σ.χ ij (jk.trans kl)) (Iso.refl (f ≫ x)) (tensorTri (σ.χ jk kl)
        (Iso.refl (g ≫ y)) (Iso.refl (h ≫ z)))) (c.app _)))
    (c.isEquivalence_img _ (σ.isEquivalence_fold _ _ hx (σ.isEquivalence_fold _ _ hy hz)) (hc _))
    (over _ _ _) (over _ _ _)

include hc hx in
/-- The cells `γ` form a modification. -/
theorem left_naturality {γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f} (hγ : c.LeftOver @γ)
    (f : A ⟶ A') :
    compHom T.comp (idHom T.id (obj (v i))) ((F _ _).map f) ◁ (γ A').hom ≫
        (pasteNat (compNat T.comp (ιNat ι (v i)) (idNat ((F _ _).map f)))
          (pasteNat (χNat χ (idHom S.id (v i)) f) ((F _ _).mapSquare (lNat S.leftUnitor f)))).hom =
      (lNat T.leftUnitor ((F _ _).map f)).hom ≫ (γ A).hom ▷ (F _ _).map f := by
  unfold LeftOver at hγ
  exact TriangleComm.unique (n := compTri (tensorTri (τ.χ le_rfl ij) (unitTri (τ.ι i))
      ((F _ _).mapTri (Iso.refl (f ≫ x)) (c.app ij))) (leftTri T.leftUnitor (τ.γ ij) (c.img ij x)))
    (n' := compTri (c.leftEnd ij (f ≫ x)) ((F _ _).mapTri (Iso.refl (f ≫ x)) (c.app ij)))
    (c.isEquivalence_img _ hx (hc _)) (over _ _ _) (over _ _ _)

include hc hx in
/-- The cells `δ` form a modification. -/
theorem right_naturality {δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f}
    (hδ : c.RightOver @δ) (f : A ⟶ A') :
    compHom T.comp ((F _ _).map f) (idHom T.id (obj (v j))) ◁ (δ A').hom ≫
        (rNat T.rightUnitor ((F _ _).map f)).hom =
      (pasteNat (compNat T.comp (idNat ((F _ _).map f)) (ιNat ι (v j)))
          (pasteNat (χNat χ f (idHom S.id (v j))) ((F _ _).mapSquare (rNat S.rightUnitor f)))).hom ≫
        (δ A).hom ▷ (F _ _).map f := by
  unfold RightOver at hδ
  exact TriangleComm.unique (n := compTri (tensorTri (τ.χ ij le_rfl)
      ((F _ _).mapTri (Iso.refl (f ≫ x)) (c.app ij)) (unitTri (τ.ι j))) (c.rightStart ij x))
    (n' := compTri (rightTri T.rightUnitor (τ.δ ij) (c.img ij (f ≫ x)))
      ((F _ _).mapTri (Iso.refl (f ≫ x)) (c.app ij)))
    (c.isEquivalence_img _ hx (hc _)) (over _ _ _) (over _ _ _)

end Naturality

section Axioms

variable {A : S.Hom (v i) (v j)} {B : S.Hom (v j) (v k)} {C : S.Hom (v k) (v l)}
  {D : S.Hom (v l) (v m)} (x : A ⟶ σ.arr i j ij) (y : B ⟶ σ.arr j k jk) (z : C ⟶ σ.arr k l kl)
  (w : D ⟶ σ.arr l m lm)
  {ω : ∀ {a b c d : S.Obj} (f : S.Hom a b) (g : S.Hom b c) (h : S.Hom c d), AssocCell χ f g h}
  (hω : c.AssocOver @ω)

/-- The triangle of the path at which the sides of (HTA1) start. -/
abbrev startTri :=
  compTri (tensorTri (τ.χ (ij.trans (jk.trans kl)) lm) (tensorTri (τ.χ (ij.trans jk) kl)
      (c.comp ij jk x y) (λ_ (c.img kl z))) (λ_ (c.img lm w)))
    (compTri (tensorTri (τ.χ (ij.trans (jk.trans kl)) lm)
      (c.comp (ij.trans jk) kl (σ.fold ij jk x y) z) (λ_ (c.img lm w)))
    (compTri (c.comp (ij.trans (jk.trans kl)) lm (σ.fold (ij.trans jk) kl (σ.fold ij jk x y) z) w)
    (compTri ((F _ _).mapTri (tensorTri (σ.χ (ij.trans (jk.trans kl)) lm) (σ.assoc ij jk kl x y z)
      (λ_ w)) (c.app (ij.trans (jk.trans (kl.trans lm)))))
    (compTri ((F _ _).mapTri (σ.assoc ij (jk.trans kl) lm x (σ.fold jk kl y z) w)
      (c.app (ij.trans (jk.trans (kl.trans lm)))))
      ((F _ _).mapTri (tensorTri (σ.χ ij (jk.trans (kl.trans lm))) (λ_ x) (σ.assoc jk kl lm y z w))
        (c.app (ij.trans (jk.trans (kl.trans lm)))))))))

/-- The triangle of the path at which the sides of (HTA1) end. -/
abbrev endTri :=
  compTri (τ.assoc (ij.trans jk) kl lm (τ.fold ij jk (c.img ij x) (c.img jk y)) (c.img kl z)
      (c.img lm w))
    (compTri (τ.assoc ij jk (kl.trans lm) (c.img ij x) (c.img jk y)
      (τ.fold kl lm (c.img kl z) (c.img lm w)))
    (compTri (tensorTri (τ.χ ij (jk.trans (kl.trans lm))) (λ_ (c.img ij x))
      (tensorTri (τ.χ jk (kl.trans lm)) (λ_ (c.img jk y)) (c.comp kl lm z w)))
    (compTri (tensorTri (τ.χ ij (jk.trans (kl.trans lm))) (λ_ (c.img ij x))
      (c.comp jk (kl.trans lm) y (σ.fold kl lm z w)))
      (c.comp ij (jk.trans (kl.trans lm)) x (σ.fold jk (kl.trans lm) y (σ.fold kl lm z w))))))

include hω in
/-- One side of (HTA1) lies over a string. -/
theorem hta1Left_over (hτ : τ.PentagonatorOver T.pentagonator) :
    TriangleComm (c.startTri ij jk kl lm x y z w) (c.endTri ij jk kl lm x y z w)
      (hta1Left ω A B C D) := by
  unfold AssocOver at hω
  unfold ArrowString.PentagonatorOver at hτ
  unfold hta1Left
  exact over _ _ _

include hω in
/-- The other side of (HTA1) lies over a string. -/
theorem hta1Right_over (hσ : σ.PentagonatorOver S.pentagonator) :
    TriangleComm (c.startTri ij jk kl lm x y z w) (c.endTri ij jk kl lm x y z w)
      (hta1Right ω A B C D) := by
  unfold AssocOver at hω
  unfold ArrowString.PentagonatorOver at hσ
  unfold hta1Right
  exact over _ _ _

/-- The triangle of the path at which the sides of (HTA2) start. -/
abbrev unitStartTri :=
  compTri (c.comp ij jk x y)
    (compTri ((F _ _).mapTri (tensorTri (σ.χ ij jk) (rInvTri S (σ.δ ij) x) (λ_ y))
      (c.app (ij.trans jk)))
    (compTri ((F _ _).mapTri (σ.assoc ij le_rfl jk x (σ.ι j) y) (c.app (ij.trans jk)))
      ((F _ _).mapTri (tensorTri (σ.χ ij jk) (λ_ x) (leftTri S.leftUnitor (σ.γ jk) y))
        (c.app (ij.trans jk)))))

/-- The mate of the cell `δ` lies over a string. -/
theorem δFig_over {δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f} (hδ : c.RightOver @δ) :
    TriangleComm ((F _ _).mapTri (rInvTri S (σ.δ ij) x) (c.app ij))
      (compTri (rInvTri T (τ.δ ij) (c.img ij x))
        (compTri (tensorTri (τ.χ ij le_rfl) (λ_ (c.img ij x)) (c.ι j))
          (c.comp ij le_rfl x (σ.ι j)))) (δFig δ A).hom := by
  unfold RightOver at hδ
  unfold δFig
  refine (TriangleComm.leftUnitor_inv _).comp ((TriangleComm.whiskerRight (TriangleComm.inv
    (rCounitIso_triangleComm T (τ.δ ij) (c.img ij x))) _).comp
      ((TriangleComm.associator_hom _ _ _).comp (TriangleComm.whiskerLeft _ ?_)))
  exact over _ _ _

include hω in
/-- One side of (HTA2) lies over a string. -/
theorem hta2Left_over {γ : ∀ {a b : S.Obj} (f : S.Hom a b), LeftCell χ ι f} (hγ : c.LeftOver @γ)
    {δ : ∀ {a b : S.Obj} (f : S.Hom a b), RightCell χ ι f} (hδ : c.RightOver @δ)
    (hτ : τ.MiddleUnitOver T.middleUnit) :
    TriangleComm (c.unitStartTri ij jk x y) (c.comp ij jk x y) (hta2Left ω γ δ A B) := by
  unfold AssocOver at hω
  unfold LeftOver at hγ
  have hδ' := fun {i j : Fin (n + 1)} (ij : i ≤ j) {A : S.Hom (v i) (v j)} (x : A ⟶ σ.arr i j ij) =>
    c.δFig_over ij x hδ
  unfold ArrowString.MiddleUnitOver at hτ
  unfold hta2Left μFig
  exact over _ _ _

/-- The other side of (HTA2) lies over a string. -/
theorem hta2Right_over (hσ : σ.MiddleUnitOver S.middleUnit) :
    TriangleComm (c.unitStartTri ij jk x y) (c.comp ij jk x y) (hta2Right χ A B) := by
  unfold ArrowString.MiddleUnitOver at hσ
  unfold hta2Right μFig
  exact over _ _ _

end Axioms

end StatementNotions.AlgebraicTrifunctor.Comparison
