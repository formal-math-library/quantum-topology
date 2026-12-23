/-
A comparison of pieces with the system of linear values from the pieces of the generators.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.TreeCommutes
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.WordIsoOfGenerators

/-!
# The comparison with the linear values

Let the spaces of a system of pieces at the four generators be morphism spaces of `C`, those of
the pants by a family `P`, and let the pieces of the two trees and of the exchanged pants have
values which send glued pieces to composites and on which the associator, the braiding and the
twist act as those of `C`.  Then the system is compared with the values in linear categories so
that the comparison commutes with the three cells.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_wordIso_commutes`: the comparison.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

universe w v v' u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  {D : ModularObjectData V.toSymMonBicat} {C : Type u'} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {E : C ≌ dataCat V D} [E.functor.Additive]
  [E.functor.Linear k]
  {μ : ∀ X Y : C, E.functor.obj (X ⊗ Y) ≅
    V.mulObj (dataMul V D) (E.functor.obj X) (E.functor.obj Y)}
  {I : Type u} {W : I → C}
  (hc : ∀ g : PUnit.{u + 1}, IsSimpleFamily k (dataColour V D E W g))
  {S : PieceSystem.{v'} I k CylinderCell.{u}}

/-- **The comparison commuting with the associator, the braiding and the twist.** -/
theorem exists_wordIso_commutes [BraidedCategory C] (hD : D.BiadjointLaw)
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      E.functor.map (f ⊗ₘ g) ≫ (μ X' Y').hom =
        (μ X Y).hom ≫ V.mulHom (dataMul V D) (E.functor.map f) (E.functor.map g))
    (hα : ∀ X Y Z : C, E.functor.map (α_ X Y Z).hom ≫ (μ X (Y ⊗ Z)).hom ≫
        V.mulHom (dataMul V D) (𝟙 (E.functor.obj X)) (μ Y Z).hom =
      (μ (X ⊗ Y) Z).hom ≫ V.mulHom (dataMul V D) (μ X Y).hom (𝟙 (E.functor.obj Z)) ≫
        (V.assocObj (dataMul V D) D.assoc (E.functor.obj X) (E.functor.obj Y)
          (E.functor.obj Z)).hom)
    (hβ : ∀ X Y : C, E.functor.map (β_ X Y).hom ≫ (μ Y X).hom =
      (μ X Y).hom ≫ (V.braidObj (dataMul V D) D.braid (E.functor.obj X) (E.functor.obj Y)).hom)
    {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, E.functor.map (θ.hom.app X) =
      (appIso (C := dataCat V D) (D := dataCat V D) D.twist (E.functor.obj X)).hom)
    (ι : E.functor.obj (𝟙_ C) ≅ (dataUnit V D).functor.obj V.unitObj)
    (hS : S.IsSpanned)
    (hS₀ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinaryWord₁.Symbol PUnit.{u + 1} a b) (X : WordColour I a), S.symVec x X ≠ 0)
    (hS₀' : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
      (x : BinaryWord₁.Symbol PUnit.{u + 1} a b) (Y : WordColour I b), S.symInvVec x Y ≠ 0)
    (P : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y ≃ₗ[k] (W y ⟶ W i ⊗ W j))
    (Q : ∀ i j y : I, S.space RibbonGen₁.Δ y (i, j) ≃ₗ[k] (W i ⊗ W j ⟶ W y))
    (U : ∀ (x : WordColour I (.unit : FreeMonoidalCategory PUnit.{u + 1})) (y : I),
      S.space RibbonGen₁.u x y ≃ₗ[k] (W y ⟶ 𝟙_ C))
    (U' : ∀ (x : WordColour I (.unit : FreeMonoidalCategory PUnit.{u + 1})) (y : I),
      S.space RibbonGen₁.e y x ≃ₗ[k] (𝟙_ C ⟶ W y))
    (R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k] (W y ⟶ W i ⊗ (W j ⊗ W l)))
    (hR : ∀ (i j l z y : I) (v : S.space RibbonGen₁.m (j, l) z) (w : S.space RibbonGen₁.m (i, z) y),
      R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
            RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
          (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
          (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
            (i, z) y
            (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) z
              (S.symVec (.id RibbonGen₁.A) i) v) w)) =
        P i z y w ≫ (𝟙 (W i) ⊗ₘ P j l z v))
    (hactα : ∀ (i j l z y : I) (v : S.space RibbonGen₁.m (i, j) z)
        (w : S.space RibbonGen₁.m (z, l) y),
      R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
          (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
            (z, l) y
            (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) z l l v
              (S.symVec (.id RibbonGen₁.A) l)) w)) =
        P z l y w ≫ (P i j z v ⊗ₘ 𝟙 (W l)) ≫ (α_ (W i) (W j) (W l)).hom)
    (R' : ∀ i j y : I, S.space (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y →ₗ[k]
      (W y ⟶ W j ⊗ W i))
    (hR' : ∀ (i j y : I) (v : S.space RibbonGen₁.m (j, i) y),
      R' i j y (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
        (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) = P j i y v)
    (hactβ : ∀ (i j y : I) (v : S.space RibbonGen₁.m (i, j) y),
      R' i j y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩) (i, j) y v) =
        P i j y v ≫ (β_ (W i) (W j)).hom)
    (t : I → k) (ht : ∀ i, θ.hom.app (W i) = t i • 𝟙 (W i))
    (hactθ : ∀ i, S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩) i i
        (S.symVec (.id RibbonGen₁.A) i) = t i • S.symVec (.id RibbonGen₁.A) i) :
    ∃ φ : WordIso S (linearSystem V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D)
        (dataColour V D E W) (fun c : CylinderCell _ _ => dataHom₂ D c.1) hc),
      φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ∧
      φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩) ∧
      φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩) := by
  obtain ⟨φ, hφ⟩ := exists_wordIso hS (isSpanned_linearSystem ..) hS₀ hS₀'
    (symVec_linearSystem_ne_zero _ _ _ _ _ hc) (symInvVec_linearSystem_ne_zero _ _ _ _ _ hc)
    fun {a b} g => match a, b, g with
      | _, _, .pants => fun X y => P X.1 X.2 y ≪≫ₗ (mulPiece V D E μ W X.1 X.2 y).symm
      | _, _, .copants => fun y Y => Q Y.1 Y.2 y ≪≫ₗ (comulPiece V D E μ W hD Y.1 Y.2 y).symm
      | _, _, .cup => fun x y => U x y ≪≫ₗ (unitPiece V D E W ι x y).symm
      | _, _, .cap => fun y x => U' x y ≪≫ₗ (counitPiece V D E W hD ι x y).symm
  have hP : ∀ (i j y : I) (v : S.space RibbonGen₁.m (i, j) y),
      mulPiece V D E μ W i j y (φ.equiv RibbonGen₁.m (i, j) y v) = (P i j y).toLinearMap v :=
    fun i j y v => (congrArg (mulPiece V D E μ W i j y)
      (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap (hφ .pants (i, j) y)) v)).trans
        ((mulPiece V D E μ W i j y).apply_symm_apply _)
  exact ⟨φ, commutes_alpha φ (fun i j y => (P i j y).toLinearMap) hP hμ hS hα R hR hactα,
    commutes_beta φ (fun i j y => (P i j y).toLinearMap) hP hS hβ R' hR' hactβ,
    commutes_theta φ hS hθ t ht hactθ⟩

end ShortProofs.TuraevViroExtended.Pieces

end
