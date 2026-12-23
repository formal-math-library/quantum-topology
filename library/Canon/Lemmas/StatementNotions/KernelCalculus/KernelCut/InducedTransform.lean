/-
Obstructions and transforms induced step by step.
-/
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelTransform.Steps
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.Obstruction

/-!
# Obstructions and transforms induced step by step

A transform whose four steps are induced by functors of complexes that correspond on squares of
twists carries obstructions to obstructions, wherever an augmentation of the first three steps to
a lift keeps the twists and is a quasi-isomorphism.  Everything is about abelian categories in
general, so that functors of complexes are never compared by unfolding.

## Main results

* `KernelCalculus.KhovanovStudies.KernelCut.commShiftIso_transform`
* `KernelCalculus.KhovanovStudies.KernelCut.map_obstruction_transform`
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory KernelCalculus.CategoryTheory Category Limits SquareZeroThickening ComplexShape

open KhovanovStudies.KernelTransform

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelCut

/-- The shift isomorphism of a transform is that of its steps, the one of the product with the
fixed object being natural in it. -/
theorem commShiftIso_transform {A W Y B : Type*} [Category* A] [Category* W] [Category* Y]
    [Category* B] [HasShift A ℤ] [HasShift W ℤ] [HasShift Y ℤ] [HasShift B ℤ] {q : A ⥤ W}
    [q.CommShift ℤ] {E : W ⥤ W ⥤ Y} {Δ : Y ⥤ W} [Δ.CommShift ℤ] {π : W ⥤ B} [π.CommShift ℤ]
    {K : W} [(E.flip.obj K).CommShift ℤ] (s : ℤ)
    (t : shiftFunctor W s ⋙ E ⋙ (Functor.whiskeringRight _ _ _).obj Δ ≅
      (E ⋙ (Functor.whiskeringRight _ _ _).obj Δ) ⋙
        (Functor.whiskeringRight _ _ _).obj (shiftFunctor W s))
    (ht : ∀ x, (t.hom.app x).app K = Δ.map (((E.flip.obj K).commShiftIso s).hom.app x) ≫
      (Δ.commShiftIso s).hom.app ((E.obj x).obj K)) (X : A) :
    ((q ⋙ (E.flip.obj K ⋙ Δ) ⋙ π).commShiftIso s).hom.app X =
      ((Functor.transformCommIso (E ⋙ (Functor.whiskeringRight _ _ _).obj Δ) (q.commShiftIso s) t
        (π.commShiftIso s)).hom.app K).app X := by
  simp [Functor.transformCommIso, Functor.commShiftIso_comp_hom_app, ht]

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {Cw : Type u₃} [Category.{v₃} Cw] [Abelian Cw] [HasDerivedCategory.{w₃} Cw]
  {Cv : Type u₄} [Category.{v₄} Cv] [Abelian Cv] [HasDerivedCategory.{w₄} Cv]
  {B' : Type u₅} [Category.{v₅} B'] [Abelian B'] {C' : Type u₆} [Category.{v₆} C'] [Abelian C']
  {𝔗 : SquareZeroThickening (CochainComplex C₁ ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex C₂ ℤ) C'}
  {q' : DerivedCategory C₁ ⥤ DerivedCategory Cw} [q'.CommShift ℤ]
  {E' : DerivedCategory Cw ⥤ DerivedCategory Cw ⥤ DerivedCategory Cv}
  {a : CochainComplex Cw ℤ} [(E'.flip.obj (DerivedCategory.Q.obj a)).CommShift ℤ]
  {Δ' : DerivedCategory Cv ⥤ DerivedCategory Cw} [Δ'.CommShift ℤ]
  {π' : DerivedCategory Cw ⥤ DerivedCategory C₂} [π'.CommShift ℤ]
  {TA : CochainComplex C₁ ℤ ⥤ CochainComplex C₁ ℤ}
  {TW : CochainComplex Cw ℤ ⥤ CochainComplex Cw ℤ}
  {TV : CochainComplex Cv ℤ ⥤ CochainComplex Cv ℤ}
  {TB : CochainComplex C₂ ℤ ⥤ CochainComplex C₂ ℤ}
  {TA' : DerivedCategory C₁ ⥤ DerivedCategory C₁} {TW' : DerivedCategory Cw ⥤ DerivedCategory Cw}
  {TY : DerivedCategory Cv ⥤ DerivedCategory Cv} {TB' : DerivedCategory C₂ ⥤ DerivedCategory C₂}

/-- **A transform induced step by step carries obstructions to obstructions** at the objects of
complexes at which an augmentation of its steps to a lift is a quasi-isomorphism. -/
theorem map_obstruction_transform (s₁ : Induced q')
    (s₂ : Induced (E'.flip.obj (DerivedCategory.Q.obj a))) (s₃ : Induced Δ') (s₄ : Induced π')
    {E : CochainComplex Cw ℤ ⥤ CochainComplex Cw ℤ ⥤ CochainComplex Cv ℤ}
    (b : s₂.functor ≅ E.flip.obj a)
    {e₂ : TwoSquare DerivedCategory.Q (E.flip.obj a) (E'.flip.obj (DerivedCategory.Q.obj a))
      DerivedCategory.Q}
    (he₂ : ∀ x, s₂.iso.hom.app x ≫ DerivedCategory.Q.map (b.hom.app x) = e₂.natTrans.app x)
    {σA : DerivedCategory.Q ⋙ TA' ≅ TA ⋙ DerivedCategory.Q}
    {σW : DerivedCategory.Q ⋙ TW' ≅ TW ⋙ DerivedCategory.Q}
    {σV : DerivedCategory.Q ⋙ TY ≅ TV ⋙ DerivedCategory.Q}
    {σB : DerivedCategory.Q ⋙ TB' ≅ TB ⋙ DerivedCategory.Q}
    (d₁ : TA ⋙ s₁.functor ⟶ s₁.functor ⋙ TW)
    (d₂ : TW ⋙ E ⟶ E ⋙ (Functor.whiskeringRight _ _ _).obj TV)
    (d₃ : TV ⋙ s₃.functor ⟶ s₃.functor ⋙ TW) (d₄ : TW ⋙ s₄.functor ⟶ s₄.functor ⋙ TB)
    (p : TA' ⋙ q' ≅ q' ⋙ TW') (l : TW' ⋙ E' ≅ E' ⋙ (Functor.whiskeringRight _ _ _).obj TY)
    (k : TY ⋙ Δ' ≅ Δ' ⋙ TW') (r : TW' ⋙ π' ≅ π' ⋙ TB')
    (t : TW' ⋙ E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ' ≅
      (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') ⋙ (Functor.whiskeringRight _ _ _).obj TW')
    (ht : ∀ x, (t.hom.app x).app (DerivedCategory.Q.obj a) =
      Δ'.map ((l.hom.app x).app (DerivedCategory.Q.obj a)) ≫
        k.hom.app ((E'.obj x).obj (DerivedCategory.Q.obj a)))
    (h₁ : Corresponds σA σW s₁.iso.hom d₁ p.hom)
    (h₂ : Corresponds σW σV e₂ (atSecond d₂ a)
      (((flipFunctor _ _ _).map l.hom).app (DerivedCategory.Q.obj a)))
    (h₃ : Corresponds σV σW s₃.iso.hom d₃ k.hom) (h₄ : Corresponds σW σB s₄.iso.hom d₄ r.hom)
    {G₀ : CochainComplex C₁ ℤ ⥤ CochainComplex Cw ℤ}
    {G : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ}
    (β : s₁.functor ⋙ E.flip.obj a ⋙ s₃.functor ⟶ G₀) (pre : G₀ ⋙ s₄.functor ≅ G)
    {u : TA ⋙ G₀ ⟶ G₀ ⋙ TW} {tG : TA ⋙ G ⟶ G ⋙ TB} {M : CochainComplex C₁ ℤ}
    (hin : FloerLinks.ThreeStepsSquare d₁ d₂ d₃ β u M)
    (hout : s₄.functor.map (u.app M) ≫ d₄.app (G₀.obj M) ≫ TB.map (pre.hom.app M) =
      pre.hom.app (TA.obj M) ≫ tG.app M)
    (hiso : IsIso (DerivedCategory.Q.map (s₄.functor.map (β.app M))))
    (L : Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)
    (e : DerivedCategory.Q ⋙ TA' ≅ 𝔗.T ⋙ DerivedCategory.Q)
    (e' : DerivedCategory.Q ⋙ TB' ≅ 𝔖.T ⋙ DerivedCategory.Q)
    (hT : 𝔗.T = TA) (hT' : 𝔖.T = TB) (hG : L.G = G) (htw : HEq L.twist tG)
    (he : HEq e σA) (he' : HEq e' σB) (P : 𝔗.Presentation M) (hW : 𝔖.IsFlat (L.G'.obj P.W))
    {X : DerivedCategory C₁} (i : DerivedCategory.Q.obj M ≅ X) :
    (q' ⋙ (E'.flip.obj (DerivedCategory.Q.obj a) ⋙ Δ') ⋙ π').map
        ((𝔠.obstruction TA' e).app X) ≫
      ((q' ⋙ (E'.flip.obj (DerivedCategory.Q.obj a) ⋙ Δ') ⋙ π').commShiftIso (2 : ℤ)).hom.app
        (TA'.obj X) ≫
      (((Functor.transformCommIso (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') p t r).hom.app
        (DerivedCategory.Q.obj a)).app X)⟦(2 : ℤ)⟧' =
      (𝔠'.obstruction TB' e').app
        ((q' ⋙ (E'.flip.obj (DerivedCategory.Q.obj a) ⋙ Δ') ⋙ π').obj X) := by
  let s := s₁.comp ((s₂.comp s₃).comp s₄)
  let d : TwoSquare TW s₂.functor s₂.functor TV :=
    ((TwoSquare.mk TW (E.flip.obj a) (E.flip.obj a) TV (((flipFunctor _ _ _).map d₂).app a)
      ).whiskerLeft b.inv).whiskerRight b.hom
  have hc := corresponds_transform p l k r t ht h₁ (Corresponds.conj b he₂ h₂) h₃ h₄
  have hη : ∀ z, s.iso.hom.app z = (TwoSquare.vComp s₁.iso.hom
      ((TwoSquare.vComp s₂.iso.hom s₃.iso.hom).vComp s₄.iso.hom)).natTrans.app z := fun z => by
    simp [s, Induced.comp, TwoSquare.vComp, TwoSquare.natTrans]
  let α : s.functor ⟶ G :=
    Functor.whiskerLeft s₁.functor (Functor.whiskerRight (Functor.whiskerRight b.hom s₃.functor)
      s₄.functor) ≫ augment β pre.hom
  have hc' : Corresponds σA σB (TwoSquare.mk DerivedCategory.Q s.functor _ DerivedCategory.Q
      s.iso.hom) (TwoSquare.vComp d₁ ((d.vComp d₃).vComp d₄))
      ((Functor.transformCommIso (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') p t r).hom.app
        (DerivedCategory.Q.obj a)) := fun z => by
    dsimp only [TwoSquare.natTrans, TwoSquare.mk]
    rw [hη, hη]
    exact hc z
  have : NatTrans.CommShift (TwoSquare.mk DerivedCategory.Q s.functor _ DerivedCategory.Q
      s.iso.hom).natTrans ℤ := s.commShift_iso
  have : IsIso ((TwoSquare.mk DerivedCategory.Q s.functor _ DerivedCategory.Q
      s.iso.hom).natTrans.app M) := inferInstanceAs (IsIso (s.iso.hom.app M))
  have hα : ∀ z, α.app z = s₄.functor.map (s₃.functor.map (b.hom.app (s₁.functor.obj z))) ≫
      (augment β pre.hom).app z := fun z => rfl
  refine map_obstruction_of_corresponds (Φ := s.functor) s.connecting s.shortExact L 𝔠 𝔠' hc' α
    ?_ ?_ e e' hT hT' hG htw he he' P hW i
  · have hk := keeps_augment hin hout
    simp only [TwoSquare.vComp, TwoSquare.natTrans, Functor.comp_obj] at hk
    rw [hα, hα]
    simp [d, s, Induced.comp, TwoSquare.vComp, TwoSquare.natTrans, TwoSquare.whiskerLeft,
      TwoSquare.whiskerRight] at hk ⊢
    have hb := b.hom.naturality (d₁.app M)
    have h₃' := d₃.naturality (b.inv.app (s₁.functor.obj M))
    have h₄' := d₄.naturality (s₃.functor.map (b.inv.app (s₁.functor.obj M)))
    simp only [Functor.comp_obj, Functor.flip_obj_map, Functor.flip_obj_obj] at hb
    simp only [Functor.comp_obj, Functor.comp_map] at h₃' h₄'
    rw [← s₄.functor.map_comp_assoc, ← s₃.functor.map_comp, hb, s₃.functor.map_comp,
      s₄.functor.map_comp, Category.assoc]
    rw [← s₄.functor.map_comp_assoc (s₃.functor.map (TV.map _)), h₃', s₄.functor.map_comp,
      Category.assoc, reassoc_of% h₄', ← Functor.map_comp_assoc TB, ← s₄.functor.map_comp,
      ← s₃.functor.map_comp, Iso.inv_hom_id_app]
    simp [hk]
  · rw [hα, augment_app]
    erw [Functor.map_comp, Functor.map_comp]
    exact IsIso.comp_isIso' ((DerivedCategory.Q.mapIso (s₄.functor.mapIso (s₃.functor.mapIso
      (b.app (s₁.functor.obj M))))).isIso_hom)
      (IsIso.comp_isIso' hiso (DerivedCategory.Q.mapIso (pre.app M)).isIso_hom)

end KernelCalculus.KhovanovStudies.KernelCut

end
