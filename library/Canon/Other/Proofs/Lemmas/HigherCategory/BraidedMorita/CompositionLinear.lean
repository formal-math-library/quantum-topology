import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Bifunctor
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.Category.Linear.Comparison

/-!
# Linear functors over a composite of central algebras

A cocontinuous linear functor with comparisons for the actions of the objects from pairs, natural
and compatible with tensor products, units and the middle isomorphism, is linear over the
composite of two central algebras, with these comparisons on pairs.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6 and Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}
  (γ : CentralAlgebraComposition C D T)
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  {Z' : Type u} [Category.{v} Z'] [Preadditive Z'] [Linear k Z'] [IsLocallyPresentable.{v} Z']
  {H : Z ⥤ Z'}

section Left

variable [MonoidalLeftAction T.carrier Z] [MonoidalLeftAction T.carrier Z']

/-- Comparisons on pairs give a linear structure over the composite. -/
theorem CentralAlgebraComposition.exists_leftLinear (hH : IsCocontinuousLinear k H)
    (hZ : ∀ z : Z, IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier z))
    (hZ' : ∀ z : Z', IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier z))
    (J : ∀ p : C.carrier × D.carrier,
      H ⋙ MonoidalLeftAction.actionLeft Z' (γ.proj.obj p) ≅
        MonoidalLeftAction.actionLeft Z (γ.proj.obj p) ⋙ H)
    (hmap : ∀ {p p' : C.carrier × D.carrier} (f : p ⟶ p'),
      IsLeftCompatible (J p).hom.app (J p').hom.app (γ.proj.map f))
    (hδ : ∀ p p', IsLeftCompatible (J (p ⊗ p')).hom.app
      (leftTensorComparison (J p).hom.app (J p').hom.app) (δ γ.proj p p'))
    (hη : IsLeftCompatible (J (𝟙_ _)).hom.app
      (fun z ↦ (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv) (η γ.proj))
    (hmid : ∀ b, IsLeftCompatible (J ((C.rightFunctor.obj b), 𝟙_ D.carrier)).hom.app
      (J (𝟙_ C.carrier, D.leftFunctor.obj b)).hom.app (γ.middle.hom.app b)) :
    ∃ μ : H.LeftLinear T.carrier, ∀ p z,
      letI := μ
      Functor.LaxLeftLinear.μₗ H (γ.proj.obj p) z = (J p).hom.app z := by
  let _ := restrictRightAction C.rightFunctor C.carrier
  let _ := restrictLeftAction D.leftFunctor D.carrier
  let Φ : T.carrier ⥤ Z ⥤ Z' :=
    MonoidalLeftAction.curriedAction T.carrier Z' ⋙ (Functor.whiskeringLeft Z Z' Z').obj H
  let Ψ : T.carrier ⥤ Z ⥤ Z' :=
    MonoidalLeftAction.curriedAction T.carrier Z ⋙ (Functor.whiskeringRight Z Z Z').obj H
  have hΦ : ∀ z, IsCocontinuousLinear k (Φ.flip.obj z) := fun z ↦ hZ' (H.obj z)
  have hΨ : ∀ z, IsCocontinuousLinear k (Ψ.flip.obj z) := fun z ↦ (hZ z).comp hH
  have hJ : ∀ p {z z' : Z} (g : z ⟶ z'),
      γ.proj.obj p ⊴ₗ H.map g ≫ (J p).hom.app z' = (J p).hom.app z ≫ H.map (γ.proj.obj p ⊴ₗ g) :=
    fun p _ _ g ↦ (J p).hom.naturality g
  have hsplit : ∀ c d, IsLeftCompatible (J (c, d)).hom.app
      (leftTensorComparison (J (c, 𝟙_ D.carrier)).hom.app (J (𝟙_ C.carrier, d)).hom.app)
      (splitPair γ.proj c d).hom := fun c d ↦ (hmap _).comp (hδ _ _)
  -- the comparisons on pairs commute with the balancing
  have hbal : ∀ c b d, IsLeftCompatible (J (c ⊗ C.rightFunctor.obj b, d)).hom.app
      (J (c, D.leftFunctor.obj b ⊗ d)).hom.app (middleBalance γ.middle c b d).hom := by
    intro c b d
    have hL : IsLeftCompatible (J (c ⊗ C.rightFunctor.obj b, 𝟙_ D.carrier)).hom.app
        (leftTensorComparison (J (c, 𝟙_ D.carrier)).hom.app
          (J (C.rightFunctor.obj b, 𝟙_ D.carrier)).hom.app)
        (δ (inclLeft C.carrier D.carrier ⋙ γ.proj) c (C.rightFunctor.obj b)) :=
      (hmap _).comp (hδ _ _)
    have hR : IsLeftCompatible
        (leftTensorComparison (J (𝟙_ C.carrier, D.leftFunctor.obj b)).hom.app
          (J (𝟙_ C.carrier, d)).hom.app)
        (J (𝟙_ C.carrier, D.leftFunctor.obj b ⊗ d)).hom.app
        (μ (inclRight C.carrier D.carrier ⋙ γ.proj) (D.leftFunctor.obj b) d) :=
      IsLeftCompatible.inv (e := (Functor.Monoidal.μIso
        (inclRight C.carrier D.carrier ⋙ γ.proj) (D.leftFunctor.obj b) d).symm)
        ((hmap _).comp (hδ _ _))
    exact (hsplit _ _).comp ((hL.whiskerRight.comp ((IsLeftCompatible.associator (hJ _)).comp
      (((hmid b).whiskerRight.comp hR).whiskerLeft (hJ _)))).comp (hsplit _ _).inv)
  obtain ⟨α, hα⟩ := γ.universal.exists_natIso₂ hΦ hΨ (fun c d ↦ (J (c, d)).hom)
    (fun f d ↦ NatTrans.ext (funext (hmap _)))
    (fun c _ _ g ↦ NatTrans.ext (funext (hmap _)))
    (fun c b d ↦ NatTrans.ext (funext (hbal c b d))) (fun c d ↦ (J (c, d)).isIso_hom)
  let m : ∀ (x : T.carrier) (z : Z), x ⊙ₗ H.obj z ≅ H.obj (x ⊙ₗ z) :=
    fun x z ↦ (α.app x).app z
  have hm : ∀ p z, (m (γ.proj.obj p) z).hom = (J p).hom.app z :=
    fun p z ↦ congr_app (hα p.1 p.2) z
  have hnat : ∀ {x y : T.carrier} (u : x ⟶ y),
      IsLeftCompatible (fun z ↦ (m x z).hom) (fun z ↦ (m y z).hom) u :=
    fun u z ↦ congr_app (α.hom.naturality u) z
  have hnat' : ∀ x {z z' : Z} (g : z ⟶ z'),
      x ⊴ₗ H.map g ≫ (m x z').hom = (m x z).hom ≫ H.map (x ⊴ₗ g) :=
    fun x _ _ g ↦ (α.hom.app x).naturality g
  -- the comparison at a tensor product, extended from pairs in each factor
  have h₀ : ∀ p p' z, (m (γ.proj.obj p ⊗ γ.proj.obj p') z).hom =
      leftTensorComparison (fun z ↦ (m (γ.proj.obj p) z).hom)
        (fun z ↦ (m (γ.proj.obj p') z).hom) z := by
    intro p p' z
    rw [← cancel_epi (δ γ.proj p p' ⊵ₗ H.obj z)]
    simp only [leftTensorComparison, hm]
    refine (hnat _ z).trans (Eq.trans ?_ (hδ p p' z).symm)
    simp only [hm]
  have h₁ : ∀ p y z, (m (γ.proj.obj p ⊗ y) z).hom =
      leftTensorComparison (fun z ↦ (m (γ.proj.obj p) z).hom) (fun z ↦ (m y z).hom) z :=
    fun p y z ↦ γ.universal.hom_ext
      ((T.isCocontinuousLinear_tensorLeft (γ.proj.obj p)).comp (hΦ z))
      ((T.isCocontinuousLinear_tensorLeft (γ.proj.obj p)).comp (hΨ z))
      (fun y ↦ (m (γ.proj.obj p ⊗ y) z).hom)
      (fun y ↦ leftTensorComparison (fun z ↦ (m (γ.proj.obj p) z).hom) (fun z ↦ (m y z).hom) z)
      (fun u ↦ hnat (γ.proj.obj p ◁ u) z)
      (fun u ↦ (hnat u).whiskerLeft (hnat' _) z) (fun c d ↦ h₀ p (c, d) z) y
  have h₂ : ∀ x y z, (m (x ⊗ y) z).hom =
      leftTensorComparison (fun z ↦ (m x z).hom) (fun z ↦ (m y z).hom) z :=
    fun x y z ↦ γ.universal.hom_ext
      ((T.isCocontinuousLinear_tensorRight y).comp (hΦ z))
      ((T.isCocontinuousLinear_tensorRight y).comp (hΨ z))
      (fun x ↦ (m (x ⊗ y) z).hom)
      (fun x ↦ leftTensorComparison (fun z ↦ (m x z).hom) (fun z ↦ (m y z).hom) z)
      (fun u ↦ hnat (u ▷ y) z) (fun u ↦ (hnat u).whiskerRight z) (fun c d ↦ h₁ (c, d) y z) x
  refine ⟨leftLinearOfIso m (fun u z ↦ hnat u z) hnat' (fun x y z ↦ ?_) (fun z ↦ ?_), hm⟩
  · rw [h₂]
    simp [leftTensorComparison, ← Functor.map_comp]
  · have h : (m (𝟙_ T.carrier) z).hom = (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv := by
      rw [← cancel_epi (η γ.proj ⊵ₗ H.obj z)]
      exact ((hnat _ z).trans (congrArg (· ≫ _) (hm _ z))).trans (hη z).symm
    rw [h, Category.assoc, ← H.map_comp, Iso.inv_hom_id, H.map_id, Category.comp_id]

end Left

section Right

variable [MonoidalRightAction T.carrier Z] [MonoidalRightAction T.carrier Z']

/-- Comparisons on pairs give a linear structure over the composite for right actions. -/
theorem CentralAlgebraComposition.exists_rightLinear (hH : IsCocontinuousLinear k H)
    (hZ : ∀ z : Z, IsCocontinuousLinear k (MonoidalRightAction.actionLeft T.carrier z))
    (hZ' : ∀ z : Z', IsCocontinuousLinear k (MonoidalRightAction.actionLeft T.carrier z))
    (J : ∀ p : C.carrier × D.carrier,
      H ⋙ MonoidalRightAction.actionRight Z' (γ.proj.obj p) ≅
        MonoidalRightAction.actionRight Z (γ.proj.obj p) ⋙ H)
    (hmap : ∀ {p p' : C.carrier × D.carrier} (f : p ⟶ p'),
      IsRightCompatible (J p).hom.app (J p').hom.app (γ.proj.map f))
    (hδ : ∀ p p', IsRightCompatible (J (p ⊗ p')).hom.app
      (rightTensorComparison (J p).hom.app (J p').hom.app) (δ γ.proj p p'))
    (hη : IsRightCompatible (J (𝟙_ _)).hom.app
      (fun z ↦ (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv) (η γ.proj))
    (hmid : ∀ b, IsRightCompatible (J ((C.rightFunctor.obj b), 𝟙_ D.carrier)).hom.app
      (J (𝟙_ C.carrier, D.leftFunctor.obj b)).hom.app (γ.middle.hom.app b)) :
    ∃ μ : H.RightLinear T.carrier, ∀ p z,
      letI := μ
      Functor.LaxRightLinear.μᵣ H z (γ.proj.obj p) = (J p).hom.app z := by
  let _ := restrictRightAction C.rightFunctor C.carrier
  let _ := restrictLeftAction D.leftFunctor D.carrier
  let Φ : T.carrier ⥤ Z ⥤ Z' :=
    MonoidalRightAction.curriedAction T.carrier Z' ⋙ (Functor.whiskeringLeft Z Z' Z').obj H
  let Ψ : T.carrier ⥤ Z ⥤ Z' :=
    MonoidalRightAction.curriedAction T.carrier Z ⋙ (Functor.whiskeringRight Z Z Z').obj H
  have hΦ : ∀ z, IsCocontinuousLinear k (Φ.flip.obj z) := fun z ↦ hZ' (H.obj z)
  have hΨ : ∀ z, IsCocontinuousLinear k (Ψ.flip.obj z) := fun z ↦ (hZ z).comp hH
  have hJ : ∀ p {z z' : Z} (g : z ⟶ z'),
      H.map g ⊵ᵣ γ.proj.obj p ≫ (J p).hom.app z' = (J p).hom.app z ≫ H.map (g ⊵ᵣ γ.proj.obj p) :=
    fun p _ _ g ↦ (J p).hom.naturality g
  have hsplit : ∀ c d, IsRightCompatible (J (c, d)).hom.app
      (rightTensorComparison (J (c, 𝟙_ D.carrier)).hom.app (J (𝟙_ C.carrier, d)).hom.app)
      (splitPair γ.proj c d).hom := fun c d ↦ (hmap _).comp (hδ _ _)
  -- the comparisons on pairs commute with the balancing
  have hbal : ∀ c b d, IsRightCompatible (J (c ⊗ C.rightFunctor.obj b, d)).hom.app
      (J (c, D.leftFunctor.obj b ⊗ d)).hom.app (middleBalance γ.middle c b d).hom := by
    intro c b d
    have hL : IsRightCompatible (J (c ⊗ C.rightFunctor.obj b, 𝟙_ D.carrier)).hom.app
        (rightTensorComparison (J (c, 𝟙_ D.carrier)).hom.app
          (J (C.rightFunctor.obj b, 𝟙_ D.carrier)).hom.app)
        (δ (inclLeft C.carrier D.carrier ⋙ γ.proj) c (C.rightFunctor.obj b)) :=
      (hmap _).comp (hδ _ _)
    have hR : IsRightCompatible
        (rightTensorComparison (J (𝟙_ C.carrier, D.leftFunctor.obj b)).hom.app
          (J (𝟙_ C.carrier, d)).hom.app)
        (J (𝟙_ C.carrier, D.leftFunctor.obj b ⊗ d)).hom.app
        (μ (inclRight C.carrier D.carrier ⋙ γ.proj) (D.leftFunctor.obj b) d) :=
      IsRightCompatible.inv (e := (Functor.Monoidal.μIso
        (inclRight C.carrier D.carrier ⋙ γ.proj) (D.leftFunctor.obj b) d).symm)
        ((hmap _).comp (hδ _ _))
    exact (hsplit _ _).comp
        (((hL.whiskerRight (hJ _)).comp ((IsRightCompatible.associator (hJ _)).comp
      (((hmid b).whiskerRight (hJ _)).comp hR).whiskerLeft)).comp (hsplit _ _).inv)
  obtain ⟨α, hα⟩ := γ.universal.exists_natIso₂ hΦ hΨ (fun c d ↦ (J (c, d)).hom)
    (fun f d ↦ NatTrans.ext (funext (hmap _)))
    (fun c _ _ g ↦ NatTrans.ext (funext (hmap _)))
    (fun c b d ↦ NatTrans.ext (funext (hbal c b d))) (fun c d ↦ (J (c, d)).isIso_hom)
  let m : ∀ (x : T.carrier) (z : Z), H.obj z ⊙ᵣ x ≅ H.obj (z ⊙ᵣ x) :=
    fun x z ↦ (α.app x).app z
  have hm : ∀ p z, (m (γ.proj.obj p) z).hom = (J p).hom.app z :=
    fun p z ↦ congr_app (hα p.1 p.2) z
  have hnat : ∀ {x y : T.carrier} (u : x ⟶ y),
      IsRightCompatible (fun z ↦ (m x z).hom) (fun z ↦ (m y z).hom) u :=
    fun u z ↦ congr_app (α.hom.naturality u) z
  have hnat' : ∀ x {z z' : Z} (g : z ⟶ z'),
      H.map g ⊵ᵣ x ≫ (m x z').hom = (m x z).hom ≫ H.map (g ⊵ᵣ x) :=
    fun x _ _ g ↦ (α.hom.app x).naturality g
  -- the comparison at a tensor product, extended from pairs in each factor
  have h₀ : ∀ p p' z, (m (γ.proj.obj p ⊗ γ.proj.obj p') z).hom =
      rightTensorComparison (fun z ↦ (m (γ.proj.obj p) z).hom)
        (fun z ↦ (m (γ.proj.obj p') z).hom) z := by
    intro p p' z
    rw [← cancel_epi (H.obj z ⊴ᵣ δ γ.proj p p')]
    simp only [rightTensorComparison, hm]
    refine (hnat _ z).trans (Eq.trans ?_ (hδ p p' z).symm)
    simp only [hm]
  have h₁ : ∀ p y z, (m (γ.proj.obj p ⊗ y) z).hom =
      rightTensorComparison (fun z ↦ (m (γ.proj.obj p) z).hom) (fun z ↦ (m y z).hom) z :=
    fun p y z ↦ γ.universal.hom_ext
      ((T.isCocontinuousLinear_tensorLeft (γ.proj.obj p)).comp (hΦ z))
      ((T.isCocontinuousLinear_tensorLeft (γ.proj.obj p)).comp (hΨ z))
      (fun y ↦ (m (γ.proj.obj p ⊗ y) z).hom)
      (fun y ↦ rightTensorComparison (fun z ↦ (m (γ.proj.obj p) z).hom) (fun z ↦ (m y z).hom) z)
      (fun u ↦ hnat (γ.proj.obj p ◁ u) z)
      (fun u ↦ (hnat u).whiskerLeft z) (fun c d ↦ h₀ p (c, d) z) y
  have h₂ : ∀ x y z, (m (x ⊗ y) z).hom =
      rightTensorComparison (fun z ↦ (m x z).hom) (fun z ↦ (m y z).hom) z :=
    fun x y z ↦ γ.universal.hom_ext
      ((T.isCocontinuousLinear_tensorRight y).comp (hΦ z))
      ((T.isCocontinuousLinear_tensorRight y).comp (hΨ z))
      (fun x ↦ (m (x ⊗ y) z).hom)
      (fun x ↦ rightTensorComparison (fun z ↦ (m x z).hom) (fun z ↦ (m y z).hom) z)
      (fun u ↦ hnat (u ▷ y) z) (fun u ↦ (hnat u).whiskerRight (hnat' _) z)
      (fun c d ↦ h₁ (c, d) y z) x
  refine ⟨rightLinearOfIso (fun z x ↦ m x z) (fun z _ _ u ↦ hnat u z)
    (fun g x ↦ hnat' x g) (fun z x y ↦ ?_) (fun z ↦ ?_), hm⟩
  · rw [h₂]
    simp [rightTensorComparison, ← Functor.map_comp]
  · have h : (m (𝟙_ T.carrier) z).hom = (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv := by
      rw [← cancel_epi (H.obj z ⊴ᵣ η γ.proj)]
      exact ((hnat _ z).trans (congrArg (· ≫ _) (hm _ z))).trans (hη z).symm
    rw [h, Category.assoc, ← H.map_comp, Iso.inv_hom_id, H.map_id, Category.comp_id]

end Right

end Canon
