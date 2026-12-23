/-
Obstructions and augmented steps of a transform on complexes.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Commute
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.AugmentationThreeSteps
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.Exchange

/-!
# Obstructions and augmented steps of a transform on complexes

Let a functor of complexes, bracketed as a transform, map to a functor that lifts to two
square-zero thickenings by an augmentation of its first three steps that carries the squares of
twists.  Then the functor that it induces carries obstructions to obstructions, at the objects of
complexes at which the map is a quasi-isomorphism.

## Main definitions and results

* `KernelCalculus.KhovanovStudies.KernelCut.augment`,
  `KernelCalculus.KhovanovStudies.KernelCut.keeps_augment`
* `KernelCalculus.KhovanovStudies.KernelCut.map_obstruction_of_corresponds`
-/

universe w₁ w₂ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Category Limits SquareZeroThickening

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelCut

section Augment

variable {A W A₂ V V' B : Type*} [Category* A] [Category* W] [Category* A₂] [Category* V]
  [Category* V'] [Category* B] {TA : A ⥤ A} {TW : W ⥤ W} {TV : V ⥤ V} {TV' : V' ⥤ V'}
  {TB : B ⥤ B} {q : A ⥤ W} {E : W ⥤ A₂ ⥤ V} {a : A₂} {Δ : V ⥤ V'} {π : V' ⥤ B} {G₀ : A ⥤ V'}
  {G : A ⥤ B}

/-- A map out of the first three steps, pushed forward, as one out of the bracketed composite. -/
def augment (β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G₀) (pre : G₀ ⋙ π ⟶ G) :
    q ⋙ (E.flip.obj a ⋙ Δ) ⋙ π ⟶ G :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight β π ≫ pre

theorem augment_app (β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G₀) (pre : G₀ ⋙ π ⟶ G) (M : A) :
    (augment β pre).app M = π.map (β.app M) ≫ pre.app M := by
  simp [augment]

/-- An augmentation that carries the squares of three steps, pushed forward, carries that of the
four. -/
theorem keeps_augment {β : q ⋙ E.flip.obj a ⋙ Δ ⟶ G₀} {pre : G₀ ⋙ π ⟶ G}
    {d₁ : TA ⋙ q ⟶ q ⋙ TW} {d₂ : TW ⋙ E ⟶ E ⋙ (Functor.whiskeringRight A₂ V V).obj TV}
    {d₃ : TV ⋙ Δ ⟶ Δ ⋙ TV'} {d₄ : TV' ⋙ π ⟶ π ⋙ TB} {u : TA ⋙ G₀ ⟶ G₀ ⋙ TV'}
    {t : TA ⋙ G ⟶ G ⋙ TB} {M : A} (hin : FloerLinks.ThreeStepsSquare d₁ d₂ d₃ β u M)
    (hout : π.map (u.app M) ≫ d₄.app (G₀.obj M) ≫ TB.map (pre.app M) =
      pre.app (TA.obj M) ≫ t.app M) :
    (TwoSquare.vComp d₁ ((TwoSquare.vComp (TwoSquare.mk TW (E.flip.obj a) (E.flip.obj a) TV
        (((flipFunctor _ _ _).map d₂).app a)) d₃).vComp d₄)).natTrans.app M ≫
          TB.map ((augment β pre).app M) =
      (augment β pre).app (TA.obj M) ≫ t.app M := by
  rw [augment_app, augment_app]
  refine Eq.trans ?_ (FloerLinks.pushSquare d₄ hin hout).symm
  simp [TwoSquare.vComp, TwoSquare.natTrans]

end Augment

section Obstruction

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {B' : Type u₂} [Category.{v₂} B'] [Abelian B']
  {C₂ : Type u₃} [Category.{v₃} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C' : Type u₄} [Category.{v₄} C'] [Abelian C']
  {𝔗 : SquareZeroThickening (CochainComplex C₁ ℤ) B'}
  {𝔖 : SquareZeroThickening (CochainComplex C₂ ℤ) C'}
  {T : CochainComplex C₁ ℤ ⥤ CochainComplex C₁ ℤ} {T' : CochainComplex C₂ ℤ ⥤ CochainComplex C₂ ℤ}
  {Td : DerivedCategory C₁ ⥤ DerivedCategory C₁} {Td' : DerivedCategory C₂ ⥤ DerivedCategory C₂}
  {F : DerivedCategory C₁ ⥤ DerivedCategory C₂} [F.CommShift ℤ]
  {Φ : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ} [Φ.PreservesZeroMorphisms] [Φ.CommShift ℤ]
  {G : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ}

omit [F.CommShift ℤ] [Φ.PreservesZeroMorphisms] [Φ.CommShift ℤ] in
/-- The map to a lift and its square of twists, for functors equal to the given ones. -/
private theorem exists_map_of_eq {η : TwoSquare DerivedCategory.Q Φ F DerivedCategory.Q}
    {σ : DerivedCategory.Q ⋙ Td ≅ T ⋙ DerivedCategory.Q}
    {σ' : DerivedCategory.Q ⋙ Td' ≅ T' ⋙ DerivedCategory.Q} {d : TwoSquare T Φ Φ T'}
    {τ : TwoSquare Td F F Td'} (hc : Corresponds σ σ' η d τ) (α : Φ ⟶ G) {t : T ⋙ G ⟶ G ⋙ T'}
    {M : CochainComplex C₁ ℤ}
    (hα : d.natTrans.app M ≫ T'.map (α.app M) = α.app (T.obj M) ≫ t.app M)
    (hiso : IsIso (DerivedCategory.Q.map (α.app M)))
    {S : CochainComplex C₁ ℤ ⥤ CochainComplex C₁ ℤ} (hS : S = T)
    {S' : CochainComplex C₂ ℤ ⥤ CochainComplex C₂ ℤ} (hS' : S' = T')
    {H : CochainComplex C₁ ℤ ⥤ CochainComplex C₂ ℤ} (hH : H = G)
    {s : S ⋙ H ⟶ H ⋙ S'} (hs : HEq s t)
    {e : DerivedCategory.Q ⋙ Td ≅ S ⋙ DerivedCategory.Q} (he : HEq e σ)
    {e' : DerivedCategory.Q ⋙ Td' ≅ S' ⋙ DerivedCategory.Q} (he' : HEq e' σ') :
    ∃ β : Φ ⟶ H, IsIso (DerivedCategory.Q.map (β.app M)) ∧
      F.map (e.inv.app M) ≫ τ.natTrans.app (DerivedCategory.Q.obj M) ≫
          Td'.map (η.natTrans.app M ≫ DerivedCategory.Q.map (β.app M)) =
        (η.natTrans.app (S.obj M) ≫ DerivedCategory.Q.map (β.app (S.obj M) ≫ s.app M)) ≫
          e'.inv.app (H.obj M) := by
  subst hS hS' hH
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq he'
  refine ⟨α, hiso, ?_⟩
  have hn := e'.inv.naturality (α.app M)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  rw [← hα, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [hn, reassoc_of% (hc M)]

/-- **A functor of complexes whose square of twists corresponds to that of the functor it induces
carries obstructions to obstructions**, where a map to a lift that keeps the twists computes it. -/
theorem map_obstruction_of_corresponds {η : TwoSquare DerivedCategory.Q Φ F DerivedCategory.Q}
    [NatTrans.CommShift η.natTrans ℤ] (hΦ : CochainComplex.MapsConnectingMaps Φ)
    (hex : ∀ S : ShortComplex (CochainComplex C₁ ℤ), S.ShortExact → (S.map Φ).ShortExact)
    (L : Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)
    {σ : DerivedCategory.Q ⋙ Td ≅ T ⋙ DerivedCategory.Q}
    {σ' : DerivedCategory.Q ⋙ Td' ≅ T' ⋙ DerivedCategory.Q} {d : TwoSquare T Φ Φ T'}
    {τ : TwoSquare Td F F Td'} (hc : Corresponds σ σ' η d τ) (α : Φ ⟶ G) {t : T ⋙ G ⟶ G ⋙ T'}
    {M : CochainComplex C₁ ℤ}
    (hα : d.natTrans.app M ≫ T'.map (α.app M) = α.app (T.obj M) ≫ t.app M)
    (hiso : IsIso (DerivedCategory.Q.map (α.app M))) [IsIso (η.natTrans.app M)]
    (e : DerivedCategory.Q ⋙ Td ≅ 𝔗.T ⋙ DerivedCategory.Q)
    (e' : DerivedCategory.Q ⋙ Td' ≅ 𝔖.T ⋙ DerivedCategory.Q)
    (hT : 𝔗.T = T) (hT' : 𝔖.T = T') (hG : L.G = G) (ht : HEq L.twist t)
    (he : HEq e σ) (he' : HEq e' σ') (P : 𝔗.Presentation M) (hW : 𝔖.IsFlat (L.G'.obj P.W))
    {X : DerivedCategory C₁} (i : DerivedCategory.Q.obj M ≅ X) :
    F.map ((𝔠.obstruction Td e).app X) ≫ (F.commShiftIso (2 : ℤ)).hom.app (Td.obj X) ≫
        (τ.natTrans.app X)⟦(2 : ℤ)⟧' =
      (𝔠'.obstruction Td' e').app (F.obj X) := by
  obtain ⟨β, hβ, hτ⟩ := exists_map_of_eq hc α hα hiso hT hT' hG ht he he'
  exact L.map_obstruction 𝔠 𝔠' hΦ η.natTrans hex β P hW e e' τ.natTrans hτ i

end Obstruction

end KernelCalculus.KhovanovStudies.KernelCut

end
