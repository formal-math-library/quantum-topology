import Canon.Other.Proofs.HigherCategory.BraidedMorita.InducedFunctor
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BimoduleExtension

/-!
# Functors induced between vertical composites of centred bimodules

Functors of centred bimodules `M ⟶ M'` and `N ⟶ N'` induce one between vertical composites of
`M`, `N` and of `M'`, `N'`: composed with the second composite they give a balanced functor that
carries the centred structures, and it extends along the first composite as a centred bimodule
functor.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace Canon

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆ v₇ u₇ v₈ u₈ v₉ u₉

variable {k : Type w} [CommRing k]

section Centring

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₄} [Category.{v₄} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {a₁ : A ⥤ DrinfeldCenter C} [a₁.Monoidal] {a₂ : A ⥤ DrinfeldCenter D} [a₂.Monoidal]
  {a₃ : A ⥤ DrinfeldCenter E} [a₃.Monoidal]
  {M : Type u₅} [Category.{v₅} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {M' : Type u₆} [Category.{v₆} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {N : Type u₇} [Category.{v₇} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {N' : Type u₈} [Category.{v₈} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BimoduleCategory k D E N']
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]
  {P' : Type u₉} [Category.{v₉} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction C P'] [MonoidalRightAction E P'] [BimoduleCategory k C E P']

/-- Pulled back along centred bimodule functors, a balanced functor still carries the centred
structures. -/
theorem BimoduleBalancedFunctor.CarriesCentering.pullback
    {T : BimoduleBalancedFunctor k C D E M' N' P}
    {η : CenteredStructure k a₁ a₂ M} {η' : CenteredStructure k a₁ a₂ M'}
    {ζ : CenteredStructure k a₂ a₃ N} {ζ' : CenteredStructure k a₂ a₃ N'}
    {θ : CenteredStructure k a₁ a₃ P} (hT : T.CarriesCentering η' ζ' θ)
    {F : BimoduleFunctor k C D M M'} (hF : F.IsCentered η η')
    {G : BimoduleFunctor k D E N N'} (hG : G.IsCentered ζ ζ') :
    (T.pullback F G).CarriesCentering η ζ θ := by
  intro a m n
  change (θ.iso a _).hom ≫ (T.rightIso _ _ _).hom ≫
      (T.toFunctor.obj _).map (μᵣ G.toFunctor n (a₃.obj a).1) =
    ((T.leftIso _ _ _).hom ≫ (T.toFunctor.map (μₗ F.toFunctor (a₁.obj a).1 m)).app _) ≫
      (T.toFunctor.map (F.toFunctor.map (η.iso a m).hom)).app _ ≫
        ((T.toFunctor.map (δᵣ F.toFunctor m (a₂.obj a).1)).app _ ≫ (T.balance _ _ _).hom ≫
          (T.toFunctor.obj _).map (μₗ G.toFunctor (a₂.obj a).1 n)) ≫
        (T.toFunctor.obj _).map (G.toFunctor.map (ζ.iso a n).hom)
  rw [reassoc_of% (hT a (F.toFunctor.obj m) (G.toFunctor.obj n))]
  simp only [Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  rw [reassoc_of% (hF a m), hG a n]
  simp

/-- A bimodule functor extending one balanced functor along another is centred when both carry
the centred structures. -/
theorem BimoduleExtension.isCentered {T : BimoduleBalancedFunctor k C D E M N P}
    {T' : BimoduleBalancedFunctor k C D E M N P'} (X : BimoduleExtension T T')
    {S : ObjectProperty (P ⥤ P')} (hS : T.Determines S) (hX : S X.G.toFunctor)
    {η : CenteredStructure k a₁ a₂ M} {ζ : CenteredStructure k a₂ a₃ N}
    {θ : CenteredStructure k a₁ a₃ P} {θ' : CenteredStructure k a₁ a₃ P'}
    (h : T.CarriesCentering η ζ θ) (h' : T'.CarriesCentering η ζ θ') :
    X.G.IsCentered θ θ' := fun a p ↦ by
  refine hS.hom_ext (hS.comp_actionLeft (a₁.obj a).1 hX) (hS.actionRight_comp (a₃.obj a).1 hX)
    (fun q ↦ (μₗ X.G.toFunctor (a₁.obj a).1 q ≫ X.G.toFunctor.map (θ.iso a q).hom :
      (a₁.obj a).1 ⊙ₗ X.G.toFunctor.obj q ⟶ X.G.toFunctor.obj (q ⊙ᵣ (a₃.obj a).1)))
    (fun q ↦ ((θ'.iso a (X.G.toFunctor.obj q)).hom ≫ μᵣ X.G.toFunctor q (a₃.obj a).1 :
      (a₁.obj a).1 ⊙ₗ X.G.toFunctor.obj q ⟶ X.G.toFunctor.obj (q ⊙ᵣ (a₃.obj a).1)))
    (fun {q q'} f ↦ ?_) (fun {q q'} f ↦ ?_) (fun m n ↦ ?_) p
  · change (a₁.obj a).1 ⊴ₗ X.G.toFunctor.map f ≫ μₗ X.G.toFunctor _ q' ≫ _ =
      (μₗ X.G.toFunctor _ q ≫ _) ≫ X.G.toFunctor.map (f ⊵ᵣ (a₃.obj a).1)
    rw [μₗ_naturality_right_assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      θ.naturality_right]
  · change (a₁.obj a).1 ⊴ₗ X.G.toFunctor.map f ≫ (θ'.iso a _).hom ≫ _ =
      ((θ'.iso a _).hom ≫ _) ≫ X.G.toFunctor.map (f ⊵ᵣ (a₃.obj a).1)
    rw [reassoc_of% (θ'.naturality_right a (X.G.toFunctor.map f)), μᵣ_naturality_left,
      Category.assoc]
  · change (_ : (a₁.obj a).1 ⊙ₗ X.G.toFunctor.obj _ ⟶ X.G.toFunctor.obj (_ ⊙ᵣ (a₃.obj a).1)) = _
    rw [← cancel_mono (X.G.toFunctor.map (T.rightIso m n (a₃.obj a).1).hom ≫
      (X.iso m (n ⊙ᵣ (a₃.obj a).1)).hom)]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, h, X.iso_rightAction]
    simp only [Functor.map_comp, Category.assoc, X.iso_naturality_right]
    rw [reassoc_of% X.iso_balance, reassoc_of% X.iso_naturality_left,
      reassoc_of% X.iso_leftAction, ← reassoc_of% (θ'.naturality_right a (X.iso m n).hom),
      h' a m n]

end Centring

section Composites

variable {A B : BraidedTensorCat.{w, v, u} k} {C D E : CentralAlgebra A B}

namespace CenteredBimodule

/-- Acting from the left by an object is cocontinuous and linear. -/
theorem isCocontinuousLinear_actionLeft (M : CenteredBimodule C D) (c : C.carrier) :
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M.carrier c) :=
  ⟨(BimoduleCategory.left_actionLeft (k := k) (D := D.carrier) (M := M.carrier) c).additive,
    (BimoduleCategory.left_actionLeft (k := k) (D := D.carrier) (M := M.carrier) c).linear,
    M.preservesColimits_left c⟩

/-- Acting from the right by an object is cocontinuous and linear. -/
theorem isCocontinuousLinear_actionRight (M : CenteredBimodule C D) (d : D.carrier) :
    IsCocontinuousLinear k (MonoidalRightAction.actionRight M.carrier d) :=
  ⟨(BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := M.carrier) d).additive,
    (BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := M.carrier) d).linear,
    M.preservesColimits_right d⟩

/-- A functor of centred bimodules is cocontinuous and linear. -/
theorem Hom.isCocontinuousLinear {M N : CenteredBimodule C D} (F : Hom M N) :
    IsCocontinuousLinear k F.functor.toFunctor :=
  ⟨F.functor.rightExactLinear.additive, F.functor.rightExactLinear.linear, F.preservesColimits⟩

end CenteredBimodule

variable {M : CenteredBimodule C D} {N : CenteredBimodule D E} {P P' : CenteredBimodule C E}

/-- A balanced Deligne–Kelly product of centred bimodules determines cocontinuous linear functors
into a centred bimodule. -/
theorem BimoduleBalancedFunctor.determines_of_isBalancedDeligneKellyProduct
    {T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier}
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    T.Determines (fun H : P.carrier ⥤ P'.carrier ↦ IsCocontinuousLinear k H) :=
  have := P'.isLocallyPresentable
  { hom_ext := fun hG hG' ↦ hT.hom_ext hG hG'
    exists_natIso := fun hG hG' ↦ hT.exists_natIso hG hG'
    isRightExactLinear := fun hG ↦ IsCocontinuousLinear.isRightExactLinear k hG
    comp_actionLeft := fun c _ hG ↦ hG.comp (P'.isCocontinuousLinear_actionLeft c)
    actionLeft_comp := fun c _ hG ↦ (P.isCocontinuousLinear_actionLeft c).comp hG
    comp_actionRight := fun e _ hG ↦ hG.comp (P'.isCocontinuousLinear_actionRight e)
    actionRight_comp := fun e _ hG ↦ (P.isCocontinuousLinear_actionRight e).comp hG }

variable {M' : CenteredBimodule C D} {N' : CenteredBimodule D E}

/-- A pair of functors of centred bimodules induces one between vertical composites. -/
theorem exists_isVerticallyInduced
    (T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier)
    (T' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier
      P'.carrier)
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hTl : T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft)
    (hTr : T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight)
    (hT' : IsCocontinuousBilinear k T'.toFunctor)
    (hTl' : T'.CarriesCentering M'.centeredLeft N'.centeredLeft P'.centeredLeft)
    (hTr' : T'.CarriesCentering M'.centeredRight N'.centeredRight P'.centeredRight)
    (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N') :
    ∃ H, IsVerticallyInduced T T' F G H := by
  have := P'.isLocallyPresentable
  let R := T'.pullback F.functor G.functor
  have hR : IsCocontinuousBilinear k R.toFunctor :=
    ⟨fun m ↦ G.isCocontinuousLinear.comp (hT'.cocontinuousLinear_left _),
      fun n ↦ F.isCocontinuousLinear.comp (hT'.cocontinuousLinear_right _)⟩
  obtain ⟨H, hH, i, h₁, h₂, h₃⟩ := hT.exists_extension R.toBalancedFunctor hR
  have hS := BimoduleBalancedFunctor.determines_of_isBalancedDeligneKellyProduct (P' := P') hT
  obtain ⟨X, rfl⟩ := exists_bimoduleExtension_of_determines T R (S := fun H ↦
    IsCocontinuousLinear k H) hH i h₁ h₂ h₃ hS
  refine ⟨⟨X.G, hH.preservesColimits,
      X.isCentered hS hH hTl (hTl'.pullback F.centered_left G.centered_left),
      X.isCentered hS hH hTr (hTr'.pullback F.centered_right G.centered_right)⟩, ⟨⟨X.iso,
    fun {m₁ m₂} f {n₁ n₂} g ↦ ?_, fun m d n ↦ ?_, fun c m n ↦ ?_, fun m n e ↦ ?_⟩⟩⟩
  · change X.G.toFunctor.map _ ≫ (X.iso m₂ n₂).hom =
      (X.iso m₁ n₁).hom ≫ (R.toFunctor.map f).app n₁ ≫ (R.toFunctor.obj m₂).map g
    rw [Functor.map_comp, Category.assoc, X.iso_naturality_right,
      reassoc_of% (X.iso_naturality_left f n₁)]
  · refine ((reassoc_of% (X.iso_balance m d n)) _).trans ?_
    refine congrArg (fun t ↦ (X.iso (m ⊙ᵣ d) n).hom ≫ t) ?_
    change ((T'.toFunctor.map (δᵣ F.functor.toFunctor m d)).app _ ≫ (T'.balance _ d _).hom ≫
      (T'.toFunctor.obj _).map (μₗ G.functor.toFunctor d n)) ≫
        (T'.toFunctor.obj _).map (δₗ G.functor.toFunctor d n) = _
    simp [← Functor.map_comp]
  · exact (X.iso_leftAction c m n).trans rfl
  · exact (X.iso_rightAction m n e).trans rfl

end Composites

end Canon
