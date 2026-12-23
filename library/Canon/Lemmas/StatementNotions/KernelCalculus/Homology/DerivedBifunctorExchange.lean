/-
Derived totalisations after derived bifunctors.
-/
import Canon.Lemmas.CategoryTheory.Localization.ResolvedBifunctor
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.TotalisationQuasiIsoTotal

/-!
# Derived totalisations after derived bifunctors

If an augmented complex-valued functor resolves a functor `T` on the values of a bifunctor at
resolved complexes, and `T` carries that bifunctor to a second one along `T₁` and `T₂`, then the
derived totalisation after the first derived bifunctor is the second derived bifunctor after the
derived totalisations resolving `T₁` and `T₂`.

## Main results

* `KernelCalculus.HomologicalComplex₂.derivedBifunctorExchangeIso`
-/

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.HomologicalComplex₂

open _root_.HomologicalComplex₂

variable {A₁ A₂ A B₁ B₂ B : Type*} [Category* A₁] [Category* A₂] [Category* A] [Category* B₁]
  [Category* B₂] [Category* B] [Abelian A₁] [Abelian A₂] [Abelian A] [Abelian B₁] [Abelian B₂]
  [Abelian B]
  [∀ K : HomologicalComplex₂ A₁ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ A (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B₁ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [HasDerivedCategory A₁] [HasDerivedCategory A₂] [HasDerivedCategory A] [HasDerivedCategory B₁]
  [HasDerivedCategory B₂] [HasDerivedCategory B]
  (F₀ : A₁ ⥤ A₂ ⥤ A) [F₀.Additive] [∀ M, (F₀.obj M).Additive]
  (F : B₁ ⥤ B₂ ⥤ B) [F.Additive] [∀ M, (F.obj M).Additive]
  {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {T : A ⥤ B} [T.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) T]
  (τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0)
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ DerivedCategory.Q))
  {Φ₁ : A₁ ⥤ CochainComplex B₁ ℤ} [Φ₁.Additive] {T₁ : A₁ ⥤ B₁} [T₁.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) T₁]
  (h₁ : (HomologicalComplex.quasiIso A₁ (up ℤ)).IsInvertedBy
    (totalisation Φ₁ ⋙ DerivedCategory.Q))
  {Φ₂ : A₂ ⥤ CochainComplex B₂ ℤ} [Φ₂.Additive] {T₂ : A₂ ⥤ B₂} [T₂.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) T₂]
  (h₂ : (HomologicalComplex.quasiIso A₂ (up ℤ)).IsInvertedBy
    (totalisation Φ₂ ⋙ DerivedCategory.Q))
  {C₁ : A₁ ⥤ CochainComplex A₁ ℤ} [C₁.Additive] {C₂ : A₂ ⥤ CochainComplex A₂ ℤ} [C₂.Additive]
  (r₁ : totalisation C₁ ⟶ 𝟭 _) (hr₁ : ∀ K, QuasiIso (r₁.app K))
  (r₂ : totalisation C₂ ⟶ 𝟭 _) (hr₂ : ∀ L, QuasiIso (r₂.app L))
  (E₀' : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory A)
  (l₀ : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
    ((F₀.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
      (totalFunctor A (up ℤ) (up ℤ) (up ℤ))) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) E₀')
  (E' : DerivedCategory B₁ ⥤ DerivedCategory B₂ ⥤ DerivedCategory B)
  (l : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso B₁ (up ℤ)) (HomologicalComplex.quasiIso B₂ (up ℤ))
    ((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙ (Functor.whiskeringRight _ _ _).obj
      (totalFunctor B (up ℤ) (up ℤ) (up ℤ))) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) E')
  (e : T₁ ⋙ F ⋙ (Functor.whiskeringLeft _ _ _).obj T₂ ≅
    F₀ ⋙ (Functor.whiskeringRight _ _ _).obj T)
  (e₁ : C₁ ⋙ T₁.mapHomologicalComplex (up ℤ) ≅ Φ₁)
  (e₂ : C₂ ⋙ T₂.mapHomologicalComplex (up ℤ) ≅ Φ₂)
  (hτ : ∀ K L, TotalisesToQuasiIso τ (((F₀.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
    (Functor.whiskeringRight _ _ _).obj (totalFunctor A (up ℤ) (up ℤ) (up ℤ))).obj
      ((totalisation C₁).obj K)).obj ((totalisation C₂).obj L)))

include hr₁ hr₂ in
/-- **A derived totalisation after a derived bifunctor is a derived bifunctor after derived
totalisations.** -/
def derivedBifunctorExchangeIso :
    E₀' ⋙ (Functor.whiskeringRight _ _ _).obj (derivedTotalisation Φ h) ≅
      derivedTotalisation Φ₁ h₁ ⋙ E' ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedTotalisation Φ₂ h₂) :=
  letI := l₀
  letI := l
  Localization.lift₂ResolvedExchangeIso DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso A₁ (up ℤ)) (HomologicalComplex.quasiIso A₂ (up ℤ))
    r₁ (fun K => (HomologicalComplex.mem_quasiIso_iff _).2 (hr₁ K))
    r₂ (fun L => (HomologicalComplex.mem_quasiIso_iff _).2 (hr₂ L))
    (HomologicalComplex.quasiIso B₁ (up ℤ)) (HomologicalComplex.quasiIso B₂ (up ℤ))
    E₀' E' (derivedTotalisationFactors Φ h) (totalAugmentation τ)
    (fun K L => TotalisesToQuasiIso.isIso_Q_map τ (hτ K L))
    (derivedTotalisationFactors Φ₁ h₁) (derivedTotalisationFactors Φ₂ h₂)
    (Functor.mapBifunctorTotalTransportIso e).symm
    ((totalisationMapIso T₁ C₁).symm ≪≫ totalisationIso e₁)
    ((totalisationMapIso T₂ C₂).symm ≪≫ totalisationIso e₂)

end KernelCalculus.HomologicalComplex₂

end
