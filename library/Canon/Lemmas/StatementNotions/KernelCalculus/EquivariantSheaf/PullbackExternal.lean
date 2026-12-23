/-
Derived pullback of external products.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.DerivedTensorAssocOfExternal
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackExternalResolution
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PullbackTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.Homology.DerivedBifunctorExchange

/-!
# Derived pullback of external products

The derived pullback along a product of morphisms takes derived external products to derived
external products of derived pullbacks, naturally and with no boundedness.  So derived pullback
commutes with derived tensor products, and derived tensor products are associative.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPullbackExternalIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPullbackTensorIso`
* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedTensorAssoc`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule
  KernelCalculus.CategoryTheory.Linear.RightModule ComplexShape

open HomologicalComplex₂ KernelCalculus.HomologicalComplex₂

noncomputable section

namespace KernelCalculus.HomologicalComplex₂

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

/-- Derived totalisations after derived bifunctors, for functors known by what they lift. -/
theorem nonempty_derivedBifunctorExchange
    (F₀ : A₁ ⥤ A₂ ⥤ A) [F₀.Additive] [∀ M, (F₀.obj M).Additive]
    (F : B₁ ⥤ B₂ ⥤ B) [F.Additive] [∀ M, (F.obj M).Additive]
    {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] {T : A ⥤ B} [T.Additive]
    [∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J) T]
    (τ : Φ ⟶ T ⋙ HomologicalComplex.single B (up ℤ) 0)
    {D : DerivedCategory A ⥤ DerivedCategory B} {h} (hD : D = derivedTotalisation Φ h)
    {Φ₁ : A₁ ⥤ CochainComplex B₁ ℤ} [Φ₁.Additive] {T₁ : A₁ ⥤ B₁} [T₁.Additive]
    [∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J) T₁]
    {D₁ : DerivedCategory A₁ ⥤ DerivedCategory B₁} {h₁} (hD₁ : D₁ = derivedTotalisation Φ₁ h₁)
    {Φ₂ : A₂ ⥤ CochainComplex B₂ ℤ} [Φ₂.Additive] {T₂ : A₂ ⥤ B₂} [T₂.Additive]
    [∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J) T₂]
    {D₂ : DerivedCategory A₂ ⥤ DerivedCategory B₂} {h₂} (hD₂ : D₂ = derivedTotalisation Φ₂ h₂)
    {C₁ : A₁ ⥤ CochainComplex A₁ ℤ} [C₁.Additive] {C₂ : A₂ ⥤ CochainComplex A₂ ℤ} [C₂.Additive]
    (r₁ : totalisation C₁ ⟶ 𝟭 _) (hr₁ : ∀ K, QuasiIso (r₁.app K))
    (r₂ : totalisation C₂ ⟶ 𝟭 _) (hr₂ : ∀ L, QuasiIso (r₂.app L))
    {E₀ : CochainComplex A₁ ℤ ⥤ CochainComplex A₂ ℤ ⥤ CochainComplex A ℤ}
    (hE₀ : E₀ = F₀.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (totalFunctor A (up ℤ) (up ℤ) (up ℤ)))
    {i₀} {E₀' : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory A}
    (hE₀' : E₀' = Localization.lift₂
      (W₁ := HomologicalComplex.quasiIso A₁ (up ℤ)) (W₂ := HomologicalComplex.quasiIso A₂ (up ℤ))
      (E₀ ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) i₀
      DerivedCategory.Q DerivedCategory.Q)
    {E : CochainComplex B₁ ℤ ⥤ CochainComplex B₂ ℤ ⥤ CochainComplex B ℤ}
    (hE : E = F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (totalFunctor B (up ℤ) (up ℤ) (up ℤ)))
    {i} {E' : DerivedCategory B₁ ⥤ DerivedCategory B₂ ⥤ DerivedCategory B}
    (hE' : E' = Localization.lift₂
      (W₁ := HomologicalComplex.quasiIso B₁ (up ℤ)) (W₂ := HomologicalComplex.quasiIso B₂ (up ℤ))
      (E ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q) i
      DerivedCategory.Q DerivedCategory.Q)
    (e : T₁ ⋙ F ⋙ (Functor.whiskeringLeft _ _ _).obj T₂ ≅
      F₀ ⋙ (Functor.whiskeringRight _ _ _).obj T)
    (e₁ : C₁ ⋙ T₁.mapHomologicalComplex (up ℤ) ≅ Φ₁)
    (e₂ : C₂ ⋙ T₂.mapHomologicalComplex (up ℤ) ≅ Φ₂)
    (hτ : ∀ K L, TotalisesToQuasiIso τ
      ((E₀.obj ((totalisation C₁).obj K)).obj ((totalisation C₂).obj L))) :
    Nonempty (E₀' ⋙ (Functor.whiskeringRight _ _ _).obj D ≅
      D₁ ⋙ E' ⋙ (Functor.whiskeringLeft _ _ _).obj D₂) := by
  subst hD hD₁ hD₂ hE₀ hE hE₀' hE'
  exact ⟨derivedBifunctorExchangeIso F₀ F τ h h₁ h₂ r₁ hr₁ r₂ hr₂ _
    (Localization.instLifting₂Lift₂ _ i₀ DerivedCategory.Q DerivedCategory.Q) _
    (Localization.instLifting₂Lift₂ _ i DerivedCategory.Q DerivedCategory.Q) e e₁ e₂ hτ⟩

end KernelCalculus.HomologicalComplex₂

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'}

variable (φ : Map X X') (ψ : Map Y Y')

/-- The derived pullback of an external product is isomorphic to the external product of the
derived pullbacks. -/
theorem nonempty_derivedPullbackExternalIso :
    Nonempty (derivedExternalProduct X' Y' ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.prodMap φ ψ)) ≅
      derivedPullback φ ⋙ derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback ψ)) :=
  nonempty_derivedBifunctorExchange (externalProduct X' Y') (externalProduct X Y) (prodAug φ ψ)
    (D := derivedPullback (Map.prodMap φ ψ)) rfl (D₁ := derivedPullback φ) rfl
    (D₂ := derivedPullback ψ) rfl
    (totalisationCoverAug ℂ X'.Site) quasiIso_totalisationCoverAug
    (totalisationCoverAug ℂ Y'.Site) quasiIso_totalisationCoverAug
    (E₀ := externalTotal X' Y') rfl (E₀' := derivedExternalProduct X' Y') rfl
    (E := externalTotal X Y) rfl (E' := derivedExternalProduct X Y) rfl
    (tensorExternalIso φ ψ).symm (coverBarIso φ.bimodule) (coverBarIso ψ.bimodule)
    (totalisesToQuasiIso_externalTotal φ ψ)

/-- **The derived pullback of an external product is the external product of the derived
pullbacks**, naturally in both variables. -/
def derivedPullbackExternalIso :
    derivedExternalProduct X' Y' ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedPullback (Map.prodMap φ ψ)) ≅
      derivedPullback φ ⋙ derivedExternalProduct X Y ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback ψ) :=
  (nonempty_derivedPullbackExternalIso φ ψ).some

/-- **The derived pullback of a derived tensor product is the derived tensor product of the
derived pullbacks.** -/
def derivedPullbackTensorIso {Y : GradedRingDiagram Q} (φ : Map X Y) :
    derivedTensor Y ⋙ (Functor.whiskeringRight _ _ _).obj (derivedPullback φ) ≅
      derivedPullback φ ⋙ derivedTensor X ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedPullback φ) :=
  derivedPullbackTensorIsoOfExternal φ (derivedPullbackExternalIso φ φ)

/-- **The derived tensor product is associative**, naturally in the three variables. -/
def derivedTensorAssoc (X : GradedRingDiagram P) :
    bifunctorComp₁₂ (derivedTensor X) (derivedTensor X) ≅
      bifunctorComp₂₃ (derivedTensor X) (derivedTensor X) :=
  derivedTensorAssocOfExternal X (derivedPullbackExternalIso _ _) (derivedPullbackExternalIso _ _)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
