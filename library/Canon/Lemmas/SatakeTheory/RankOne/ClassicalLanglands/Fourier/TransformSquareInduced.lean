import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.CechComparisonQuasiIso
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.TransformSquare
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.UntwistTransform

/-!
# The square of transforms at induced complexes

Suppose the base is covered by opens such that over every affine open `W` inside one of them each
intersection of the cover meets `f⁻¹W` in an affine open with affine inverse image in `Z` and a
monomial presentation of `P`. Then the map from the transform of the underlying complex to the
direct image of the de Rham transform is a quasi-isomorphism at every, possibly unbounded, complex
of induced D-modules.

## Main results

* `ClassicalLanglands.ConnectionAlong.quasiIso_transformSquare_induced`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (qcProp qcPushforward affineSections)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

/-- A natural map of complexes of quasi-coherent modules is a quasi-isomorphism at an object if the
underlying map is one on the sections over the affine opens inside members of an open cover. -/
theorem quasiIso_app_of_underlying {A : Type*} [Category* A] {B : Scheme.{u}}
    {T₁ T₂ : A ⥤ CochainComplex (qcProp B).FullSubcategory ℤ}
    {S₁ S₂ : A ⥤ HomologicalComplex B.Modules (ComplexShape.up ℤ)} (θ : T₁ ⟶ T₂) (η : S₁ ⟶ S₂)
    (h : Arrow.mk η = Arrow.mk (Functor.whiskerRight θ
      ((qcProp B).ι.mapHomologicalComplex (ComplexShape.up ℤ)))) {κ : Type*} (O : κ → B.Opens)
    (hO : ⨆ j, O j = ⊤) (N : A)
    (hη : ∀ W : B.Opens, IsAffineOpen W → (∃ j, W ≤ O j) →
      QuasiIso (((sectionsAt (R := B.ringCatSheaf) W).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (η.app N))) :
    QuasiIso (θ.app N) := by
  refine Scheme.Modules.quasiIso_of_affineSections O hO _ fun W hW hWO =>
    quasiIso_affineSections_of_underlying _ W ?_
  suffices ∀ a : Arrow (A ⥤ HomologicalComplex B.Modules (ComplexShape.up ℤ)), Arrow.mk η = a →
      QuasiIso (((sectionsAt (R := B.ringCatSheaf) W).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (a.hom.app N)) from this _ h
  rintro _ rfl
  exact hη W hW hWO

/-- The natural map underlying a lifted square. -/
theorem arrow_mk_liftSquare {A A₁ A₂ M S B ι : Type*} [Category* A] [Category* A₁] [Category* A₂]
    [Category* M] [Category* S] [Category* B] [HasZeroMorphisms A] [HasZeroMorphisms A₁]
    [HasZeroMorphisms A₂] [HasZeroMorphisms M] [HasZeroMorphisms S] [HasZeroMorphisms B]
    {P : ObjectProperty S} {Q : ObjectProperty B} {c : ComplexShape ι} {F₁ : A ⥤ A₁} {F₂ : A₁ ⥤ A₂}
    {H : A₂ ⥤ Q.FullSubcategory} {h₁ : F₁.PreservesZeroMorphisms} {h₂ : F₂.PreservesZeroMorphisms}
    {_ : (F₁ ⋙ F₂).PreservesZeroMorphisms} {hH : H.PreservesZeroMorphisms}
    {_ : (H ⋙ Q.ι).PreservesZeroMorphisms} {_ : Q.ι.PreservesZeroMorphisms}
    {K : HomologicalComplex A₂ c ⥤ HomologicalComplex A₂ c}
    {T : HomologicalComplex A c ⥤ HomologicalComplex M c}
    {L : HomologicalComplex M c ⥤ HomologicalComplex M c} {R : M ⥤ S} {G : S ⥤ B}
    {_ : R.PreservesZeroMorphisms} {_ : (R ⋙ G).PreservesZeroMorphisms}
    {hG : ∀ N : P.FullSubcategory, Q ((P.ι ⋙ G).obj N)}
    {hQ : (Q.lift (P.ι ⋙ G) hG).PreservesZeroMorphisms}
    {hT : ∀ N m, P (((T ⋙ L ⋙ R.mapHomologicalComplex c).obj N).X m)}
    (η : (F₁ ⋙ F₂).mapHomologicalComplex c ⋙ K ⋙ (H ⋙ Q.ι).mapHomologicalComplex c ⟶
      T ⋙ L ⋙ (R ⋙ G).mapHomologicalComplex c) :
    Arrow.mk η = Arrow.mk (Functor.whiskerRight (SatakeTheory.RankOne.liftSquare (h₁ := h₁)
      (h₂ := h₂) (hH := hH) (hG := hG) (hQ := hQ) (hT := hT) η) (Q.ι.mapHomologicalComplex c)) :=
  rfl

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z S : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] (p : Y ⟶ X) (ρ : Z ⟶ Y) {q : Z ⟶ S} {P₀ : Y.left.Modules} {P : Z.left.Modules}
  [P₀.IsQuasicoherent] [P.IsQuasicoherent]
  (ι₀ : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)
  {B : Scheme.{u}} {f : Y.left ⟶ B} {π : S.left ⟶ B} (w : ρ.left ≫ f = q.left ≫ π)

namespace ConnectionAlong

variable (C : ConnectionAlong (ρ ≫ p) q P) {n : ℕ} (F : Fin n → vectorFields X ⊤)
  (hF : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
    ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (F j))

/-- The pushed top inclusion at a complex of induced D-modules is a quasi-isomorphism on the
sections over an affine open with a monomial presentation. -/
theorem quasiIso_sections_pushedTopInclusion_induced {D : Y.left.Opens} {U : X.left.Opens}
    (h : D ≤ p.left ⁻¹ᵁ U) (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
    (hΦ : ∀ r, Φ.coeff r = mulOn X U r)
    (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1)
    (hι : IsMonomialPresentation p ρ ι₀ h Φ hΦ F hv C) (hU : IsAffineOpen U) (hD : IsAffineOpen D)
    (hρD : IsAffineOpen (ρ.left ⁻¹ᵁ D)) (M : CochainComplex (qcProp X.left).FullSubcategory ℤ) :
    QuasiIso (((sectionsAt (R := pulledBackSheaf f) D).mapHomologicalComplex
      (ComplexShape.up ℤ)).map ((C.pushedTopInclusion p ρ ι₀ w F hF).app
        (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))) := by
  refine quasiIso_sections_of_pushed w _ D fun φ hφ => ?_
  refine C.quasiIso_sections_deRhamTopInclusion p ρ ι₀ h Φ hΦ F hF hv hι hU hD hρD M φ fun a => ?_
  rw [hφ a]
  exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => rfl)

variable
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact q.left] [QuasiSeparated q.left]
  [QuasiCompact π] [QuasiSeparated π] {ι : Type} [LinearOrder ι] [Fintype ι]
  (V : ι → Y.left.Opens) (V' : ι → Z.left.Opens) [∀ s : Finset ι, QuasiCompact (s.inf V).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf V').ι] (hV : ∀ i, V' i ≤ ρ.left ⁻¹ᵁ V i)

/-- **The square is a quasi-isomorphism at induced complexes.** -/
theorem quasiIso_transformSquare_induced (hV' : ∀ i, V' i = ρ.left ⁻¹ᵁ V i) {κ : Type*}
    (O : κ → B.Opens) (hO : ⨆ j, O j = ⊤)
    (hpres : ∀ W : B.Opens, IsAffineOpen W → (∃ j, W ≤ O j) → ∀ s : Finset ι, s.Nonempty →
      ∃ (U : X.left.Opens) (h : s.inf V ⊓ f ⁻¹ᵁ W ≤ p.left ⁻¹ᵁ U)
        (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
        (hΦ : ∀ r, Φ.coeff r = mulOn X U r)
        (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1),
        IsAffineOpen U ∧ IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W) ∧
          IsAffineOpen (ρ.left ⁻¹ᵁ (s.inf V ⊓ f ⁻¹ᵁ W)) ∧
          IsMonomialPresentation p ρ ι₀ h Φ hΦ F hv C)
    (M : CochainComplex (qcProp X.left).FullSubcategory ℤ) :
    QuasiIso ((C.transformSquare p ρ ι₀ w F hF V V' hV).app
      (((induceQuasicoherent X).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) := by
  refine quasiIso_app_of_underlying (C.transformSquare p ρ ι₀ w F hF V V' hV)
    (cechComparison w hV (C.pushedTopInclusion p ρ ι₀ w F hF))
    (arrow_mk_liftSquare _) O hO _ fun W hW hWO =>
      quasiIso_sections_cechComparison w hV _ hV' _ W fun s hs => ?_
  obtain ⟨U, h, Φ, hΦ, hv, hU, hD, hρD, hι⟩ := hpres W hW hWO s hs
  exact C.quasiIso_sections_pushedTopInclusion_induced p ρ ι₀ w F hF h Φ hΦ hv hι hU hD hρD M

end ConnectionAlong

end SatakeTheory.RankOne.ClassicalLanglands

end
