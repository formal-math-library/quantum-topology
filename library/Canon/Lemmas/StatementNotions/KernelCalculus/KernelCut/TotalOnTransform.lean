/-
Transforms whose last step is an alternating Čech totalisation.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelCut.InducedTransform

/-!
# Obstructions and transforms ending in an alternating Čech totalisation

For a transform induced step by step whose last step is a totalisation over a family of systems,
the lift is the totalisation of the composite systems and its twist comes from two squares of
functors.  So only the twist of the first three steps remains a hypothesis.

## Main results

* `KernelCalculus.KhovanovStudies.KernelCut.map_obstruction_transform_totalOn`
-/

universe w w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

open CategoryTheory KernelCalculus.CategoryTheory Category Limits SquareZeroThickening ComplexShape

open KhovanovStudies.KernelTransform

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelCut

open AlternatingCech

/-- A map of functors of complexes is a quasi-isomorphism at a complex.  Named, so that two
spellings of the functors are compared on their own rather than through the component. -/
def QuasiIsoApp {A B : Type*} [Category* A] [Category* B] [Abelian B]
    {F G : A ⥤ CochainComplex B ℤ} (β : F ⟶ G) (M : A) : Prop :=
  QuasiIso (β.app M)

/-- A component that is a quasi-isomorphism. -/
theorem QuasiIsoApp.intro {A B : Type*} [Category* A] [Category* B] [Abelian B]
    {F G : A ⥤ CochainComplex B ℤ} {β : F ⟶ G} {M : A} (h : QuasiIso (β.app M)) :
    QuasiIsoApp β M :=
  h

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
  {T : C₁ ⥤ C₁} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {T₁ : Cw ⥤ Cw} [T₁.Additive] [PreservesFiniteLimits T₁] [PreservesFiniteColimits T₁]
  {H : C₂ ⥤ C₂} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {TV : CochainComplex Cv ℤ ⥤ CochainComplex Cv ℤ}
  {TY : DerivedCategory Cv ⥤ DerivedCategory Cv}
  {ι : Type w} [LinearOrder ι] [Fintype ι] {S : Cw ⥤ Finset ι ⥤ C₂} [S.Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U) [CochainComplex.MapsQuasiIsos (totalOn S hU)]
  [∀ s, PreservesFiniteLimits (S ⋙ (evaluation (Finset ι) C₂).obj s)]
  [∀ s, PreservesFiniteColimits (S ⋙ (evaluation (Finset ι) C₂).obj s)]

/-- **A transform ending in a totalisation over systems carries obstructions to obstructions** to
the totalisation of composite systems. -/
theorem map_obstruction_transform_totalOn (s₁ : Induced q')
    (s₂ : Induced (E'.flip.obj (DerivedCategory.Q.obj a))) (s₃ : Induced Δ')
    {E : CochainComplex Cw ℤ ⥤ CochainComplex Cw ℤ ⥤ CochainComplex Cv ℤ}
    (b : s₂.functor ≅ E.flip.obj a)
    {e₂ : TwoSquare DerivedCategory.Q (E.flip.obj a) (E'.flip.obj (DerivedCategory.Q.obj a))
      DerivedCategory.Q}
    (he₂ : ∀ x, s₂.iso.hom.app x ≫ DerivedCategory.Q.map (b.hom.app x) = e₂.natTrans.app x)
    {σV : DerivedCategory.Q ⋙ TY ≅ TV ⋙ DerivedCategory.Q}
    (d₁ : T.mapHomologicalComplex (up ℤ) ⋙ s₁.functor ⟶
      s₁.functor ⋙ T₁.mapHomologicalComplex (up ℤ))
    (d₂ : T₁.mapHomologicalComplex (up ℤ) ⋙ E ⟶
      E ⋙ (Functor.whiskeringRight _ _ _).obj TV)
    (d₃ : TV ⋙ s₃.functor ⟶ s₃.functor ⋙ T₁.mapHomologicalComplex (up ℤ))
    (p : T.mapDerivedCategory ⋙ q' ≅ q' ⋙ T₁.mapDerivedCategory)
    (l : T₁.mapDerivedCategory ⋙ E' ≅ E' ⋙ (Functor.whiskeringRight _ _ _).obj TY)
    (k : TY ⋙ Δ' ≅ Δ' ⋙ T₁.mapDerivedCategory)
    (t : T₁.mapDerivedCategory ⋙ E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ' ≅
      (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') ⋙
        (Functor.whiskeringRight _ _ _).obj T₁.mapDerivedCategory)
    (ht : ∀ x, (t.hom.app x).app (DerivedCategory.Q.obj a) =
      Δ'.map ((l.hom.app x).app (DerivedCategory.Q.obj a)) ≫
        k.hom.app ((E'.obj x).obj (DerivedCategory.Q.obj a)))
    (h₁ : Corresponds T.mapDerivedCategoryFactors T₁.mapDerivedCategoryFactors s₁.iso.hom d₁ p.hom)
    (h₂ : Corresponds T₁.mapDerivedCategoryFactors σV e₂ (atSecond d₂ a)
      (((flipFunctor _ _ _).map l.hom).app (DerivedCategory.Q.obj a)))
    (h₃ : Corresponds σV T₁.mapDerivedCategoryFactors s₃.iso.hom d₃ k.hom)
    {F : C₁ ⥤ Cw} [F.Additive] (u : T ⋙ F ≅ F ⋙ T₁)
    (r : T₁ ⋙ S ≅ S ⋙ (Functor.whiskeringRight (Finset ι) C₂ C₂).obj H)
    (β : s₁.functor ⋙ E.flip.obj a ⋙ s₃.functor ⟶ F.mapHomologicalComplex (up ℤ))
    {M : CochainComplex C₁ ℤ}
    (hin : FloerLinks.ThreeStepsSquare d₁ d₂ d₃ β (FloerLinks.squareMap u) M)
    (hβ : QuasiIsoApp β M)
    (L : Lift 𝔗 𝔖) (𝔠 : 𝔗.Cover) (𝔠' : 𝔖.Cover)
    (e : DerivedCategory.Q ⋙ T.mapDerivedCategory ≅ 𝔗.T ⋙ DerivedCategory.Q)
    (e' : DerivedCategory.Q ⋙ H.mapDerivedCategory ≅ 𝔖.T ⋙ DerivedCategory.Q)
    (hT : 𝔗.T = T.mapHomologicalComplex (up ℤ)) (hT' : 𝔖.T = H.mapHomologicalComplex (up ℤ))
    (hG : L.G = totalOn (F ⋙ S) hU) (htw : HEq L.twist (systemTrans hU (composeSquares u r).hom))
    (he : HEq e T.mapDerivedCategoryFactors) (he' : HEq e' H.mapDerivedCategoryFactors)
    (P : 𝔗.Presentation M) (hW : 𝔖.IsFlat (L.G'.obj P.W))
    {X : DerivedCategory C₁} (i : DerivedCategory.Q.obj M ≅ X) :
    (q' ⋙ (E'.flip.obj (DerivedCategory.Q.obj a) ⋙ Δ') ⋙ CochainComplex.descend (totalOn S hU)).map
        ((𝔠.obstruction T.mapDerivedCategory e).app X) ≫
      ((q' ⋙ (E'.flip.obj (DerivedCategory.Q.obj a) ⋙ Δ') ⋙
        CochainComplex.descend (totalOn S hU)).commShiftIso (2 : ℤ)).hom.app
        (T.mapDerivedCategory.obj X) ≫
      (((Functor.transformCommIso (E' ⋙ (Functor.whiskeringRight _ _ _).obj Δ') p t
        (Functor.isoWhiskerRight (CochainComplex.descendMapIso T₁).symm _ ≪≫
          (CochainComplex.descendComp _ (totalOn S hU)).symm ≪≫
          CochainComplex.descendNatIso (totalOnPrecompIso S hU T₁ ≪≫ totalOnIso hU r ≪≫
            (totalOnPostcompIso S hU H).symm) ≪≫
          CochainComplex.descendComp (totalOn S hU) _ ≪≫
          Functor.isoWhiskerLeft _ (CochainComplex.descendMapIso H))).hom.app
        (DerivedCategory.Q.obj a)).app X)⟦(2 : ℤ)⟧' =
      (𝔠'.obstruction H.mapDerivedCategory e').app
        ((q' ⋙ (E'.flip.obj (DerivedCategory.Q.obj a) ⋙ Δ') ⋙
          CochainComplex.descend (totalOn S hU)).obj X) :=
  have : QuasiIso (β.app M) := hβ
  map_obstruction_transform s₁ s₂ s₃ (Induced.ofTotalOn S hU) b he₂ d₁ d₂ d₃ _ p l k _ t ht h₁ h₂ h₃
    (corresponds_descend (totalOn S hU) T₁ H
      (totalOnPrecompIso S hU T₁ ≪≫ totalOnIso hU r ≪≫ (totalOnPostcompIso S hU H).symm))
    β (totalOnPrecompIso S hU F) hin
    (FloerLinks.totalOn_map_comp_systemTrans_app hU u r M)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (CochainComplex.MapsQuasiIsos.quasiIso_map (F := totalOn S hU) (β.app M))) L 𝔠 𝔠' e e' hT hT'
        hG htw he he' P hW i

end KernelCalculus.KhovanovStudies.KernelCut

end
