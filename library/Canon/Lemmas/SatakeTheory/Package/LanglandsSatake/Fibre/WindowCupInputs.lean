import Canon.Lemmas.LanglandsSatake.Fibre.TransportDerivation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointIota
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.UnitProductClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowDeterminant

/-!
# The determinant classes as classes of windows

On the windows as smooth spaces the determinant classes of the lattices of graphs pull back along
the composition to the sum of the classes of the two factors. Through the products of the functions
of the point, the inverse image of a determinant class of a factor to a product is that class times
the unit: the inputs that make cup product with the determinant class a derivation of the monoidal
structure on cohomology.

## Main definitions

* `LanglandsSatake.pointCup`, `LanglandsSatake.windowCup`, `LanglandsSatake.windowCupFst`,
  `LanglandsSatake.windowCupSnd`.

## Main results

* `LanglandsSatake.gradedPre_gradedMap_windowCup`: the classes add.
* `LanglandsSatake.gradedPre_extClasses_pointDeterminantClass_fst`,
  `LanglandsSatake.gradedPre_extClasses_pointDeterminantClass_snd`: classes times units.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

open SmoothSpace

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt smooth_graphAmbient_prod
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (j : Fin ρ.count)

/-- A determinant class in the spelling of the functions of the point. -/
def pointCup (Q : SmoothSpace k) {N : ℕ} (φ : Q.toOver ⟶ ρ.latticeAmbient N k) :
    ∀ n, Ext (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k))
      (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k)) n :=
  pointDeterminantClass j (toPoint Q).map φ

/-- The determinant class of the lattices of the graphs of a window. -/
def windowCup (a b : ℕ) :
    ∀ n, Ext (((smoothPullbackSystem k).pull (toPoint (windowSpace ρ a b))).obj (pointModule k))
      (((smoothPullbackSystem k).pull (toPoint (windowSpace ρ a b))).obj (pointModule k)) n :=
  pointCup ρ j (windowSpace ρ a b) (graphLattice ρ a b)

/-- The class of the upper of two windows on their product. -/
def windowCupFst (a b c : ℕ) :
    ∀ n, Ext (((smoothPullbackSystem k).pull (toPoint
        (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
          (windowSpace ρ a b)))).obj (pointModule k))
      (((smoothPullbackSystem k).pull (toPoint
        (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
          (windowSpace ρ a b)))).obj (pointModule k)) n :=
  pointCup ρ j (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b))
    ((prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _) ≫ graphLattice ρ b c)

/-- The class of the lower of two windows on their product. -/
def windowCupSnd (a b c : ℕ) :
    ∀ n, Ext (((smoothPullbackSystem k).pull (toPoint
        (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
          (windowSpace ρ a b)))).obj (pointModule k))
      (((smoothPullbackSystem k).pull (toPoint
        (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
          (windowSpace ρ a b)))).obj (pointModule k)) n :=
  pointCup ρ j (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b))
    ((prod.snd : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _) ≫ graphLattice ρ a b)

theorem isEven_windowCup (a b : ℕ) : IsEven (windowCup ρ j a b) :=
  isEven_pointDeterminantClass j _ _

/-! ### The classes on a space equal to a product -/

section OfEq

variable {X Y Z T : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth T.hom]

/-- `pointDeterminantClass_graphComp` on a space equal to the product. -/
theorem pointDeterminantClass_graphComp_of_eq {a b c : ℕ}
    (hZ : Z = (graphAmbient ρ b c ⨯ graphAmbient ρ a b)) (p : Z ⟶ T)
    {μ : Z ⟶ graphAmbient ρ a c} (hμ : HEq μ (graphComp ρ a b c))
    {v : Z ⟶ graphAmbient ρ b c}
    (hv : HEq v (prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _))
    {w : Z ⟶ graphAmbient ρ a b}
    (hw : HEq w (prod.snd : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _)) :
    pointDeterminantClass j p (μ ≫ graphLattice ρ a c) =
      pointDeterminantClass j p (v ≫ graphLattice ρ b c) +
        pointDeterminantClass j p (w ≫ graphLattice ρ a b) := by
  subst hZ
  obtain rfl := eq_of_heq hμ
  obtain rfl := eq_of_heq hv
  obtain rfl := eq_of_heq hw
  exact pointDeterminantClass_graphComp j p

variable [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom] {a : X ⟶ T} {b : Y ⟶ T}
  {r : X ⨯ Y ⟶ T} {N : ℕ}
  {ι : (modulePullback r).obj (structureModule T) ⟶
    ((externalProduct X Y).obj ((modulePullback a).obj (structureModule T))).obj
      ((modulePullback b).obj (structureModule T))}
  (hι : Carries r ι (oneSection T ⊤) ((externalPairing X Y _ _).app (a.left ⁻¹ᵁ ⊤) (b.left ⁻¹ᵁ ⊤)
    (transferUnitOn a (structureModule T) le_rfl (oneSection T ⊤))
    (transferUnitOn b (structureModule T) le_rfl (oneSection T ⊤))))
  {G : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {R : SheafOfModules.{u} (differentialOperatorSheaf Z)} {ι₀ : R ⟶ (G.obj A).obj B}
  {C₁ : ∀ n, Ext R R n} {r₁ : Z ⟶ T} {ψ : Z ⟶ ρ.latticeAmbient N k}

include hι

omit [Smooth (X ⨯ Y).hom] in
/-- A determinant class of the first factor times the unit, for any spelling of the product. -/
theorem gradedPre_gradedMap_pointDeterminantClass_fst
    [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [PreservesFiniteLimits (modulePullback (prod.fst : X ⨯ Y ⟶ X))]
    [PreservesFiniteColimits (modulePullback (prod.fst : X ⨯ Y ⟶ X))] {e : prod.fst ≫ a = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback prod.fst).obj ((modulePullback a).obj (structureModule T))}
    (hγ : IsPullbackComposition e (structureModule T) γ) {φ : X ⟶ ρ.latticeAmbient N k}
    (hZ : Z = (X ⨯ Y)) (hG : HEq G (externalProduct X Y))
    (hA : A = (modulePullback a).obj (structureModule T))
    (hB : B = (modulePullback b).obj (structureModule T))
    (hr : HEq r₁ r) (hR : R = (modulePullback r₁).obj (structureModule T))
    {_ : (G.flip.obj B).Additive} {_ : PreservesFiniteLimits (G.flip.obj B)}
    {_ : PreservesFiniteColimits (G.flip.obj B)} (h₀ : HEq ι₀ ι) {C : ∀ n, Ext A A n}
    (hC : HEq C (pointDeterminantClass j a φ))
    (hψ : HEq ψ ((prod.fst : X ⨯ Y ⟶ X) ≫ φ)) (hC₁ : HEq C₁ (pointDeterminantClass j r₁ ψ)) :
    gradedPre ι₀ (LanglandsSatake.gradedMap (G.flip.obj B) C) = gradedPost C₁ ι₀ := by
  subst hZ hA hB
  obtain rfl := eq_of_heq hr
  subst hR
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq h₀
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hψ
  obtain rfl := eq_of_heq hC₁
  exact gradedPre_gradedMap_fst hι hγ (gradedPre_gradedMap_pointDeterminantClass j e hγ φ)

omit [Smooth (X ⨯ Y).hom] in
/-- A determinant class of the second factor times the unit, for any spelling of the product. -/
theorem gradedPre_gradedMap_pointDeterminantClass_snd
    [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [PreservesFiniteLimits (modulePullback (prod.snd : X ⨯ Y ⟶ Y))]
    [PreservesFiniteColimits (modulePullback (prod.snd : X ⨯ Y ⟶ Y))] {e : prod.snd ≫ b = r}
    {γ : (modulePullback r).obj (structureModule T) ⟶
      (modulePullback prod.snd).obj ((modulePullback b).obj (structureModule T))}
    (hγ : IsPullbackComposition e (structureModule T) γ) {φ : Y ⟶ ρ.latticeAmbient N k}
    (hZ : Z = (X ⨯ Y)) (hG : HEq G (externalProduct X Y))
    (hA : A = (modulePullback a).obj (structureModule T))
    (hB : B = (modulePullback b).obj (structureModule T))
    (hr : HEq r₁ r) (hR : R = (modulePullback r₁).obj (structureModule T))
    {_ : (G.obj A).Additive} {_ : PreservesFiniteLimits (G.obj A)}
    {_ : PreservesFiniteColimits (G.obj A)} (h₀ : HEq ι₀ ι) {C : ∀ n, Ext B B n}
    (hC : HEq C (pointDeterminantClass j b φ))
    (hψ : HEq ψ ((prod.snd : X ⨯ Y ⟶ Y) ≫ φ)) (hC₁ : HEq C₁ (pointDeterminantClass j r₁ ψ)) :
    gradedPre ι₀ (LanglandsSatake.gradedMap (G.obj A) C) = gradedPost C₁ ι₀ := by
  subst hZ hA hB
  obtain rfl := eq_of_heq hr
  subst hR
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq h₀
  obtain rfl := eq_of_heq hC
  obtain rfl := eq_of_heq hψ
  obtain rfl := eq_of_heq hC₁
  exact gradedPre_gradedMap_snd hι hγ (gradedPre_gradedMap_pointDeterminantClass j e hγ φ)

end OfEq

/-- The class of a composite window pulls back to the sum of the classes of the factors, on any
space equal to the product of two windows. -/
theorem gradedPre_gradedMap_windowCup_on (a b c : ℕ) {Q : SmoothSpace k}
    (hQ : Q.toOver = (graphAmbient ρ b c ⨯ graphAmbient ρ a b)) {μ : Q ⟶ windowSpace ρ a c}
    (hμ : HEq μ.map (graphComp ρ a b c)) (e : μ ≫ toPoint (windowSpace ρ a c) = toPoint Q)
    {v : Q.toOver ⟶ graphAmbient ρ b c}
    (hv : HEq v (prod.fst : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _))
    {w : Q.toOver ⟶ graphAmbient ρ a b}
    (hw : HEq w (prod.snd : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ _))
    {C₁ C₂ : ∀ n, Ext (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k))
      (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k)) n}
    (h₁ : C₁ = pointCup ρ j Q (v ≫ graphLattice ρ b c))
    (h₂ : C₂ = pointCup ρ j Q (w ≫ graphLattice ρ a b)) :
    gradedPre (((smoothPullbackSystem k).compMap μ _ _ e).app (pointModule k))
        (LanglandsSatake.gradedMap ((smoothPullbackSystem k).pull μ) (windowCup ρ j a c)) =
      gradedPost (C₁ + C₂) (((smoothPullbackSystem k).compMap μ _ _ e).app (pointModule k)) := by
  subst h₁ h₂
  have := Q.smooth
  have := preservesFiniteLimits_pullback μ
  have := preservesFiniteColimits_pullback μ
  refine (gradedPre_gradedMap_pointDeterminantClass j (congrArg SmoothSpace.Hom.map e)
    (isPullbackComposition_compMap k μ _ e (pointModule k)) (graphLattice ρ a c)).trans ?_
  exact congrArg (fun x => gradedPost x _)
    (pointDeterminantClass_graphComp_of_eq ρ j hQ _ hμ hv hw)

/-- **The classes of two windows add**: the class of the composite window pulls back to their
sum, along any map equal to the composition. -/
theorem gradedPre_gradedMap_windowCup (a b c : ℕ)
    {μ : ((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b) ⟶
      windowSpace ρ a c} (hμ : μ = windowMult ρ a b c)
    (e : μ ≫ toPoint (windowSpace ρ a c) = toPoint
      (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b))) :
    gradedPre (((smoothPullbackSystem k).compMap μ _ _ e).app (pointModule k))
        (LanglandsSatake.gradedMap ((smoothPullbackSystem k).pull μ) (windowCup ρ j a c)) =
      gradedPost (windowCupFst ρ j a b c + windowCupSnd ρ j a b c)
        (((smoothPullbackSystem k).compMap μ _ _ e).app (pointModule k)) :=
  gradedPre_gradedMap_windowCup_on ρ j a b c
    (Q := ((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b))
    rfl (heq_of_eq (congrArg SmoothSpace.Hom.map hμ)) e HEq.rfl HEq.rfl rfl rfl

/-! ### Classes times units -/

variable {P Q : SmoothSpace k} {N : ℕ}

omit [CharZero k] in
/-- The maps of equal spaces to the point. -/
private theorem heq_toPoint {S S' : SmoothSpace k} (h : S = S') :
    HEq (toPoint S).map (toPoint S').map := by
  subst h
  rfl

section SystemPart

variable (E : ExternalSystem (smoothPullbackSystem k)) (hE : (E.tensor.obj P).obj Q = P.prod Q)
  (hG : HEq (E.ext P Q) (externalProduct P.toOver Q.toOver)) {A : P.Modules} {B : Q.Modules}
  (hA : A = ((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k))
  (hB : B = ((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k))
  {R : ((E.tensor.obj P).obj Q).Modules}
  (hR : R = ((smoothPullbackSystem k).pull (toPoint ((E.tensor.obj P).obj Q))).obj (pointModule k))
  {ι : R ⟶ ((E.ext P Q).obj A).obj B} (hι : HEq ι (pointIota P Q)) {C₁ : ∀ n, Ext R R n}
  {ψ : ((E.tensor.obj P).obj Q).toOver ⟶ ρ.latticeAmbient N k}
  (hC₁ : HEq C₁ (pointDeterminantClass j (toPoint ((E.tensor.obj P).obj Q)).map ψ))

include hE hG hA hB hR hι hC₁

private theorem gradedPre_extClasses_fst_of_heq {φ : P.toOver ⟶ ρ.latticeAmbient N k}
    (hψ : HEq ψ ((prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) ≫ φ)) {C : ∀ n, Ext A A n}
    (hC : HEq C (pointDeterminantClass j (toPoint P).map φ)) :
    gradedPre ι (E.extClasses C (gradedOf (𝟙 B))) = gradedPost C₁ ι :=
  by
  have : Smooth (P.toOver ⨯ Q.toOver).hom := (P.prod Q).smooth
  let F : P.prod Q ⟶ P := ⟨prod.fst, by rw [← Over.prodLeftIsoPullback_hom_fst]; infer_instance⟩
  have := preservesFiniteLimits_pullback F
  have := preservesFiniteColimits_pullback F
  have : EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf P.toOver)) :=
    enoughInjectives_modules P
  have e : F ≫ toPoint P = toPoint (P.prod Q) := map_eq_toPoint _
  exact E.gradedPre_extClasses_id_right (gradedPre_gradedMap_pointDeterminantClass_fst ρ j
    (carries_pointIota P Q) (isPullbackComposition_compMap k F _ e (pointModule k))
    (congrArg SmoothSpace.toOver hE) hG hA hB (heq_toPoint hE) hR hι hC hψ hC₁)

private theorem gradedPre_extClasses_snd_of_heq {φ : Q.toOver ⟶ ρ.latticeAmbient N k}
    (hψ : HEq ψ ((prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) ≫ φ)) {C : ∀ n, Ext B B n}
    (hC : HEq C (pointDeterminantClass j (toPoint Q).map φ)) :
    gradedPre ι (E.extClasses (gradedOf (𝟙 A)) C) = gradedPost C₁ ι :=
  by
  have : Smooth (P.toOver ⨯ Q.toOver).hom := (P.prod Q).smooth
  let F : P.prod Q ⟶ Q := ⟨prod.snd, by rw [← Over.prodLeftIsoPullback_hom_snd]; infer_instance⟩
  have := preservesFiniteLimits_pullback F
  have := preservesFiniteColimits_pullback F
  have : EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Q.toOver)) :=
    enoughInjectives_modules Q
  have e : F ≫ toPoint Q = toPoint (P.prod Q) := map_eq_toPoint _
  exact E.gradedPre_extClasses_id_left (gradedPre_gradedMap_pointDeterminantClass_snd ρ j
    (carries_pointIota P Q) (isPullbackComposition_compMap k F _ e (pointModule k))
    (congrArg SmoothSpace.toOver hE) hG hA hB (heq_toPoint hE) hR hι hC hψ hC₁)

end SystemPart

/-- **A determinant class of the first factor times the unit** is its inverse image to the
product. -/
theorem gradedPre_extClasses_pointDeterminantClass_fst (φ : P.toOver ⟶ ρ.latticeAmbient N k) :
    gradedPre (C := Modules (((smoothExternalSystem k).tensor.obj P).obj Q)) (pointIota P Q)
      ((smoothExternalSystem k).extClasses (P := P) (Q := Q)
        (pointDeterminantClass j (toPoint P).map φ)
        (gradedOf (𝟙 (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k))))) =
      gradedPost (pointDeterminantClass j
          (toPoint (((smoothExternalSystem k).tensor.obj P).obj Q)).map
          ((prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver) ≫ φ))
        (pointIota P Q) :=
  gradedPre_extClasses_fst_of_heq ρ j (smoothExternalSystem k) rfl HEq.rfl rfl rfl rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl

/-- **A determinant class of the second factor times the unit** is its inverse image to the
product. -/
theorem gradedPre_extClasses_pointDeterminantClass_snd (φ : Q.toOver ⟶ ρ.latticeAmbient N k) :
    gradedPre (C := Modules (((smoothExternalSystem k).tensor.obj P).obj Q)) (pointIota P Q)
      ((smoothExternalSystem k).extClasses (P := P) (Q := Q)
        (gradedOf (𝟙 (((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k))))
        (pointDeterminantClass j (toPoint Q).map φ)) =
      gradedPost (pointDeterminantClass j
          (toPoint (((smoothExternalSystem k).tensor.obj P).obj Q)).map
          ((prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver) ≫ φ))
        (pointIota P Q) :=
  gradedPre_extClasses_snd_of_heq ρ j (smoothExternalSystem k) rfl HEq.rfl rfl rfl rfl HEq.rfl
    HEq.rfl HEq.rfl HEq.rfl

end SatakePackage.LanglandsSatake

end
