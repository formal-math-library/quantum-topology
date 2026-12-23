import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DegreeWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowPsi

/-!
# Degrees of classes in the system of smooth spaces

In the system of smooth spaces classes on the parts of one codimension lower degrees when they
move classes, and products of classes add degrees and reflect them when they are injective.

## Main definitions

* `SatakeTheory.systemClasses`

## Main results

* `SatakeTheory.actClasses_mem_degreeClasses`
* `SatakeTheory.pointBox_degrees`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

variable {k : Type u} [Field k] [CharZero k] {pt : SmoothSpace k} {O : pt.Modules}

/-- The classes of one degree on a smooth space, spelled in the system. -/
def systemClasses {Q : SmoothSpace k} (e : ℤ) (A M : Q.Modules) :
    Submodule k (∀ n, Ext.{u} A M n) :=
  degreeClasses (X := Q.toOver) e A M

omit [CharZero k] in
/-- The degrees are independent. -/
theorem iSupIndep_systemClasses {Q : SmoothSpace k} {A M : Q.Modules} :
    iSupIndep fun e => systemClasses e A M :=
  iSupIndep_degreeClasses (X := Q.toOver)

/-- **Classes of the codimensions `δ + q` lower degrees by `δ`** when they move classes. -/
theorem actClasses_mem_degreeClasses {S R : SmoothSpace k} (μ : S ⟶ R) {p : R ⟶ pt} {q : S ⟶ pt}
    (h : μ ≫ p = q) {Z : R.Modules} {K : S.Modules} {δ : ℕ}
    {c : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull μ).obj Z) K n}
    (hc : c ∈ codimensionClasses μ.map δ Z K) {e : ℤ}
    {x : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull p).obj O) Z n}
    (hx : x ∈ systemClasses e _ Z) :
    (smoothPullbackSystem k).actClasses O μ p q h c x ∈
      systemClasses (e - δ) _ K := by
  have := SmoothSpace.preservesFiniteLimits_pullback μ
  have := SmoothSpace.preservesFiniteColimits_pullback μ
  exact pullbackClasses_mem_degreeClasses μ.map _ hc hx

/-- Products of classes add degrees and reflect them in any spelling of the external product. -/
private theorem externalClasses_degrees {S R Y : Over (Spec (CommRingCat.of k))}
    [Smooth S.hom] [Smooth R.hom] [Smooth Y.hom] (eY : Y = (S ⨯ R))
    {G : SheafOfModules.{u} (differentialOperatorSheaf S) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf R) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Y)}
    [iA : ∀ M, (G.obj M).Additive] [iA' : ∀ N, (G.flip.obj N).Additive]
    [iL : ∀ M, PreservesFiniteLimits (G.obj M)] [iR : ∀ M, PreservesFiniteColimits (G.obj M)]
    [iL' : ∀ N, PreservesFiniteLimits (G.flip.obj N)]
    [iR' : ∀ N, PreservesFiniteColimits (G.flip.obj N)]
    (hG : HEq G (externalProduct S R)) {A₀ A : SheafOfModules.{u} (differentialOperatorSheaf S)}
    {B₀ B : SheafOfModules.{u} (differentialOperatorSheaf R)}
    {O₂ : SheafOfModules.{u} (differentialOperatorSheaf Y)} (ι : O₂ ⟶ (G.obj A₀).obj B₀)
    (x : ∀ n, Ext.{u} A₀ A n) {y : ∀ n, Ext.{u} B₀ B n} {e e' : ℤ}
    (hy : y ∈ degreeClasses e' B₀ B) :
    (x ∈ degreeClasses e A₀ A →
      gradedPre ι (gradedComp (gradedMap (G.flip.obj B₀) x) (gradedMap (G.obj A) y)) ∈
        degreeClasses (e + e') O₂ _) ∧
    ((Function.Injective fun x : ∀ n, Ext.{u} A₀ A n =>
        gradedPre ι (gradedComp (gradedMap (G.flip.obj B₀) x) (gradedMap (G.obj A) y))) →
      gradedPre ι (gradedComp (gradedMap (G.flip.obj B₀) x) (gradedMap (G.obj A) y)) ∈
        degreeClasses (e + e') O₂ _ →
      x ∈ degreeClasses e A₀ A) := by
  subst eY
  have eG := eq_of_heq hG
  subst eG
  exact ⟨fun hx => externalClasses_mem_degreeClasses (X := S) (Y := R) ι hx hy,
    fun hinj h => mem_degreeClasses_of_externalClasses_mem (X := S) (Y := R) ι hy hinj h⟩

/-- Products of classes add degrees and reflect them in any system whose external product is that
of D-modules. -/
private theorem pointBox_degrees_of_eq {E : ExternalSystem (smoothPullbackSystem k)}
    {S R : SmoothSpace k} (eY : ((E.tensor.obj S).obj R).toOver = (S.toOver ⨯ R.toOver))
    (hG : HEq (E.ext S R) (externalProduct S.toOver R.toOver)) {p : S ⟶ pt} {q : R ⟶ pt}
    {r : (E.tensor.obj S).obj R ⟶ pt}
    (ι : ((smoothPullbackSystem k).pull r).obj O ⟶
      ((E.ext S R).obj (((smoothPullbackSystem k).pull p).obj O)).obj
        (((smoothPullbackSystem k).pull q).obj O)) {A : S.Modules} {B : R.Modules}
    {y : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull q).obj O) B n} {e e' : ℤ}
    (x : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull p).obj O) A n)
    (hy : y ∈ systemClasses e' _ B) :
    (x ∈ systemClasses e _ A → E.pointBox ι x y ∈ systemClasses (e + e') _ _) ∧
    ((Function.Injective fun x : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull p).obj O) A n =>
        E.pointBox ι x y) →
      E.pointBox ι x y ∈ systemClasses (e + e') _ _ → x ∈ systemClasses e _ A) := by
  have key := externalClasses_degrees (S := S.toOver) (R := R.toOver)
    (Y := ((E.tensor.obj S).obj R).toOver) (G := E.ext S R) eY (iA := E.additive_obj)
    (iA' := E.additive_flip) (iL := E.preservesFiniteLimits_obj)
    (iR := E.preservesFiniteColimits_obj) (iL' := E.preservesFiniteLimits_flip)
    (iR' := E.preservesFiniteColimits_flip) hG ι (e := e) x hy
  exact key

variable {S R : SmoothSpace k} {p : S ⟶ pt} {q : R ⟶ pt}
  {r : ((smoothExternalSystem k).tensor.obj S).obj R ⟶ pt}
  (ι : ((smoothPullbackSystem k).pull r).obj O ⟶
    (((smoothExternalSystem k).ext S R).obj (((smoothPullbackSystem k).pull p).obj O)).obj
      (((smoothPullbackSystem k).pull q).obj O))
  {A : S.Modules} {B : R.Modules}
  {y : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull q).obj O) B n}

/-- **Products add degrees, and those that are injective reflect them.** -/
theorem pointBox_degrees {e e' : ℤ}
    (x : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull p).obj O) A n)
    (hy : y ∈ systemClasses e' _ B) :
    (x ∈ systemClasses e _ A →
      (smoothExternalSystem k).pointBox ι x y ∈ systemClasses (e + e') _ _) ∧
    ((Function.Injective fun x : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull p).obj O) A n =>
        (smoothExternalSystem k).pointBox ι x y) →
      (smoothExternalSystem k).pointBox ι x y ∈ systemClasses (e + e') _ _ →
      x ∈ systemClasses e _ A) :=
  pointBox_degrees_of_eq (E := smoothExternalSystem k) rfl
    (heq_of_eq (smoothExternalSystem_ext S R)) ι x hy

end SatakePackage.SatakeTheory

end
