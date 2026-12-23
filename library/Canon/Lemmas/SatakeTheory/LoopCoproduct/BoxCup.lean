/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ActCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ProjectionBox
import Canon.Lemmas.SatakeTheory.PairData.JetChart

/-!
# Cup products with classes of one factor

On a product of two smooth spaces, cup product with the inverse image of a class of one factor is
cup product with the class in that factor, for classes of even degree in the second.

## Main definitions

* `SatakeTheory.IsPointCup`: cup products of classes out of the functions of a point.
* `SatakeTheory.actPoint`, `SatakeTheory.boxClasses`: inverse images and exterior products of such
  classes.

## Main results

* `SatakeTheory.isPointCup_boxClasses_left`, `SatakeTheory.isPointCup_boxClasses_right`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace

noncomputable section

namespace SatakeTheory

section Sign

universe w t v u'

variable {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {O M : C} {K : DerivedCategory C} {t : (singleFunctor C 0).obj O ⟶ K} {a : ℕ}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)} {z z' : ∀ n, Ext.{w} O M n}

/-- Cup products with a class of even degree respect signs. -/
theorem IsFamilyCup.gradedSign (h : IsFamilyCup t y z z') (ha : Even a) :
    IsFamilyCup t y (SatakeTheory.gradedSign z) (SatakeTheory.gradedSign z') := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨g, hg, hg'⟩ := h.1 n
    have hh : ∀ {i : ℕ} (r : ℤ) (x : Ext.{w} O M i), (r • x).hom = r • x.hom := fun r x =>
      map_zsmul Ext.homAddEquiv r x
    refine ⟨(-1 : ℤ) ^ n • g, ?_, ?_⟩
    · rw [SatakeTheory.gradedSign, hh, ← hg, Preadditive.comp_zsmul]
    · rw [SatakeTheory.gradedSign, hh, ← hg', pow_add, ha.neg_one_pow, mul_one]
      simp only [ShiftedHom.comp, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  · simp [SatakeTheory.gradedSign, h.2 n hn]

/-- Cup products before a map are additive in the family. -/
theorem IsFamilyCup.gradedPre_add {O' : C} {ε : O ⟶ O'} {x x' x₂ x₂' : ∀ n, Ext.{w} O' M n}
    (h : IsFamilyCup t y (gradedPre ε x) (gradedPre ε x'))
    (h₂ : IsFamilyCup t y (gradedPre ε x₂) (gradedPre ε x₂')) :
    IsFamilyCup t y (gradedPre ε (x + x₂)) (gradedPre ε (x' + x₂')) := by
  rw [LanglandsSatake.gradedPre_add, LanglandsSatake.gradedPre_add]
  exact h.add h₂

/-- Cup products before a map with a class of even degree respect signs. -/
theorem IsFamilyCup.gradedPre_gradedSign {O' : C} {ε : O ⟶ O'} {x x' : ∀ n, Ext.{w} O' M n}
    (h : IsFamilyCup t y (gradedPre ε x) (gradedPre ε x')) (ha : Even a) :
    IsFamilyCup t y (gradedPre ε (SatakeTheory.gradedSign x))
      (gradedPre ε (SatakeTheory.gradedSign x')) := by
  have e : ∀ x : ∀ n, Ext.{w} O' M n,
      gradedPre ε (SatakeTheory.gradedSign x) = SatakeTheory.gradedSign (gradedPre ε x) := fun x => by
    funext n
    exact ExtExternal.comp_zsmul _ _ _ _
  rw [e, e]
  exact h.gradedSign ha

end Sign

section Generic

universe w t' v v' u₁ u'

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} {N : AssociatorSystem E} (U : PointProducts N)
  {J A : V}

/-- **Cup products with classes of the second factor**, from those with inverse images. -/
theorem isFamilyCup_pointBox_snd {p : (E.tensor.obj J).obj A ⟶ A} (h : SndUnitAlong U p) {B : M J}
    {B' : M A} (l : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from J)).obj U.O) B n)
    [HasDerivedCategory.{t'} (M ((E.tensor.obj J).obj A))] {O : M ((E.tensor.obj J).obj A)}
    {ε : O ⟶ (Φ.pull (U.terminal.from _)).obj U.O}
    {K : DerivedCategory (M ((E.tensor.obj J).obj A))} {t : (singleFunctor _ 0).obj O ⟶ K} {a : ℕ}
    {y : ShiftedHom ((singleFunctor _ 0).obj O) K (a : ℤ)}
    {v v' : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B' n}
    (hv : ∀ ψ : ∀ n, Ext.{w} ((Φ.pull p).obj B') (((E.ext J A).obj B).obj B') n, IsFamilyCup t y
      (gradedPre ε (Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _)
        (U.terminal.hom_ext _ _) ψ v))
      (gradedPre ε (Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _)
        (U.terminal.hom_ext _ _) ψ v')))
    (hv' : ∀ ψ : ∀ n, Ext.{w} ((Φ.pull p).obj B') (((E.ext J A).obj B).obj B') n, IsFamilyCup t y
      (gradedPre ε (Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _)
        (U.terminal.hom_ext _ _) ψ (gradedSign v)))
      (gradedPre ε (Φ.actClasses U.O p (U.terminal.from A) (U.terminal.from _)
        (U.terminal.hom_ext _ _) ψ (gradedSign v')))) :
    IsFamilyCup t y (gradedPre ε (E.pointBox (U.iota J A) l v))
      (gradedPre ε (E.pointBox (U.iota J A) l v')) := by
  obtain ⟨ψ, ψ', hψ⟩ := exists_pointBox_snd U h B' l
  rw [hψ, hψ]
  exact (hv ψ).gradedPre_add (hv' ψ')

end Generic

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k]

/-- The classes of a module on a smooth space, out of the functions of a point. -/
abbrev PointClasses (R : SmoothSpace k) (M : R.Modules) : Type u :=
  ∀ n, Ext.{u} (((smoothPullbackSystem k).pull ((systemPoints k).terminal.from R)).obj
    (systemPoints k).O) M n

/-- The family `z'` is the cup product of a class `y` on a closed subset with the family `z`. -/
def IsPointCup {R : SmoothSpace k} {a : ℕ}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
    (t : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L)
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L (a : ℤ)) {M : R.Modules}
    (z z' : PointClasses R M) : Prop :=
  IsCupOver (T := point k) ((systemPoints k).terminal.from R) t y z z'

/-- Cup products with a class of even degree respect signs. -/
theorem IsPointCup.gradedSign {R : SmoothSpace k} {a : ℕ}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
    {t : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L (a : ℤ)} {M : R.Modules}
    {z z' : PointClasses R M} (h : IsPointCup t y z z') (ha : Even a) :
    IsPointCup t y (SatakeTheory.gradedSign z) (SatakeTheory.gradedSign z') :=
  IsFamilyCup.gradedPre_gradedSign h ha

/-- The inverse images of classes along `μ`, composed with classes `ψ` of that of the module. -/
def actPoint {Q R : SmoothSpace k} (μ : Q ⟶ R) {M : R.Modules} {K : Q.Modules}
    (ψ : ∀ n, Ext ((modulePullback μ.map).obj M) K n) (z : PointClasses R M) : PointClasses Q K :=
  (smoothPullbackSystem k).actClasses (systemPoints k).O μ ((systemPoints k).terminal.from R)
    ((systemPoints k).terminal.from Q) ((systemPoints k).terminal.hom_ext _ _) ψ z

/-- **Inverse images of cup products**, for classes out of the functions of a point. -/
theorem IsPullbackClass.isPointCup [IsAlgClosed k] {Q R : SmoothSpace k} {μ : Q ⟶ R} {a : ℕ}
    {Z : Closeds R.toOver.left} {W : Closeds Q.toOver.left}
    {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q.toOver))}
    {t₁ : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L₁}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L₁ (a : ℤ)}
    {t : (singleFunctor _ 0).obj (structureModule Q.toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q.toOver)) L (a : ℤ)}
    (hy : IsPullbackClass (modulePullback μ.map) (transferPullbackEvalIso μ.map).inv t₁ y₁ t y)
    (ht₁ : IsConstantComplex Z t₁) (ht : IsConstantComplex W t) (hQ : smoothSeparated k Q.toOver)
    (hR : smoothSeparated k R.toOver) (hWZ : W ≤ Z.preimage μ.map.left.continuous) {M : R.Modules}
    {z z' : PointClasses R M} (hz : IsPointCup t₁ y₁ z z') {K : Q.Modules}
    (hK : IsHolonomicDModule K)
    (hW : ∀ V : Q.toOver.left.Opens, Disjoint (V : Set Q.toOver.left) W → IsZeroOn K V)
    (ψ : ∀ n, Ext ((modulePullback μ.map).obj M) K n) :
    IsPointCup t y (actPoint μ ψ z) (actPoint μ ψ z') :=
  hy.isCupOver ht₁ ht hQ hR hWZ (T := point k) (q := (systemPoints k).terminal.from Q)
    ((systemPoints k).terminal.hom_ext _ _) hz hK hW ψ

/-- The exterior products of classes on two smooth spaces. -/
def boxClasses {J A : SmoothSpace k} {B : J.Modules} {B' : A.Modules} (l : PointClasses J B)
    (v : PointClasses A B') :
    PointClasses (J.prod A) (((externalProduct J.toOver A.toOver).obj B).obj B') :=
  (smoothExternalSystem k).pointBox ((systemPoints k).iota J A) l v

/-- **Cup product with the inverse image of a class of the first factor.** -/
theorem isPointCup_boxClasses_left [IsAlgClosed k] {J A : SmoothSpace k} {p : J.prod A ⟶ J}
    (hp : FstUnitAlong (systemPoints k) p) (hJ : smoothSeparated k J.toOver)
    (hA : smoothSeparated k A.toOver) {a : ℕ} {W : Closeds (J.prod A).toOver.left}
    {Z : Closeds J.toOver.left} (hWZ : W ≤ Z.preimage p.map.left.continuous)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (J.prod A).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (J.prod A).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (J.prod A).toOver)) L (a : ℤ)}
    (ht : IsConstantComplex W t)
    {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf J.toOver))}
    {t₁ : (singleFunctor _ 0).obj (structureModule J.toOver) ⟶ L₁}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule J.toOver)) L₁ (a : ℤ)}
    (ht₁ : IsConstantComplex Z t₁)
    (hy : IsPullbackClass (modulePullback p.map) (transferPullbackEvalIso p.map).inv t₁ y₁ t y)
    {B : J.Modules} {B' : A.Modules}
    (hB : IsHolonomicDModule (((externalProduct J.toOver A.toOver).obj B).obj B'))
    (hW : ∀ V : (J.prod A).toOver.left.Opens, Disjoint (V : Set (J.prod A).toOver.left) W →
      IsZeroOn (((externalProduct J.toOver A.toOver).obj B).obj B') V)
    {l l' : PointClasses J B} (hl : IsPointCup t₁ y₁ l l') (v : PointClasses A B') :
    IsPointCup t y (boxClasses l v) (boxClasses l' v) := by
  obtain ⟨ψ, hψ⟩ := exists_pointBox_fst (systemPoints k) hp B v
  rw [boxClasses, boxClasses, hψ, hψ]
  exact hy.isPointCup ht₁ ht (smoothSeparated_prod hJ hA) hJ hWZ hl hB hW ψ

/-- **Cup product with the inverse image of a class of the second factor**, in even degrees. -/
theorem isPointCup_boxClasses_right [IsAlgClosed k] {J A : SmoothSpace k} {p : J.prod A ⟶ A}
    (hp : SndUnitAlong (systemPoints k) p) (hJ : smoothSeparated k J.toOver)
    (hA : smoothSeparated k A.toOver) {a : ℕ} (ha : Even a) {W : Closeds (J.prod A).toOver.left}
    {Z : Closeds A.toOver.left} (hWZ : W ≤ Z.preimage p.map.left.continuous)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (J.prod A).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (J.prod A).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (J.prod A).toOver)) L (a : ℤ)}
    (ht : IsConstantComplex W t)
    {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf A.toOver))}
    {t₁ : (singleFunctor _ 0).obj (structureModule A.toOver) ⟶ L₁}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule A.toOver)) L₁ (a : ℤ)}
    (ht₁ : IsConstantComplex Z t₁)
    (hy : IsPullbackClass (modulePullback p.map) (transferPullbackEvalIso p.map).inv t₁ y₁ t y)
    {B : J.Modules} {B' : A.Modules}
    (hB : IsHolonomicDModule (((externalProduct J.toOver A.toOver).obj B).obj B'))
    (hW : ∀ V : (J.prod A).toOver.left.Opens, Disjoint (V : Set (J.prod A).toOver.left) W →
      IsZeroOn (((externalProduct J.toOver A.toOver).obj B).obj B') V)
    (l : PointClasses J B) {v v' : PointClasses A B'} (hv : IsPointCup t₁ y₁ v v') :
    IsPointCup t y (boxClasses l v) (boxClasses l v') :=
  isFamilyCup_pointBox_snd (systemPoints k) hp l
    (fun ψ => hy.isPointCup ht₁ ht (smoothSeparated_prod hJ hA) hA hWZ hv hB hW ψ)
    (fun ψ => hy.isPointCup ht₁ ht (smoothSeparated_prod hJ hA) hA hWZ (hv.gradedSign ha) hB hW ψ)

end SatakeTheory

end
