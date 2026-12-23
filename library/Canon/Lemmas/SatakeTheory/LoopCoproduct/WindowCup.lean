/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseComposition
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LevelCup
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.SystemRespects

/-!
# Cup products on the windows of graphs

The classes on a window are out of the functions of a base. Read out of the functions of the window,
their inverse images along maps of windows respect cup products with inverse images of classes.

## Main results

* `SatakeTheory.IsPullbackClass.isFamilyCup_eval`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  LanglandsStatement.MatrixRealisation DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section Eval

variable {k : Type u} [Field k] [CharZero k] {Q R T : Over (Spec (CommRingCat.of k))}
  [Smooth R.hom] [Smooth T.hom] {f : Q ⟶ R} [Smooth f.left] {r : R ⟶ T} {q : Q ⟶ T}
  (hq : f ≫ r = q)
  {γ : transferPullback q (structureModule T) ⟶
    transferPullback f (transferPullback r (structureModule T))}
  (hγ : IsPullbackComposition hq (structureModule T) γ)
  {M : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {K : SheafOfModules.{u} (differentialOperatorSheaf Q)}

include hγ

/-- Classes out of the functions of a base, read out of the functions of the space, and their
inverse images. -/
theorem gradedPre_eval_gradedComp (z : ∀ n, Ext ((modulePullback r).obj (structureModule T)) M n)
    (ψ : ∀ n, Ext ((modulePullback f).obj M) K n) :
    gradedPre (transferPullbackEvalIso q).inv
        (gradedComp (gradedPre γ (gradedMap (modulePullback f) z)) ψ) =
      gradedPre (transferPullbackEvalIso f).inv
        (gradedComp (gradedMap (modulePullback f) (gradedPre (transferPullbackEvalIso r).inv z))
          ψ) := by
  have h : (transferPullbackEvalIso q).inv ≫ γ = (transferPullbackEvalIso f).inv ≫
      (modulePullback f).map (transferPullbackEvalIso r).inv :=
    inv_comp_eq_of_triangle (F := modulePullback f) (comp_map_transferPullbackEvalIso hq hγ)
  rw [gradedMap_gradedPre, gradedPre_gradedComp, gradedPre_gradedComp, gradedPre_gradedPre,
    gradedPre_gradedPre, h]

variable [IsAlgClosed k] [Smooth Q.hom] {a : ℕ} {Z : Closeds R.left} {W : Closeds Q.left}
  {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R))}
  {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q))}
  {t₁ : (singleFunctor _ 0).obj (structureModule R) ⟶ L₁}
  {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule R)) L₁ (a : ℤ)}
  {t : (singleFunctor _ 0).obj (structureModule Q) ⟶ L}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q)) L (a : ℤ)}

/-- **Inverse images of cup products**, for classes out of the functions of a base. -/
theorem IsPullbackClass.isFamilyCup_eval
    (hy : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t₁ y₁ t y)
    (ht₁ : IsConstantComplex Z t₁) (ht : IsConstantComplex W t) (hQ : smoothSeparated k Q)
    (hR : smoothSeparated k R) (hWZ : W ≤ Z.preimage f.left.continuous)
    {z z' : ∀ n, Ext ((modulePullback r).obj (structureModule T)) M n}
    (hz : IsFamilyCup t₁ y₁ (gradedPre (transferPullbackEvalIso r).inv z)
      (gradedPre (transferPullbackEvalIso r).inv z')) (hK : IsHolonomicDModule K)
    (hW : ∀ V : Q.left.Opens, Disjoint (V : Set Q.left) W → IsZeroOn K V)
    (ψ : ∀ n, Ext ((modulePullback f).obj M) K n) :
    IsFamilyCup t y
      (gradedPre (transferPullbackEvalIso q).inv
        (gradedComp (gradedPre γ (gradedMap (modulePullback f) z)) ψ))
      (gradedPre (transferPullbackEvalIso q).inv
        (gradedComp (gradedPre γ (gradedMap (modulePullback f) z')) ψ)) := by
  rw [gradedPre_eval_gradedComp hq hγ, gradedPre_eval_gradedComp hq hγ]
  exact hy.isFamilyCup ht₁ ht hQ hR hWZ hz hK hW ψ

end Eval

section Generic

variable {k : Type u} [Field k] [CharZero k] {Q R T : SmoothSpace k}

/-- Let `t` be the constant sheaf on a closed subset of a smooth space over `T`. The family `z'` of
classes out of the functions of `T` is the cup product of a class `y` on the closed subset with the
family `z`. -/
def IsCupOver (r : R ⟶ T) {a : ℕ}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
    (t : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L)
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L (a : ℤ)) {M : R.Modules}
    (z z' : ∀ n, Ext (((smoothPullbackSystem k).pull r).obj (structureModule T.toOver)) M n) :
    Prop :=
  IsFamilyCup t y (gradedPre (transferPullbackEvalIso r.map).inv z)
    (gradedPre (transferPullbackEvalIso r.map).inv z')

variable [IsAlgClosed k] {μ : Q ⟶ R} {a : ℕ} {Z : Closeds R.toOver.left} {W : Closeds Q.toOver.left}
  {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R.toOver))}
  {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q.toOver))}
  {t₁ : (singleFunctor _ 0).obj (structureModule R.toOver) ⟶ L₁}
  {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule R.toOver)) L₁ (a : ℤ)}
  {t : (singleFunctor _ 0).obj (structureModule Q.toOver) ⟶ L}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q.toOver)) L (a : ℤ)}

/-- **Inverse images of cup products**, for classes in the system of smooth spaces. -/
theorem IsPullbackClass.isCupOver
    (hy : IsPullbackClass (modulePullback μ.map) (transferPullbackEvalIso μ.map).inv t₁ y₁ t y)
    (ht₁ : IsConstantComplex Z t₁) (ht : IsConstantComplex W t) (hQ : smoothSeparated k Q.toOver)
    (hR : smoothSeparated k R.toOver) (hWZ : W ≤ Z.preimage μ.map.left.continuous) {r : R ⟶ T}
    {q : Q ⟶ T} (h : μ ≫ r = q) {M : R.Modules}
    {z z' : ∀ n, Ext (((smoothPullbackSystem k).pull r).obj (structureModule T.toOver)) M n}
    (hz : IsCupOver r t₁ y₁ z z') {K : Q.Modules} (hK : IsHolonomicDModule K)
    (hW : ∀ V : Q.toOver.left.Opens, Disjoint (V : Set Q.toOver.left) W → IsZeroOn K V)
    (ψ : ∀ n, Ext (((smoothPullbackSystem k).pull μ).obj M) K n) :
    IsCupOver q t y
      ((smoothPullbackSystem k).actClasses (structureModule T.toOver) μ r q h ψ z)
      ((smoothPullbackSystem k).actClasses (structureModule T.toOver) μ r q h ψ z') :=
  hy.isFamilyCup_eval (congrArg Hom.map h)
    (isPullbackComposition_compMap k μ r h (structureModule T.toOver)) ht₁ ht hQ hR hWZ hz hK hW ψ

end Generic

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- **The action of a class on a level**: a linear map that takes cup products of families. -/
theorem exists_levelMap {a : ℕ} {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (hη : IsActionOf ρ γ P x η) (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) (hA : ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    (z : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    ∃ z', (η.app A).hom (cohomologyLevel γ A hn z) = cohomologyLevel γ A hn z' ∧
      IsFamilyCup (toConstantComplex _ (isClosed_grassmannianPart ρ n))
        (toConstantComplex _ (isClosed_grassmannianPart ρ n) ≫ x n)
        (levelClasses (ρ.latticeAmbient n k) z) (levelClasses (ρ.latticeAmbient n k) z') := by
  have hM := supportedModules_of_isSatakeModule ρ hA
  let E := LinearEquiv.ofBijective _ (bijective_cohomologyLevel P ρ γ hγ A hn)
  let T := E.symm.toLinearMap ∘ₗ (η.app A).hom ∘ₗ E.toLinearMap
  refine ⟨T z, (E.apply_symm_apply _).symm, isFamilyCup_levelClasses hA.1 (fun V hV O hO =>
    hM O (hO.trans fun v hv h' => Set.disjoint_left.1 hV hv
      ((grassmannianPart_eq_closure ρ n).symm ▸ h'))) T (fun e h => ?_) z⟩
  obtain ⟨h', hcup, he⟩ := hη A n hn hA e h
  refine ⟨h', hcup, ?_⟩
  rw [levelClass_eq_comp, levelClass_eq_comp] at he
  exact (congrArg E.symm he).trans (E.symm_apply_apply _)

attribute [local instance] smooth_graphLattice

/-- The part of a level of the affine Grassmannian on the bottom window. -/
def bottomLocus (c : ℕ) : Closeds (graphAmbient ρ 0 c).left :=
  Closeds.preimage ⟨grassmannianPart ρ c, isClosed_grassmannianPart ρ c⟩
    (graphLattice ρ 0 c).left.continuous

/-- The classes of a level on a bottom window, read out of the functions of the window. -/
theorem gradedPre_eval_windowBottom {T : SmoothSpace k} (τ : ∀ b, windowSpace ρ 0 b ⟶ T)
    (D : ρ.SatakeCategory P) {c : ℕ} (hc : StableSystem.start D.obj ≤ c)
    (hM : supportedModules ρ c (StableSystem.obj D.obj c))
    (v : (totalPointPushforward (ρ.latticeAmbient c k)).obj (StableSystem.obj D.obj c)) :
    gradedPre (transferPullbackEvalIso (τ c).map).inv
        (windowBottom ρ γ hγ τ D c (cohomologyLevel γ D hc v)) =
      gradedPre (transferPullbackEvalIso (graphLattice ρ 0 c)).inv
        (gradedComp (gradedMap (modulePullback (graphLattice ρ 0 c))
          (levelClasses (ρ.latticeAmbient c k) v))
            (gradedOf ((bottomTheta ρ c).hom.app ⟨_, hM⟩))) := by
  have h : windowBottom ρ γ hγ τ D c (cohomologyLevel γ D hc v) =
      gradedPre (windowKappa ρ τ c).hom (gradedPost (gradedMap (modulePullback (graphLattice ρ 0 c))
        (levelClasses (ρ.latticeAmbient c k) v)) ((bottomTheta ρ c).hom.app ⟨_, hM⟩)) :=
    (bottomClasses_cohomologyLevel ρ (bottomTheta ρ) (windowKappa ρ τ c).hom γ hγ D hc hM v).trans
      rfl
  have hκ : (transferPullbackEvalIso (τ c).map).inv ≫ (windowKappa ρ τ c).hom =
      (transferPullbackEvalIso (graphLattice ρ 0 c)).inv :=
    (transferPullbackEvalIso (τ c).map).inv_hom_id_assoc _
  rw [gradedComp_gradedOf, ← hκ, h]
  exact gradedPre_gradedPre _ _ _

end SatakeTheory

end
