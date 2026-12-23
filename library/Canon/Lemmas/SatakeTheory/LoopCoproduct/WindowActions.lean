/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.BoxCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductWindows

/-!
# The action of a class on products of windows

On a window of lattices, cup products with the inverse image of a class are its actions on the
classes of an object. On pairs of windows, those with its inverse image along the multiplication are
its actions on the classes of a product.

## Main definitions

* `SatakeTheory.pairMult`: the multiplication of graphs of loops, as a map of smooth spaces.

## Main results

* `SatakeTheory.isPointCup_systemBottom`, `SatakeTheory.isPointCup_mult`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  LanglandsStatement.MatrixRealisation DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient
  smooth_graphLattice smooth_prod

section Factors

variable {k : Type u} [Field k] [CharZero k]

/-- **Cup product with the inverse image of a class of the first factor**, given along a map to a
proper variety. -/
theorem isPointCup_boxClasses_left_of_inverseImage [IsAlgClosed k] {J A : SmoothSpace k}
    {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [IsProper T.hom] {Z : Set T.left}
    {hZ : IsClosed Z} {a : ℕ} {x : closedCohomology T hZ a} {g : J.toOver ⟶ T} [Smooth g.left]
    {p : J.prod A ⟶ J} [Smooth (p.map ≫ g).left] (hp : FstUnitAlong (systemPoints k) p)
    (hJ : smoothSeparated k J.toOver) (hA : smoothSeparated k A.toOver) (hT : smoothSeparated k T)
    {W : Closeds (J.prod A).toOver.left}
    (hWZ : W ≤ (Closeds.preimage ⟨Z, hZ⟩ g.left.continuous).preimage p.map.left.continuous)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (J.prod A).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (J.prod A).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (J.prod A).toOver)) L (a : ℤ)}
    (ht : IsConstantComplex W t) (hy : IsInverseImage (p.map ≫ g) x t y) {B : J.Modules}
    {B' : A.Modules} (hB : IsHolonomicDModule (((externalProduct J.toOver A.toOver).obj B).obj B'))
    (hW : ∀ V : (J.prod A).toOver.left.Opens, Disjoint (V : Set (J.prod A).toOver.left) W →
      IsZeroOn (((externalProduct J.toOver A.toOver).obj B).obj B') V)
    {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf J.toOver))}
    {t₁ : (singleFunctor _ 0).obj (structureModule J.toOver) ⟶ L₁}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule J.toOver)) L₁ (a : ℤ)}
    (ht₁ : IsConstantComplex (Closeds.preimage ⟨Z, hZ⟩ g.left.continuous) t₁)
    (hy₁ : IsInverseImage g x t₁ y₁) {l l' : PointClasses J B} (hl : IsPointCup t₁ y₁ l l')
    (v : PointClasses A B') :
    IsPointCup t y (boxClasses l v) (boxClasses l' v) :=
  isPointCup_boxClasses_left hp hJ hA hWZ ht ht₁ (IsPullbackClass.of_comp_modulePullback hy hy₁
    (smoothSeparated_prod hJ hA) hJ hT (isConstantComplex_toConstantComplex _ _) ht₁ ht.1 hWZ
      le_rfl) hB hW hl v

/-- **Cup product with the inverse image of a class of the second factor**, given along a map to a
proper variety. -/
theorem isPointCup_boxClasses_right_of_inverseImage [IsAlgClosed k] {J A : SmoothSpace k}
    {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [IsProper T.hom] {Z : Set T.left}
    {hZ : IsClosed Z} {a : ℕ} (ha : Even a) {x : closedCohomology T hZ a} {g : A.toOver ⟶ T}
    [Smooth g.left] {p : J.prod A ⟶ A} [Smooth (p.map ≫ g).left]
    (hp : SndUnitAlong (systemPoints k) p) (hJ : smoothSeparated k J.toOver)
    (hA : smoothSeparated k A.toOver) (hT : smoothSeparated k T)
    {W : Closeds (J.prod A).toOver.left}
    (hWZ : W ≤ (Closeds.preimage ⟨Z, hZ⟩ g.left.continuous).preimage p.map.left.continuous)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (J.prod A).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (J.prod A).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (J.prod A).toOver)) L (a : ℤ)}
    (ht : IsConstantComplex W t) (hy : IsInverseImage (p.map ≫ g) x t y) {B : J.Modules}
    {B' : A.Modules} (hB : IsHolonomicDModule (((externalProduct J.toOver A.toOver).obj B).obj B'))
    (hW : ∀ V : (J.prod A).toOver.left.Opens, Disjoint (V : Set (J.prod A).toOver.left) W →
      IsZeroOn (((externalProduct J.toOver A.toOver).obj B).obj B') V)
    {L₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf A.toOver))}
    {t₁ : (singleFunctor _ 0).obj (structureModule A.toOver) ⟶ L₁}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule A.toOver)) L₁ (a : ℤ)}
    (ht₁ : IsConstantComplex (Closeds.preimage ⟨Z, hZ⟩ g.left.continuous) t₁)
    (hy₁ : IsInverseImage g x t₁ y₁) (l : PointClasses J B) {v v' : PointClasses A B'}
    (hv : IsPointCup t₁ y₁ v v') :
    IsPointCup t y (boxClasses l v) (boxClasses l v') :=
  isPointCup_boxClasses_right hp hJ hA ha hWZ ht ht₁ (IsPullbackClass.of_comp_modulePullback hy hy₁
    (smoothSeparated_prod hJ hA) hA hT (isConstantComplex_toConstantComplex _ _) ht₁ ht.1 hWZ
      le_rfl) hB hW l hv

end Factors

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
/-- The action of a class on a bottom window, out of the functions of the point of the system. -/
theorem isPointCup_systemBottom [MonoidalCategory (ρ.SatakeCategory P)] {a : ℕ}
    {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : IsActionOf ρ γ P x η)
    {D : ρ.SatakeCategory P} {n c : ℕ} (hD : HasSatakeLevel ρ P D n) (hc : n ≤ c)
    {L : DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf (windowSpace ρ 0 c).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (windowSpace ρ 0 c).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (windowSpace ρ 0 c).toOver)) L
      (a : ℤ)}
    (ht : IsConstantComplex (bottomLocus ρ c) t)
    (hy : IsInverseImage (graphLattice ρ 0 c) (x c) t y) (z : (ρ.cohomology P γ).obj D) :
    IsPointCup (M := windowObj ρ P D 0 c) t y (systemBottom P ρ γ hγ D c z)
      (systemBottom P ρ γ hγ D c ((η.app D).hom z)) :=
  isCupOver_windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) hη D (hD.1.trans hc)
    (hD.2 c hc).1 ht hy z

variable (k) in
/-- The multiplication of graphs of loops, as a map of smooth spaces. -/
def pairMult (N b : ℕ) : loopFactorSpace k ρ N b ⟶ windowSpace ρ 0 (N + b) :=
  systemMult ρ 0 b (N + b)

include hγ in
/-- **The action of a class on a product** is the cup product with its inverse image along the
multiplication of loops and lattices. -/
theorem isPointCup_mult [MonoidalCategory (ρ.SatakeCategory P)] {a : ℕ}
    {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : IsActionOf ρ γ P x η)
    {D : ρ.SatakeCategory P} {n N b : ℕ} (hD : HasSatakeLevel ρ P D n) (hn : n ≤ N + b)
    [Smooth ((pairMult k ρ N b).map ≫ graphLattice ρ 0 (N + b)).left]
    {W : Closeds (loopFactorSpace k ρ N b).toOver.left}
    (hW : W ≤ (bottomLocus ρ (N + b)).preimage (pairMult k ρ N b).map.left.continuous)
    {L : DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf (loopFactorSpace k ρ N b).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (loopFactorSpace k ρ N b).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (loopFactorSpace k ρ N b).toOver)) L
      (a : ℤ)}
    (ht : IsConstantComplex W t)
    (hy : IsInverseImage ((pairMult k ρ N b).map ≫ graphLattice ρ 0 (N + b)) (x (N + b)) t y)
    {K : (loopFactorSpace k ρ N b).Modules}
    (hK : IsHolonomicDModule K)
    (hKW : ∀ V : (loopFactorSpace k ρ N b).toOver.left.Opens,
      Disjoint (V : Set (loopFactorSpace k ρ N b).toOver.left) W → IsZeroOn K V)
    (ψ : ∀ n, Ext ((modulePullback (pairMult k ρ N b).map).obj (windowObj ρ P D 0 (N + b))) K n)
    (z : (ρ.cohomology P γ).obj D) :
    IsPointCup t y
      (actPoint (pairMult k ρ N b) ψ (systemBottom P ρ γ hγ D (N + b) z))
      (actPoint (pairMult k ρ N b) ψ (systemBottom P ρ γ hγ D (N + b) ((η.app D).hom z))) :=
  isCupOver_actClasses ρ γ hγ (T := point k) (fun b => toPoint (windowSpace ρ 0 b)) hη D
    (hD.1.trans hn) (hD.2 _ hn).1 (smoothSeparated_prod (smoothSeparated_graphAmbient ρ b (N + b))
      (smoothSeparated_graphAmbient ρ 0 b)) (pairMult k ρ N b)
    (q := (systemPoints k).terminal.from _) ((systemPoints k).terminal.hom_ext _ _) hW ht hy hK hKW
    ψ z

end SatakeTheory

end
