/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.BottomCup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseUnique

/-!
# The action of a class and the multiplication of windows

Cup product with the inverse image of a class along the multiplication of two windows is the action
of the class on the product of two objects.

## Main results

* `SatakeTheory.isCupOver_actClasses`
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
  smooth_graphLattice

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
/-- **The action of a class at a map to a bottom window** is the cup product with its inverse
image. -/
theorem isCupOver_actClasses {T : SmoothSpace k} (τ : ∀ b, windowSpace ρ 0 b ⟶ T) {a : ℕ}
    {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : IsActionOf ρ γ P x η)
    (D : ρ.SatakeCategory P) {c : ℕ} (hc : StableSystem.start D.obj ≤ c)
    (hD : ρ.IsSatakeModule P c (StableSystem.obj D.obj c)) {Q : SmoothSpace k}
    (hQ : smoothSeparated k Q.toOver) (μ : Q ⟶ windowSpace ρ 0 c) {q : Q ⟶ T} (h : μ ≫ τ c = q)
    [Smooth (μ.map ≫ graphLattice ρ 0 c).left] {W : Closeds Q.toOver.left}
    (hW : W ≤ (bottomLocus ρ c).preimage μ.map.left.continuous)
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Q.toOver))}
    {t : (singleFunctor _ 0).obj (structureModule Q.toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Q.toOver)) L (a : ℤ)}
    (ht : IsConstantComplex W t) (hy : IsInverseImage (μ.map ≫ graphLattice ρ 0 c) (x c) t y)
    {K : Q.Modules} (hK : IsHolonomicDModule K)
    (hKW : ∀ V : Q.toOver.left.Opens, Disjoint (V : Set Q.toOver.left) W → IsZeroOn K V)
    (ψ : ∀ n, Ext (((smoothPullbackSystem k).pull μ).obj (windowObj ρ P D 0 c)) K n)
    (z : (ρ.cohomology P γ).obj D) :
    let p := fun z => (smoothPullbackSystem k).actClasses (structureModule T.toOver) μ (τ c) q h ψ
      (windowBottom ρ γ hγ τ D c z)
    IsCupOver q t y (p z) (p ((η.app D).hom z)) := by
  have hX := smoothSeparated_latticeAmbient ρ c
  have hR := smoothSeparated_graphAmbient ρ 0 c
  obtain ⟨L₁, t₁, y₁, ht₁, hy₁⟩ := exists_isInverseImage hR hX (graphLattice ρ 0 c) (x c)
  have h₂ := IsPullbackClass.of_comp_modulePullback hy hy₁ hQ hR hX
    (isConstantComplex_toConstantComplex _ _) ht₁ ht.1 hW le_rfl
  exact h₂.isCupOver ht₁ ht hQ hR hW h (isCupOver_windowBottom ρ γ hγ τ hη D hc hD ht₁ hy₁ z) hK
    hKW ψ

end SatakeTheory

end
