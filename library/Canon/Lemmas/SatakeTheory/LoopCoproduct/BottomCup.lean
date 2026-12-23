/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.WindowCup

/-!
# The action of a class on a bottom window

## Main results

* `SatakeTheory.isCupOver_windowBottom`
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

/-- A relation between the values of a map at points and their images, read on a surjection. -/
theorem rel_of_surjective {V V' F : Type*} {L : V' → V} (hL : Function.Surjective L) {η : V → V}
    {b : V → F} {b' : V' → F} (hb : ∀ v, b (L v) = b' v) (R : F → F → Prop)
    (h : ∀ v, ∃ v', η (L v) = L v' ∧ R (b' v) (b' v')) (z : V) : R (b z) (b (η z)) := by
  obtain ⟨v, rfl⟩ := hL z
  obtain ⟨v', hv, hR⟩ := h v
  rw [hv, hb, hb]
  exact hR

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
/-- **The action of a class on a bottom window** is the cup product with its inverse image. -/
theorem isCupOver_windowBottom {T : SmoothSpace k} (τ : ∀ b, windowSpace ρ 0 b ⟶ T) {a : ℕ}
    {x : LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : IsActionOf ρ γ P x η)
    (D : ρ.SatakeCategory P) {c : ℕ} (hc : StableSystem.start D.obj ≤ c)
    (hD : ρ.IsSatakeModule P c (StableSystem.obj D.obj c))
    {L : DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf (windowSpace ρ 0 c).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (windowSpace ρ 0 c).toOver) ⟶ L}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (windowSpace ρ 0 c).toOver)) L
      (a : ℤ)}
    (ht : IsConstantComplex (bottomLocus ρ c) t)
    (hy : IsInverseImage (graphLattice ρ 0 c) (x c) t y) (z : (ρ.cohomology P γ).obj D) :
    IsCupOver (τ c) t y (windowBottom ρ γ hγ τ D c z)
      (windowBottom ρ γ hγ τ D c ((η.app D).hom z)) := by
  have hM := supportedModules_of_isSatakeModule ρ hD
  refine rel_of_surjective (L := cohomologyLevel γ D hc) (η := (η.app D).hom)
    (b := fun z => gradedPre (transferPullbackEvalIso (τ c).map).inv
      (windowBottom ρ γ hγ τ D c z)) (bijective_cohomologyLevel P ρ γ hγ D hc).2
    (gradedPre_eval_windowBottom ρ γ hγ τ D hc hM) (IsFamilyCup t y) (fun v => ?_) z
  obtain ⟨v', hv', hcup⟩ := exists_levelMap ρ γ hγ hη D hc hD v
  refine ⟨v', hv', IsPullbackClass.isFamilyCup hy
    (isConstantComplex_toConstantComplex _ _) ht (smoothSeparated_graphAmbient ρ 0 c)
    (smoothSeparated_latticeAmbient ρ c) le_rfl hcup (isHolonomicDModule_graphLift ρ hD.1)
    (fun V hV O hO => ?_) _⟩
  refine isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ 0 c _) O
    fun p hp hp' => Set.disjoint_left.1 hV (hO hp) ?_
  exact graphLattice_mem_grassmannianPart ρ (Nat.zero_add c).symm hp'

end SatakeTheory

end
