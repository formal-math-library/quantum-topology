/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LevelDetection
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LiftDetection
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LiftLevels
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairReading

/-!
# The cohomology of convolutions detects classes on the products of loops and lattices

A class on the products of loops and lattices whose cup products with the cohomology of all
convolutions of finitely many objects vanish restricts to zero on the products of a smaller level.

## Main results

* `SatakeTheory.detectsOnWindows_loopReading`
-/

noncomputable section

universe w t v u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake LanglandsSatake.PairingWindows
  LanglandsSatake.SmoothSpace DerivedCategory HopfAlgebra TopologicalSpace
open scoped TensorProduct

namespace SatakeTheory

/-- A class whose cup product with a family is zero annihilates the family. -/
theorem IsFamilyCup.annihilates {C : Type u'} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [HasDerivedCategory.{t} C] {O M : C} {K : DerivedCategory C}
    {f : (singleFunctor C 0).obj O ⟶ K} {a : ℕ}
    {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)} {z : ∀ n, Ext.{w} O M n}
    (h : IsFamilyCup f y z 0) : Annihilates f y z := fun n => by
  have h' := h.1 n
  rwa [Pi.zero_apply, Ext.zero_hom] at h'

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient

section Box

variable {k : Type u} [Field k] [CharZero k] (J A : SmoothSpace k)

/-- The functions on a product are the exterior product of the functions on the factors. -/
def functionsProductIso : structureModule (J.prod A).toOver ≅
    ((externalProduct J.toOver A.toOver).obj (systemFunctions J)).obj (systemFunctions A) :=
  (transferPullbackEvalIso ((systemPoints k).terminal.from (J.prod A)).map).symm ≪≫
    @asIso _ _ _ _ ((systemPoints k).iota J A) (isIso_systemPoints_iota J A)

variable {J A}

set_option maxHeartbeats 1000000 in
/-- Exterior products of classes, read on the product. -/
theorem readPoint_boxClasses {B : J.Modules} {B' : A.Modules} (l : PointClasses J B)
    (v : PointClasses A B') :
    readPoint (J.prod A) (((externalProduct J.toOver A.toOver).obj B).obj B') (boxClasses l v) =
      gradedPre (functionsProductIso J A).hom (productClasses k
        (externalProduct J.toOver A.toOver) (systemFunctions J) B (systemFunctions A) B' l v) := by
  have h := gradedPre_gradedPre (A := structureModule (J.prod A).toOver)
    (transferPullbackEvalIso ((systemPoints k).terminal.from (J.prod A)).map).inv
    ((systemPoints k).iota J A) (productClasses k (externalProduct J.toOver A.toOver)
      (systemFunctions J) B (systemFunctions A) B' l v)
  exact (readAlong_apply _ _ _).trans h

end Box


variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {Ψ : GraphPairing P ρ} [μ : (ρ.cohomology P γ).Monoidal]
  {lift : ∀ A b c, (ρ.cohomology P γ).obj A →ₗ[k]
    PointClasses (windowSpace ρ b c) (windowObj ρ P A b c)}

set_option linter.unusedSectionVars false in
set_option maxHeartbeats 1000000 in
/-- A class that annihilates the cohomology of a convolution annihilates the exterior products. -/
theorem annihilates_productClasses {A B : ρ.SatakeCategory P} {N b a : ℕ}
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (loopFactors ρ N b)))}
    {t : (singleFunctor _ 0).obj (structureModule (loopFactors ρ N b)) ⟶ K}
    {z : ShiftedHom ((singleFunctor _ 0).obj (structureModule (loopFactors ρ N b))) K (a : ℤ)}
    {w : (ρ.cohomology P γ).obj (A ⊗ B)}
    {l : PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b))}
    {v : PointClasses (windowSpace ρ 0 b) (windowObj ρ P B 0 b)}
    (e : loopClasses P ρ γ hγ Ψ A B N b w = boxClasses l v)
    (h : IsFamilyCup t z (loopReading P ρ γ hγ Ψ A B N b w) 0) :
    Annihilates t z (gradedPre (functionsProductIso (windowSpace ρ b (N + b))
      (windowSpace ρ 0 b)).hom (productClasses k
        (externalProduct (windowSpace ρ b (N + b)).toOver (windowSpace ρ 0 b).toOver)
        (systemFunctions (windowSpace ρ b (N + b))) (windowObj ρ P A b (N + b))
        (systemFunctions (windowSpace ρ 0 b)) (windowObj ρ P B 0 b) l v)) := by
  rw [loopReading_apply, e] at h
  have h' := h.annihilates
  have e' := readPoint_boxClasses l v
  exact (congrArg (Annihilates t z) e').mp h'

set_option maxHeartbeats 8000000 in
/-- **The cohomology of convolutions detects classes on the products of loops and lattices.** -/
theorem detectsOnWindows_loopReading (hG : IsReductive k H)
    (hstep : ∀ θ ν : Λ →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant ν → ReachesSchubert ρ P ν → ReachesSchubert ρ P (θ + ν))
    (hK : IsLoopKunneth P ρ γ hγ Ψ μ lift) (L : ℕ) :
    ∃ (T : List (ρ.SatakeCategory P)) (n : ℕ), ∀ L', n ≤ L' → ∃ n', ∀ N b, n' ≤ N → n' ≤ b →
      DetectsOnWindows T L L' N b fun A B => loopReading P ρ γ hγ Ψ A B N b := by
  have := hG.1
  obtain ⟨T, n₀, hT⟩ := exists_detectsLevel hG hstep L
  obtain ⟨ψ, hψ, hpsi⟩ := Ψ.universal
  choose m hm using fun A => Internal.exists_liftLevels hG hK hψ hpsi A
  choose p hp using hK.loopClasses_μ
  obtain ⟨s, hs⟩ := (T.finite_toSet.image (satakeLevel ρ P)).bddAbove
  obtain ⟨s₁, hs₁⟩ := (T.finite_toSet.image m).bddAbove
  obtain ⟨s₂, hs₂⟩ := (Set.Finite.image2 p T.finite_toSet T.finite_toSet).bddAbove
  refine ⟨T, n₀ + s + L, fun L' hL' => ?_⟩
  obtain ⟨n₁, h₁⟩ := hT L' (by omega)
  refine ⟨n₁ + s₁ + s₂ + L', fun N b hN hb => ?_⟩
  have hlev : ∀ A ∈ T, HasSatakeLevel ρ P A L' := fun A hA =>
    (hasSatakeLevel_satakeLevel ρ P A).mono ((hs ⟨A, hA, rfl⟩).trans (by omega))
  have hl : ∀ A ∈ T, _ := fun A hA =>
    hm A N b ((hs₁ ⟨A, hA, rfl⟩).trans (by omega)) ((hs₁ ⟨A, hA, rfl⟩).trans (by omega))
  intro K K' t f ht ht' a z hz
  refine LoopCoproduct.Internal.comp_eq_zero_of_annihilates_lift ρ γ hγ Ψ.even Ψ.natural Ψ.assoc hG
    (h₁ N b (by omega) (by omega)) hlev (by omega) (by omega) (by omega) (fun A hA => (hl A hA).1)
    (fun A hA => (hl A hA).2.1) hK.unit_bijective (fun A => lift A b (N + b))
    (fun A hA => (hl A hA).2.2.1) (fun A hA => (hl A hA).2.2.2) ht ht' z
    (functionsProductIso (windowSpace ρ b (N + b)) (windowSpace ρ 0 b))
    fun A hA B hB u v => ?_
  have hB' := hlev B hB
  obtain ⟨y, rfl⟩ := (bijective_systemBottom ρ γ hγ hG (hB'.1.trans (by omega))
    (hB'.2 b (by omega)).1).2 v
  exact annihilates_productClasses (hp A B N b ((hs₂ ⟨A, hA, B, hB, rfl⟩).trans (by omega))
    ((hs₂ ⟨A, hA, B, hB, rfl⟩).trans (by omega)) u y) (hz A hA B hB (u, y))

end SatakeTheory

end
