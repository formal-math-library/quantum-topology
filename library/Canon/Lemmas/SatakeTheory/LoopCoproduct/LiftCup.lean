/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ConstantComplex
import Canon.Lemmas.SatakeTheory.LoopCoproduct.DeltaClasses
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LiftWindows
import Canon.Lemmas.SatakeTheory.LoopCoproduct.PairReading.Supports

/-!
# Cup products with inverse images of classes on the loops

The inverse image of classes on the loops carries the action of a class on the affine Grassmannian
to the cup product with its inverse image.

## Main results

* `SatakeTheory.exists_isPointCup_lift`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  LanglandsStatement.MatrixRealisation DerivedCategory TopologicalSpace LanglandsSatake.SmoothSpace
  LanglandsSatake.PairingWindows
open scoped CategoryTheory.MonoidalCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient smooth_graphAmbient
  smooth_graphLattice smooth_prod smooth_graphComp smooth_comp_left

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}

/-- The lifts of an object to windows live on the graphs with lattice in the affine Grassmannian. -/
theorem isZeroOn_windowObj_grassmannianPart {A : ρ.SatakeCategory P} {N b c : ℕ}
    (hA : HasSatakeLevel ρ P A N) (hc : N ≤ c) (V : (graphAmbient ρ b c).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ b c).left) (Closeds.preimage
      ⟨grassmannianPart ρ c, isClosed_grassmannianPart ρ c⟩
        (graphLattice ρ b c).left.continuous)) : IsZeroOn (windowObj ρ P A b c) V :=
  isZeroOn_windowObj ρ hA hc V (hV.mono_right fun _ hx =>
    levelLocus_subset_grassmannianPart ρ hc hx.2)

theorem isHolonomicDModule_windowObj {A : ρ.SatakeCategory P} {N b c : ℕ}
    (hA : HasSatakeLevel ρ P A N) (hc : N ≤ c) : IsHolonomicDModule (windowObj ρ P A b c) :=
  isHolonomicDModule_graphLift ρ (a := b) (hA.2 c hc).1.1

/-- Classes of an object on a window of graphs have cup products. -/
theorem exists_isPointCup_windowObj {A : ρ.SatakeCategory P} {N b c a : ℕ}
    (hA : HasSatakeLevel ρ P A N) (hc : N ≤ c)
    {L : DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf (windowSpace ρ b c).toOver))}
    {t : (singleFunctor _ 0).obj (structureModule (windowSpace ρ b c).toOver) ⟶ L}
    (ht : IsConstantComplex (Closeds.preimage
      ⟨grassmannianPart ρ c, isClosed_grassmannianPart ρ c⟩
        (graphLattice ρ b c).left.continuous) t)
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (windowSpace ρ b c).toOver)) L
      (a : ℤ)) (l : PointClasses (windowSpace ρ b c) (windowObj ρ P A b c)) :
    ∃ l', IsPointCup t y l l' :=
  exists_isPointCup (R := windowSpace ρ b c) (M := windowObj ρ P A b c) ht
    (isHolonomicDModule_windowObj hA hc)
    (isZeroOn_windowObj_grassmannianPart hA hc) l

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {hγ : ∀ n, IsFundamentalClass (γ n)} [MonoidalCategory (ρ.SatakeCategory P)]
  {Ψ : GraphPairing P ρ}

set_option maxHeartbeats 4000000 in
/-- On the products with the unit, the action of a class is read by its inverse image under the
multiplication; the class acts on the loops by its inverse image. -/
theorem exists_pair_class (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
    (A : ρ.SatakeCategory P) :
    ∃ n, ∀ N b, n ≤ N → n ≤ b → ∀ {a : ℕ} {x : LevelClasses ρ a}
      {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}, IsActionOf ρ γ P x η →
      ∀ {L : DerivedCategory (SheafOfModules.{u}
          (differentialOperatorSheaf (windowSpace ρ b (N + b)).toOver))}
        {t : (singleFunctor _ 0).obj (structureModule (windowSpace ρ b (N + b)).toOver) ⟶ L}
        {y : ShiftedHom ((singleFunctor _ 0).obj
          (structureModule (windowSpace ρ b (N + b)).toOver)) L (a : ℤ)},
        IsConstantComplex (Closeds.preimage
          ⟨grassmannianPart ρ (N + b), isClosed_grassmannianPart ρ (N + b)⟩
            (graphLattice ρ b (N + b)).left.continuous) t →
        IsInverseImage (graphLattice ρ b (N + b)) (x (N + b)) t y →
        ∃ (K : DerivedCategory (SheafOfModules.{u}
            (differentialOperatorSheaf (loopFactorSpace k ρ N b).toOver)))
          (s : (singleFunctor _ 0).obj (structureModule (loopFactorSpace k ρ N b).toOver) ⟶ K)
          (y' : ShiftedHom ((singleFunctor _ 0).obj
            (structureModule (loopFactorSpace k ρ N b).toOver)) K (a : ℤ)),
          (∀ l : PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b)),
            ∃ l', IsPointCup t y l l') ∧
          (∀ (l l' l₁ : PointClasses (windowSpace ρ b (N + b)) (windowObj ρ P A b (N + b)))
            (v : PointClasses (windowSpace ρ 0 b) (windowObj ρ P (𝟙_ _) 0 b)),
            IsPointCup t y l l' → IsPointCup (R := loopFactorSpace k ρ N b)
              (M := loopModule P ρ A (𝟙_ _) N b) s y' (boxClasses l v) (boxClasses l₁ v) →
                boxClasses l' v = boxClasses l₁ v) ∧
          ∀ z, IsPointCup (M := loopModule P ρ A (𝟙_ _) N b) s y'
            (actPoint (pairMult k ρ N b) (loopPsi P ρ Ψ A (𝟙_ _) N b)
              (latticeReading P ρ γ hγ (A ⊗ 𝟙_ _) (N + b) z))
            (actPoint (pairMult k ρ N b) (loopPsi P ρ Ψ A (𝟙_ _) N b)
              (latticeReading P ρ γ hγ (A ⊗ 𝟙_ _) (N + b) ((η.app (A ⊗ 𝟙_ _)).hom z))) := by
  obtain ⟨N₁, hN₁⟩ := exists_hasSatakeLevel ρ P A
  obtain ⟨N₂, hN₂⟩ := exists_hasSatakeLevel ρ P (A ⊗ 𝟙_ _)
  obtain ⟨N₃, hN₃⟩ := exists_hasSatakeLevel ρ P (𝟙_ (ρ.SatakeCategory P))
  obtain ⟨n₁, h₁⟩ := hdelta
  obtain ⟨n₂, h₂⟩ := exists_supports_windowPair ρ P A (𝟙_ _)
  refine ⟨N₁ + N₂ + N₃ + n₁ + n₂, fun N b hN hb a x η hη L t y ht hy => ?_⟩
  obtain ⟨hK, hKT⟩ := h₂ n₂ N b le_rfl (by omega) (by omega)
  have hJ := smoothSeparated_graphAmbient ρ b (N + b)
  have hQ := smoothSeparated_prod hJ (smoothSeparated_graphAmbient ρ 0 b)
  have := hQ.2.1
  have := hQ.2.2
  obtain ⟨K, s, hs⟩ := exists_isConstantComplex (loopFactors ρ N b) (windowPart ρ n₂ N b)
  have hT : windowPart ρ n₂ N b ≤ Closeds.preimage
      ⟨grassmannianPart ρ (N + b), isClosed_grassmannianPart ρ (N + b)⟩
        (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b)).left.continuous :=
    fun p hp => graphComp_mem_grassmannianPart ρ hp (by omega)
  obtain ⟨y', hy'⟩ := exists_isPullbackClass
    (f := graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b))
    (isConstantComplex_toConstantComplex _ (isClosed_grassmannianPart ρ (N + b))) hQ
    (smoothSeparated_latticeAmbient ρ (N + b)) hT hs.1
    (toConstantComplex _ (isClosed_grassmannianPart ρ (N + b)) ≫ x (N + b)) s
  refine ⟨K, s, y', ?_, ?_, ?_⟩
  · exact exists_isPointCup_windowObj hN₁ (by omega) ht y
  · exact fun l l' l₁ v hl h => boxClasses_eq_of_delta ρ (M := windowObj ρ P A b (N + b))
      (D := StableSystem.obj (𝟙_ (ρ.SatakeCategory P)).obj b)
      (isConstantComplex_toConstantComplex _ (isClosed_grassmannianPart ρ (N + b))) ht hy hs hy' hT
      (fun p hp => fst_mem_grassmannianPart ρ hp (by omega))
      (isHolonomicDModule_windowObj hN₁ (by omega)) (hN₃.2 b (by omega)).1.1 (h₁ b (by omega))
      hKT hl h
  · have : Smooth ((pairMult k ρ N b).map ≫ graphLattice ρ 0 (N + b)).left :=
      inferInstanceAs (Smooth (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b)).left)
    exact fun z => isPointCup_mult ρ γ hγ hη hN₂ (by omega) hT hs hy'
      (K := loopModule P ρ A (𝟙_ _) N b) hK hKT (loopPsi P ρ Ψ A (𝟙_ _) N b) z

variable [ConnectedSpace (PrimeSpectrum H)] {μ : (ρ.cohomology P γ).Monoidal}
  {lift : FamilyLift (space := windowSpace ρ) P ρ γ (systemPoints k) (windowObj ρ P)}

set_option maxHeartbeats 8000000 in
/-- **The inverse image of a class on the loops carries the action of a class on the affine
Grassmannian to its cup product.** -/
theorem exists_isPointCup_lift (hG : HopfAlgebra.IsReductive k H)
    (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))
    (hK : IsKunneth P ρ γ (isAssociativeMult_systemMult ρ) Ψ.even Ψ.natural Ψ.assoc
      (systemBottom P ρ γ hγ) μ lift) (A : ρ.SatakeCategory P) :
    ∃ n, ∀ N b, n ≤ N → n ≤ b → ∀ {a : ℕ} {x : LevelClasses ρ a}
      {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}, IsActionOf ρ γ P x η →
      ∀ {L : DerivedCategory (SheafOfModules.{u}
          (differentialOperatorSheaf (windowSpace ρ b (N + b)).toOver))}
        {t : (singleFunctor _ 0).obj (structureModule (windowSpace ρ b (N + b)).toOver) ⟶ L}
        {y : ShiftedHom ((singleFunctor _ 0).obj
          (structureModule (windowSpace ρ b (N + b)).toOver)) L (a : ℤ)},
        IsConstantComplex (Closeds.preimage
          ⟨grassmannianPart ρ (N + b), isClosed_grassmannianPart ρ (N + b)⟩
            (graphLattice ρ b (N + b)).left.continuous) t →
        IsInverseImage (graphLattice ρ b (N + b)) (x (N + b)) t y →
          ∀ u : (ρ.cohomology P γ).obj A, IsPointCup (R := windowSpace ρ b (N + b))
            (M := windowObj ρ P A b (N + b)) t y (lift A b (N + b) u)
              (lift A b (N + b) ((η.app A).hom u)) := by
  obtain ⟨n, h⟩ := exists_lift_of_cups hG hK A
  obtain ⟨m, h'⟩ := exists_pair_class (hγ := hγ) (Ψ := Ψ) hdelta A
  refine ⟨n + m, fun N b hN hb a x η hη L t y ht hy u => ?_⟩
  obtain ⟨K, s, y', h₁, h₂, h₃⟩ := h' N b (by omega) (by omega) hη ht hy
  have h := h N b (by omega) (by omega) η
    (fun l l' => IsPointCup (R := windowSpace ρ b (N + b)) (M := windowObj ρ P A b (N + b))
      t y l l')
    (fun z z' => IsPointCup (R := loopFactorSpace k ρ N b) (M := loopModule P ρ A (𝟙_ _) N b)
      s y' z z')
  have h := h h₁
  have h := h h₂
  have h := h h₃
  exact h u

end SatakeTheory

end
