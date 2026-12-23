/-
The empty curve.
-/
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.SkeinCount.StableMaps

/-!
# The empty curve

The map from the empty surface is a stable map of class zero for every brane.

## Main definitions

* `SkeinsOnBranes.NodalMap.empty`: the map.
* `SkeinsOnBranes.emptyCurve`: the family with this map alone.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The charts of the empty surface. -/
local instance : ChartedSpace (EuclideanHalfSpace 2) Empty :=
  .empty _ _

/-- The empty surface. -/
local instance : BorderedRiemannSurface Empty where
  compatible he _ := absurd he (notMem_empty _)
  t2 x := x.elim
  isHolomorphicInside _ he := absurd he (notMem_empty _)

variable (E X) in
/-- The map from the empty surface. -/
def NodalMap.empty : NodalMap E X where
  carrier := Empty
  orientation := ⟨fun x => x.elim, fun x => x.elim⟩
  orientation_eq p := p.elim
  toFun := Empty.elim
  contMDiff_toFun x := x.elim
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- Any two maps from empty surfaces are isomorphic. -/
theorem NodalMap.isomorphic_of_isEmpty (u v : NodalMap E X) [IsEmpty u.carrier]
    [IsEmpty v.carrier] : u.Isomorphic v := by
  have h : ∀ (S T : Type) [TopologicalSpace S] [TopologicalSpace T]
      [ChartedSpace (EuclideanHalfSpace 2) S] [ChartedSpace (EuclideanHalfSpace 2) T] [IsEmpty S]
      (f : S → T), BorderedRiemannSurface.IsHolomorphic f := fun S T _ _ _ _ _ f =>
    ⟨continuous_of_const fun x => isEmptyElim x, fun e _ e' _ z hz =>
      isEmptyElim (e.symm (EuclideanHalfSpace.ofComplex z))⟩
  let e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier :=
    ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  exact ⟨e, ⟨h _ _ _, h _ _ _⟩, fun p => isEmptyElim p,
    Set.ext fun q => q.ind fun p _ => isEmptyElim p⟩

/-- It is a stable map of class zero. -/
theorem isCurveAt_empty (B : RadialBraneFamily σ IM M) (s : ℝ) :
    (NodalMap.empty E X).IsCurveAt B.toBraneFamily 0 s :=
  ⟨⟨{ NodalMap.empty E X with
      mapsTo_boundary := fun p => p.elim
      mapsTo_elliptic := fun p => p.elim
      isStable := fun p => p.elim }, rfl⟩, 0, fun p => p.elim, fun φ => (φ 0).elim, map_zero _⟩

theorem isEmbedded_empty : (NodalMap.empty E X).IsEmbedded :=
  ⟨rfl, fun p => p.elim, fun p => p.elim⟩

theorem isTransverse_empty (B : RadialBraneFamily σ IM M) (s : ℝ) :
    (NodalMap.empty E X).IsTransverse B.toBraneFamily s :=
  ⟨fun p => p.elim, fun p => p.elim, fun p => p.elim⟩

theorem smoothedEuler_empty : (NodalMap.empty E X).smoothedEuler = 0 :=
  congrArg₂ (· - ·) (AlgebraicTopology.eulerCharacteristic_of_isEmpty (X := Empty)) Finset.sum_empty

theorem linkingNumber_empty (B : RadialBraneFamily σ IM M) (s : ℝ) :
    (NodalMap.empty E X).linkingNumber B s = 0 := by
  have h0 (f : (NodalMap.empty E X).carrier → X) :
      (NodalMap.empty E X).chainCount B.toBraneFamily s B.chainComponent f = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun q => q.1.elim
  unfold NodalMap.linkingNumber NodalMap.shiftNumber
  split_ifs with h
  · exact (h.choose_spec.2 0 ⟨univ, Filter.univ_mem, fun Φ _ => .of_forall fun t _ => h0 _⟩).symm
  · exact h0 _

/-- The family with the empty curve alone. -/
abbrev emptyCurve (B : RadialBraneFamily σ IM M) : CurveFamily B 0 where
  Label := Unit
  curve _ := NodalMap.empty E X
  eq_of_isomorphic _ _ _ := rfl
  hasCurveTopology := hasCurveTopology_of_discreteTopology _
  Param := Unit
  pathConnected := inferInstance
  time _ := 0
  continuous_time := continuous_const
  moduli _ := univ
  isCurveAt _ := ⟨0, isCurveAt_empty B 0⟩
  isCurveAt_time _ _ _ := isCurveAt_empty B 0

end SkeinsOnBranes
