/-
The perturbation scheme of holomorphic curves.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.StableMaps

/-!
# Holomorphic curves as a perturbation scheme

## Main results

* `SkeinsOnBranes.PerturbationScheme.exists_holomorphic`: the holomorphic curves for the almost
  complex structures of a path-connected space form a perturbation scheme.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- **Holomorphic curves form a perturbation scheme.**  For almost complex structures `J l`, with
`l` in a path-connected space `P`, there is a scheme with the parameters `P`, in which the maps of
`l` are the `J l`-holomorphic stable maps of class `A`. -/
theorem exists_holomorphic (B : RadialBraneFamily σ IM M) (A : B.RelativeClass) {P : Type}
    [TopologicalSpace P] [PathConnectedSpace P] {time : P → ℝ} (ht : Continuous time)
    (J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    ∃ (S : PerturbationScheme.{1} B A) (e : P ≃ₜ S.Param), ∀ l, S.time (e l) = time l ∧
      ∀ c, c ∈ S.moduli (e l) ↔
        (S.curve c).IsStableMap B A (time l) ∧ (S.curve c).IsHolomorphicOn (J l) univ := by
  let D : CurveFamily B A :=
    { Label := Empty
      curve := Empty.elim
      eq_of_isomorphic := fun q => q.elim
      hasCurveTopology := hasCurveTopology_of_discreteTopology _
      Param := P
      pathConnected := inferInstance
      time := time
      continuous_time := ht
      moduli := fun _ => ∅
      isCurveAt := fun q => q.elim
      isCurveAt_time := fun _ q => q.elim }
  exact ⟨{
    Point := D.Point
    curve := D.map
    isCurveAt := D.isCurveAt_map
    existsUnique := D.existsUnique_map
    hasCurveTopology := D.hasCurveTopology_map
    Param := P
    pathConnected := inferInstance
    time := time
    continuous_time := ht
    moduli := fun l => {c | (D.map c).IsStableMap B A (time l) ∧
      (D.map c).IsHolomorphicOn (J l) univ}
    isCurveAt_time := fun l c hc => hc.1 }, Homeomorph.refl P, fun l => ⟨rfl, fun c => .rfl⟩⟩

end SkeinsOnBranes.PerturbationScheme
