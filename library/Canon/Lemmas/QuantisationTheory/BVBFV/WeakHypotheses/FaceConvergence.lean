/-
The limits in the fibre integrals of hidden faces exist.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.HiddenIntegrable
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes

/-!
# Convergence of the fibre integrals at a collapse in the interior

For the forms of a gauge fixing the integrand of a graph that collapses at an interior point has a
limit at every relative position of distinct points, and the limit is integrable over them.  So the
values that `BVBFV.hiddenFaceIntegral` gives to missing limits and to divergent integrals do not
enter there.

## Main results

* `QuantisationTheory.BVBFV.exists_tendsto_hiddenFaceIntegrand`: **the limit exists.**
* `QuantisationTheory.BVBFV.hiddenFace_converges`: the fibre integrals of a gauge fixing converge.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {τ : Fin (j + 2) → V.Monomial}
  {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}

/-- **The limit of the integrand exists** at relative positions of distinct points. -/
theorem exists_tendsto_hiddenFaceIntegrand (heta : IsSmoothOnTwoPoints P G.eta)
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {ε : ℝ} {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) {u : ConfigurationVector n j 1}
    (hu : u ∈ interiorDomain ε) :
    ∃ L, Tendsto (fun t => hiddenFaceIntegrand V G τ Q p ε v t u) (𝓝[>] 0) (𝓝 L) := by
  classical
  let e : Fin (j + 2) ⊕ Fin 0 ≃ Fin (j + 2) := Equiv.sumEmpty _ _
  choose A hA using fun a (ha : a ∈ innerFactorSlots e (τ := τ) Q) =>
    exists_tendsto_innerFormAt e (τ := τ) heta hQ hp hu ha
  let H : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
      HomForm (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) := fun a =>
    if ha : a ∈ innerFactorSlots e (τ := τ) Q then
      ⟨slotDegree (innerTarget e (τ := τ) Q) a, A a ha⟩ else ⟨0, 0⟩
  exact ⟨_, (tendsto_wedgeValue_map (f := fun t a => (⟨slotDegree (innerTarget e (τ := τ) Q) a,
      innerFormAt e Q (interiorPoints p ε t (0, u)) (interiorPointsDeriv p ε t u) a⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1))) (H := H) _
    (fun a ha => ⟨_, _, A a ha, hA a ha, dif_pos ha, Eventually.of_forall fun _ => rfl⟩) _).congr
      fun t => (hiddenFaceIntegrand_eq e (τ := τ) (Q := Q) p ε v t u).symm⟩

/-- **The fibre integrals of a gauge fixing converge**: the limit exists at every relative position
of distinct points and is integrable on vectors of the standard basis. -/
theorem hiddenFace_converges {gf : GaugeFixing P} (c : ResidualBases gf)
    {τ : Fin (j + 2) → V.Monomial}
    {Q : HalfEdge V c.gaugeData τ ([] : List (c.gaugeData.variables ι).Point) →
      Option (HalfEdge V c.gaugeData τ ([] : List (c.gaugeData.variables ι).Point))}
    (hQ : IsJoining V c.gaugeData τ ([] : List (c.gaugeData.variables ι).Point) Q) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (ε : ℝ) {q : ℕ} (i : Fin q → Fin (n + 1)) :
    (∀ u ∈ interiorDomain ε, ∃ L, Tendsto (fun t => hiddenFaceIntegrand V c.gaugeData τ Q p ε
      (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) t u)
        (𝓝[>] 0) (𝓝 L)) ∧
      IntegrableOn (fun u => limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V c.gaugeData τ Q p ε
        (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) t u)
        (interiorDomain ε) :=
  ⟨fun _ hu => exists_tendsto_hiddenFaceIntegrand gf.isPropagator.1 hQ hp _ hu,
    integrableOn_hiddenFace rfl gf.isPropagator.1 hQ hp ε i⟩

end QuantisationTheory.BVBFV
