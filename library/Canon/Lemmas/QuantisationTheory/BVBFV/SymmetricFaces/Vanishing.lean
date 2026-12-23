/-
Hidden faces of interactions with constant coefficients and a symmetric propagator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.GraphIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.HiddenTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces

/-!
# Hidden faces for a symmetric propagator

In odd dimension `d = n + 1 ≥ 3`, for an interaction with constant coefficients and a propagator
symmetric up to a smooth form, the faces where three or more points collapse in the interior
vanish graph by graph.  With the classical master equation and unimodularity all hidden faces
vanish.

## Main results

* `QuantisationTheory.BVBFV.hiddenFaceIntegral_eq_zero_of_symmetric`: **graph by graph.**
* `QuantisationTheory.BVBFV.hiddenFacesVanish_of_symmetric`: **all hidden faces.**
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **The fibre integral of three or more points vanishes.** -/
theorem hiddenFaceIntegral_eq_zero_of_symmetric (hn : Even n) (hn0 : n ≠ 0)
    (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hsym : IsSymmetricUpToSmooth G.eta) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (hj : 1 ≤ j) {τ : Fin (j + 2) → V.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    (hQ : IsJoining V G τ ([] : List (G.variables ι).Point) Q) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : hiddenFaceIntegral V G τ Q x v = 0 := by
  obtain ⟨α, δ, hα, hlim⟩ := exists_symmetricEdgeLimit hn heta hsym hx
  set K := ((List.finRange (j + 2)).map fun w => c (τ w)).prod
  set es := joinEdges τ Q
  have hmeas : ∀ ε : ℝ, MeasurableSet (interiorDomain (n := n) (j := j) ε) := fun ε =>
    (isOpen_interiorSliceDomain ε).measurableSet
  have hlimit : ∀ (ε : ℝ) {r : ℕ} (z : Fin r → EuclideanSpace ℝ (Fin (n + 1))),
      EqOn (fun u => limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q x ε z t u)
        (fun u => K * interiorFaceValue α ε es z u) (interiorDomain ε) :=
    fun ε {r} z u hu => limUnder_hiddenFaceIntegrand hc hQ hu
      (fun a b hab => hlim j ε u a b hab) z
  rw [hiddenFaceIntegral, setIntegral_congr_fun (hmeas 1) (hlimit 1 v),
    setIntegral_congr_fun (hmeas (-1)) (hlimit (-1) v), integral_const_mul, integral_const_mul,
    ← mul_sub]
  rcases eq_or_ne K 0 with hK | hK
  · rw [hK, zero_mul]
  refine mul_eq_zero_of_right _ (integral_interiorFaceValue_symmetric_eq_zero hα hn hn0 hj
    (joinEdges_loopless hQ) v fun ε _ => ?_)
  have h := integrableOn_interiorFaceValue (α := α) (K := K) (es := es)
    (fun i => (integrableOn_hiddenFace hincl heta hQ hx ε i).congr_fun (hlimit ε _) (hmeas ε)) v
  refine IntegrableOn.congr_fun (h.const_mul K⁻¹) (fun u _ => ?_) (hmeas ε)
  rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul]

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- **The hidden faces vanish** for constant coefficients, a symmetric propagator and odd `d ≥ 3`,
given the master equation and unimodularity for two points. -/
theorem hiddenFacesVanish_of_symmetric (hn : Even n) (hn0 : n ≠ 0)
    (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hsym : IsSymmetricUpToSmooth G.eta) {c : V.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (hcme : V.SatisfiesCME) (hU : V.IsUnimodular) : HiddenFacesVanish V G := by
  intro j w x hx q v
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hiddenFaceTotal_zero_eq_zero (Nat.one_le_iff_ne_zero.2 hn0) hincl heta
      (fun _ => ⟨hcme, hU⟩) hx w v
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
    Finset.sum_eq_zero fun σ _ => ?_
  have h := hiddenFaceIntegral_eq_zero_of_symmetric hn hn0 hincl heta hsym hc hj
    (Finset.mem_filter.1 hQ).2.1 hx v
  split_ifs
  · simp [h, hbarMonomial]
  · rfl

end QuantisationTheory.BVBFV
