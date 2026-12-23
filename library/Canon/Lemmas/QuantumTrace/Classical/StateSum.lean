/-
The face trace as a sum over enumerated lifts, and the state sum of a cut knot.
-/
import Canon.Lemmas.QuantumTrace.FaceTraceLeading
import Canon.Lemmas.QuantumTrace.Classical.TraceSum
import Canon.Lemmas.Teichmuller.ShearSeparation

/-!
# The state sum of a cut knot

A face trace of a triangulated surface sends the class of a stated tangle, vertically transverse
to the inner edges, to the sum over its lifts to the faces of the products of the triangle
traces of the pieces.  This file puts that sum in the form used for the classical limit: when
the lifts are enumerated by a finite family and the triangle trace of every piece is a scalar
times the monomial of its sums of states, the value is a finite sum of monomials; and when the
family is indexed by the assignments of a state to each crossing of an itinerary, with the
entries of the turn matrices as scalars, the evaluation at positive numbers on the edges is
the itinerary trace.

## Main results

* `Skein.IsFaceTrace.coe_apply_mk_eq_sum_of_lifts`: the value of a face trace on a tangle whose
  lifts are enumerated, as a sum of scalar multiples of monomials, over any commutative ring
  and for any parameter.
* `Teichmuller.shearEval_monomial`: the evaluation of a monomial of the Chekhov–Fock algebra at
  numbers on the edges.
* `Skein.IsFaceTrace.shearEval_eq_itineraryTrace_of_lifts`: for the parameter `1`, a tangle
  whose lifts are the state assignments of an itinerary, with the turn matrices as values of
  the pieces, evaluates to the itinerary trace.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface

noncomputable section

universe u v t

namespace Skein

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} [Fintype F] {w : Rˣ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}

/-- **The face trace as a sum over enumerated lifts.**  Let `T` be a face trace of the
triangulated surface and `K` a stated tangle that crosses the inner edges vertically and at
different heights.  If the lifts of `K` to the faces are the members `Λ i` of a finite family,
each once, the triangle trace of the piece `Λ i f` is `c i f` times the monomial of its sums of
states, and these sums are the numbers `k i` of the edges, then `T [K]` is the sum over `i` of
the product of the `c i f` times the monomial with the exponents `k i`. -/
theorem IsFaceTrace.coe_apply_mk_eq_sum_of_lifts
    {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}
    (hT : IsFaceTrace w o lam T)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      (fun e : {e : F × ModelTriangle.{u} // e.2 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
          χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) e.1.2))
    {ι : Type*} [Fintype ι] {Λ : ι → F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hΛ : Set.BijOn Λ Set.univ (IsTriangularDecomposition.lifts χ K))
    {c : ι → F → R}
    (hc : ∀ i f, triangleTrace w ψ
        (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (Λ i f)) =
      c i f • ChekhovFock.monomial w ModelTriangle.triangulation.{u}.side fun e =>
        (Λ i f).stateSum (ModelTriangle.triangulation.{u}.edgeSet e))
    {k : ι → E → ℤ}
    (hk : ∀ i f s, (Λ i f).stateSum (ModelTriangle.triangulation.{u}.edgeSet
      (ModelTriangle.triangulation.{u}.side () s)) = k i (lam.side f s)) :
    (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
      ∑ i, (∏ f, c i f) • ChekhovFock.monomial w lam.side (k i) := by
  classical
  have := lam.t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  have hs : Function.Injective (τ.side ()) := IdealTriangulation.side_unit_injective τ
  have hbij : Function.Bijective (τ.side ()) := ⟨hs, Finite.injective_iff_surjective.1 hs⟩
  obtain ⟨ρ, ⟨-, -, χ', hχ', -, hsum⟩, hsplit⟩ := hT.exists_faceSplit_eq hψ
  obtain rfl : χ = χ' := hχ.eq hχ'
  apply ChekhovFock.faceSplit_injective w lam.side hs lam.side_surjective
  rw [hsplit K, hsum K hK]
  have h1 : (∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K,
      PiTensorProduct.tprod R fun f => StatedSkein.mk ModelTriangle.orientation R w⁻¹ (T₀ f)) =
      ∑ i, PiTensorProduct.tprod R fun f =>
        StatedSkein.mk ModelTriangle.orientation R w⁻¹ (Λ i f) := by
    rw [← finsum_eq_sum_of_fintype,
      ← finsum_mem_univ (f := fun i => PiTensorProduct.tprod R fun f =>
        StatedSkein.mk ModelTriangle.orientation R w⁻¹ (Λ i f))]
    exact (finsum_mem_eq_of_bijOn Λ hΛ fun i _ => rfl).symm
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiTensorProduct.map_tprod, map_smul, ChekhovFock.faceSplit_monomial]
  have h2 : ∀ f, facePullback lam.side τ.side f (k i) =
      fun e => (Λ i f).stateSum (τ.edgeSet e) := by
    intro f
    funext e
    obtain ⟨s, rfl⟩ := hbij.2 e
    rw [facePullback_side lam.side hs, hk]
  simp only [hc, h2]
  rw [MultilinearMap.map_smul_univ]

end Skein

namespace Teichmuller

open Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} [Fintype F] [Fintype E]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : IdealTriangulation S F E}

/-- The evaluation at the numbers `x` of a monomial of the Chekhov–Fock algebra is the product
of the powers of the square roots. -/
theorem shearEval_monomial (w : ℂˣ) (side : F → Fin 3 → E) (x : E → ℝ) (k : E → ℤ) :
    shearEval w side x (ChekhovFock.monomial w side k) =
      ∏ e, ((Real.sqrt (x e) : ℝ) : ℂ) ^ k e := by
  rw [shearEval_apply, ChekhovFock.monomial_eq_e, QuantumTorus.repr_e,
    Finsupp.sum_single_index (by simp), one_mul]

/-- A power of a nonzero element with a sum of integers as exponent is the product of the
powers. -/
theorem _root_.zpow_finset_sum₀ {G : Type*} [CommGroupWithZero G] {ι : Type*} {z : G}
    (hz : z ≠ 0) (s : Finset ι) (n : ι → ℤ) : z ^ (∑ j ∈ s, n j) = ∏ j ∈ s, z ^ n j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zpow_add₀ hz, ih]

open Classical in
/-- **The state sum of a cut knot is its itinerary trace.**  Let `T` be a face trace at the
parameter `1`, and `K` a stated tangle, vertically transverse to the inner edges, whose lifts
to the faces are the members `Λ ε` of a family indexed by the assignments `ε` of a state to each
of the `m ≥ 1` crossings of an itinerary `(t, f, a, b, y)`, each once.  Suppose that the
triangle trace of the piece `Λ ε φ` is the monomial of its sums of states times the product,
over the pieces `j` of the itinerary in the face `φ`, of the entries of the turn matrices
between the states `ε j` and `ε (j + 1)`, and that the sum of the states of `Λ ε φ` on a side
is the sum of the signs of `ε` at the crossings of the edge of this side.  Then the evaluation
of `T [K]` at positive numbers `x` on the edges is the itinerary trace. -/
theorem _root_.Skein.IsFaceTrace.shearEval_eq_itineraryTrace_of_lifts
    {T : (CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ChekhovFock.balanced (R := ℂ) (1 : ℂˣ) lam.side}
    (hT : IsFaceTrace (1 : ℂˣ) o lam T)
    {ψ : TriangleAlgebra ℂ (1 : ℂˣ)⁻¹ ≃ₐ[ℂ]
      StatedSkein ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹}
    (hψ : IsCornerArcPresentation (1 : ℂˣ)⁻¹ ψ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      (fun e : {e : F × ModelTriangle.{u} // e.2 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
          χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) e.1.2))
    {x : E → ℝ} (hx : ∀ e, 0 < x e) {m : ℕ} [NeZero m] (t : ℤ → ℝ) (f : ℤ → F)
    (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ)
    {Λ : (Fin m → Fin 2) → F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hΛ : Set.BijOn Λ Set.univ (IsTriangularDecomposition.lifts χ K))
    (hval : ∀ ε φ, triangleTrace (1 : ℂˣ) ψ
        (StatedSkein.mk ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹ (Λ ε φ)) =
      (∏ j : Fin m, if f j = φ then
        ((turnMatrix (a j) (b j) (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1))
          (ε j) (ε (j + 1)) : ℝ) : ℂ) else 1) •
        ChekhovFock.monomial (1 : ℂˣ) ModelTriangle.triangulation.{u}.side fun e =>
          (Λ ε φ).stateSum (ModelTriangle.triangulation.{u}.edgeSet e))
    (hstate : ∀ ε φ s, (Λ ε φ).stateSum (ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () s)) =
      ∑ j : Fin m, if lam.side (f j) (a j) = lam.side φ s then
        (if ε j = 0 then (1 : ℤ) else -1) else 0) :
    shearEval (1 : ℂˣ) lam.side x
        (T (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ (1 : ℂˣ) lam.side) =
      ((itineraryTrace lam x m t f a b y : ℝ) : ℂ) := by
  rw [hT.coe_apply_mk_eq_sum_of_lifts hψ hχ hK hΛ hval
    (k := fun ε e => ∑ j : Fin m, if lam.side (f j) (a j) = e then
      (if ε j = 0 then (1 : ℤ) else -1) else 0) hstate,
    map_sum, coe_itineraryTrace_eq_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_smul, shearEval_monomial, smul_eq_mul, Finset.prod_mul_distrib, mul_comm]
  have hz : ∀ e, ((Real.sqrt (x e) : ℝ) : ℂ) ≠ 0 := fun e => by
    exact_mod_cast (Real.sqrt_pos.2 (hx e)).ne'
  congr 1
  · simp only [zpow_finset_sum₀ (hz _)]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_single (lam.side (f j) (a j)) (fun e _ he => by
      rw [if_neg (Ne.symm he), zpow_zero]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    split_ifs <;> simp
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_ite_eq]
    exact if_pos (Finset.mem_univ _)

end Teichmuller
