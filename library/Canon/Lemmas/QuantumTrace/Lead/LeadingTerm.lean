/-
The leading monomial of the face trace of a curve system in normal position.
-/
import Canon.Lemmas.QuantumTrace.FaceTraceLeading
import Canon.Lemmas.QuantumTrace.Lead.Adapt
import Canon.Lemmas.QuantumTrace.Lead.PieceUnit

/-!
# The leading monomial of the trace of a curve system in normal position

Let `lam` be a smooth ideal triangulation of a surface without boundary, `C` a system of curves
in normal position with respect to `lam` which meets the edge `e` in `k e` points, and `K` the
stated tangle whose bands are `C × [-1, 1]`.  For a face trace `T` of `lam` the element `T [K]`
of the Chekhov–Fock algebra has an invertible coefficient at the Weyl ordered monomial with the
exponents `k`, and all its other monomials have exponents below `k` (Bonahon–Wong, Quantum
traces for representations of surface groups in `SL₂(ℂ)`, Lemma 25 and the proof of
Proposition 29).

The tangle is first put in good position and lifted to the faces with all states `+`
(`Surface.IdealTriangulation.IsNormalCurve.exists_isotopicB_plusLift`); the triangle trace of
each piece of the lift is an invertible multiple of a monomial
(`Skein.IsPlusArcFamily.exists_unit_smul_monomial`); and every other lift has smaller state sums
(`Skein.IsFaceTrace.isUnit_repr_and_le_of_plus`).

## Main statements

* `Skein.IsFaceTrace.repr_apply_mk_of_isNormalCurve`: the leading monomial.
-/

open scoped Manifold ContDiff Topology
open MulOpposite Set Surface

universe u v t

noncomputable section

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E}

/-- A family of vertical arcs with all states `+` has no end with the state `-`. -/
theorem IsPlusArcFamily.ends_neg_eq_empty {D : Type u} [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {T : StatedSurfaceTangle (𝓡∂ 2) D} {m : ℕ} {α : Fin m → ℝ → D} {η : Fin m → ℝ → ℝ} {r : ℝ}
    (hT : IsPlusArcFamily T α η r) : T.1.2 (-1) = ∅ := by
  obtain ⟨-, -, -, -, -, h, rfl⟩ := hT
  refine eq_empty_of_forall_notMem fun p hp => ?_
  change p ∈ bandEnds _ (fun _ _ => (1 : ℤˣ)) (-1) at hp
  obtain ⟨e, he, -⟩ := mem_bandEnds_iff.1 hp
  exact absurd he (by decide)

/-- **The leading monomial of the trace of a curve system in normal position.**  Let `T` be a
face trace of a smooth ideal triangulation `lam` of a surface without boundary, `C` a system of
curves in normal position which meets the edge `e` in `k e` points, and `K` the stated tangle
whose bands are `C × [-1, 1]`.  Then `T [K]` has an invertible coefficient at the monomial with
the exponents `k`, and its other monomials have exponents below `k`. -/
theorem IsFaceTrace.repr_apply_mk_of_isNormalCurve {R : Type*} [CommRing R] {w : Rˣ}
    [BoundarylessManifold (𝓡∂ 2) S] [Fintype F]
    {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}
    (hT : IsFaceTrace w o lam T) (h : lam.IsSmooth (𝓡∂ 2) o)
    {C : Set S} {k : E → ℤ} (hC : lam.IsNormalCurve C k)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.1.1 = C ×ˢ Set.Icc (-1 : ℝ) 1) :
    IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) k) ∧
      ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) l ≠ 0 →
        l ≤ k := by
  have := lam.t2Space
  obtain ⟨ρ, ψ, ⟨-, -, χ, hχ, -, -⟩, hψ, -⟩ := id hT
  obtain ⟨K', K₀, m, α, η, hiso, hK', hK₀, hpiece, hsides, htr, hk⟩ :=
    hC.exists_isotopicB_plusLift h hχ hK
  have hmk : CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K = CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K' :=
    TangleSkein.mk_eq_of_isotopicB o _ _ R _ hiso
  rw [hmk]
  exact hT.isUnit_repr_and_le_of_plus hψ hχ
    ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK') hK₀
    (fun f => (hpiece f).ends_neg_eq_empty) (fun f i => hk f i)
    fun f => (hpiece f).exists_unit_smul_monomial w hψ (hsides f) (htr f)

end Skein
