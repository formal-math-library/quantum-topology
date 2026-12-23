/-
The Euler characteristic of an oriented cobordism between three-manifolds.
-/
import Canon.Lemmas.Manifold.SignatureEuler
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Lemmas.SingularHomology.SumBetti
import Canon.Lemmas.Topology.SumPathComponents
import Canon.Manifold.OrientedCobordism

/-!
# The Euler characteristic of a cobordism

The boundary of an oriented cobordism from `M` to `M'` is the disjoint union of `M` and `M'`, so its
Betti numbers are the sums of those of `M` and `M'`.  For a cobordism between three-manifolds this
gives the Euler characteristic by the intersection form and Betti numbers in degrees zero and one.

## Main results

* `AlgebraicTopology.bettiNumber_zero_sum`: the zeroth Betti number of a disjoint union.
* `Manifold.IsOrientedCobordism.toNat_bettiNumber_boundary`: the Betti numbers of the boundary.
* `Manifold.IsOrientedCobordism.eulerCharacteristic_eq`: the Euler characteristic.
* `Manifold.IsOrientedCobordism.eulerCharacteristic_add_eq`: the sum of the Euler characteristic,
  the signature and the numbers `b₁ - b₀` of the two ends, one of them reversed, is even.
-/

open Set AlgebraicTopology QuadraticForm
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

/-- The zeroth Betti number of a disjoint union is the sum of those of the two spaces. -/
theorem bettiNumber_zero_sum.{u} (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    bettiNumber 0 (X ⊕ Y) = bettiNumber 0 X + bettiNumber 0 Y := by
  let f : ZerothHomotopy X ⊕ ZerothHomotopy Y → ZerothHomotopy (X ⊕ Y) :=
    Sum.elim (ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (.inl x)) fun _ _ p =>
      ZerothHomotopy.sound (p.map continuous_inl))
      (ZerothHomotopy.lift (fun y => ZerothHomotopy.mk (.inr y)) fun _ _ p =>
        ZerothHomotopy.sound (p.map continuous_inr))
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨x⟩⟩ | ⟨⟨y⟩⟩) (⟨⟨x'⟩⟩ | ⟨⟨y'⟩⟩) h
      · obtain ⟨p⟩ : Joined (Sum.inl x : X ⊕ Y) (Sum.inl x') := Quotient.exact h
        exact congrArg _ (ZerothHomotopy.sound
          (p.map (f := Sum.elim id fun _ => x) (by fun_prop)))
      · exact (ZerothHomotopy.mk_inl_ne_mk_inr x y' h).elim
      · exact (ZerothHomotopy.mk_inl_ne_mk_inr x' y h.symm).elim
      · obtain ⟨p⟩ : Joined (Sum.inr y : X ⊕ Y) (Sum.inr y') := Quotient.exact h
        exact congrArg _ (ZerothHomotopy.sound
          (p.map (f := Sum.elim (fun _ => y) id) (by fun_prop)))
    · rintro ⟨x | y⟩
      exacts [⟨.inl (.mk x), rfl⟩, ⟨.inr (.mk y), rfl⟩]
  rw [bettiNumber_zero_eq_mk_zerothHomotopy, bettiNumber_zero_eq_mk_zerothHomotopy,
    bettiNumber_zero_eq_mk_zerothHomotopy, Cardinal.add_def]
  exact (Cardinal.mk_congr (Equiv.ofBijective f hf)).symm

end AlgebraicTopology

namespace Manifold

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M'] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
  [T2Space W] [CompactSpace W] {oM : Orientation (𝓡 n) M} {oM' : Orientation (𝓡 n) M'}
  {oW : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ M' → W}

/-- The Betti numbers of the boundary of an oriented cobordism are the sums of those of its two
ends. -/
theorem IsOrientedCobordism.toNat_bettiNumber_boundary (h : IsOrientedCobordism oM oM' oW j)
    (i : ℕ) : (bettiNumber i ((𝓡∂ (n + 1)).boundary W)).toNat =
      (bettiNumber i M).toNat + (bettiNumber i M').toNat := by
  obtain ⟨-, -, hj, hr, -⟩ := h
  have hcl : IsClosed ((𝓡∂ (n + 1)).boundary W) := (𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)
  have := hj.t2Space
  have := (Topology.IsClosedEmbedding.mk hj (hr ▸ hcl)).compactSpace
  have : T2Space M := Topology.IsEmbedding.inl.t2Space (Y := M ⊕ M')
  have : T2Space M' := Topology.IsEmbedding.inr.t2Space (Y := M ⊕ M')
  have : CompactSpace M := (Topology.IsClosedEmbedding.inl (Y := M')).compactSpace
  have : CompactSpace M' := (Topology.IsClosedEmbedding.inr (X := M)).compactSpace
  rw [← toNat_bettiNumber_congr (hj.toHomeomorph.trans (Homeomorph.setCongr hr)) i,
    ← Cardinal.toNat_add (bettiNumber_lt_aleph0_of_compactSpace (𝓡 n) i M)
      (bettiNumber_lt_aleph0_of_compactSpace (𝓡 n) i M')]
  cases i with
  | zero => rw [bettiNumber_zero_sum]
  | succ i => rw [bettiNumber_sum]

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] [CompactSpace W] {oM : Orientation (𝓡 3) M} {oM' : Orientation (𝓡 3) M'}
  {oW : Orientation (𝓡∂ 4) W} {j : M ⊕ M' → W}

/-- **The Euler characteristic of a cobordism between three-manifolds.**  With the rank of the
intersection form, the sum of the numbers of its positive and negative squares, it is
`2 b₀(W) - 2 b₁(W) + rank + b₁(M) + b₁(M') - b₀(M) - b₀(M')`. -/
theorem IsOrientedCobordism.eulerCharacteristic_eq (h : IsOrientedCobordism oM oM' oW j)
    {z : singularChain W (2 + 2)} (hz : IsFundamentalCycle oW z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    eulerCharacteristic W = 2 * (bettiNumber 0 W).toNat - 2 * (bettiNumber 1 W).toNat +
      (sigPos Q + sigNeg Q) + (bettiNumber 1 M).toNat + (bettiNumber 1 M').toNat -
        (bettiNumber 0 M).toNat - (bettiNumber 0 M').toNat := by
  have h0 := h.toNat_bettiNumber_boundary 0
  have h1 := h.toNat_bettiNumber_boundary 1
  rw [eulerCharacteristic_eq_of_isFundamentalCycle hz hQ]
  omega

/-- The number `χ(W) + σ(W) + b₁(M') - b₀(M') - b₁(M) + b₀(M)` of an oriented cobordism `W` from
`M` to `M'` is twice `b₀(W) - b₁(W) + b⁺(W) + b₁(M') - b₀(M')`. -/
theorem IsOrientedCobordism.eulerCharacteristic_add_eq (h : IsOrientedCobordism oM oM' oW j)
    {z : singularChain W (2 + 2)} (hz : IsFundamentalCycle oW z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) 2)}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ ((𝓡∂ 4).boundary W) 2, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) :
    eulerCharacteristic W + (sigPos Q - sigNeg Q) + (bettiNumber 1 M').toNat -
        (bettiNumber 0 M').toNat - (bettiNumber 1 M).toNat + (bettiNumber 0 M).toNat =
      2 * ((bettiNumber 0 W).toNat - (bettiNumber 1 W).toNat + sigPos Q +
        (bettiNumber 1 M').toNat - (bettiNumber 0 M').toNat) := by
  rw [h.eulerCharacteristic_eq hz hQ]
  ring

end Manifold
