/-
The L²-signature of a four-manifold over a group is that of its intersection form.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.IntersectionForm
import Canon.Lemmas.TopManifold.EquivariantHomology.Rank
import Canon.Lemmas.TopologicalFour.LTwoSignature.PositivePart

/-!
# The `L²`-signature of a four-manifold over a group

The `L²`-signature `σ⁽²⁾(V, ψ)` of a compact oriented 4-manifold `V` with `ψ : π₁(V) → Γ` is that of
the equivariant intersection form on `H₂(V; ℤ[Γ])`: the number `tr_Γ (p₊(h)) - tr_Γ (p₋(h))` for the
matrix `h` of the form on classes that generate the homology over the skew field of fractions.  The
theorems here show that the definition by large families of relative cocycles gives this number.

## Main results

* `TopManifold.isEquivariantL2Signature_iff_intersectionForm`: the comparison.
* `TopManifold.isEquivariantL2Signature_iff_exists_cycles`: the same, written out.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant TopManifold.EquivariantHomology
open TopologicalFour TopologicalFour.LTwo

noncomputable section

namespace TopManifold

variable {V : Type} [TopologicalSpace V] [CompactSpace V] {Γ : Type} [Group Γ]
  {a : singularCochain V Γ 1} {z : singularChain V 4} {s : ℝ}

/-- **The `L²`-signature is that of the intersection form on `H₂(V; ℤ[Γ])`.**  Let `V` be a compact
4-manifold with a cocycle `a` in a PTFA group `Γ` and a relative fundamental cycle `z`.  The number
`s` is `tr_Γ (p₊(h)) - tr_Γ (p₋(h))`, in the von Neumann algebra of `Γ`, for the matrix `h` of the
equivariant intersection form `λ` on classes `x i` of `H₂(V; ℤ[Γ])`.  These generate the homology
over the fractions: every cycle has a nonzero multiple that is a combination of the `x i` up to a
boundary (`IsGenerating`).  The number `λ(x, y)` is the value on `x` of the relative cocycle
Poincaré dual to `y` (`IsIntersectionNumber`), and `tr_Γ (p₊(h))` is the dimension of the positive
spectral subspace of the operator of `h` on `ℓ²(Γ)^k`. -/
theorem isEquivariantL2Signature_iff_intersectionForm (hV : IsTopologicalManifold 4 V)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : IsRelativeFundamentalCycle z) :
    IsEquivariantL2Signature a z s ↔
      ∃ (k : ℕ) (x : Fin k → CoverChain ℤ V Γ 2) (h : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
        IsGenerating ℤ a x ∧ (∀ i j, IsIntersectionNumber a z (x i) (x j) (h i j)) ∧
          s = vonNeumannDimension (positiveSubspace (regularOperator h)) -
            vonNeumannDimension (positiveSubspace (-regularOperator h)) := by
  constructor
  · intro hs
    obtain ⟨k, x, hx⟩ := exists_isGenerating hV (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) ha 1
    choose h hh using fun i j =>
      (existsUnique_isIntersectionNumber hV ha hz (hx.1 i) (hx.1 j)).exists
    obtain ⟨-, he⟩ := isEquivariantL2Signature_iff_isL2Signature hV ha hz hΓ hx
      (h := Matrix.of h) (s := s) hh
    exact ⟨k, x, Matrix.of h, hx, hh, ((isL2Signature_iff_vonNeumannDimension _ _).1 (he.1 hs)).2⟩
  · rintro ⟨k, x, h, hx, hh, hs⟩
    obtain ⟨hherm, he⟩ := isEquivariantL2Signature_iff_isL2Signature hV ha hz hΓ hx (s := s) hh
    exact he.2 ((isL2Signature_iff_vonNeumannDimension _ _).2 ⟨hherm, hs⟩)

/-- **The same, written out.**  The cycles of the covering are exactly the chains with a nonzero
multiple that is a combination of the `x i` up to a boundary; the relative cocycle `φ i` is Poincaré
dual to `x i`; and `P` and `N` are the positive and the negative part of the operator on `ℓ²(Γ)^k`
of the matrix of the values of the `φ j` on the `x i`. -/
theorem isEquivariantL2Signature_iff_exists_cycles (hV : IsTopologicalManifold 4 V)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : IsRelativeFundamentalCycle z) :
    IsEquivariantL2Signature a z s ↔
      ∃ (k : ℕ) (x : Fin k → CoverChain ℤ V Γ 2) (φ : Fin k → equivariantCocycles a (boundary 4 V))
        (P N : GroupVonNeumann.GroupL2 (Γ × Fin k) →L[ℂ] GroupVonNeumann.GroupL2 (Γ × Fin k)),
        (∀ y, coverBoundary ℤ a 1 y = 0 ↔
          ∃ r ≠ (0 : MonoidAlgebra ℤ Γ), ∃ d : Fin k → MonoidAlgebra ℤ Γ,
            r • y - ∑ i, d i • x i ∈ LinearMap.range (coverBoundary ℤ a 2)) ∧
        (∀ i, capProduct a z (φ i) - complexChain (x i) ∈ LinearMap.range (coverBoundary ℂ a 2)) ∧
        P.IsPositive ∧ N.IsPositive ∧ P ∘L N = 0 ∧
        P - N = regularOperator
          (fun i j => Finsupp.linearCombination _ (φ j).1 (complexChain (x i))) ∧
        s = vonNeumannDimension P.range.topologicalClosure -
          vonNeumannDimension N.range.topologicalClosure := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  constructor
  · intro hs
    obtain ⟨k, x, hx⟩ := exists_isGenerating hV (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) ha 1
    choose φ hφ w hw using fun i => exists_capProduct_sub_complexChain hV ha hz (hx.1 i)
    obtain ⟨hherm, he⟩ := isEquivariantL2Signature_iff_isL2Signature hV ha hz hΓ hx (s := s)
      (h := fun i j => Finsupp.linearCombination _ (φ j) (complexChain (x i)))
      fun i j => ⟨φ j, hφ j, ⟨w j, hw j⟩, rfl⟩
    obtain ⟨P, N, hP, hN, h, e⟩ := exists_isPositive_sub (isSelfAdjoint_regularOperator hherm)
    refine ⟨k, x, fun i => ⟨φ i, hφ i⟩, P, N, fun y => ⟨fun hy => ?_, ?_⟩,
      fun i => ⟨w i, (hw i).symm⟩, hP, hN, h, e.symm, ?_⟩
    · obtain ⟨r, hr, d, v, hv⟩ := hx.2 y hy
      exact ⟨r, hr, d, v, hv.symm⟩
    · rintro ⟨r, hr, d, v, hv⟩
      have h1 := congrArg (coverBoundary ℤ a 1) hv
      rw [coverBoundary_coverBoundary ha, map_sub, map_smul, map_sum] at h1
      simp only [map_smul, hx.1, smul_zero, Finset.sum_const_zero, sub_zero] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left hr
    · have h1 := ((isL2Signature_iff_vonNeumannDimension _ _).1 (he.1 hs)).2
      simpa only [e, positiveSubspace_sub hP hN h, positiveSubspace_neg_sub hP hN h] using h1
  · rintro ⟨k, x, φ, P, N, hx, hφ, hP, hN, h, e, hs⟩
    have hx' : IsGenerating ℤ a x := by
      classical
      refine ⟨fun i => (hx _).2 ⟨1, one_ne_zero, Pi.single i 1, ?_⟩, fun y hy => ?_⟩
      · simp [Pi.single_apply]
      · obtain ⟨r, hr, d, v, hv⟩ := (hx y).1 hy
        exact ⟨r, hr, d, v, hv.symm⟩
    obtain ⟨hherm, he⟩ := isEquivariantL2Signature_iff_isL2Signature hV ha hz hΓ hx' (s := s)
      (h := fun i j => Finsupp.linearCombination _ (φ j).1 (complexChain (x i)))
      fun i j => ⟨φ j, (φ j).2, (hφ j).imp fun _ => Eq.symm, rfl⟩
    refine he.2 ((isL2Signature_iff_vonNeumannDimension _ _).2 ⟨hherm, ?_⟩)
    simpa only [← e, positiveSubspace_sub hP hN h, positiveSubspace_neg_sub hP hN h] using hs

end TopManifold

end
