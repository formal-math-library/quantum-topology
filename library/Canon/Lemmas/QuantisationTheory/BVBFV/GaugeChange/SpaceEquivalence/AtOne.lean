/-
Exact differences of two series with the vertex variable set to one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.BoundedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ValueProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceEquivalence.WeightPart
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState

/-!
# The primitive at one

For cubic interactions, if two series with weight bounds differ, after a constant with an order
bound, by a value of `ħ² Δ + Ω`, then their values at one differ, after the value of the constant,
by the image of a formal functional of bounded order, symmetric in the letters.

## Main results

* `QuantisationTheory.BVBFV.mem_boundedSymmetric_of_isValueAtOne`: values at one.
* `QuantisationTheory.BVBFV.exists_isFormalImage_sub_valueAtOne`: the primitive at one.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} [Fintype ι] {V : Interaction n M ι} {G : GaugeData n M N}
  {oN : Manifold.Orientation (𝓡 n) N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- The weight of a list is the sum of the weights of its variables. -/
theorem listWeight_eq_variableWeightSum (l : List (G.variables ι).Point) :
    listWeight l = ((l.map variableWeight).sum : ℕ) := by
  simp only [listWeight, Nat.cast_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    obtain ⟨_ | c, v⟩ := x <;> rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] [Fintype ι] in
/-- **The value at one of a bounded symmetric series** is of bounded order and symmetric, and has
its degree. -/
theorem mem_boundedSymmetric_of_isValueAtOne {c : ℤ}
    {Φ : List (G.variables ι).Point → StateRing} {f : List (G.variables ι).Point → LaurentSeries ℂ}
    (hΦ : Φ ∈ formalFunctionals (G.variables ι) StateRing) (hs : IsWordSymmetric G Φ)
    (hw : HasWeightBound variableWeight c Φ) (hf : IsValueAtOne Φ f) :
    f ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg ∧
      ∀ {d : ℤ}, HasDegree d Φ → HasDegree d f := by
  refine ⟨⟨⟨valueAtOne_mem hΦ hf, -c, fun l e hle => ?_⟩, fun pre post inA u v a b q α => ?_⟩,
    fun hd l hl => ?_⟩
  · rw [(hf l e).2]
    refine finsum_eq_zero_of_forall_eq_zero fun K => ?_
    by_contra hne
    have := hw l K e hne
    rw [listWeight_eq_variableWeightSum] at hle
    omega
  · ext e
    rw [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, (hf _ e).2, (hf _ e).2,
      smul_finsum' _ (hf _ e).1]
    refine finsum_congr fun K => ?_
    rw [hs pre post inA u v a b q α, koszulSign, ← zsmul_eq_mul, map_zsmul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  · ext e
    rw [(hf l e).2, HahnSeries.coeff_zero]
    exact finsum_eq_zero_of_forall_eq_zero fun K => by simp [hd l hl]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Exact differences at one.** -/
theorem exists_isFormalImage_sub_valueAtOne (hn : n ≠ 0) (hA : IsClopen G.aPart)
    (hcubic : ∀ t, V.arity t = 3) (hwords : HasBoundedWords V G) {z : StateRing}
    {w : LaurentSeries ℂ} (hz : HasOrderBound 0 z) (hzw : Union.SumsTo z w) {c : ℤ}
    {Ψ Φ ζ : List (G.variables ι).Point → StateRing}
    {f g : List (G.variables ι).Point → LaurentSeries ℂ}
    (hΨw : HasWeightBound variableWeight c Ψ) (hΦw : HasWeightBound variableWeight c Φ)
    (hf : IsValueAtOne Ψ f) (hg : IsValueAtOne Φ g)
    (hζ : ζ ∈ formalFunctionals (G.variables ι) StateRing) (hsymm : IsWordSymmetric G ζ)
    (hdeg : HasDegree (-1) ζ) (heq : z • Ψ - Φ = masterOperator V G oN ζ) :
    ∃ ξ ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg, HasDegree (-1) ξ ∧
      IsFormalImage (masterOperator V G oN) ξ (w • f - g) := by
  have hzero : ∀ l, HasOrderBound (((l.map variableWeight).sum : ℕ) + c) ((z • Ψ) l) := fun l => by
    simpa using hz.mul (hΨw l)
  have hy : HasWeightBound variableWeight c (z • Ψ - Φ) := fun l K e he => by
    by_contra hle
    refine he ?_
    rw [Pi.sub_apply, map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      Union.coeff_eq_zero_of_hasOrderBound (hzero l) (by omega),
      Union.coeff_eq_zero_of_hasOrderBound (hΦw l) (by omega), sub_zero]
  obtain ⟨ξ, hξ, hξs, hξd, hξw, hmaster⟩ :=
    exists_primitive_hasWeightBound hn hcubic hζ hsymm hdeg hy heq.symm
  obtain ⟨x, hx⟩ := exists_isValueAtOne hξw
  obtain ⟨hmem, hd⟩ := mem_boundedSymmetric_of_isValueAtOne hξ hξs hξw hx
  refine ⟨x, hmem, hd hξd, isFormalImage_masterOperator_of_eq oN hn hA
    (fun t => (hcubic t).ge) hwords hξ hξw hx (fun l e => ?_) hmaster⟩
  have h₁ := Union.SumsTo.mul hz (hΨw l) hzw (hf l) e
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, AddMonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, HahnSeries.coeff_sub, h₁.2, (hg l e).2]
  refine ⟨(h₁.1.union (hg l e).1).subset fun K hK => ?_,
    (finsum_sub_distrib h₁.1 (hg l e).1).symm⟩
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hK (by rw [hc.1, hc.2, sub_zero])

end QuantisationTheory.BVBFV

end
