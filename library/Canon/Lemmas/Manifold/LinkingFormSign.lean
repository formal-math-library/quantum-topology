/-
The linking form and changes of sign.
-/
import Canon.Lemmas.Manifold.FundamentalCycleNeg
import Canon.Lemmas.Manifold.LinkingFormValue
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Signs in the linking form

Reversing the orientation negates the linking values; negating both classes keeps them.

## Main results

* `Manifold.IsLinkingValue.neg_orientation`
* `Manifold.IsLinkingValue.neg_neg`
-/

noncomputable section

open scoped Manifold
open CategoryTheory AlgebraicTopology

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Reversing the orientation changes the sign of a linking value. -/
theorem IsLinkingValue.neg_orientation {o : Orientation I M} {k : ℕ}
    {y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {q : AddCircle (1 : ℚ)} (h : IsLinkingValue o y z q) : IsLinkingValue (-o) y z (-q) := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have hcap : ∀ (α : singularCochain M ℤ (k + 1)) (φ : singularCochain M ℤ k),
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α)) (-μ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ := by
    intro α φ
    have h4 : cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α) =
        -cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α := map_neg _ _
    rw [h4, map_neg, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  refine ⟨h1, h2, h3, hy, hz, -μ, -α, -α', -γ, -γ', c, c',
    hμ.neg_orientation, fun σ => ?_, fun σ => ?_, fun φ => ?_,
    hcy, fun φ => ?_, hcz, ?_⟩
  · rw [map_neg, Pi.neg_apply, hγ σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, Pi.neg_apply, hγ' σ, Pi.neg_apply, Int.cast_neg]
  · rw [hc φ, hcap]
  · rw [hc' φ, hcap]
  · have h5 : (fun σ => (((-γ) σ : ℚ) : AddCircle (1 : ℚ))) =
        -(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) := by
      funext σ
      rw [Pi.neg_apply, Pi.neg_apply, AddCircle.coe_neg]
    have h6 : cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (-(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)))) (-α') =
        cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) α' := by
      rw [map_neg, map_neg, LinearMap.neg_apply, _root_.neg_neg]
    rw [h5, h6, map_neg]

/-- Opposite classes have the same linking value. -/
theorem IsLinkingValue.neg_neg {o : Orientation I M} {k : ℕ}
    {y z : ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {q : AddCircle (1 : ℚ)} (h : IsLinkingValue o y z q) : IsLinkingValue o (-y) (-z) q := by
  obtain ⟨h1, h2, h3, hy, hz, μ, α, α', γ, γ', c, c', hμ, hγ, hγ', hc, hcy, hc', hcz, rfl⟩ := h
  have hcap : ∀ (α : singularCochain M ℤ (k + 1)) (φ : singularCochain M ℤ k),
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α)) μ =
        -Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α) μ := by
    intro α φ
    have h4 : cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (-α) =
        -cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ α := map_neg _ _
    rw [h4, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  refine ⟨h1, h2, h3, neg_mem hy, neg_mem hz, μ, -α, -α', -γ, -γ', -c, -c', hμ, fun σ => ?_,
    fun σ => ?_, fun φ => ?_, ?_, fun φ => ?_, ?_, ?_⟩
  · rw [map_neg, Pi.neg_apply, hγ σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, Pi.neg_apply, hγ' σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, map_neg, hc φ, hcap]
  · exact (map_neg _ _).trans (congrArg Neg.neg hcy)
  · rw [map_neg, map_neg, hc' φ, hcap]
  · exact (map_neg _ _).trans (congrArg Neg.neg hcz)
  · have h5 : (fun σ => (((-γ) σ : ℚ) : AddCircle (1 : ℚ))) =
        -(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) := by
      funext σ
      rw [Pi.neg_apply, Pi.neg_apply, AddCircle.coe_neg]
    have h6 : cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (-(fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ)))) (-α') =
        cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
          (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) α' := by
      rw [map_neg, map_neg, LinearMap.neg_apply, _root_.neg_neg]
    rw [h5, h6]

end Manifold
