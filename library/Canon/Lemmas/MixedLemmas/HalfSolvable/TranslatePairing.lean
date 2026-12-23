/-
Products with sums of translates on an infinite cyclic covering.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.Transfer

/-!
# Products with sums of translates

On an infinite cyclic covering, the integral of a cochain of bounded height, taken by the transfer,
is its value on a chain of the covering space.  A sum of translates of a cochain can be infinite,
but in its product with another cochain, integrated over a chain, finitely many translates count.

## Main results

* `MixedLemmas.HalfSolvable.IsTurnHeight.exists_chain_transfer`: the integral as a value.
* `MixedLemmas.HalfSolvable.IsTurnHeight.linearCombination_cup_translateSum`: the product with a sum.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ} {θ : C(E, ℝ)} (hθ : IsTurnHeight θ) {K : Set E}
  (hK : Bornology.IsBounded (θ '' K))

include hθ hK in
/-- On the cochains of a given bounded height, the value of the transfer on a chain is the value on
a chain of the covering space. -/
theorem IsTurnHeight.exists_chain_transfer (z : singularChain X n) :
    ∃ Z : singularChain E n, ∀ φ, IsVanishingOn φ Kᶜ →
      Finsupp.linearCombination ℤ (transfer hp φ) z = Finsupp.linearCombination ℤ φ Z := by
  obtain ⟨z, rfl⟩ := Finsupp.mapDomain_surjective (M := ℤ)
    (CassonGordon.surjective_singularSimplexMap_proj hp (n := n)) z
  obtain ⟨T, hT⟩ := hθ.exists_translateSum_eq hp hK z.support
  refine ⟨∑ k ∈ T, singularChainPush n (deck hp k) z, fun φ hφ => ?_⟩
  have h1 : Finsupp.linearCombination ℤ (transfer hp φ) (singularChainPush n (proj hp) z) =
      Finsupp.linearCombination ℤ (translateSum hp 1 φ) z := by
    rw [← singularCochainMap_transfer, linearCombination_singularCochainMap_eq]
  refine h1.trans ?_
  simp only [map_sum, linearCombination_singularChainPush]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [hT T subset_rfl φ hφ 1 σ hσ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.one_apply, one_mul]; rfl

include hθ hK in
/-- The product with a sum of translates, when the products with the translates are known. -/
theorem IsTurnHeight.linearCombination_cup_translateSum {j q : ℕ} {α : singularCochain E ℚ j}
    (hα : IsVanishingOn α Kᶜ) {ω : singularCochain E ℚ q} {Z : singularChain E n} {a : ℤ →₀ ℚ}
    (h : ∀ k, Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n
      (singularCochainMap ℚ ℚ j (deck hp k) α) ω) Z = a k) (c : ℤ → ℚ) :
    Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) j q n (translateSum hp c α) ω) Z =
      Finsupp.linearCombination ℚ c a := by
  classical
  obtain ⟨T, hT⟩ := hθ.exists_translateSum_eq hp hK (Z.support.image fun σ =>
    (TopCat.toSSet.obj (TopCat.of E)).map (frontFace j n).op σ)
  rw [Finsupp.linearCombination_apply ℚ, Finsupp.sum_of_support_subset a
    (Finset.subset_union_right (s₁ := T)) (fun k x => x • c k) fun k _ => zero_smul ℚ _]
  simp only [← h]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [cochainCupAux_apply, hT (T ∪ a.support) Finset.subset_union_left α hα c _
    (Finset.mem_image_of_mem _ hσ), map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show Z σ • (c k * α _ * ω _) = Z σ • (α _ * ω _) * c k
  simp only [zsmul_eq_mul]
  ring

end MixedLemmas.HalfSolvable
