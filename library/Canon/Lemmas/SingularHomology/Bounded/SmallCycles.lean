/-
Cocycles that are coboundaries on small simplices vanish on relative cycles.
-/
import Canon.Lemmas.SingularHomology.Bounded.Cochain
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# Cocycles that are coboundaries on small simplices

A cocycle that vanishes on the simplices in `B` and is, on the simplices that are small for a
family whose interiors cover the space, the coboundary of a cochain vanishing in `B` takes the
value zero on every chain whose boundary lies in `B`.

## Main results

* `SingularSubdivision.linearCombination_eq_zero_of_isSmall`: the vanishing.
-/

noncomputable section

open Finsupp Set

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

theorem linearCombination_eq_zero_of_support {f : C(Splx n, X) → ℝ} {c : SChain X n}
    (h : ∀ τ ∈ c.support, f τ = 0) : linearCombination ℤ f c = 0 := by
  rw [linearCombination_apply]
  exact Finset.sum_eq_zero fun τ hτ => by simp only [h τ hτ, smul_zero]

/-- A cocycle that is a relative coboundary on small simplices kills the relative cycles. -/
theorem linearCombination_eq_zero_of_isSmall {B : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) {f : C(Splx (n + 1), X) → ℝ} {G : C(Splx n, X) → ℝ}
    (hf : ∀ σ : C(Splx (n + 1), X), range σ ⊆ B → f σ = 0)
    (hcyc : ∀ σ, cobdry X (n + 1) f σ = 0) (hG : ∀ σ : C(Splx n, X), range σ ⊆ B → G σ = 0)
    (hGf : ∀ σ : C(Splx (n + 1), X), IsSmall 𝒰 σ → cobdry X n G σ = f σ)
    (c : SChain X (n + 1)) (hc : ∀ τ ∈ (sbdry X n c).support, range τ ⊆ B) :
    linearCombination ℤ f c = 0 := by
  have hdc : SmallSupp ({B} : Set (Set X)) (sbdry X n c) := fun τ hτ => ⟨B, rfl, hc τ hτ⟩
  have hbd : ∀ {m} {d : SChain X (m + 1)}, SmallSupp ({B} : Set (Set X)) d →
      SmallSupp ({B} : Set (Set X)) (sbdry X m d) := fun {m d} hd =>
    hd.apply _ fun σ hσ => by
      rw [sbdry_single]
      exact smallSupp_sum _ _ fun i _ => (smallSupp_single (hσ.comp (face m i)) 1).zsmul _
  set v := hop 𝒰 n (sbdry X n c) with hv
  have hvB : SmallSupp ({B} : Set (Set X)) v := hdc.map_hop
  set c' := c - sbdry X (n + 1) (hop 𝒰 (n + 1) c) - v with hc'
  have hsmall : SmallSupp 𝒰 c' := smallSupp_sub_hop h𝒰 c
  have hfc' : linearCombination ℤ f c' = 0 := by
    have h1 : linearCombination ℤ f c' = linearCombination ℤ (cobdry X n G) c' := by
      rw [linearCombination_apply, linearCombination_apply]
      exact Finset.sum_congr rfl fun τ hτ => by simp only [hGf τ (hsmall τ hτ)]
    rw [h1, linearCombination_cobdry]
    refine linearCombination_eq_zero_of_support fun τ hτ => ?_
    have hB' : SmallSupp ({B} : Set (Set X)) (sbdry X n c') := by
      rw [hc', map_sub, map_sub, sbdry_sbdry, sub_zero]
      exact hdc.sub (hbd hvB)
    obtain ⟨_, rfl, hτB⟩ := hB' τ hτ
    exact hG τ hτB
  have hfv : linearCombination ℤ f v = 0 := linearCombination_eq_zero_of_support fun τ hτ => by
    obtain ⟨_, rfl, hτB⟩ := hvB τ hτ
    exact hf τ hτB
  have hfd : linearCombination ℤ f (sbdry X (n + 1) (hop 𝒰 (n + 1) c)) = 0 := by
    rw [← linearCombination_cobdry]
    exact linearCombination_eq_zero_of_support fun τ _ => hcyc τ
  have h : c = c' + sbdry X (n + 1) (hop 𝒰 (n + 1) c) + v := by rw [hc']; abel
  rw [h, map_add, map_add, hfc', hfd, hfv, add_zero, add_zero]

end SingularSubdivision
