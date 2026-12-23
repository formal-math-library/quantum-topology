/-
Products of a relative primitive and a disjointly supported cocycle on a fundamental cycle.
-/
import Canon.Lemmas.Duality.Oriented.CupPairing

/-!
# Products of disjointly supported cocycles on a small fundamental cycle

On an oriented manifold let `ψ` be a cocycle off the closed set `L` and `φ` a cocycle vanishing off
a compact set `K` outside `L`.  On a fundamental cycle each of whose simplices misses `L` or `K`
the product `ψ ⌣ φ` has the value of the cup pairing in any open set between `K` and the complement
of `L`.  With `ψ` a primitive of a class at `L` this is the linking number of `L` and `K`.

## Main results

* `FarTopology.Rank.Base.linearCombination_cup_eq_cupPairing`: the product and the pairing.
-/

open Set AlgebraicTopology

noncomputable section

namespace FarTopology.Rank.Base

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
  {O : singularChain M n → M → Prop}

/-- The value of a product on a small fundamental cycle is the local cup pairing. -/
theorem linearCombination_cup_eq_cupPairing (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n)
    {W K L : Set M} (hW : IsOpen W) (hK : IsCompact K) (hL : IsClosed L) (hKW : K ⊆ W)
    (hWL : W ⊆ Lᶜ) {ψ : singularCochain M ℚ j} (hψ : ψ ∈ cocyclesOn Lᶜ j)
    {φ : singularCochain M ℚ q} (hφ : singularCoboundary ℚ M ℚ q φ = 0) (hφK : IsVanishingOn φ Kᶜ)
    {z : singularChain M n} (hzK : IsOrientedFundamentalChain O K z)
    (hz : z ∈ singularChainsIn M Lᶜ n ⊔ singularChainsIn M Kᶜ n) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ) z =
      Oriented.cupPairing O W ψ φ := by
  set f := cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ with hf
  obtain ⟨z₁, hz₁, hz₁K⟩ := exists_isOrientedFundamentalChain_mem hO hK hW hKW
  rw [Oriented.cupPairing_eq hO hW hjq (cocyclesOn_anti hWL j hψ) hφ hK hKW hφK hz₁ hz₁K]
  -- the homology between the two fundamental chains is made small
  obtain ⟨w, u, hu, hw⟩ := hz₁K.homologousRel hO hK hzK
  have hcov : (univ : Set M) = Lᶜ ∪ Kᶜ := (eq_univ_iff_forall.2 fun x => by
    by_cases hx : x ∈ K
    · exact Or.inl (hWL (hKW hx))
    · exact Or.inr hx).symm
  have hdw : singularChainBoundary M (n + 1) w ∈
      singularChainsIn M Lᶜ n ⊔ singularChainsIn M Kᶜ n := by
    rw [hw, sub_eq_add_neg, sub_eq_add_neg]
    exact Submodule.add_mem _ (Submodule.add_mem _ hz (Submodule.neg_mem _
      (Submodule.mem_sup_left (singularChainsIn_mono hWL n hz₁))))
      (Submodule.neg_mem _ (Submodule.mem_sup_right hu))
  obtain ⟨e, -, wL, hwL, wK, hwK, he⟩ :=
    exists_add_add_boundary_of_mem_singularChainsIn_union hL.isOpen_compl
      hK.isClosed.isOpen_compl (c := w) (by
        rw [← hcov]
        exact (mem_singularChainsIn_iff w).2 fun _ _ _ => mem_univ _) hdw
  have hsplit : z - z₁ - u =
      singularChainBoundary M (n + 1) wL + singularChainBoundary M (n + 1) wK := by
    have h := singularChainBoundary_succ_singularChainBoundary (n + 1) e
    rw [he, map_sub, map_sub, sub_sub, sub_eq_zero] at h
    rw [← hw, h]
  have hright : ∀ c ∈ singularChainsIn M Kᶜ n, Finsupp.linearCombination ℤ f c = 0 := fun c hc =>
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j n ψ hφK).linearCombination_eq_zero hc
  have hleft : Finsupp.linearCombination ℤ f (singularChainBoundary M (n + 1) wL) = 0 := by
    have h := linearCombination_cochainCupAux_boundary (R := ℚ) (LinearMap.mul ℚ ℚ)
      (show n + 1 = j + q + 1 by omega) ψ φ wL
    rw [hφ, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h
    rw [← (IsVanishingOn.cochainCupAux_left (LinearMap.mul ℚ ℚ) q (n + 1) φ
      (mem_cocyclesOn.1 hψ)).linearCombination_eq_zero hwL, ← h]
    rfl
  have h := congrArg (Finsupp.linearCombination ℤ f) hsplit
  rw [map_sub, map_sub, map_add, hright u hu, hleft,
    hright _ (singularChainBoundary_mem_singularChainsIn (n := n + 1) hwK), sub_zero, add_zero,
    sub_eq_zero] at h
  exact h

end FarTopology.Rank.Base

end
