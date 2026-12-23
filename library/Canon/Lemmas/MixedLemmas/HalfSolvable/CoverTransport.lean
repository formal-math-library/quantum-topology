/-
Cycles with dual cocycles carried from one infinite cyclic covering to another.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverDual
import Canon.Lemmas.MixedLemmas.HalfSolvable.Descent
import Canon.Lemmas.MixedLemmas.HalfSolvable.DualSpan
import Canon.Lemmas.MixedLemmas.HalfSolvable.PushCochain

/-!
# Change of the covering

Let `D` and `E` be infinite cyclic coverings of an oriented 4-manifold `X` and `Φ : D → E` a map
over `X` which turns the deck transformation `k` into `d k`.  Cycles of `D` with equivariant
intersection numbers zero and with duals in the base, half as many as the rank of the second
homology of `X`, are carried by `Φ` to cycles of `E` of the same kind.

## Main results

* `MixedLemmas.HalfSolvable.isCoverLagrangian_pushCochain`
-/

open AlgebraicTopology CategoryTheory CyclicCovering Set

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ}

/-- The values of the transfer on the projections of chains. -/
theorem linearCombination_transfer (φ : singularCochain E ℚ n) (A : singularChain E n) :
    Finsupp.linearCombination ℤ (transfer hp φ) (singularChainPush n (proj hp) A) =
      Finsupp.linearCombination ℤ (translateSum hp 1 φ) A := by
  rw [← singularCochainMap_transfer, linearCombination_singularCochainMap_eq]

variable {hp} in
/-- Cycles with dual cocycles and intersection numbers zero, such that every cycle orthogonal to
them is rationally a combination of them in the base. -/
theorem IsCoverLagrangian.of_span {O : singularChain X 4 → X → Prop} {L : Set X} {m : ℕ}
    {α : Fin m → singularCochain E ℚ 2} {l : Fin m → singularChain E 2}
    (hα : ∀ i, singularCoboundary ℚ E ℚ 2 (α i) = 0) (hl : ∀ i, singularChainBoundary E 2 (l i) = 0)
    (hK : ∃ K : Set E, IsCompact K ∧ p '' K ⊆ L ∧ ∀ i, IsVanishingOn (α i) Kᶜ)
    (hdual : ∀ i ω, singularCoboundary ℚ E ℚ 2 ω = 0 →
      Oriented.cupPairing (pullbackOrientation (proj hp) O) univ ω (α i) =
        Finsupp.linearCombination ℤ ω (l i))
    (hαl : ∀ i j k, Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (deck hp k) (l j)) = 0)
    (hspan : ∀ Z, singularChainBoundary E 2 Z = 0 →
      (∀ i k, Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (deck hp k) Z) = 0) →
      ∃ N : ℤ, N ≠ 0 ∧ ∃ (a : Fin m → ℤ) (B : singularChain X 3),
        singularChainBoundary X 3 B = singularChainPush 2 (proj hp) (N • Z - ∑ i, a i • l i)) :
    IsCoverLagrangian hp O L α l where
  cocycle := hα
  cycle := hl
  support := hK
  dual := hdual
  isotropic := hαl
  orthogonal θ hθ K' hK' ω hωK hω hωl Z hZ hαZ := by
    obtain ⟨K, hK, -, hαK⟩ := hK
    exact hθ.linearCombination_eq_zero hp (K := K ∪ K')
      (by rw [image_union]; exact (hK.image θ.continuous).isBounded.union hK')
      (fun i => (hαK i).mono (compl_subset_compl.2 subset_union_left)) hα hl hαl hspan
      (hωK.mono (compl_subset_compl.2 subset_union_right)) hω hωl hZ hαZ

variable {D : Type} [TopologicalSpace D] [AddAction ℤ D] {q : D → X}
  (hq : IsAddQuotientCoveringMap q ℤ) {Φ : C(D, E)} (hΦ : ∀ x, p (Φ x) = q x) {d : ℤ}
  (hd : ∀ (k : ℤ) x, Φ (k +ᵥ x) = (d * k) +ᵥ Φ x) {θ : C(D, ℝ)} (hθ : IsTurnHeight θ)
  {θ' : C(E, ℝ)} (hθ' : IsTurnHeight θ') [T2Space D] [T2Space E] [T2Space X]
  {O : singularChain X 4 → X → Prop} (hO : IsOrientation O) {L : Set X} {m : ℕ}
  {φ : Fin m → singularCochain D ℚ 2} {l : Fin m → singularChain D 2}
  (hφ : ∀ i, singularCoboundary ℚ D ℚ 2 (φ i) = 0) (hl : ∀ i, singularChainBoundary D 2 (l i) = 0)
  {K : Set D} (hK : IsCompact K) (hKL : q '' K ⊆ L) (hφK : ∀ i, IsVanishingOn (φ i) Kᶜ)
  (hdual : ∀ i ω, singularCoboundary ℚ D ℚ 2 ω = 0 →
    Oriented.cupPairing (pullbackOrientation (proj hq) O) univ ω (φ i) =
      Finsupp.linearCombination ℤ ω (l i))

omit [T2Space D] [T2Space X] in
include hθ hφ hK hφK in
/-- The transfer of a cocycle with compact support is one. -/
theorem IsTurnHeight.transfer_mem_compactSupportCocycles (i : Fin m) :
    transfer hq (φ i) ∈ compactSupportCocycles (univ : Set X) 2 := by
  refine mem_compactSupportCocycles.2 ⟨⟨q '' K, hK.image hq.continuous, subset_univ _,
    isVanishingOn_transfer hq (hφK i) Subset.rfl⟩, ?_⟩
  rw [hθ.singularCoboundary_transfer hq (hK.image θ.continuous).isBounded (hφK i), hφ]
  exact funext fun σ => finsum_eq_zero_of_forall_eq_zero fun k => rfl

include hθ hO hφ hK hφK hdual in
/-- The transfer of a dual cocycle is dual in the base. -/
theorem IsTurnHeight.linearCombination_eq_cupPairing_transfer (i : Fin m)
    {w : singularCochain X ℚ 2} (hw : singularCoboundary ℚ X ℚ 2 w = 0) :
    Finsupp.linearCombination ℤ w (singularChainPush 2 (proj hq) (l i)) =
      Oriented.cupPairing O univ w (transfer hq (φ i)) := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (hK.image hq.continuous)
  have hw' : singularCoboundary ℚ D ℚ 2 (singularCochainMap ℚ ℚ 2 (proj hq) w) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hw, map_zero]
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), ← hdual i _ hw',
    cupPairing_eq_transfer hq hO rfl hw' (hφ i) hK (hφK i) Subset.rfl hz, transfer_cochainCupAux]
  exact (Oriented.cupPairing_eq hO isOpen_univ rfl (by rw [cocyclesOn_univ]; exact hw)
    (mem_compactSupportCocycles.1 (hθ.transfer_mem_compactSupportCocycles hq hφ hK hφK i)).2
    (hK.image hq.continuous) (subset_univ _) (isVanishingOn_transfer hq (hφK i) Subset.rfl)
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz).symm

include hΦ hd hθ hθ' hO hφ hl hK hKL hφK hdual in
/-- **Change of the covering.**  The images of the cycles have the push-forwards as dual cocycles,
intersection numbers zero and fill half of the homology of the base. -/
theorem isCoverLagrangian_pushCochain
    (hφl : ∀ i j k, Finsupp.linearCombination ℤ (φ i) (singularChainPush 2 (deck hq k) (l j)) = 0)
    {b : Fin m → singularChain X 2} (hb : ∀ j, singularChainBoundary X 2 (b j) = 0)
    (hφb : ∀ i j, Finsupp.linearCombination ℤ (transfer hq (φ i)) (b j) = if i = j then 1 else 0)
    (hrank : Module.rank ℤ ((singularChainComplexB ℤ X).homology 2) ≤ 2 * m) :
    IsCoverLagrangian hp O L (fun i => pushCochain Φ (φ i))
      fun i => singularChainPush 2 Φ (l i) := by
  refine .of_span (fun i => ?_) (fun i => ?_) ?_ (fun i ω hω => ?_) (fun i j k => ?_)
    fun Z hZ h => ?_
  · rw [hθ.singularCoboundary_pushCochain hq hp hΦ hd (hK.image θ.continuous).isBounded (hφK i), hφ]
    exact funext fun σ => finsum_mem_eq_zero_of_forall_eq_zero fun τ _ => rfl
  · rw [singularChainBoundary_singularChainPush, hl, map_zero]
  · refine ⟨Φ '' K, hK.image Φ.continuous, ?_, fun i => isVanishingOn_pushCochain (hφK i)⟩
    rw [image_image]
    simpa only [hΦ] using hKL
  · obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (hK.image hq.continuous)
    have hb : Bornology.IsBounded (θ '' K) := (hK.image θ.continuous).isBounded
    have hω' : singularCoboundary ℚ D ℚ 2 (singularCochainMap ℚ ℚ 2 Φ ω) = 0 := by
      rw [← singularCochainMap_singularCoboundary, hω, map_zero]
    rw [← linearCombination_singularCochainMap_eq (R := ℚ), ← hdual i _ hω',
      cupPairing_eq_transfer hq hO rfl hω' (hφ i) hK (hφK i) Subset.rfl hz,
      cupPairing_eq_transfer hp hO rfl hω ?_ (hK.image Φ.continuous)
        (isVanishingOn_pushCochain (hφK i)) ?_ hz, ← pushCochain_cochainCupAux hq hp hΦ hd,
      hθ.transfer_pushCochain hq hp hΦ hd hb (IsVanishingOn.cochainCupAux_right _ 2 4 _ (hφK i))]
    · rw [hθ.singularCoboundary_pushCochain hq hp hΦ hd hb (hφK i), hφ]
      exact funext fun σ => finsum_mem_eq_zero_of_forall_eq_zero fun τ _ => rfl
    · rw [image_image]
      simp only [hΦ, Subset.rfl]
  · rw [← singularChainPush_comp, ← linearCombination_singularCochainMap_eq (R := ℚ),
      singularCochainMap_pushCochain hq hp hΦ hd]
    exact hθ.linearCombination_translateSum_eq_zero hq (hK.image θ.continuous).isBounded (hφK i)
      (hφl i j) _
  · have hb' : Bornology.IsBounded (θ '' K) := (hK.image θ.continuous).isBounded
    have hqΦ : (proj hp).comp Φ = proj hq := ContinuousMap.ext hΦ
    obtain ⟨N, hN, a, B, hB⟩ := exists_boundary_eq_sub_sum hO
      (fun i => hθ.transfer_mem_compactSupportCocycles hq hφ hK hφK i)
      (l := fun i => singularChainPush 2 (proj hq) (l i)) (fun i => by
        rw [singularChainBoundary_singularChainPush, hl, map_zero]) hb
      (fun i w hw => hθ.linearCombination_eq_cupPairing_transfer hq hO hφ hK hφK hdual i hw) hφb
      hrank (fun i j => by
        rw [linearCombination_transfer]
        exact hθ.linearCombination_translateSum_eq_zero hq hb' (hφK i) (hφl i j) 1)
      (c := singularChainPush 2 (proj hp) Z) (by
        rw [singularChainBoundary_singularChainPush, hZ, map_zero]) fun i => by
          rw [← hθ.transfer_pushCochain hq hp hΦ hd hb' (hφK i), linearCombination_transfer]
          exact hθ'.linearCombination_translateSum_eq_zero hp
            ((hK.image Φ.continuous).image θ'.continuous).isBounded
            (isVanishingOn_pushCochain (hφK i)) (h i) 1
    refine ⟨N, hN, a, B, hB.trans ?_⟩
    rw [map_sub, map_zsmul, map_sum]
    simp only [map_zsmul, ← singularChainPush_comp, hqΦ]

end MixedLemmas.HalfSolvable
