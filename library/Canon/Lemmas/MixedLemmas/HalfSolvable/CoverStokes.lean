/-
Stokes' formula for an infinite cyclic covering of a manifold with an end.
-/
import Canon.Lemmas.Duality.Oriented.EndLagrangian.Basic
import Canon.Lemmas.MixedLemmas.HalfSolvable.LineCover
import Canon.Lemmas.MixedLemmas.HalfSolvable.Transfer

/-!
# Stokes' formula on an infinite cyclic covering

Let `X` be an oriented manifold with an end `β : ℝ × V → X`, for a closed manifold `V`.  A
fundamental chain of the part of `X` outside the end can be chosen with a cycle of a slice as its
boundary.  So the integral over the infinite cyclic covering of `X` of the coboundary of a cochain
of bounded height, taken by the transfer, is the integral of the cochain over the covering of `V`.

## Main results

* `MixedLemmas.HalfSolvable.exists_core_chain`: the fundamental chain.
* `MixedLemmas.HalfSolvable.linearCombination_transfer_singularCoboundary`: Stokes' formula.
-/

open AlgebraicTopology CategoryTheory Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

/-- A compact set misses the far part of an end. -/
theorem exists_subset_compl_end {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
    {β : C(ℝ × V, X)} (hβ : IsOpenEmbedding β) (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    {C : Set X} (hC : IsCompact C) : ∃ a : ℝ, C ⊆ (β '' (Iio a ×ˢ univ))ᶜ := by
  have h1 : IsCompact (β ⁻¹' (C ∩ β '' (Iic 0 ×ˢ univ))) :=
    (hβ.isInducing.isCompact_preimage_iff (inter_subset_right.trans (image_subset_range _ _))).2
      (hC.inter_right (hclosed 0))
  obtain ⟨a, ha⟩ := (h1.image continuous_fst).bddBelow
  refine ⟨min a 0, fun x hx => ?_⟩
  rintro ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
  have hs' := lt_min_iff.1 (mem_Iio.1 hs)
  exact (ha ⟨(s, v), ⟨hx, (s, v), ⟨hs'.2.le, mem_univ _⟩, rfl⟩, rfl⟩).not_gt hs'.1

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {β : C(ℝ × V, X)} {n : ℕ}

/-- The part of a manifold outside an end has a fundamental chain whose boundary is a cycle of a
slice, a multiple of the fundamental class. -/
theorem exists_core_chain [T2Space X] [T2Space V] [CompactSpace V] [PreconnectedSpace V]
    [Nonempty V] (hβ : IsOpenEmbedding β) {O : singularChain V n → V → Prop}
    {O' : singularChain X (n + 1) → X → Prop} (hO : IsOrientation O) (hO' : IsOrientation O')
    (hn : n ≠ 0) (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (End.band β)ᶜ) :
    ∃ (z : singularChain X (n + 1)) (c : singularChain V n) (μ : ℚ),
      IsOrientedFundamentalChain O' (End.band β)ᶜ z ∧ singularChainBoundary V n c = 0 ∧
      singularChainBoundary X (n + 1) z = singularChainPush n (End.slice β (-1)) c ∧ μ ≠ 0 ∧
      ∀ φ ∈ singularCocyclesB ℚ V ℚ n, ∀ z₀, IsOrientedFundamentalChain O univ z₀ →
        Finsupp.linearCombination ℤ φ c = μ * Finsupp.linearCombination ℤ φ z₀ := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hcpt
  obtain ⟨c, hc, hcz⟩ := End.exists_cycle hβ hz
  obtain ⟨μ, hμ, hμ0, hkey⟩ := End.exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  let H : C(unitInterval × End.NegPart V, X) := β.comp
    ⟨fun r => ((1 - (r.1 : ℝ)) * r.2.1.1 + (r.1 : ℝ) * (-1), r.2.1.2), by fun_prop⟩
  have h0 : homotopySlice H 0 = End.negIncl β := ContinuousMap.ext fun r => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * r.1.1 + ((0 : unitInterval) : ℝ) * (-1), r.1.2) =
      β r.1
    simp
  have h1 : homotopySlice H 1 = (End.slice β (-1)).comp End.negProj := ContinuousMap.ext fun r => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * r.1.1 + ((1 : unitInterval) : ℝ) * (-1), r.1.2) =
      β (-1, r.1.2)
    simp
  have hH : ∀ x t, H (t, x) ∈ End.band β := fun x t => mem_image_of_mem β ⟨by
    have h2 := t.2.1
    have h3 := t.2.2
    have h4 : x.1.1 < 0 := x.2.1
    show (1 - (t : ℝ)) * x.1.1 + (t : ℝ) * (-1) < 0
    rcases h2.eq_or_lt with h5 | h5
    · rw [← h5]
      linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h3) h4.le], mem_univ _⟩
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H n c
  rw [hr0 hc, sub_zero, h0, h1, hcz, singularChainPush_comp] at hr
  have hmem : prismOperator H n c ∈ singularChainsIn X (End.band β) (n + 1) :=
    prismOperator_mem_singularChainsIn H n (S := univ) (fun x _ t => hH x t)
      ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _)
  refine ⟨z + prismOperator H n c, singularChainPush n End.negProj c,
    μ (Classical.arbitrary V), ?_, ?_, ?_, hμ0 _, fun φ hφ z₀ hz₀ => ?_⟩
  · refine IsOrientedFundamentalChain.of_homologousRel hO' hz ⟨0, prismOperator H n c, ?_, ?_⟩
    · rwa [compl_compl]
    · rw [map_zero]
      abel
  · rw [singularChainBoundary_singularChainPush, hc, map_zero]
  · rw [map_add, hr]
    exact add_sub_cancel _ _
  · rw [hkey φ hφ z₀ hz₀, ← smul_eq_mul, ← linearCombination_smul_cochain]
    congr 2
    funext σ
    rw [Pi.smul_apply, smul_eq_mul, scaleCochain,
      hμ.apply_eq_of_preconnectedSpace _ (Classical.arbitrary V)]

/-- **Stokes' formula** on the covering of a manifold with an end, for a chain whose boundary is a
cycle of a slice up to a chain over which the cochain vanishes. -/
theorem linearCombination_transfer_singularCoboundary {f : C(X, Circle)} {p : C(V, Circle)}
    (hf : ∀ s v, f (β (s, v)) = p v) {z : singularChain X (n + 1)} {c : singularChain V n}
    {U : Set X} {e : singularChain X n} (he : e ∈ singularChainsIn X U n)
    (hz : singularChainBoundary X (n + 1) z = singularChainPush n (End.slice β (-1)) c + e)
    {K : Set (LineCover f)} (hK : Bornology.IsBounded (LineCover.height f '' K))
    {φ : singularCochain (LineCover f) ℚ n} (hφ : IsVanishingOn φ Kᶜ)
    (hφU : IsVanishingOn φ ((fun x : LineCover f => x.1.1) ⁻¹' U)) :
    Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap f)
        (singularCoboundary ℚ _ ℚ n φ)) z =
      Finsupp.linearCombination ℤ (transfer (LineCover.isAddQuotientCoveringMap p)
        (singularCochainMap ℚ ℚ n (End.slice (LineCover.endMap hf) (-1)) φ)) c := by
  have h1 := isVanishingOn_transfer (LineCover.isAddQuotientCoveringMap f)
    (K := ((fun x : LineCover f => x.1.1) ⁻¹' U)ᶜ) (by rwa [compl_compl])
    (image_preimage_subset (fun x : LineCover f => x.1.1) Uᶜ)
  rw [compl_compl] at h1
  rw [← (LineCover.isTurnHeight_height f).singularCoboundary_transfer _ hK hφ,
    linearCombination_singularCoboundary_eq, hz, map_add, h1.linearCombination_eq_zero he,
    add_zero, ← linearCombination_singularCochainMap_eq (R := ℚ),
    transfer_singularCochainMap (LineCover.isAddQuotientCoveringMap f)
      (LineCover.isAddQuotientCoveringMap p) (g := End.slice β (-1)) (fun _ => rfl) fun _ _ => rfl]

end MixedLemmas.HalfSolvable
