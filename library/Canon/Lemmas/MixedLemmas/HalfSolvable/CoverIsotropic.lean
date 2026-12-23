/-
A metaboliser of a Seifert matrix from classes on the infinite cyclic covering of a 4-manifold.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverExtension
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverFunctionals
import Canon.Lemmas.MixedLemmas.HalfSolvable.CoverPrimitive
import Canon.Lemmas.MixedLemmas.HalfSolvable.DualCocycles
import Canon.Lemmas.MixedLemmas.HalfSolvable.Isotropic

/-!
# A metaboliser from the infinite cyclic covering

Let `X` be an oriented 4-manifold with an end `β : ℝ × V → X`, let `f` be a map to the circle which
on the end is `p ∘ snd`, and let `l i` be cycles of the infinite cyclic covering of `X` whose
translates have intersection number zero and which fill half of the rational homology of `X`
(`MixedLemmas.HalfSolvable.IsCoverLagrangian`, with dual cocycles `α i`).  On the levels of `p` near
`1` there are cycles, with a matrix `S`, as in `AlgebraicTopology.End.exists_isotropic_of_pages`.
If `S - Sᵀ` is invertible, then `S` vanishes on a subspace of at least half the dimension.

Off the end `X` is compact, or it is an open part of a manifold `Y` which is, and the closed
1-cochains of the covering are exact near the rest of `Y` (`MixedLemmas.HalfSolvable.IsExactNear`).

Let `P` be the combinations of the cycles of the level zero on which all primitives of sums of
translates of the `α i` vanish.  These combinations bound off the translates, and their dual
cocycles extend over the covering of `X`.  The values of the extended cocycles on the bounded chains
are the functionals of the criterion `MixedLemmas.HalfSolvable.exists_isotropic_of_functionals`.

## Main results

* `MixedLemmas.HalfSolvable.exists_isotropic_of_isCoverLagrangian`.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Matrix Module Opposite Set Simplicial Topology

noncomputable section

namespace MixedLemmas.HalfSolvable

attribute [local instance] LineCover.addAction

variable {V X Y : Type} [TopologicalSpace V] [TopologicalSpace X] [TopologicalSpace Y] [T2Space V]
  [CompactSpace V] [PreconnectedSpace V] [Nonempty V] [T2Space Y] {β : C(ℝ × V, X)}
  {f : C(X, Circle)} {p : C(V, Circle)} (hf : ∀ s v, f (β (s, v)) = p v) {ι : C(X, Y)}
  {O : singularChain V 3 → V → Prop} {O' : singularChain Y 4 → Y → Prop} {m r : ℕ}
  {α : Fin m → singularCochain (LineCover f) ℚ 2} {l : Fin m → singularChain (LineCover f) 2}
  {δ : ℝ} {γ : ℝ → Fin r → singularChain V 1} {S : Matrix (Fin r) (Fin r) ℚ} {k : ℚ}

include hf in
/-- **A metaboliser from the infinite cyclic covering.** -/
theorem exists_isotropic_of_isCoverLagrangian (hι : IsOpenEmbedding ι) (hexact : IsExactNear ι f)
    (hβ : IsOpenEmbedding β) (hO : IsOrientation O) (hO' : IsOrientation O')
    (hclosed : ∀ a : ℝ, IsClosed (ι.comp β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (End.band (ι.comp β))ᶜ)
    (h : IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) (pullbackOrientation ι O')
      (End.band β)ᶜ α l)
    (hδ : 0 < δ) (hπ : δ < Real.pi)
    (hγ : ∀ s ∈ Ioo (-δ) δ, ∀ i, γ s i ∈ singularChainsIn V (p ⁻¹' {Circle.exp s}) 1 ∧
      singularChainBoundary V 1 (γ s i) = 0)
    (hcyl : End.IsLevelCylinder p δ γ)
    (hspan : ∀ a b, -δ ≤ a → b ≤ δ → ∀ s ∈ Ioo a b, ∀ x ∈ cocyclesOn (levelBand p a b) 1,
      (∀ i, Finsupp.linearCombination ℤ x (γ s i) = 0) → x ∈ coboundariesOn (levelBand p a b) 1)
    (hu : End.IsLevelDual γ O p δ S k) (hk : k ≠ 0) (hS : (S - Sᵀ).det ≠ 0) :
    ∃ K : Submodule ℚ (Fin r → ℚ), r ≤ 2 * finrank ℚ K ∧
      ∀ x ∈ K, ∀ y ∈ K, x ⬝ᵥ S *ᵥ y = 0 := by
  have := hι.isEmbedding.t2Space
  set hE := LineCover.isAddQuotientCoveringMap f
  set hD := LineCover.isAddQuotientCoveringMap p
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  obtain ⟨K₀, hK₀, hK₀L, hα⟩ := h.support
  have hθ := LineCover.isTurnHeight_height f
  have hb₀ : Bornology.IsBounded (LineCover.height f '' K₀) :=
    (hK₀.image (LineCover.height f).continuous).isBounded
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  choose g hg hgγ using fun i => LineCover.exists_level_lift (hγ 0 hδ0 i).1
  have hg0 : ∀ i, singularChainBoundary (LineCover p) 1 (g i) = 0 := fun i => by
    refine LineCover.eq_of_singularChainPush_eq (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
      (singularChainBoundary_mem_singularChainsIn (singularChainsIn_mono
        (fun v (hv : LineCover.height p v = 0) => mem_preimage.2 (hv ▸ ⟨by norm_num, by norm_num⟩))
          1 (hg i))) (Submodule.zero_mem _) ?_
    rw [map_zero]
    exact (singularChainBoundary_singularChainPush 1 _ (g i)).symm.trans
      ((congrArg _ (hgγ i)).trans (hγ 0 hδ0 i).2)
  set j : ℝ → C(LineCover p, LineCover f) := End.slice (LineCover.endMap hf) with hj
  have hjdeck : ∀ (s : ℝ) (k : ℤ), (deck hE k).comp (j s) = (j s).comp (deck hD k) :=
    fun s k => ContinuousMap.ext fun v => rfl
  -- the values of the primitives on the cycles of the level zero, and their annihilator
  set R := primitiveValues hE hθ hb₀ hα fun i => singularChainPush 1 (j (-1)) (g i)
  set P := R.dualAnnihilator.comap (dotProductEquiv ℚ (Fin r)).toLinearMap with hPdef
  have hPR : ∀ x, x ∈ P ↔ ∀ v ∈ R, x ⬝ᵥ v = 0 := fun x => by
    simp [hPdef, Submodule.mem_dualAnnihilator]
  have hP : ∀ x, x ∈ P ↔ ∀ ξ, IsTranslatePrimitive hE α ξ → ∀ s < 0,
      x ⬝ᵥ (fun i => Finsupp.linearCombination ℤ ξ (singularChainPush 1 (j s) (g i))) = 0 := by
    refine fun x => (hPR x).trans ⟨fun hx ξ hξ s hs => ?_, fun hx v ⟨ξ, hξ, hv⟩ => ?_⟩
    · simp only [hj, linearCombination_push_slice (h.mem_cocyclesOn_band hf hξ) (hg0 _) hs
        (show (-1 : ℝ) < 0 by norm_num)]
      exact hx _ ⟨ξ, hξ, fun i => rfl⟩
    · rw [← funext hv]
      exact hx ξ hξ (-1) (by norm_num)
  refine exists_isotropic_of_functionals (P := P) hS (fun x x' hx => ?_) (fun v hv => ?_)
    fun y hy => ?_
  · have key : ∀ ξ, IsTranslatePrimitive hE α ξ → ∀ s < 0,
        x ⬝ᵥ (fun i => Finsupp.linearCombination ℤ ξ (singularChainPush 1 (j s) (g i))) =
          x' ⬝ᵥ fun i => Finsupp.linearCombination ℤ ξ
            (singularChainPush 1 (deck hE 1) (singularChainPush 1 (j s) (g i))) := by
      intro ξ hξ s hs
      have h1 := LineCover.dotProduct_eq_of_mulVec_eq hδ hπ hO hγ hcyl hspan hu hk hg hgγ hx
        (h.singularCoboundary_slice hf hξ hs)
      simp only [linearCombination_singularCochainMap_eq, ← singularChainPush_comp] at h1 ⊢
      rw [hjdeck]
      exact h1
    simp only [hP]
    refine ⟨fun h1 ξ hξ s hs => ?_, fun h1 ξ hξ s hs => ?_⟩
    · have h2 := (key _ (hξ.deck hE (-1)) s hs).symm.trans (h1 _ (hξ.deck hE (-1)) s hs)
      simp only [linearCombination_singularCochainMap_eq, ← singularChainPush_comp] at h2 ⊢
      rwa [← ContinuousMap.comp_assoc, show (deck hE (-1)).comp (deck hE 1) = ContinuousMap.id _
        from ContinuousMap.ext fun v => neg_vadd_vadd (1 : ℤ) v] at h2
    · have h2 := h1 _ (hξ.deck hE 1) s hs
      simp only [linearCombination_singularCochainMap_eq] at h2
      rw [key ξ hξ s hs, h2]
  · -- the vectors orthogonal to the annihilator are values of primitives
    obtain ⟨ξ, hξ, hξv⟩ : v ∈ R := mem_of_forall_dotProduct_eq_zero fun x hx => hv x ((hPR x).2 hx)
    have hprim : ∀ ξ, IsTranslatePrimitive hE α ξ → singularCoboundary ℚ (LineCover p) ℚ 1
        (singularCochainMap ℚ ℚ 1 (j (-1)) ξ) = 0 := fun ξ hξ =>
      h.singularCoboundary_slice hf hξ (by norm_num)
    obtain ⟨w, hw, hwpair⟩ := LineCover.exists_mulVec_eq_of_cut hπ hO hγ hcyl hspan hu hk hg hgγ hδ0
      (hprim ξ hξ) hz
    refine ⟨w, (hPR w).2 ?_, hw.trans (funext fun i => ?_)⟩
    · rintro _ ⟨ξ', hξ', hξ'v⟩
      have h1 := hwpair _ (hprim ξ' hξ')
      rw [h.linearCombination_transfer_cut hf hι hO' hexact hβ hclosed hcpt hO hz hξ hξ' 0, eq_comm,
        mul_eq_zero] at h1
      rw [← funext hξ'v]
      simp only [linearCombination_singularCochainMap_eq] at h1
      exact h1.resolve_left hk
    · rw [← hξv, linearCombination_singularCochainMap_eq]
  · obtain ⟨b, hb, hbpair, hbC⟩ :=
      LineCover.exists_dual_cocycles hδ hπ hO hγ hcyl hspan hu hk hg hgγ hz
    obtain ⟨ω, K, s, hs, hω, hK, hωK, hωl, hωb⟩ := h.exists_extension hf hι hO' hβ hclosed hcpt
      hO hz (compactSupportCocycles_mono (subset_univ _) 2 (hb y)) fun ξ hξ s hs => by
        rw [hbpair y _ (h.singularCoboundary_slice hf hξ hs)]
        simp only [linearCombination_singularCochainMap_eq]
        exact mul_eq_zero_of_right _ ((hP y).1 hy ξ hξ s hs)
    obtain ⟨φ, hφ, hφC⟩ := h.exists_functionals hθ hω hK hωK hωl
      fun i => singularChainPush 1 (j s) (g i)
    refine ⟨φ, fun x hx => hφ x fun ξ hξ => (hP x).1 hx ξ hξ s hs, fun x _ x' _ hxx' k => ?_⟩
    obtain ⟨N, u, u', hN, hu, hu'⟩ := exists_int_multiples x x'
    obtain ⟨n, hn, C, hC, hCb⟩ := hbC u u' (by rw [hu, hu', mulVec_smul, mulVec_smul, hxx'])
    have h1 := hφC u u' n (singularChainPush 2 (j s) C) (by
      rw [singularChainBoundary_singularChainPush, hC]
      simp only [map_zsmul, map_sub, map_sum, ← singularChainPush_comp, hjdeck]) (fun i k => by
      rw [← singularChainPush_comp]
      exact (hα i).linearCombination_eq_zero (singularChainPush_mem_singularChainsIn_of_forall 2
        ((deck hE k).comp (j s)) (T := K₀ᶜ) (fun v hv => hK₀L ⟨_, hv, rfl⟩
          ⟨(s, v.1.1), ⟨hs, mem_univ _⟩, rfl⟩) C)) k
    rw [← singularChainPush_comp, hjdeck, singularChainPush_comp,
      ← linearCombination_singularCochainMap_eq (R := ℚ), hωb, hCb, hu, hu', smul_dotProduct,
      map_smul, map_smul] at h1
    simp only [neg_eq_zero, smul_eq_mul] at h1
    have h2 : (n : ℚ) * (N * (φ k x - φ (k - 1) x')) =
        n * (N * if k = 0 then -(x ⬝ᵥ (S - Sᵀ) *ᵥ y) else 0) := by
      split_ifs at h1 ⊢ <;> linarith
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hN) (mul_left_cancel₀ (Int.cast_ne_zero.2 hn) h2)

end MixedLemmas.HalfSolvable
