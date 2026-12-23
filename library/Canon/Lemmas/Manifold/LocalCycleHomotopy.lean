/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalSimplexFaces

/-!
# Local cycles along a homotopy

A chain that represents the orientation of a manifold at a point does so after a homotopy, at the
new place of the point, if the boundary of the chain does not meet the point on its way.

## Main results

* `Manifold.IsLocalCycleAt.of_homotopy`
* `Manifold.IsLocalCycleAt.of_homotopy_injective`: a homotopy that separates the point from others.
-/

open Set Filter Module AlgebraicTopology
open scoped Manifold Topology unitInterval

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold J 1 M]

/-- The segment between two numbers of the unit interval. -/
def unitSegment (s t : I) : C(I, I) :=
  ⟨fun u => ⟨(1 - (u : ℝ)) • (s : ℝ) + (u : ℝ) • (t : ℝ), convex_Icc (0 : ℝ) 1 s.2 t.2
    (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩, by fun_prop⟩

/-- **A local cycle stays one along a homotopy**, if its boundary does not meet the point. -/
theorem IsLocalCycleAt.of_homotopy {o : Orientation J M} {n : ℕ} (hn : finrank ℝ E = n) {A : Type}
    [TopologicalSpace A] (K : C(I × A, M)) {x : A} (hi : ∀ s, J.IsInteriorPoint (K (s, x)))
    {L : Set A} (hL : IsCompact L) (hK : ∀ s, ∀ w ∈ L, K (s, w) ≠ K (s, x)) {c : singularChain A n}
    (hc : singularChainBoundary A n c ∈ singularChainsIn A L (n - 1))
    (h : IsLocalCycleAt o (singularChainPush n (homotopySlice K 0) c) (K (0, x))) :
    IsLocalCycleAt o (singularChainPush n (homotopySlice K 1) c) (K (1, x)) := by
  refine PreconnectedSpace.induction₂' (fun s t : I =>
    IsLocalCycleAt o (singularChainPush n (homotopySlice K s) c) (K (s, x)) →
      IsLocalCycleAt o (singularChainPush n (homotopySlice K t) c) (K (t, x))) (fun s₀ => ?_)
    ⟨fun _ _ _ h h' => h' ∘ h⟩ 0 1 h
  have h₁ : ∀ᶠ z : I × M in 𝓝 (s₀, K (s₀, x)), ∀ w ∈ L, K (z.1, w) ≠ z.2 :=
    hL.eventually_forall_of_forall_eventually fun w hw => by
      refine (isOpen_ne_fun (f := fun z : (I × M) × A => K (z.1.1, z.2)) (by fun_prop)
        (by fun_prop)).mem_nhds (hK s₀ w hw)
  rw [nhds_prod_eq] at h₁
  obtain ⟨V, hV, U, hU, hVU⟩ := Filter.mem_prod_iff.1 h₁
  obtain ⟨N, hN, hNU, -, -, hprop⟩ := exists_nhds_isLocalCycleAt o hn (hi s₀) hU
  have hx : ContinuousAt (fun s => K (s, x)) s₀ := by fun_prop
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hx hN))
  have key : ∀ s ∈ Metric.ball s₀ ε, ∀ t ∈ Metric.ball s₀ ε,
      IsLocalCycleAt o (singularChainPush n (homotopySlice K s) c) (K (s, x)) →
        IsLocalCycleAt o (singularChainPush n (homotopySlice K t) c) (K (t, x)) := by
    intro s hs t ht h
    have hs' : K (s, x) ∈ N := (hb hs).2
    have ht' : K (t, x) ∈ N := (hb ht).2
    let K' : C(I × A, M) := K.comp ((unitSegment s t).prodMap (.id A))
    have hK' : ∀ w ∈ L, ∀ u, K' (u, w) ∈ Nᶜ := fun w hw u hN' => by
      have hu : unitSegment s t u ∈ Metric.ball s₀ ε := by
        have := (convex_ball (s₀ : ℝ) ε) (Metric.mem_ball.1 hs) (Metric.mem_ball.1 ht)
          (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)
        exact this
      exact hVU (mk_mem_prod (hb hu).1 (hNU hN')) w hw rfl
    have h₀ : homotopySlice K' 0 = homotopySlice K s := ContinuousMap.ext fun w =>
      congrArg (fun s => K (s, w)) (Subtype.ext (by simp [unitSegment]))
    have h₁ : homotopySlice K' 1 = homotopySlice K t := ContinuousMap.ext fun w =>
      congrArg (fun s => K (s, w)) (Subtype.ext (by simp [unitSegment]))
    obtain ⟨r, hr, -, hr'⟩ := exists_singularChainBoundary_prismOperator K' n c
    have hr₁ : r ∈ singularChainsIn M {K (t, x)}ᶜ n :=
      have hsub : Nᶜ ⊆ {K (t, x)}ᶜ := fun w hw e => hw (e ▸ ht')
      singularChainsIn_mono hsub n (hr' L Nᶜ hK' hc)
    have hrel : HomologousRel {K (t, x)}ᶜ (singularChainPush n (homotopySlice K s) c)
        (singularChainPush n (homotopySlice K t) c) :=
      ⟨prismOperator K' n c, r, hr₁, by rw [hr, h₀, h₁]⟩
    have h₂ : ∀ w ∈ L, homotopySlice K s w ∈ Nᶜ := fun w hw => by
      rw [← h₀]
      exact hK' w hw 0
    refine (hprop _ ?_ _ hs' _ ht' h).of_homologousRel hrel
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn (n - 1) (homotopySlice K s) (S := L) (T := Nᶜ)
      h₂ hc
  exact eventually_of_mem (Metric.ball_mem_nhds s₀ hε) fun t ht =>
    ⟨key s₀ (Metric.mem_ball_self hε) t ht, key t ht s₀ (Metric.mem_ball_self hε)⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The boundary of a local cycle misses the point. -/
theorem IsLocalCycleAt.singularChainBoundary_mem {o : Orientation J M} {n : ℕ}
    (hn : finrank ℝ E = n) {z : singularChain M n} {x : M} (h : IsLocalCycleAt o z x) :
    singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
  obtain ⟨a, b, t₀, τ, w, u, c, hb, -, ht₀, hp, hτ, hu, hw⟩ := h
  exact singularChainBoundary_mem_compl_of_local hn b hb ht₀ hp hτ hu hw

/-- **A local cycle stays one along a homotopy** that starts with an injective map and never brings
another point to the point. -/
theorem IsLocalCycleAt.of_homotopy_injective {o : Orientation J M} {n : ℕ} (hn : finrank ℝ E = n)
    {A : Type} [TopologicalSpace A] (K : C(I × A, M)) {x : A}
    (hi : ∀ s, J.IsInteriorPoint (K (s, x))) (h₀ : Function.Injective (homotopySlice K 0))
    (hK : ∀ s w, K (s, w) = K (s, x) → w = x) {c : singularChain A n}
    (h : IsLocalCycleAt o (singularChainPush n (homotopySlice K 0) c) (K (0, x))) :
    IsLocalCycleAt o (singularChainPush n (homotopySlice K 1) c) (K (1, x)) := by
  classical
  have hb := h.singularChainBoundary_mem hn
  rw [singularChainBoundary_singularChainPush, mem_singularChainsIn_iff] at hb
  have hc : ∀ τ ∈ (singularChainBoundary A n c).support, ∀ t, SingularSimplex.toMap τ t ≠ x := by
    intro τ hτ t e
    refine hb (singularSimplexMap (n - 1) (homotopySlice K 0) τ) ?_ t ?_
    · rw [singularChainPush, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_support_of_injective (singularSimplexMap_injective _ h₀)]
      exact Finset.mem_image_of_mem _ hτ
    · rw [toMap_singularSimplexMap]
      exact congrArg (fun w => K (0, w)) e
  refine h.of_homotopy hn K hi (L := ⋃ τ ∈ (singularChainBoundary A n c).support,
    range (SingularSimplex.toMap τ)) ((Finset.finite_toSet _).isCompact_biUnion fun τ _ =>
      isCompact_range (SingularSimplex.toMap τ).continuous) (fun s w hw e => ?_)
        ((mem_singularChainsIn_iff _).2 fun τ hτ t => mem_biUnion hτ (mem_range_self t))
  obtain ⟨τ, hτ, t, rfl⟩ := mem_iUnion₂.1 hw
  exact hc τ hτ t (hK s _ e)

end Manifold

end
