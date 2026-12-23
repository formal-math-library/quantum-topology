/-
The hits of the chains of a family of branes near those of a limit.
-/
import Canon.Lemmas.SkeinCount.BraneFamily
import Canon.Lemmas.SkeinCount.Return.OffReturn

/-!
# Hits near those of a limit

If maps `f a` tend to `x₀` at `q`, late hits of the chains near `q` are near the points of the limit
chain over `x₀`.

## Main results

* `SkeinsOnBranes.BraneFamily.eventually_forall_hit`.
* `SkeinsOnBranes.BraneFamily.eventually_forall_return`: the same for points of the Lagrangians, to
  which the chain comes back.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (B : BraneFamily σ IM M)
  {Λ S : Type*} [TopologicalSpace S] {l : Filter Λ} {s : Λ → ℝ} {s₀ : ℝ} {f : Λ → S → X}
  {q : S} {x₀ : X}

/-- What holds of the hits near each hit of the limit holds of all late hits. -/
theorem eventually_forall_hit (hs : Tendsto s l (𝓝 s₀))
    (hf : Tendsto (fun p : Λ × S => f p.1 p.2) (l ×ˢ 𝓝 q) (𝓝 x₀)) {Q : Λ × S × B.Chain → Prop}
    (hQ : ∀ w, B.chainMap s₀ w = x₀ → ∀ᶠ p : Λ × S × B.Chain in l ×ˢ (𝓝 q ×ˢ 𝓝 w),
      f p.1 p.2.1 = B.chainMap (s p.1) p.2.2 → Q p) :
    ∀ᶠ p : Λ × S in l ×ˢ 𝓝 q, ∀ w, f p.1 p.2 = B.chainMap (s p.1) w → Q (p.1, p.2, w) := by
  by_contra hev
  let π : Λ × S × B.Chain → Λ × S := fun p => (p.1, p.2.1)
  let bad : Set (Λ × S × B.Chain) := {p | f p.1 p.2.1 = B.chainMap (s p.1) p.2.2 ∧ ¬ Q p}
  have hne : (comap π (l ×ˢ 𝓝 q) ⊓ 𝓟 bad).NeBot := by
    refine frequently_mem_iff_neBot.1 (frequently_comap.2 ((not_eventually.1 hev).mono ?_))
    intro p hp
    obtain ⟨w, hw⟩ := not_forall.1 hp
    exact ⟨(p.1, p.2, w), rfl, Classical.not_imp.1 hw⟩
  set U := Ultrafilter.of (comap π (l ×ˢ 𝓝 q) ⊓ 𝓟 bad)
  have hU : (U : Filter (Λ × S × B.Chain)) ≤ comap π (l ×ˢ 𝓝 q) ⊓ 𝓟 bad := Ultrafilter.of_le _
  have hπ : Tendsto π U (l ×ˢ 𝓝 q) := tendsto_iff_comap.2 (hU.trans inf_le_left)
  have hbad : ∀ᶠ p in (U : Filter (Λ × S × B.Chain)), p ∈ bad :=
    hU (mem_inf_of_right (mem_principal_self _))
  have h1 : Tendsto (fun p : Λ × S × B.Chain => p.1) U l := hπ.fst
  have hval : Tendsto (fun p : ℝ × B.Chain => (p.1, B.chainMap p.1 p.2))
      (U.map fun p => (s p.1, p.2.2) : Ultrafilter (ℝ × B.Chain)) (𝓝 (s₀, x₀)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine Tendsto.congr' (hbad.mono fun p hp => ?_) ((hs.comp h1).prodMk_nhds (hf.comp hπ))
    exact Prod.ext rfl hp.1
  obtain ⟨⟨t, w⟩, htw, hle⟩ := (isProperMap_iff_ultrafilter.1 B.isProperMap_chainMap).2 hval
  obtain ⟨rfl, hw⟩ := Prod.mk.inj htw
  have hlim : Tendsto (fun p : Λ × S × B.Chain => p) U (l ×ˢ (𝓝 q ×ˢ 𝓝 w)) :=
    h1.prodMk (hπ.snd.prodMk ((continuous_snd.tendsto (t, w)).comp
      (show Tendsto (fun p : Λ × S × B.Chain => (s p.1, p.2.2)) U _ from hle)))
  obtain ⟨p, hp, hp'⟩ := (hbad.and (hlim.eventually (hQ w hw))).exists
  exact hp.2 (hp' hp.1)

/-- Near a point of the Lagrangian where the vector field is not zero, late returns of the chain are
near those to this point. -/
theorem eventually_forall_return {m₀ : M} (hm₀ : B.vectorField s₀ m₀ ≠ 0)
    (hs : Tendsto s l (𝓝 s₀))
    (hf : Tendsto (fun p : Λ × S => f p.1 p.2) (l ×ˢ 𝓝 q) (𝓝 (B.map s₀ m₀)))
    (hL : ∀ᶠ p : Λ × S in l ×ˢ 𝓝 q, f p.1 p.2 ∈ range (B.map (s p.1)))
    {Q : Λ × S × B.Chain → Prop}
    (hQ : ∀ w ∉ range B.boundaryParam, B.chainMap s₀ w = B.map s₀ m₀ →
      ∀ᶠ p : Λ × S × B.Chain in l ×ˢ (𝓝 q ×ˢ 𝓝 w), f p.1 p.2.1 = B.chainMap (s p.1) p.2.2 → Q p) :
    ∀ᶠ p : Λ × S in l ×ˢ 𝓝 q, ∀ w ∉ range B.boundaryParam, f p.1 p.2 = B.chainMap (s p.1) w →
      Q (p.1, p.2, w) := by
  have h := B.eventually_forall_hit hs hf (Q := fun p => f p.1 p.2.1 ∈ range (B.map (s p.1)) →
    p.2.2 ∉ range B.boundaryParam → Q p) fun w hw => by
    by_cases hwb : w ∈ range B.boundaryParam
    · obtain ⟨b, rfl⟩ := hwb
      have hb : Sum.elim id id b = m₀ := by
        rw [B.chainMap_boundaryParam] at hw
        exact (B.isLagrangian s₀).1.isEmbedding.injective hw
      have h1 : Tendsto (fun p : Λ × S × B.Chain => (s p.1, p.2.2))
          (l ×ˢ (𝓝 q ×ˢ 𝓝 (B.boundaryParam b))) (𝓝 (s₀, B.boundaryParam b)) :=
        (hs.comp tendsto_fst).prodMk_nhds (tendsto_snd.comp tendsto_snd)
      filter_upwards [h1.eventually (eventually_mem_range_boundaryParam (B := B) (hb ▸ hm₀))]
        with p hp hhit ⟨m, hm⟩ hne
      exact absurd (hp m (hhit.symm.trans hm.symm)) hne
    · exact (hQ w hwb hw).mono fun p hp hhit _ _ => hp hhit
  filter_upwards [h, hL] with p hp hpL w hw hhit
  exact hp w hhit hpL hw

end SkeinsOnBranes.BraneFamily
