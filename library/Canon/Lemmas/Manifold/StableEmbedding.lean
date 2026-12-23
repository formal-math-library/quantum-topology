/-
Embeddings of a compact manifold form an open set in every family of maps.
-/
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.TopologicalFour.Immersion.StableImmersion

/-!
# Stability of embeddings

In a continuously differentiable family of maps of a compact manifold, possibly with boundary or
corners, the members near an injective immersion are injective immersions.

## Main results

* `Manifold.eventually_injective_of_immersion`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [CompactSpace A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] {F : L × A → M}

/-- **Embeddings are stable.**  The members of a `C¹` family of maps of a compact manifold near an
injective immersion are injective. -/
theorem eventually_injective_of_immersion (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM 1 F) {l : L}
    (hi : Injective fun x => F (l, x))
    (hd : ∀ x, Injective (mfderiv IA IM (fun y => F (l, y)) x)) :
    ∀ᶠ l' in 𝓝 l, Injective fun x => F (l', x) := by
  have hG : ContMDiff (𝓘(ℝ, L).prod IA) (𝓘(ℝ, L).prod IM) 1 fun p : L × A => (p.1, F p) :=
    contMDiff_fst.prodMk hF
  have hGd : ∀ x, Injective (mfderiv (𝓘(ℝ, L).prod IA) (𝓘(ℝ, L).prod IM)
      (fun p : L × A => (p.1, F p)) (l, x)) := fun x => by
    have hFd := hF.mdifferentiableAt (x := (l, x)) one_ne_zero
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [mfderiv_prodMk mdifferentiableAt_fst hFd, mfderiv_fst] at hv
    have h1 : v.1 = 0 := congrArg Prod.fst hv
    have h2 : mfderiv (𝓘(ℝ, L).prod IA) IM F (l, x) v = 0 := congrArg Prod.snd hv
    have h3 : mfderiv 𝓘(ℝ, L) IM (fun z => F (z, x)) l v.1 = 0 := (congrArg _ h1).trans (map_zero _)
    have h4 := (mfderiv_prod_eq_add_apply (v := v) hFd).symm.trans h2
    exact Prod.ext h1 ((injective_iff_map_eq_zero _).1 (hd x) _
      ((zero_add _).symm.trans ((congrArg (· + _) h3.symm).trans h4)))
  obtain ⟨U, hU, hUi⟩ := InjOn.exists_mem_nhdsSet (f := fun p : L × A => (p.1, F p))
    (s := {l} ×ˢ univ) (fun p hp q hq h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨p, x⟩ := p
      obtain ⟨q, y⟩ := q
      obtain rfl : p = l := hp.1
      obtain rfl : p = q := h1
      exact Prod.ext rfl (hi h2))
    (isCompact_singleton.prod isCompact_univ) (fun p _ => hG.continuous.continuousAt) fun p hp => by
      obtain ⟨p, x⟩ := p
      obtain rfl : p = l := hp.1
      exact exists_mem_nhds_injOn_of_injective_mfderiv hG.contMDiffAt (hGd x)
  obtain ⟨V, W, hV, -, hlV, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hU)
  filter_upwards [hV.mem_nhds (hlV rfl)] with l' hl' x y h
  exact congrArg Prod.snd (hUi (x₁ := (l', x)) (x₂ := (l', y))
    (interior_subset (hVW ⟨hl', hW (mem_univ x)⟩)) (interior_subset (hVW ⟨hl', hW (mem_univ y)⟩))
    (Prod.ext rfl h))

end Manifold
