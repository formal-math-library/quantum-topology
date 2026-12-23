import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions

/-!
# A saddle between two sources

In a connected manifold the lower graph of a flow with branches to extrema is connected, so when
there is more than one source, some saddle of index one has branches from two different sources.

## Main results

* `isClosed_insert_limits`: an orbit with its two limits is closed;
* `LinearZeroFlow.nonempty_zeros_zero`: a connected manifold has a source;
* `LinearZeroFlow.exists_saddle_between_sources`: the saddle.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- A curve with limits at both ends is closed once these are added. -/
theorem isClosed_insert_limits {Y : Type*} [TopologicalSpace Y] [T2Space Y] {γ : ℝ → Y}
    (hγ : Continuous γ) {a b : Y} (ha : Tendsto γ atBot (𝓝 a)) (hb : Tendsto γ atTop (𝓝 b)) :
    IsClosed (insert a (insert b (range γ))) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  by_contra hne
  simp only [mem_insert_iff, not_or] at hne
  obtain ⟨hza, hzb, hzr⟩ := hne
  obtain ⟨U, V, hU, hV, hzU, haV, hd⟩ := t2_separation hza
  obtain ⟨U', V', hU', hV', hzU', hbV, hd'⟩ := t2_separation hzb
  obtain ⟨T, hT⟩ := eventually_atBot.1 (ha.eventually (hV.mem_nhds haV))
  obtain ⟨T', hT'⟩ := eventually_atTop.1 (hb.eventually (hV'.mem_nhds hbV))
  obtain ⟨K, hK, hKc⟩ : ∃ K, K = γ '' Icc T T' ∧ IsClosed K :=
    ⟨_, rfl, (isCompact_Icc.image hγ).isClosed⟩
  have hzK : z ∉ K := fun h => hzr (hK ▸ h |> image_subset_range _ _)
  obtain ⟨w, ⟨⟨hwU, hwU'⟩, hwK⟩, hw⟩ := mem_closure_iff.1 hz ((U ∩ U') ∩ Kᶜ)
    ((hU.inter hU').inter hKc.isOpen_compl) ⟨⟨hzU, hzU'⟩, hzK⟩
  rcases hw with rfl | rfl | ⟨t, rfl⟩
  · exact hd.le_bot ⟨hwU, haV⟩
  · exact hd'.le_bot ⟨hwU', hbV⟩
  · rcases le_total t T with ht | ht
    · exact hd.le_bot ⟨hwU, hT t ht⟩
    rcases le_total T' t with ht' | ht'
    · exact hd'.le_bot ⟨hwU', hT' t ht'⟩
    exact hwK (hK ▸ ⟨t, ⟨ht, ht'⟩, rfl⟩)

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- A source is no saddle of index one. -/
theorem ne_of_mem_zeros_zero_of_mem_zeros_one {p q : M.carrier} (hp : p ∈ H.zeros 0)
    (hq : q ∈ H.zeros 1) : p ≠ q := fun e => notMem_zeros_zero_of_mem_zeros_one hq (e ▸ hp)

/-- The past limit of a zero is itself. -/
theorem tendsto_atBot_self {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) :
    Tendsto (fun t => H.flow t p) atBot (𝓝 p) := by simp [H.flow_zero_eq hp]

/-- The future limit of a zero is itself. -/
theorem tendsto_atTop_self {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) :
    Tendsto (fun t => H.flow t p) atTop (𝓝 p) := by simp [H.flow_zero_eq hp]

/-- The saddles of index one have finitely many orbits of branches. -/
theorem exists_finite_branch_orbits : ∃ F : Set M.carrier, F.Finite ∧
    ∀ x, ∀ q ∈ H.zeros 1, Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
      ∃ y ∈ F, ∃ t, H.flow t y = x := by
  let ψ := fun q : H.zeros 1 =>
    Classical.choice (exists_linearRestPoint (H := H) (d := -1) (Or.inr rfl) q.2)
  refine ⟨↑(H.zeros 1) ∪ ⋃ q, (fun a => (ψ q).toFun (a, 0)) '' sphere 0 (ψ q).radius,
    (H.zeros 1).finite_toSet.union (finite_iUnion fun q => (finite_sphere_expanded
      fun l l' hl hl' => by
        rw [morseSign_eq_neg_one_iff] at hl hl'; exact Fin.ext (by omega)).image _),
    fun x q hq hx => ?_⟩
  by_cases hne : x = q
  · exact ⟨x, Or.inl (hne ▸ hq), 0, H.isFlow.map_zero x⟩
  have hx' : Tendsto (fun t => H.dirFlow (-1) t x) atBot (𝓝 q) := by
    simpa [Function.comp_def] using hx.comp tendsto_neg_atBot_atTop
  obtain ⟨t, a, ha, hta⟩ := (ψ ⟨q, hq⟩).exists_sphere_eq_of_tendsto_atBot hne hx'
  exact ⟨(ψ ⟨q, hq⟩).toFun (a, 0),
    Or.inr (mem_iUnion.2 ⟨⟨q, hq⟩, a, mem_sphere_zero_iff_norm.2 ha, rfl⟩), -1 * t, hta⟩

variable (hH : H.HasBranchesToExtrema)
include hH

/-- A connected manifold has a source. -/
theorem nonempty_zeros_zero [ConnectedSpace M.carrier] : (H.zeros 0).Nonempty := by
  obtain ⟨x, hx⟩ := (isConnected_lowGraph hH).nonempty
  rcases hx with hx | ⟨q, hq, -⟩
  · exact ⟨x, hx⟩
  · obtain ⟨y, hne, hlim⟩ := exists_branch hq
    obtain ⟨p, hp, -⟩ := hH.1 y q hq hne hlim
    exact ⟨p, hp⟩

/-- With more than one source in a connected manifold, some saddle of index one has branches
from two different sources. -/
theorem exists_saddle_between_sources [ConnectedSpace M.carrier]
    (h2 : 1 < (H.zeros 0).card) :
    ∃ p ∈ H.zeros 0, ∃ p' ∈ H.zeros 0, p ≠ p' ∧ ∃ q ∈ H.zeros 1, ∃ x y,
      Tendsto (fun t => H.flow t x) atBot (𝓝 p) ∧ Tendsto (fun t => H.flow t x) atTop (𝓝 q) ∧
      Tendsto (fun t => H.flow t y) atBot (𝓝 p') ∧ Tendsto (fun t => H.flow t y) atTop (𝓝 q) := by
  by_contra hno
  have huniq : ∀ q ∈ H.zeros 1, ∀ x y p p', p ∈ H.zeros 0 → p' ∈ H.zeros 0 →
      Tendsto (fun t => H.flow t x) atBot (𝓝 p) → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
      Tendsto (fun t => H.flow t y) atBot (𝓝 p') → Tendsto (fun t => H.flow t y) atTop (𝓝 q) →
      p = p' := fun q hq x y p p' hp hp' h₁ h₂ h₃ h₄ =>
    by_contra fun hne => hno ⟨p, hp, p', hp', hne, q, hq, x, y, h₁, h₂, h₃, h₄⟩
  -- The part of the lower graph belonging to one source.
  let part : M.carrier → Set M.carrier := fun p => insert p
    {x | ∃ q ∈ H.zeros 1, Tendsto (fun t => H.flow t x) atTop (𝓝 q) ∧
      ∃ z, z ≠ q ∧ Tendsto (fun t => H.flow t z) atTop (𝓝 q) ∧
        Tendsto (fun t => H.flow t z) atBot (𝓝 p)}
  have hcover : H.lowGraph ⊆ ⋃ p ∈ H.zeros 0, part p := by
    rintro x (hx | ⟨q, hq, hx⟩)
    · exact mem_biUnion hx (Or.inl rfl)
    · obtain ⟨z, hz, hlim⟩ := exists_branch hq
      obtain ⟨p, hp, hlim'⟩ := hH.1 z q hq hz hlim
      exact mem_biUnion hp (Or.inr ⟨q, hq, hx, z, hz, hlim, hlim'⟩)
  have hdisj : ∀ p ∈ H.zeros 0, ∀ p' ∈ H.zeros 0, ∀ x, x ∈ part p → x ∈ part p' → p = p' := by
    intro p hp p' hp' x hx hx'
    rcases hx with rfl | ⟨q, hq, hxq, z, hz, hzq, hzp⟩ <;>
      rcases hx' with rfl | ⟨q', hq', hxq', z', hz', hzq', hzp'⟩
    · rfl
    · exact absurd (tendsto_nhds_unique (tendsto_atTop_self hp) hxq')
        (ne_of_mem_zeros_zero_of_mem_zeros_one hp hq')
    · exact absurd (tendsto_nhds_unique (tendsto_atTop_self hp') hxq)
        (ne_of_mem_zeros_zero_of_mem_zeros_one hp' hq)
    · obtain rfl := tendsto_nhds_unique hxq hxq'
      exact huniq q hq z z' p p' hp hp' hzp hzq hzp' hzq'
  obtain ⟨F, hF, hFx⟩ := exists_finite_branch_orbits (H := H)
  have hclosed : ∀ p ∈ H.zeros 0, IsClosed (part p) := by
    intro p hp
    have horb : ∀ y ∈ F ∩ part p, ∃ K, IsClosed K ∧ range (fun t => H.flow t y) ⊆ K ∧
        K ⊆ part p := by
      rintro y ⟨-, hy⟩
      have hc : Continuous fun t => H.flow t y :=
        H.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
      rcases hy with rfl | ⟨q, hq, hyq, z, hz, hzq, hzp⟩
      · exact ⟨{y}, isClosed_singleton,
          range_subset_iff.2 fun t => H.flow_zero_eq hp t, singleton_subset_iff.2 (Or.inl rfl)⟩
      · have hqp : q ∈ part p := Or.inr ⟨q, hq, tendsto_atTop_self hq, z, hz, hzq, hzp⟩
        by_cases hne : y = q
        · subst hne
          exact ⟨{y}, isClosed_singleton,
            range_subset_iff.2 fun t => H.flow_zero_eq hq t, singleton_subset_iff.2 hqp⟩
        obtain ⟨p', hp', hyp'⟩ := hH.1 y q hq hne hyq
        obtain rfl := huniq q hq y z p' p hp' hp hyp' hyq hzp hzq
        refine ⟨_, isClosed_insert_limits hc hyp' hyq,
          (subset_insert _ _).trans (subset_insert _ _), ?_⟩
        refine insert_subset (Or.inl rfl) (insert_subset hqp ?_)
        rintro _ ⟨t, rfl⟩
        exact Or.inr ⟨q, hq, (H.tendsto_atTop_flow_iff t).2 hyq, z, hz, hzq, hzp⟩
    choose K hKc hKsup hKsub using horb
    have e : part p = {p} ∪ ⋃ y : (F ∩ part p : Set M.carrier), K y y.2 := by
      refine subset_antisymm ?_ (union_subset (singleton_subset_iff.2 (Or.inl rfl))
        (iUnion_subset fun y => hKsub y y.2))
      rintro x (rfl | ⟨q, hq, hxq, z, hz, hzq, hzp⟩)
      · exact Or.inl rfl
      · obtain ⟨y, hy, t, rfl⟩ := hFx x q hq hxq
        have hyp : y ∈ part p :=
          Or.inr ⟨q, hq, (H.tendsto_atTop_flow_iff t).1 hxq, z, hz, hzq, hzp⟩
        exact Or.inr (mem_iUnion.2 ⟨⟨y, hy, hyp⟩, hKsup y _ ⟨t, rfl⟩⟩)
    have := (hF.inter_of_left (part p)).to_subtype
    rw [e]
    exact isClosed_singleton.union (isClosed_iUnion_of_finite fun y => hKc y y.2)
  obtain ⟨p, hp, p', hp', hne⟩ := Finset.one_lt_card.1 h2
  classical
  have hrest : IsClosed (⋃ r ∈ (H.zeros 0).erase p, part r) :=
    isClosed_biUnion_finset fun r hr => hclosed r (Finset.mem_of_mem_erase hr)
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 (isConnected_lowGraph hH).isPreconnected
    (part p) _ (hclosed p hp) hrest (fun x hx => by
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hcover hx)
      by_cases e : r = p
      · exact Or.inl (e ▸ hxr)
      · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨e, hr⟩) hxr))
    ⟨p, Or.inl hp, Or.inl rfl⟩
    ⟨p', Or.inl hp', mem_biUnion (Finset.mem_erase.2 ⟨hne.symm, hp'⟩) (Or.inl rfl)⟩
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hx'
  exact (Finset.mem_erase.1 hr).1 (hdisj p hp r (Finset.mem_erase.1 hr).2 x hx hxr).symm

end LinearZeroFlow

end Canon
