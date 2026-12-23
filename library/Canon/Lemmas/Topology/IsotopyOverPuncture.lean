/-
Isotopies of a space without a point extend over the point.
-/
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Topology.IsotopyClasses

/-!
# Isotopies and punctures

Let `j : S → Y` present the space `S` as the space `Y` without the point `p`.  An isotopy of `S`
which passes through the identity extends to an isotopy of `Y` which keeps `p`.

## Main results

* `Topology.IsOpenEmbedding.exists_isotopy_over_puncture`: a family of homeomorphisms extends.
* `Topology.IsOpenEmbedding.isotopicThrough_extension`: a homeomorphism isotopic to the identity
  extends to one.
-/

open Set Filter Function Topology
open scoped unitInterval

namespace Topology.IsOpenEmbedding

variable {S Y T : Type*} [TopologicalSpace S] [TopologicalSpace Y] [T2Space Y]
  [LocallyCompactSpace Y] [TopologicalSpace T] [CompactSpace T] [PreconnectedSpace T] {j : S → Y}
  {p : Y}

/-- In an isotopy of the space without the point, the points near it are moved only inside a given
neighbourhood. -/
theorem exists_nhds_forall_mem (hj : IsOpenEmbedding j) (hr : range j = {p}ᶜ) {F G : T → S → S}
    (hF : Continuous fun q : T × S => F q.1 q.2) (hG : Continuous fun q : T × S => G q.1 q.2)
    (hGF : ∀ t x, G t (F t x) = x) {t₀ : T} (h₀ : ∀ x, F t₀ x = x) {N : Set Y} (hN : N ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, ∀ t x, j x ∈ V → j (F t x) ∈ N := by
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds hN
  have hpK : p ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have hC : IsCompact (j ⁻¹' frontier K) := by
    refine hj.isInducing.isCompact_preimage'
      (hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset) ?_
    rw [hr]
    exact fun y hy hyp => hy.2 (mem_singleton_iff.1 hyp ▸ hpK)
  have hL := ((isCompact_univ.prod hC).image hG).image hj.continuous
  refine ⟨interior K ∩ (j '' _)ᶜ, inter_mem (isOpen_interior.mem_nhds hpK)
    (hL.isClosed.isOpen_compl.mem_nhds fun ⟨x, _, hx⟩ =>
      (hr ▸ mem_range_self x : j x ∈ ({p}ᶜ : Set Y)) hx), fun t x hx => hKN ?_⟩
  -- the path of the point avoids the frontier
  have hc : Continuous fun s => j (F s x) := hj.continuous.comp (hF.comp (.prodMk_left x))
  refine interior_subset ((isPreconnected_range hc).subset_left_of_subset_union isOpen_interior
    hKc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) ?_
    ⟨j x, mem_range.2 ⟨t₀, congrArg j (h₀ x)⟩, hx.1⟩ (mem_range_self t))
  rintro _ ⟨s, rfl⟩
  by_cases hs : j (F s x) ∈ K
  · exact .inl (by_contra fun hi => hx.2 ⟨x, ⟨(s, F s x), ⟨mem_univ _, subset_closure hs, hi⟩,
      hGF s x⟩, rfl⟩)
  · exact .inr hs

/-- **Isotopies extend over a puncture.** -/
theorem exists_isotopy_over_puncture [LocallyConnectedSpace Y] (hj : IsOpenEmbedding j)
    (hr : range j = {p}ᶜ) {F : T → S ≃ₜ S} (hF : Continuous fun q : T × S => F q.1 q.2) {t₀ : T}
    (h₀ : F t₀ = 1) : ∃ E : T → Y ≃ₜ Y, Continuous (fun q : T × Y => E q.1 q.2) ∧
      (∀ t x, E t (j x) = j (F t x)) ∧ ∀ t, E t p = p := by
  have := hj.locallyCompactSpace
  have := hj.locallyConnectedSpace
  have : T2Space S := hj.isEmbedding.t2Space
  have hG := Teichmuller.continuous_symm_family F hF
  have hp : ¬∃ x, j x = p := fun ⟨x, hx⟩ =>
    (hr ▸ mem_range_self x : j x ∈ ({p}ᶜ : Set Y)) hx
  have hy : ∀ y, y ≠ p → ∃ x, j x = y := fun y h => hr.ge (mem_compl_singleton_iff.2 h)
  let e : (T → S → S) → T → Y → Y := fun f t => extend j (fun x => j (f t x)) fun _ => p
  have he : ∀ f t x, e f t (j x) = j (f t x) := fun f t x => hj.injective.extend_apply _ _ x
  have hep : ∀ f t, e f t p = p := fun f t => extend_apply' _ _ p hp
  have hc : ∀ {f g : T → S → S}, (Continuous fun q : T × S => f q.1 q.2) →
      (Continuous fun q : T × S => g q.1 q.2) → (∀ t x, g t (f t x) = x) → (∀ x, f t₀ x = x) →
      Continuous fun q : T × Y => e f q.1 q.2 := fun {f g} hf hg hgf h => by
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    by_cases hyp : y = p
    · subst hyp
      intro N hN
      replace hN : N ∈ 𝓝 y := hep f t ▸ hN
      obtain ⟨V, hV, hVN⟩ := hj.exists_nhds_forall_mem hr hf hg hgf h hN
      refine mem_map.2 (mem_of_superset (continuous_snd.continuousAt.preimage_mem_nhds hV) ?_)
      rintro ⟨s, z⟩ hz
      by_cases hzy : z = y
      · show e f s z ∈ N
        rw [hzy, hep]
        exact mem_of_mem_nhds hN
      · obtain ⟨x, rfl⟩ := hy z hzy
        show e f s (j x) ∈ N
        rw [he]
        exact hVN s x hz
    · obtain ⟨x, rfl⟩ := hy y hyp
      refine ((IsOpenEmbedding.id.prodMap hj).continuousAt_iff (x := (t, x))).1 ?_
      exact ((hj.continuous.comp hf).congr fun q => (he f q.1 q.2).symm).continuousAt
  have hF' := hc hF hG (fun t x => (F t).symm_apply_apply x) fun x => by rw [h₀]; rfl
  have hG' := hc hG hF (fun t x => (F t).apply_symm_apply x) fun x => by rw [h₀]; rfl
  have hinv : ∀ {f g : T → S → S}, (∀ t x, g t (f t x) = x) → ∀ t y, e g t (e f t y) = y :=
    fun {f g} h t y => by
      by_cases hyp : y = p
      · rw [hyp, hep, hep]
      · obtain ⟨x, rfl⟩ := hy y hyp
        rw [he, he, h]
  exact ⟨fun t => ⟨⟨e (fun t => F t) t, e (fun t => (F t).symm) t,
      hinv (fun t x => (F t).symm_apply_apply x) t, hinv (fun t x => (F t).apply_symm_apply x) t⟩,
    hF'.comp (.prodMk_right t), hG'.comp (.prodMk_right t)⟩, hF',
    he fun t => F t, hep fun t => F t⟩

/-- A homeomorphism isotopic to the identity on the space without the point extends to one isotopic
to the identity, through the extensions. -/
theorem isotopicThrough_extension [LocallyConnectedSpace Y] (hj : IsOpenEmbedding j)
    (hr : range j = {p}ᶜ) {G : Subgroup (S ≃ₜ S)} {G' : Subgroup (Y ≃ₜ Y)}
    (hG : ∀ k ∈ G, ∀ k' : Y ≃ₜ Y, (∀ x, k' (j x) = j (k x)) → k' p = p → k' ∈ G') {f : S ≃ₜ S}
    {f' : Y ≃ₜ Y} (hf : ∀ x, f' (j x) = j (f x)) (hp : f' p = p)
    (h : Homeomorph.IsotopicThrough G f 1) : Homeomorph.IsotopicThrough G' f' 1 := by
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hkG hk using hF
  obtain ⟨E, hE, hEj, hEp⟩ := hj.exists_isotopy_over_puncture hr (F := k) (t₀ := (1 : I))
    (F.continuous.congr fun q => (hk q.1 q.2).symm) (Homeomorph.ext fun x => (hk 1 x).trans (hF1 x))
  have hu : ∀ {a b : Y ≃ₜ Y}, (∀ x, a (j x) = b (j x)) → a p = b p → ∀ y, a y = b y :=
    fun {a b} h hp y => by
      by_cases hyp : y = p
      · rw [hyp, hp]
      · obtain ⟨x, rfl⟩ := hr.ge (mem_compl_singleton_iff.2 hyp)
        exact h x
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hE⟩, hu (a := E 0) (fun x => ?_) ?_,
    hu (a := E 1) (b := 1) (fun x => ?_) ?_,
    fun t => ⟨E t, hG (k t) (hkG t) _ (hEj t) (hEp t), fun _ => rfl⟩⟩
  · exact (hEj 0 x).trans ((congrArg j ((hk 0 x).trans (hF0 x))).trans (hf x).symm)
  · exact (hEp 0).trans hp.symm
  · exact (hEj 1 x).trans (congrArg j ((hk 1 x).trans (hF1 x)))
  · exact hEp 1

end Topology.IsOpenEmbedding
