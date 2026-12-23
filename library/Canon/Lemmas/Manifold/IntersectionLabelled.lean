/-
Stability of signed crossings sorted by a label.
-/
import Canon.Lemmas.Manifold.IntersectionStability

/-!
# Stability of crossings sorted by a label

Let `f : A → N` be a map and `G : P → B → N` a family of maps of complementary dimensions, `B`
compact, whose crossings stay over a compact part of `A`. If at `p₀` they are transverse, finitely
many, and a label on `B` is constant near each of them, then for nearby parameters they are
transverse and the sums of their signs at each value of the label are those at `p₀`.

## Main results

* `Manifold.eventually_labelled_finsum_eq`
-/

open scoped Manifold Topology
open Module Set Filter Function

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {G : P → B → N} {p₀ : P}

/-- **Crossings sorted by a label persist.** -/
theorem eventually_labelled_finsum_eq [IA.Boundaryless] [IB.Boundaryless] [T2Space A] [T2Space B]
    [CompactSpace B] [T2Space N] (hf : ContMDiff IA IN 1 f)
    (hG : ContMDiff (𝓘(ℝ, P).prod IB) IN 1 (uncurry G))
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN) {K : Set A} (hK : IsCompact K)
    (hin : ∀ᶠ p in 𝓝 p₀, ∀ q : A × B, f q.1 = G p q.2 → q.1 ∈ K) (lab : B → ℤ)
    (hfin : {q : A × B | f q.1 = G p₀ q.2}.Finite)
    (hlab : ∀ q : A × B, f q.1 = G p₀ q.2 → ∀ᶠ b in 𝓝 q.2, lab b = lab q.2)
    (hne : ∀ q : A × B, f q.1 = G p₀ q.2 →
      intersectionSign oA oB oN f (G p₀) q.1 q.2 ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, (∀ q : A × B, f q.1 = G p q.2 →
        intersectionSign oA oB oN f (G p) q.1 q.2 ≠ 0) ∧
      ∀ k, (∑ᶠ q : A × B, if lab q.2 = k then intersectionSign oA oB oN f (G p) q.1 q.2 else 0) =
        ∑ᶠ q : A × B, if lab q.2 = k then intersectionSign oA oB oN f (G p₀) q.1 q.2 else 0 := by
  classical
  set Z := {q : A × B | f q.1 = G p₀ q.2} with hZ
  have hfin' : finrank ℝ (EA × EB) = finrank ℝ EN := by rw [finrank_prod, hdim]
  -- compact neighbourhoods of the crossings on which the label is constant
  have hV : ∀ q ∈ Z, ∃ V : Set B, IsCompact V ∧ V ∈ 𝓝 q.2 ∧
      V ⊆ interior {b | lab b = lab q.2} := fun q hq => by
    obtain ⟨V, hV, hsub, hVc⟩ :=
      local_compact_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hlab q hq)))
    exact ⟨V, hVc, hV, hsub⟩
  choose! V hVc hVn hVs using hV
  have hnear : ∀ᶠ p in 𝓝 p₀, ∀ q : A × B, f q.1 = G p q.2 →
      q.2 ∈ ⋃ z ∈ Z, interior (V z) := by
    have hc : IsCompact (K ×ˢ (⋃ z ∈ Z, interior (V z))ᶜ) :=
      hK.prod (isOpen_biUnion fun z _ => isOpen_interior).isClosed_compl.isCompact
    have hev : ∀ᶠ p in 𝓝 p₀, ∀ q ∈ K ×ˢ (⋃ z ∈ Z, interior (V z))ᶜ, f q.1 ≠ G p q.2 :=
      hc.eventually_forall_of_forall_eventually fun q hq =>
        (isOpen_ne_fun (hf.continuous.comp (continuous_fst.comp continuous_snd))
          (hG.continuous.comp
            (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mem_nhds
          fun h => hq.2 (mem_biUnion (show q ∈ Z from h) (mem_interior_iff_mem_nhds.2 (hVn q h)))
    filter_upwards [hev, hin] with p hp hp' q hq
    by_contra hn
    exact hp q ⟨hp' q hq, hn⟩ hq
  -- stability at each value of the label that occurs
  set L := hfin.toFinset.image fun q => lab q.2 with hL
  have hstab : ∀ k ∈ L, ∀ᶠ p in 𝓝 p₀,
      (∀ x ∈ univ ×ˢ interior {b | lab b = k}, f x.1 = G p x.2 →
        Surjective (sumDeriv IA IB IN f (G p) x.1 x.2)) ∧
      {x ∈ univ ×ˢ interior {b | lab b = k} | f x.1 = G p x.2}.Finite ∧
      ∑ᶠ x ∈ univ ×ˢ interior {b | lab b = k}, intersectionSign oA oB oN f (G p) x.1 x.2 =
        ∑ᶠ x ∈ univ ×ˢ interior {b | lab b = k}, intersectionSign oA oB oN f (G p₀) x.1 x.2 := by
    intro k _
    refine eventually_transverse_finite_finsum_eq hf hG hdim (isOpen_univ.prod isOpen_interior)
      (hK.prod ((hfin.inter_of_left {q | lab q.2 = k}).isCompact_biUnion fun z hz => hVc z hz.1))
      ?_ ?_ (fun x _ hx => (intersectionSign_ne_zero_iff.1 (hne x hx)).2.2) oA oB oN
    · rintro x ⟨-, hx⟩
      obtain ⟨z, ⟨hz, hzk⟩, hxz⟩ := mem_iUnion₂.1 hx
      have hzk : lab z.2 = k := hzk
      exact ⟨mem_univ _, hzk ▸ hVs z hz hxz⟩
    · filter_upwards [hnear, hin] with p hp hp' x hxΩ hx
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hp x hx)
      refine ⟨hp' x hx, mem_biUnion (x := z) ⟨hz, ?_⟩ (interior_subset hxz)⟩
      have h1 : lab x.2 = lab z.2 := interior_subset (s := {b | lab b = lab z.2})
        (hVs z hz (interior_subset hxz))
      exact h1.symm.trans (interior_subset (s := {b | lab b = k}) hxΩ.2)
  filter_upwards [hnear, L.eventually_all.2 hstab] with p hp hps
  -- a crossing has a value of the label that occurs
  have hlabel : ∀ p', (∀ q : A × B, f q.1 = G p' q.2 → q.2 ∈ ⋃ z ∈ Z, interior (V z)) →
      ∀ q : A × B, f q.1 = G p' q.2 →
        lab q.2 ∈ L ∧ q ∈ univ ×ˢ interior {b | lab b = lab q.2} := fun p' hp' q hq => by
    obtain ⟨z, hz, hqz⟩ := mem_iUnion₂.1 (hp' q hq)
    have hin := hVs z hz (interior_subset hqz)
    have he : lab q.2 = lab z.2 := interior_subset (s := {b | lab b = lab z.2}) hin
    refine ⟨Finset.mem_image.2 ⟨z, hfin.mem_toFinset.2 hz, he.symm⟩, mem_univ _, ?_⟩
    rwa [he]
  refine ⟨fun q hq => ?_, fun k => ?_⟩
  · obtain ⟨hk, hqΩ⟩ := hlabel p hp q hq
    have hs := (hps _ hk).1 q hqΩ hq
    exact intersectionSign_ne_zero_iff.2
      ⟨hq, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin').2 hs, hs⟩
  · have hsum : ∀ p', (∀ q : A × B, f q.1 = G p' q.2 → q.2 ∈ ⋃ z ∈ Z, interior (V z)) →
        (∑ᶠ q : A × B, if lab q.2 = k then intersectionSign oA oB oN f (G p') q.1 q.2 else 0) =
          if k ∈ L then
            ∑ᶠ x ∈ univ ×ˢ interior {b | lab b = k}, intersectionSign oA oB oN f (G p') x.1 x.2
          else 0 := fun p' hp' => by
      split_ifs with hk
      · rw [finsum_mem_def]
        refine finsum_congr fun q => ?_
        by_cases hq : f q.1 = G p' q.2
        · obtain ⟨-, hqΩ⟩ := hlabel p' hp' q hq
          by_cases hqk : lab q.2 = k
          · rw [if_pos hqk, indicator_of_mem (hqk ▸ hqΩ)]
          · rw [if_neg hqk, indicator_of_notMem fun h =>
              hqk (interior_subset (s := {b | lab b = k}) h.2)]
        · simp [indicator_apply, intersectionSign_of_ne hq]
      · refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
        by_cases hqk : lab q.2 = k
        · rw [if_pos hqk]
          exact intersectionSign_of_ne fun hq => hk (hqk ▸ (hlabel p' hp' q hq).1)
        · rw [if_neg hqk]
    rw [hsum p hp, hsum p₀ hnear.self_of_nhds]
    split_ifs with hk
    · exact (hps k hk).2.2
    · rfl

end Manifold
