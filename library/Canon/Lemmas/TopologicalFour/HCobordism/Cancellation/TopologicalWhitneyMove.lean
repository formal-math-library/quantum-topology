/-
The Whitney move in a topological chart.
-/
import Canon.Lemmas.TopologicalFour.HCobordism.Cancellation.ChartFamily
import Canon.Lemmas.TopologicalFour.Immersion.WhitneyModel

/-!
# The Whitney move across a flat disc

Let a chart of a four-dimensional space, which need only be topological, carry two sets `A` and `T`
onto the bowl and the sheet of the model near the bigon.  Then an isotopy supported in a compact
subset of the chart carries `T` to a set which meets `A` in two points fewer.  Moves in disjoint
charts are made at once.

* `TopologicalFour.exists_topologicalWhitneyMove`: one move.
* `TopologicalFour.exists_topologicalWhitneyMoves`: finitely many disjoint moves.
-/

open Set Function
open scoped Topology

namespace TopologicalFour

variable {X : Type*} [TopologicalSpace X]

/-- A chart of `X` carries `(A, T)` near its domain onto the bowl at level `-1` and the sheet of
the model, its image containing the bigon between them. -/
structure IsBigonChart (e : OpenPartialHomeomorph X Whitney.Space) (A T : Set X) : Prop where
  /-- The bigon lies in the image. -/
  bigon_subset : Whitney.bigon ⊆ e.target
  /-- The set `A` is the bowl. -/
  image_bowl : e '' (e.source ∩ A) = e.target ∩ range (Whitney.bowl (-1))
  /-- The set `T` is the sheet. -/
  image_sheet : e '' (e.source ∩ T) = e.target ∩ range Whitney.sheet

/-- The two points over the corners of the bigon. -/
def bigonCorners (e : OpenPartialHomeomorph X Whitney.Space) : Set X :=
  {e.symm (Whitney.sheet (1, 0)), e.symm (Whitney.sheet (-1, 0))}

/-- In the domain of a bigon chart the two sets meet exactly over the corners. -/
theorem IsBigonChart.source_inter_eq {e : OpenPartialHomeomorph X Whitney.Space} {A T : Set X}
    (h : IsBigonChart e A T) : e.source ∩ (T ∩ A) = bigonCorners e := by
  have hmem : ∀ (S : Set X) (R : Set Whitney.Space), e '' (e.source ∩ S) = e.target ∩ R →
      ∀ x ∈ e.source, (x ∈ S ↔ e x ∈ R) := fun S R hSR x hx => by
    refine ⟨fun hxS => (hSR ▸ mem_image_of_mem e ⟨hx, hxS⟩ : e x ∈ e.target ∩ R).2, fun hb => ?_⟩
    obtain ⟨y, ⟨hy, hyS⟩, he⟩ : e x ∈ e '' (e.source ∩ S) := by
      rw [hSR]
      exact ⟨e.map_source hx, hb⟩
    rwa [← e.injOn hy hx he]
  have hA := hmem A _ h.image_bowl
  have hT := hmem T _ h.image_sheet
  have hc : ∀ σ : ℝ, σ ^ 2 = 1 → Whitney.sheet (σ, 0) ∈ e.target := fun σ hσ =>
    h.bigon_subset ⟨rfl, by simp [Whitney.sheet, hσ], le_rfl⟩
  ext x
  constructor
  · rintro ⟨hx, hxT, hxA⟩
    obtain ⟨a, ha⟩ := (hT x hx).1 hxT
    obtain ⟨b, hb⟩ := (hA x hx).1 hxA
    rcases Whitney.sheet_eq_bowl_iff.1 (ha.trans hb.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl (by rw [ha, e.left_inv hx])
    · exact Or.inr (by rw [ha, e.left_inv hx]; rfl)
  · have key : ∀ σ : ℝ, σ ^ 2 = 1 → e.symm (Whitney.sheet (σ, 0)) ∈ e.source ∩ (T ∩ A) :=
      fun σ hσ => by
        have hs := e.map_target (hc σ hσ)
        refine ⟨hs, (hT _ hs).2 ⟨(σ, 0), (e.right_inv (hc σ hσ)).symm⟩, (hA _ hs).2 ⟨(σ, 0), ?_⟩⟩
        rw [e.right_inv (hc σ hσ)]
        simp [Whitney.bowl, Whitney.sheet, hσ]
    rintro (rfl | rfl)
    exacts [key 1 (one_pow 2), key (-1) (by norm_num)]

/-- **The topological Whitney move.**  An isotopy of `X`, the identity outside a compact subset
of the chart, ends with a homeomorphism which carries `T` to a set meeting `A` in the points of
`T ∩ A` other than the two over the corners of the bigon. -/
theorem exists_topologicalWhitneyMove [T2Space X] {e : OpenPartialHomeomorph X Whitney.Space}
    {A T : Set X} (h : IsBigonChart e A T) :
    ∃ (H : ℝ → X ≃ₜ X) (K : Set X), Continuous (uncurry fun t x => H t x) ∧ (∀ x, H 0 x = x) ∧
      IsCompact K ∧ K ⊆ e.source ∧ (∀ t, ∀ x ∉ K, H t x = x) ∧
      H 1 '' T ∩ A = (T ∩ A) \ bigonCorners e := by
  obtain ⟨Θ, hΘ, hoff⟩ := Whitney.exists_whitneyPush e.open_target h.bigon_subset
  obtain ⟨hsm, h0, ⟨Θ', hsm', hinv⟩, C, hC, hCe, hid⟩ := hΘ
  obtain ⟨H, hcont, hHid, hHe, hH0⟩ :=
    exists_chartFamily e hC hCe hsm.continuous hsm'.continuous hinv hid
  refine ⟨H, e.symm '' C, hcont, hH0 0 (funext h0),
    hC.image_of_continuousOn (e.continuousOn_symm.mono hCe), ?_, hHid, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hCe hz)
  · rw [← h.source_inter_eq]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hyA⟩
      by_cases hxs : x ∈ e.source
      · obtain ⟨a, ha⟩ : e x ∈ range Whitney.sheet := (h.image_sheet ▸ mem_image_of_mem e
          ⟨hxs, hx⟩ : e x ∈ e.target ∩ range Whitney.sheet).2
        obtain ⟨hys, hye⟩ := hHe 1 x hxs
        obtain ⟨b, hb⟩ : e (H 1 x) ∈ range (Whitney.bowl (-1)) := (h.image_bowl ▸
          mem_image_of_mem e ⟨hys, hyA⟩ : e (H 1 x) ∈ e.target ∩ range (Whitney.bowl (-1))).2
        rw [hye, ← ha] at hb
        exact absurd hb.symm (hoff a b)
      · have hxK : x ∉ e.symm '' C := fun hK => hxs (by
          obtain ⟨z, hz, rfl⟩ := hK
          exact e.map_target (hCe hz))
        rw [hHid 1 x hxK] at hyA ⊢
        exact ⟨⟨hx, hyA⟩, fun hc => hxs hc.1⟩
    · rintro ⟨⟨hyT, hyA⟩, hyc⟩
      have hys : y ∉ e.source := fun hs => hyc ⟨hs, hyT, hyA⟩
      refine ⟨⟨y, hyT, hHid 1 y fun hK => hys ?_⟩, hyA⟩
      obtain ⟨z, hz, rfl⟩ := hK
      exact e.map_target (hCe hz)

/-- **Finitely many disjoint Whitney moves.**  Bigon charts with pairwise disjoint domains give
one isotopy of `X`, the identity outside a compact subset of their union, after which `T` meets
`A` in the points of `T ∩ A` over no corner. -/
theorem exists_topologicalWhitneyMoves [T2Space X] {ι : Type*} (s : Finset ι)
    (e : ι → OpenPartialHomeomorph X Whitney.Space)
    (hd : (s : Set ι).PairwiseDisjoint fun i => (e i).source) {A T : Set X}
    (h : ∀ i ∈ s, IsBigonChart (e i) A T) :
    ∃ (H : ℝ → X ≃ₜ X) (K : Set X), Continuous (uncurry fun t x => H t x) ∧ (∀ x, H 0 x = x) ∧
      IsCompact K ∧ K ⊆ ⋃ i ∈ s, (e i).source ∧ (∀ t, ∀ x ∉ K, H t x = x) ∧
      H 1 '' T ∩ A = (T ∩ A) \ ⋃ i ∈ s, bigonCorners (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Homeomorph.refl X, ∅, continuous_snd, fun _ => rfl, isCompact_empty,
      empty_subset _, fun _ _ _ => rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨H, K, hH, hH0, hK, hKs, hHid, hHT⟩ :=
      ih (hd.subset (by simp)) fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hdis : Disjoint (e i).source K := by
      refine Set.disjoint_of_subset_right hKs (disjoint_iUnion₂_right.2 fun j hj => ?_)
      exact hd (by simp) (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    have hfix : ∀ t, ∀ x ∈ (e i).source, H t x = x := fun t x hx =>
      hHid t x (Set.disjoint_left.1 hdis hx)
    have hi' : IsBigonChart (e i) A (H 1 '' T) := by
      refine ⟨(h i (Finset.mem_insert_self i s)).bigon_subset,
        (h i (Finset.mem_insert_self i s)).image_bowl, ?_⟩
      rw [← (h i (Finset.mem_insert_self i s)).image_sheet]
      congr 1
      ext x
      refine and_congr_right fun hx => ⟨?_, fun hxT => ⟨x, hxT, hfix 1 x hx⟩⟩
      rintro ⟨y, hy, hyx⟩
      rwa [← (H 1).injective (hyx.trans (hfix 1 x hx).symm)]
    obtain ⟨G, L, hG, hG0, hL, hLi, hGid, hGT⟩ := exists_topologicalWhitneyMove hi'
    refine ⟨fun t => (H t).trans (G t), K ∪ L, hG.comp (continuous_fst.prodMk hH),
      fun x => (congrArg (G 0) (hH0 x)).trans (hG0 x), hK.union hL, ?_, fun t x hx => ?_, ?_⟩
    · rw [Finset.set_biUnion_insert]
      exact union_subset (hKs.trans subset_union_right) (hLi.trans subset_union_left)
    · rw [mem_union, not_or] at hx
      show G t (H t x) = x
      rw [hHid t x hx.1, hGid t x hx.2]
    · show (fun a => G 1 (H 1 a)) '' T ∩ A = _
      rw [← image_image, hGT, hHT, Finset.set_biUnion_insert, Set.sdiff_sdiff,
        union_comm]

end TopologicalFour
