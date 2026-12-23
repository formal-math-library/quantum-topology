import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripAlong

/-!
# The germs of a moved strip along the link of a layout

A surface that is a strip along the link of a layout and moves a little meets the cells near each
point of the link in the link only, but at the changes of side on level steps, where it meets
them in one ray, which starts in the white or the black face on the side to which the spokes lean.
Above the crossings the parity off the cells vanishes on it.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.eventually_germs`
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout.IsValid.StripAlong

open Finset Canon Canon.Flyping TriangleSurface PLDisc Filter Function
open scoped Topology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid} {h : D.IsAlternating}
  {hsph : (Frame.ofDiagram h).IsSpherical} {hred : (Frame.ofDiagram h).IsReduced}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] {Z : Finset (ι × Fin N)}
  {p : ι → ℤ → Space} {S : Bool → ι → ℤ → Space} {c : Bool} {T : Finset (Finset Space)}
  (hS : hP.StripAlong h hsph hred Z p S c T)
include hS

/-- **The germs of the moved strip.** After a small motion that fixes the link and puts no other
vertex in the level, the surface meets the cells at the nodes where the heights of the spokes
change sign on a level step in a ray into the face to which they lean, elsewhere along the link in
the link only, and next to the over ends the parity off the cells vanishes on it. -/
theorem eventually_germs :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      (∀ v ∈ vertices T, v ∉ (hP.layoutCells h hsph hred).linkSet → q v 2 ≠ 0) →
      let S₁ := hP.layoutCells h hsph hred
      let M := ⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)
      (∀ x ∈ S₁.linkSet, (∀ i k, Even k → S c i (k - 1) 2 * S c i (k + 1) 2 < 0 → p i k ≠ x) →
        MeetsOnlyIn M S₁.space S₁.linkSet x) ∧
      (∀ i k K a, Even k → S c i (k - 1) 2 * S c i (k + 1) 2 < 0 → 0 < a →
        a + 1 < P.routeLength (Frame.overSlot K) →
        p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
          (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) →
        ((∀ j ∈ Set.Icc (k - 1) (k + 1),
            0 < latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S c i j)) →
          MeetsInRay M S₁.space
            (⋃ t ∈ S₁.white ((Frame.ofDiagram h).under K), convexHull ℝ (t : Set Space))
            S₁.linkSet (p i k)) ∧
        ((∀ j ∈ Set.Icc (k - 1) (k + 1),
            latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S c i j) < 0) →
          MeetsInRay M S₁.space (⋃ t ∈ S₁.black K, convexHull ℝ (t : Set Space))
            S₁.linkSet (p i k) ∧
          MeetsOnlyIn M (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space))
            S₁.linkSet (p i k))) ∧
      ∀ d, ∀ᶠ y in 𝓝 (P.spotPoint (.over d)), y ∈ M → y ∉ S₁.space → S₁.parity y = 0 := by
  classical
  set S₁ := hP.layoutCells h hsph hred
  have hsp : ∀ X, X ∈ S₁.space ↔ ∃ t ∈ S₁.triangles, X ∈ convexHull ℝ (t : Set Space) :=
    fun X => by simp [FrameCells.space]
  -- everywhere but at the changes
  let Q : Set Space :=
    {x | ∃ i k, Even k ∧ S c i (k - 1) 2 * S c i (k + 1) 2 < 0 ∧ p i k = x}
  have hplain := eventually_forall_meetsOnlyIn (P := S₁.linkSet) (W := S₁.space) (Q := Q)
    hS.embedded (fun t ht r hr => hS.full ht hr) hS.full_vertices hS.boundary_space
    (by rintro _ ⟨i, k, -, -, rfl⟩; exact hS.mem_vertices i k)
    fun x hx hxQ => by
      by_cases hn : ∃ i k, p i k = x
      · obtain ⟨i, k, rfl⟩ := hn
        exact .inl ⟨hS.mem_vertices i k,
          hS.eventually_node i k fun hk hch => hxQ ⟨i, k, hk, hch, rfl⟩⟩
      · exact .inr (hS.exists_piece hx fun i k e => hn ⟨i, k, e⟩)
  -- the changes
  let LeansTo : ℝ → ι → ℤ → Fin D.numCrossings × Bool → ℕ → Prop := fun e i k K a =>
    Even k ∧ S c i (k - 1) 2 * S c i (k + 1) 2 < 0 ∧ 0 < a ∧
      a + 1 < P.routeLength (Frame.overSlot K) ∧
      p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
        (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) ∧
      ∀ j ∈ Set.Icc (k - 1) (k + 1),
        0 < e * latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S c i j)
  have hray : ∀ v ∈ vertices T, ∀ K : Fin D.numCrossings × Bool,
      ∀ a ∈ Finset.range (P.routeLength (Frame.overSlot K)),
      ∀ᶠ q : Space → Space in 𝓝 id, (∀ u ∈ S₁.linkSet, q u = u) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      (∀ u ∈ vertices T, u ∉ S₁.linkSet → q u 2 ≠ 0) →
      ((∃ i k, LeansTo 1 i k K a ∧ p i k = v) →
        MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) S₁.space
          (⋃ t ∈ S₁.white ((Frame.ofDiagram h).under K), convexHull ℝ (t : Set Space))
          S₁.linkSet v) ∧
      ((∃ i k, LeansTo (-1) i k K a ∧ p i k = v) →
        MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) S₁.space
          (⋃ t ∈ S₁.black K, convexHull ℝ (t : Set Space)) S₁.linkSet v ∧
        MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
          (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)) S₁.linkSet v) := by
    intro v _ K a ha
    have hlt := Finset.mem_range.1 ha
    obtain ⟨L, hL, hL'⟩ := exists_latticeForm (P.routePoint (Frame.overSlot K) a)
      (P.routeStep (Frame.overSlot K) a + 1)
    have key : ∀ e : ℝ, (∃ i k, LeansTo e i k K a ∧ p i k = v) →
        (∀ᶠ q : Space → Space in 𝓝 id, (∀ u ∈ S₁.linkSet, q u = u) →
          Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
          (∀ u ∈ vertices T, u ∉ S₁.linkSet → q u 2 ≠ 0) →
          MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
            {X | X 2 = 0} {X | X 2 = 0 ∧ 0 < e * L X} S₁.linkSet v) ∧
        0 < a ∧ a + 1 < P.routeLength (Frame.overSlot K) ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1,
          v = (1 - r) • P.spotPoint (P.routeSpot (Frame.overSlot K) a) +
            r • P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1)) := by
      rintro e ⟨i, k, ⟨hk, hch, h1, h2, hy, hpos⟩, rfl⟩
      obtain ⟨a0, a1, a2⟩ := coord_routeSpot (P := P) h1 hlt
      obtain ⟨b0, b1, b2⟩ := coord_routeSpot (P := P) (show 0 < a + 1 by omega) h2
      rw [routePoint_succ hlt] at b0 b1
      have hL0 : L (P.spotPoint (P.routeSpot (Frame.overSlot K) a)) = 0 := by
        rw [hL]
        exact (latticeCoord_of_step (l := 0) (by simp [a0]) (by simp [a1])).2
      have hL1 : L (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) = 0 := by
        rw [hL]
        exact (latticeCoord_of_step (l := 1) (by simp [b0]) (by simp [b1])).2
      refine ⟨(hS.eventually_change i hk hch (l := e • L) hy (hP.spotPoint_succ_ne hlt)
        (hP.segment_subset_linkSet h hsph hred hlt) a2 b2 (by simp [hL0]) (by simp [hL1])
        fun j hj => ?_).mono fun q hq u w x y => by simpa using hq u w x y, h1, h2, ?_⟩
      · simpa [hL'] using hpos j hj
      · obtain ⟨α, β, hα, hβ, hab, hv⟩ := hy
        obtain rfl : α = 1 - β := by linarith
        exact ⟨β, ⟨hβ, by linarith⟩, hv.symm⟩
    have plus : ∀ᶠ q : Space → Space in 𝓝 id, (∀ u ∈ S₁.linkSet, q u = u) →
        Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
        (∀ u ∈ vertices T, u ∉ S₁.linkSet → q u 2 ≠ 0) → (∃ i k, LeansTo 1 i k K a ∧ p i k = v) →
        MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) S₁.space
          (⋃ t ∈ S₁.white ((Frame.ofDiagram h).under K), convexHull ℝ (t : Set Space))
          S₁.linkSet v := by
      by_cases hex : ∃ i k, LeansTo 1 i k K a ∧ p i k = v
      · obtain ⟨hev, h1, h2, r, hr, hv⟩ := key 1 hex
        have hf := hv ▸ hP.eventually_flat_step h hsph hred K h1 h2 hr
        refine hev.mono fun q hq u w x y _ => (hq u w x y).mono
          (hf.mono fun X hX hXS => hX.1.1 ((hsp X).1 hXS)) (hf.mono fun X hX hXs => ?_)
        obtain ⟨t, ht, hXt⟩ := hX.2.1 hXs.1 (by linarith [hXs.2, hL X])
        exact Set.mem_biUnion ht hXt
      · exact .of_forall fun q _ _ _ _ he => absurd he hex
    have minus : ∀ᶠ q : Space → Space in 𝓝 id, (∀ u ∈ S₁.linkSet, q u = u) →
        Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
        (∀ u ∈ vertices T, u ∉ S₁.linkSet → q u 2 ≠ 0) →
        (∃ i k, LeansTo (-1) i k K a ∧ p i k = v) →
        MeetsInRay (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) S₁.space
          (⋃ t ∈ S₁.black K, convexHull ℝ (t : Set Space)) S₁.linkSet v ∧
        MeetsOnlyIn (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space))
          (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)) S₁.linkSet v := by
      by_cases hex : ∃ i k, LeansTo (-1) i k K a ∧ p i k = v
      · obtain ⟨hev, h1, h2, r, hr, hv⟩ := key (-1) hex
        have hf := hv ▸ hP.eventually_flat_step h hsph hred K h1 h2 hr
        have hw := hv ▸ hP.eventually_notMem_white h hsph hred K h1 h2 hr
        have hvL : v ∈ S₁.linkSet := hv ▸
          hP.segment_subset_linkSet h hsph hred (show a < _ by omega)
            ⟨1 - r, r, by linarith [hr.2], hr.1.le, by ring, rfl⟩
        have hsw : ∀ X, X ∈ (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)) →
            X ∈ S₁.space := fun X hX => by
          obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hX
          exact (hsp X).2
            ⟨t, (S₁.mem_triangles t).2 (.inl (FrameCells.mem_whiteTriangles.1 ht)), hXt⟩
        refine hev.mono fun q hq u w x y _ => ⟨(hq u w x y).mono
          (hf.mono fun X hX hXS => hX.1.1 ((hsp X).1 hXS)) (hf.mono fun X hX hXs => ?_),
          ((hq u w x y).mono (hf.mono fun X hX hXS => hX.1.1 ((hsp X).1 (hsw X hXS)))
            (.of_forall fun _ g => g)).meetsOnlyIn hvL (hw.mono fun X hX hXs =>
              hX hXs.1 (by linarith [hXs.2, hL X]))⟩
        obtain ⟨t, ht, hXt⟩ := hX.2.2 hXs.1 (by linarith [hXs.2, hL X])
        exact Set.mem_biUnion ht hXt
      · exact .of_forall fun q _ _ _ _ he => absurd he hex
    filter_upwards [plus, minus] with q g g' u w x y using ⟨g u w x y, g' u w x y⟩
  -- above the crossings
  have hover : ∀ d, ∀ᶠ q : Space → Space in 𝓝 id, (∀ u ∈ S₁.linkSet, q u = u) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      ∀ᶠ y in 𝓝 (P.spotPoint (.over d)),
        y ∈ (⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)) →
        y ∉ S₁.space → S₁.parity y = 0 := by
    intro d
    have he : endSpot ((d, 3) : Fin D.numCrossings × Fin 4) = .over d := by simp [endSpot]
    have hσ : upperSign ((d, 3) : Fin D.numCrossings × Fin 4) = 1 := by simp [upperSign]
    have hmem : P.spotPoint (.over d) ∈ S₁.linkSet := by
      have := hP.segment_subset_linkSet h hsph hred (x := ((d, 3) : Fin D.numCrossings × Fin 4))
        (a := 0) (by have := hP.two_lt_routeLength (d, 3); omega) (left_mem_segment ℝ _ _)
      rwa [show P.routeSpot (d, 3) 0 = endSpot (d, 3) from if_pos rfl, he] at this
    -- the point is a node
    obtain ⟨i, k, hk⟩ : ∃ i k, p i k = P.spotPoint (.over d) := by
      by_contra hn
      obtain ⟨i, k, hk⟩ := (hS.core _).1 hmem
      have hxo := mem_openSegment_of_ne_left_right (fun e => hn ⟨i, k, e⟩)
        (fun e => hn ⟨i, k + 1, e⟩) hk
      have hne : p i k ≠ p i (k + 1) := fun e => by
        rw [← e, openSegment_same] at hxo
        exact hn ⟨i, k, hxo.symm⟩
      have htop : P.spotPoint (.over d) 2 = 1 := by simp [spotPoint, spacePoint]
      rcases hS.exists_step i k with ⟨y, hsub⟩ | ⟨y, b, hb1, hb2, hsub⟩
      · obtain ⟨α, β, hα, hβ, hab, e⟩ := mem_openSegment_of_segment_subset hsub hne hxo
        obtain rfl : α = 1 - β := by linarith
        have h2 := (hP.coord_arm y β).2.2
        rw [e, htop] at h2
        have : upperSign y ≤ 1 := by unfold upperSign; split_ifs <;> norm_num
        nlinarith
      · obtain ⟨α, β, -, -, -, e⟩ := mem_openSegment_of_segment_subset hsub hne hxo
        have h0 := congrArg (fun X : Space => X 2) e
        obtain ⟨-, -, a2⟩ := coord_routeSpot (P := P) hb1 (show b < P.routeLength y by omega)
        obtain ⟨-, -, b2⟩ := coord_routeSpot (P := P) (show 0 < b + 1 by omega) hb2
        simp [a2, b2, htop] at h0
    refine (hS.eventually_visit i k (d, 3) (by rw [hk, he])).mono fun q hq u w x => ?_
    have hlink : ∀ᶠ y in 𝓝 (P.spotPoint (.over d)), y ∈ S₁.linkSet → y ∈ S₁.space :=
      .of_forall fun y hy => S₁.linkSet_subset_space hy
    have hm := hq u w x
    rw [MeetsOnlyIn, hk] at hm
    filter_upwards [hm, hlink, hP.eventually_parity_over h hsph hred d] with y hy hy' hpar hM hns
    refine hpar (not_le.1 fun hle => hns (hy' (hy hM ?_)))
    have hab := (abs_coord_add (P := P) d (P.armDirection (d, 3)) y).1
    have h0 := abs_nonneg (P.crossCoord d (P.armDirection (d, 3) + 1) y)
    have h1 := le_abs_self (P.crossCoord d (P.armDirection (d, 3)) y)
    have h2 := neg_le_abs (P.crossCoord d (P.armDirection (d, 3)) y)
    change P.armForm (d, 3) y ≤ 0 ∧ P.armForm (D.opposite (d, 3)) y ≤ 0
    rw [armForm_apply, armForm_apply, crossCoord_opposite, upperSign_opposite, hσ]
    constructor <;> linarith
  filter_upwards [hplain,
    (vertices T).eventually_all.2 fun v hv => eventually_all.2 fun K =>
      (Finset.range (P.routeLength (Frame.overSlot K))).eventually_all.2 (hray v hv K),
    eventually_all.2 hover] with q hq hqr hqo hfix hinj hemb hav
  refine ⟨fun x hx hx' => hq hfix hinj hemb x hx fun ⟨i, k, hk, hch, e⟩ => hx' i k hk hch e,
    fun i k K a hk hch h1 h2 hy => ?_, fun d => hqo d hfix hinj hemb⟩
  have := hqr (p i k) (hS.mem_vertices i k) K a (Finset.mem_range.2 (by omega)) hfix hinj hemb hav
  exact ⟨fun hpos => this.1 ⟨i, k, ⟨hk, hch, h1, h2, hy, fun j hj => by
      simpa using hpos j hj⟩, rfl⟩,
    fun hneg => this.2 ⟨i, k, ⟨hk, hch, h1, h2, hy, fun j hj => by
      simpa using hneg j hj⟩, rfl⟩⟩

end Canon.UnorientedDiagram.Layout.IsValid.StripAlong
