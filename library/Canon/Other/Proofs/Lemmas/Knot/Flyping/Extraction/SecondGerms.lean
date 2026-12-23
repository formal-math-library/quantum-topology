import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.MovedGerms
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SecondMarks
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SecondStart

/-!
# The germs of the second reading

Cells whose white and black surfaces are two strips along the link of a layout move a little. The
white surface of the layout meets the moved cells in a ray into the white, respectively black,
cells at a node where that strip changes its side leaning to white, the other one doing nothing
or leaning to black, and in the link only where each change leans to black. At an upright shared
spoke at an over end it starts above.

## Main definitions

* `Canon.UnorientedDiagram.Layout.LeansTo`: a change of side on a level step with its lean.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.eventually_secondGerms`
* `Canon.UnorientedDiagram.Layout.IsValid.StripAlong.eventually_secondStart`
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset Canon Canon.Flyping TriangleSurface PLDisc Filter Function
open scoped Topology NNReal

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The spokes `S` of the nodes `p` lean to the white side for positive `σ` and to the black one
for negative `σ` around node `k`, which is inside a level step of an edge. -/
def LeansTo (σ : ℝ) (p S : ℤ → Space) (k : ℤ) : Prop :=
  ∃ K a, 0 < a ∧ a + 1 < P.routeLength (Frame.overSlot K) ∧
    p k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
      (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))) ∧
    ∀ j ∈ Set.Icc (k - 1) (k + 1),
      0 < σ * latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S j)

namespace IsValid.StripAlong

variable {P} {hP : P.IsValid} {h : D.IsAlternating} {hsph : (Frame.ofDiagram h).IsSpherical}
  {hred : (Frame.ofDiagram h).IsReduced} {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
  [NeZero N] {Z : Finset (ι × Fin N)} {p : ι → ℤ → Space} {S : Bool → ι → ℤ → Space}
  {C' : Type*} {F' : Frame C'} {B : FrameCells F' Space}

/-- One moved strip against the white surface of the layout. -/
private theorem eventually_whiteGerms {c : Bool} {T : Finset (Finset Space)}
    (hS : hP.StripAlong h hsph hred Z p S c T) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ (hP.layoutCells h hsph hred).linkSet, q v = v) →
      Set.InjOn q (vertices T : Set Space) → IsEmbedded (T.image (Finset.image q)) id →
      (∀ v ∈ vertices T, v ∉ (hP.layoutCells h hsph hred).linkSet → q v 2 ≠ 0) →
      let S₁ := hP.layoutCells h hsph hred
      let M := ⋃ t ∈ T.image (Finset.image q), convexHull ℝ (t : Set Space)
      let W := ⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)
      (∀ x ∈ S₁.linkSet, (∀ i k, Even k → S c i (k - 1) 2 * S c i (k + 1) 2 < 0 → p i k = x →
        P.LeansTo (-1) (p i) (S c i) k) → MeetsOnlyIn M W S₁.linkSet x) ∧
      ∀ i k, Even k → S c i (k - 1) 2 * S c i (k + 1) 2 < 0 → P.LeansTo 1 (p i) (S c i) k →
        ∃ side, MeetsInRay M W side S₁.linkSet (p i k) ∧ side ⊆ W := by
  filter_upwards [hS.eventually_germs] with q g hfix hinj hemb hav
  obtain ⟨hplain, hray, -⟩ := g hfix hinj hemb hav
  set S₁ := hP.layoutCells h hsph hred
  have hsub : ∀ y, y ∈ (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)) → y ∈ S₁.space :=
    fun y hy => by
      obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
      exact Set.mem_iUnion₂.2
        ⟨t, (S₁.mem_triangles t).2 (.inl (FrameCells.mem_whiteTriangles.1 ht)), hyt⟩
  refine ⟨fun x hx hlean => ?_, fun i k hk hch ⟨K, a, h1, h2, hy, hpos⟩ =>
    ⟨_, ((hray i k K a hk hch h1 h2 hy).1 fun j hj => by simpa using hpos j hj).mono
      (.of_forall hsub) (.of_forall fun _ => id), ?_⟩⟩
  · by_cases hc : ∃ i k, Even k ∧ S c i (k - 1) 2 * S c i (k + 1) 2 < 0 ∧ p i k = x
    · obtain ⟨i, k, hk, hch, rfl⟩ := hc
      obtain ⟨K, a, h1, h2, hy, hneg⟩ := hlean i k hk hch rfl
      exact ((hray i k K a hk hch h1 h2 hy).2 fun j hj => by simpa using hneg j hj).2
    · exact (hplain x hx fun i k hk hch e => hc ⟨i, k, hk, hch, e⟩).mono (.of_forall hsub)
  · exact Set.iUnion₂_subset fun t ht => Set.subset_biUnion_of_mem
      (u := fun t : Finset Space => convexHull ℝ (t : Set Space))
      (FrameCells.mem_whiteTriangles.2 ⟨_, ht⟩)

/-- **The germs of the second reading.** -/
theorem eventually_secondGerms (hw : hP.StripAlong h hsph hred Z p S true B.whiteTriangles)
    (hb : hP.StripAlong h hsph hred Z p S false B.mirror.whiteTriangles)
    {A : FrameCells (Frame.ofDiagram h) Space} (hA : (hP.layoutCells h hsph hred).IsImage id A) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ A.linkSet, q v = v) →
      Set.InjOn q (vertices B.triangles : Set Space) →
      (∀ v ∈ vertices B.triangles, v ∉ A.linkSet → q v 2 ≠ 0) →
      ∀ B' : FrameCells F' Space, (∀ k, B'.white k = (B.white k).image (Finset.image q)) →
        (∀ k, B'.black k = (B.black k).image (Finset.image q)) →
        let W := ⋃ t ∈ A.whiteTriangles, convexHull ℝ (t : Set Space)
        let change := fun c i k => Even k ∧ S c i (k - 1) 2 * S c i (k + 1) 2 < 0
        (∀ x ∈ A.linkSet,
          (∀ c i k, change c i k → p i k = x → P.LeansTo (-1) (p i) (S c i) k) →
          MeetsOnlyIn W B'.space A.linkSet x) ∧
        ∀ c i k, change c i k → P.LeansTo 1 (p i) (S c i) k →
          (∀ i' k', change (!c) i' k' → p i' k' = p i k →
            P.LeansTo (-1) (p i') (S (!c) i') k') →
          MeetsInRay W B'.space (if c then ⋃ t ∈ B'.whiteTriangles, convexHull ℝ (t : Set Space)
            else {y | ∃ l, ∃ t ∈ B'.black l, y ∈ convexHull ℝ (t : Set Space)})
            A.linkSet (p i k) := by
  classical
  set S₁ := hP.layoutCells h hsph hred
  have hlink : A.linkSet = S₁.linkSet := by rw [hA.linkSet_eq, Set.image_id]
  have hW : (⋃ t ∈ A.whiteTriangles, convexHull ℝ (t : Set Space)) =
      ⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space) := by
    have key : ∀ X : FrameCells (Frame.ofDiagram h) Space,
        (⋃ t ∈ X.whiteTriangles, convexHull ℝ (t : Set Space)) =
          ⋃ k, ⋃ t ∈ X.white k, convexHull ℝ (t : Set Space) := fun X => by
      ext y
      simp only [Set.mem_iUnion, FrameCells.mem_whiteTriangles, exists_prop]
      exact ⟨fun ⟨t, ⟨l, ht⟩, hy⟩ => ⟨l, t, ht, hy⟩, fun ⟨l, t, ht, hy⟩ => ⟨t, ⟨l, ht⟩, hy⟩⟩
    simp only [key, hA.white_space, Set.image_id]
  have hBt : ∀ {t}, t ∈ B.whiteTriangles → t ∈ B.triangles := fun ht =>
    (B.mem_triangles _).2 (.inl (FrameCells.mem_whiteTriangles.1 ht))
  have hBt' : ∀ {t}, t ∈ B.mirror.whiteTriangles → t ∈ B.triangles := fun ht =>
    (B.mem_triangles _).2 (.inr (FrameCells.mem_whiteTriangles.1 ht))
  filter_upwards [eventually_whiteGerms hw, eventually_whiteGerms hb] with q gw gb hfix hinj hav B'
    hwhite
    hblack
  simp only [hlink, hW] at hfix hav ⊢
  have hv : ∀ {T : Finset (Finset Space)}, (∀ {t}, t ∈ T → t ∈ B.triangles) →
      (vertices T : Set Space) ⊆ (vertices B.triangles : Set Space) := fun hT v hv => by
    obtain ⟨t, ht, hvt⟩ := TriangleSurface.mem_vertices.1 hv
    exact TriangleSurface.mem_vertices.2 ⟨t, hT ht, hvt⟩
  have ew : B'.whiteTriangles = B.whiteTriangles.image (Finset.image q) := by
    ext t
    simp only [FrameCells.mem_whiteTriangles, hwhite, Finset.mem_image]
    exact ⟨fun ⟨l, s, hs, e⟩ => ⟨s, ⟨l, hs⟩, e⟩, fun ⟨s, ⟨l, hs⟩, e⟩ => ⟨l, s, hs, e⟩⟩
  have eb : B'.mirror.whiteTriangles = B.mirror.whiteTriangles.image (Finset.image q) := by
    ext t
    simp only [FrameCells.mem_whiteTriangles, Finset.mem_image]
    constructor
    · rintro ⟨l, ht⟩
      rw [show B'.mirror.white l = B'.black l from rfl, hblack, Finset.mem_image] at ht
      obtain ⟨s, hs, e⟩ := ht
      exact ⟨s, ⟨l, hs⟩, e⟩
    · rintro ⟨s, ⟨l, hs⟩, e⟩
      refine ⟨l, ?_⟩
      rw [show B'.mirror.white l = B'.black l from rfl, hblack, Finset.mem_image]
      exact ⟨s, hs, e⟩
  let M : Bool → Set Space := fun c =>
    if c then ⋃ t ∈ B'.whiteTriangles, convexHull ℝ (t : Set Space)
    else {y | ∃ l, ∃ t ∈ B'.black l, y ∈ convexHull ℝ (t : Set Space)}
  have hMf : M false = ⋃ t ∈ B.mirror.whiteTriangles.image (Finset.image q),
      convexHull ℝ (t : Set Space) := by
    rw [← eb]
    ext y
    simp only [M, Bool.false_eq_true, if_false, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      FrameCells.mem_whiteTriangles]
    exact ⟨fun ⟨l, t, ht, hy⟩ => ⟨t, ⟨l, ht⟩, hy⟩, fun ⟨t, ⟨l, ht⟩, hy⟩ => ⟨l, t, ht, hy⟩⟩
  have germs : ∀ c, (∀ x ∈ S₁.linkSet,
      (∀ i k, Even k → S c i (k - 1) 2 * S c i (k + 1) 2 < 0 → p i k = x →
        P.LeansTo (-1) (p i) (S c i) k) →
      MeetsOnlyIn (M c) (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)) S₁.linkSet x) ∧
      ∀ i k, Even k → S c i (k - 1) 2 * S c i (k + 1) 2 < 0 → P.LeansTo 1 (p i) (S c i) k →
        ∃ side, MeetsInRay (M c) (⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space)) side
          S₁.linkSet (p i k) ∧
          side ⊆ ⋃ t ∈ S₁.whiteTriangles, convexHull ℝ (t : Set Space) := by
    intro c
    cases c
    · rw [hMf]
      exact gb hfix (hinj.mono (hv hBt')) (eb ▸ B'.mirror.isEmbedded_whiteTriangles)
        fun v hv' hvl => hav v (hv hBt' hv') hvl
    · simp only [M, if_true, ew]
      exact gw hfix (hinj.mono (hv hBt)) (ew ▸ B'.isEmbedded_whiteTriangles)
        fun v hv' hvl => hav v (hv hBt hv') hvl
  refine ⟨fun x hx hlean => B'.meetsOnlyIn_space
    ((germs true).1 x hx fun i k hk hch => hlean true i k ⟨hk, hch⟩)
    ((germs false).1 x hx fun i k hk hch => hlean false i k ⟨hk, hch⟩),
    fun c i k ⟨hk, hch⟩ hlean hother => ?_⟩
  obtain ⟨side, hray, hside⟩ := (germs c).2 i k hk hch hlean
  have hx : p i k ∈ S₁.linkSet := (hw.core _).2 ⟨i, k, left_mem_segment ℝ _ _⟩
  have hplain := (germs (!c)).1 _ hx fun i' k' hk' hch' => hother i' k' ⟨hk', hch'⟩
  cases c
  · exact B'.meetsInRay_space_black hray (.of_forall fun _ hy => hside hy) hplain
  · exact B'.meetsInRay_space_white hray (.of_forall fun _ hy => hside hy) hplain

/-- **The start of the second reading** at a visit with a shared upright spoke. -/
theorem eventually_secondStart (hw : hP.StripAlong h hsph hred Z p S true B.whiteTriangles)
    (hb : hP.StripAlong h hsph hred Z p S false B.mirror.whiteTriangles) (hred' : F'.IsReduced)
    (hlink : B.linkSet = (hP.layoutCells h hsph hred).linkSet)
    {A : FrameCells (Frame.ofDiagram h) Space} (hA : (hP.layoutCells h hsph hred).IsImage id A)
    (e : C' × Bool) (i : ι) {k : ℤ} (hk : Even k) (hx : B.axis e.1 0 = p i k)
    (K : Fin D.numCrossings × Bool) {a : ℕ} (h1 : 0 < a)
    (h2 : a + 1 < P.routeLength (Frame.overSlot K))
    (hy : p i k ∈ openSegment ℝ (P.spotPoint (P.routeSpot (Frame.overSlot K) a))
      (P.spotPoint (P.routeSpot (Frame.overSlot K) (a + 1))))
    (hup : ∀ c, ∀ j ∈ Set.Icc (k - 1) (k + 1), 0 < S c i j 2) (hshared : S false i k = S true i k)
    (hvert : ∀ d, ∀ j ∈ Set.Icc (k - 1) (k + 1), latticeCoord 0 d (S true i j) = 0)
    (hcross : latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S false i (k - 1)) *
      latticeCoord 0 (P.routeStep (Frame.overSlot K) a + 1) (S false i (k + 1)) < 0) :
    ∀ᶠ q : Space → Space in 𝓝 id, (∀ v ∈ A.linkSet, q v = v) →
      Set.InjOn q (vertices B.triangles : Set Space) →
      ∀ B' : FrameCells F' Space, (∀ l, B'.white l = (B.white l).image (Finset.image q)) →
        (∀ l, B'.black l = (B.black l).image (Finset.image q)) →
        ∀ (G : Space ≃ₜ Space) (ε : ℝ≥0), B.IsImage G B' → Set.EqOn G id B.linkSet →
          LipschitzWith ε (fun X => G X - X) → (ε : ℝ) < 1 / 2 →
          ∀ᶠ z in 𝓝 (B'.link e 0),
            z ∈ (⋃ t ∈ A.whiteTriangles, convexHull ℝ (t : Set Space)) →
              z ∉ B'.space → B'.parity z = 0 := by
  classical
  obtain ⟨G₀, hG₀⟩ := exists_cornerGerm hw hb i hk _ h1 h2 hy hup hshared hvert hcross
  set S₁ := hP.layoutCells h hsph hred
  have hA' : A.linkSet = S₁.linkSet := by rw [hA.linkSet_eq, Set.image_id]
  obtain ⟨α, β, hα, hβ, hab, hpk⟩ := id hy
  obtain rfl : α = 1 - β := by linarith
  have hflat : ∀ᶠ X in 𝓝 (p i k), X ∈ S₁.space → X 2 = 0 :=
    hpk ▸ (hP.eventually_flat_step h hsph hred K h1 h2 ⟨hβ, by linarith⟩).mono
      fun X hX hXS => hX.1.1 (by simpa [FrameCells.space] using hXS)
  filter_upwards [hw.eventually_upright i k _ h1 h2 hy (hup true),
    hb.eventually_upright i k _ h1 h2 hy (hup false)] with q uw ub hfix hinj B' hwhite hblack G ε
      himg hfixG hlip hε
  rw [hA'] at hfix
  have ew : B'.whiteTriangles = B.whiteTriangles.image (Finset.image q) := by
    ext t
    simp only [FrameCells.mem_whiteTriangles, hwhite, Finset.mem_image]
    exact ⟨fun ⟨l, s, hs, g⟩ => ⟨s, ⟨l, hs⟩, g⟩, fun ⟨s, ⟨l, hs⟩, g⟩ => ⟨l, s, hs, g⟩⟩
  have eb : B'.mirror.whiteTriangles = B.mirror.whiteTriangles.image (Finset.image q) := by
    ext t
    simp only [FrameCells.mem_whiteTriangles, Finset.mem_image,
      show ∀ (X : FrameCells F' Space) l, X.mirror.white l = X.black l from fun _ _ => rfl, hblack]
    exact ⟨fun ⟨l, s, hs, g⟩ => ⟨s, ⟨l, hs⟩, g⟩, fun ⟨s, ⟨l, hs⟩, g⟩ => ⟨l, s, hs, g⟩⟩
  have hw' := uw hfix (hinj.mono fun v hv => ?_) (ew ▸ B'.isEmbedded_whiteTriangles)
  rotate_left
  · obtain ⟨t, ht, hvt⟩ := TriangleSurface.mem_vertices.1 hv
    exact TriangleSurface.mem_vertices.2
      ⟨t, (B.mem_triangles t).2 (.inl (FrameCells.mem_whiteTriangles.1 ht)), hvt⟩
  have hb' := ub hfix (hinj.mono fun v hv => ?_) (eb ▸ B'.mirror.isEmbedded_whiteTriangles)
  rotate_left
  · obtain ⟨t, ht, hvt⟩ := TriangleSurface.mem_vertices.1 hv
    exact TriangleSurface.mem_vertices.2
      ⟨t, (B.mem_triangles t).2 (.inr (FrameCells.mem_whiteTriangles.1 ht)), hvt⟩
  rw [← ew] at hw'
  rw [← eb] at hb'
  have hfree : MeetsOnlyIn B'.space {X | X 2 ≤ 0} B.linkSet (p i k) := by
    rw [hlink]
    filter_upwards [hw', hb'] with X g₁ g₂ hX hX0
    obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hX
    rcases (B'.mem_triangles t).1 ht with h' | ⟨l, h'⟩
    · exact g₁ (Set.mem_biUnion (FrameCells.mem_whiteTriangles.2 h') hXt) hX0
    · exact g₂ (Set.mem_biUnion (FrameCells.mem_whiteTriangles.2 ⟨l, h'⟩) hXt) hX0
  have hnorm : ‖(heightForm 1).contLinear‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => by
      simpa [contLinear_heightForm] using PiLp.norm_apply_le X 2
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : B.CornerGerm (B.axis e.1 0), Γ.height = heightForm 1 := by
    rw [hx]
    exact ⟨G₀, hG₀⟩
  refine himg.eventually_parity_start hfixG hlip hred' e Γ
    (w := EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)) ?_ ?_ ?_ ?_
  · rw [hΓ, PiLp.norm_single, norm_neg, norm_one, mul_one, contLinear_heightForm]
    simp only [PiLp.single_apply, if_true, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hnorm ε.coe_nonneg, ε.coe_nonneg]
  · rw [hΓ, hx, hlink]
    exact hflat.mono fun X hX hXl => by simpa using hX (S₁.linkSet_subset_space hXl)
  · rw [hΓ, hx]
    simpa using hfree
  · rw [hΓ, hx]
    filter_upwards [hflat] with X hX hXW
    obtain ⟨t, ht, hXt⟩ := Set.mem_iUnion₂.1 hXW
    obtain ⟨l, hl⟩ := FrameCells.mem_whiteTriangles.1 ht
    have hmem : X ∈ ⋃ t ∈ S₁.white l, convexHull ℝ (t : Set Space) := by
      have := (hA.white_space l).subset (Set.mem_biUnion hl hXt)
      rwa [Set.image_id] at this
    obtain ⟨s, hs, hXs⟩ := Set.mem_iUnion₂.1 hmem
    simpa using (hX (Set.mem_iUnion₂.2 ⟨s, (S₁.mem_triangles s).2 (.inl ⟨l, hs⟩), hXs⟩)).le

end IsValid.StripAlong

end Canon.UnorientedDiagram.Layout
