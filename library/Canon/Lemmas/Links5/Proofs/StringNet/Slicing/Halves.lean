/-
The two halves of a sliced picture.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.SlicePlaces

/-!
# The two halves of a sliced picture

Where a graph is a sliced picture, its part in the lower half of the square is the lowest slice, and
its part in the upper half is the picture without this slice.

## Main definitions and results

* `Links5.StringNet.IsBelow`: the pieces of the lowest slice.
* `Links5.StringNet.IsBelow.isMadeOf`: the lower half.
* `Links5.StringNet.IsBelow.presents`: the upper half.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet (SlicedNet)
open Canon.StringNet.SlicedNet (Segment endSegment abscissa middlePoint)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L L₀ : List (C × Bool)}

/-- The picture `N` is `N₀` with one more slice, which consists of the pieces at the legs `𝓛` when
the lower half of the square is stretched to the whole square. -/
structure IsBelow (N : SlicedNet C L) (N₀ : SlicedNet C L₀) (𝓛 : List (Leg C × ℂ)) : Prop where
  /-- The legs are on the sides. -/
  isDrawing : IsDrawing 𝓛
  /-- The pieces. -/
  segments : ∀ s, s ∈ N.segments ↔ (∃ s₀ ∈ N₀.segments, s = s₀.squeeze) ∨
    ∃ x ∈ 𝓛, s = endSegment (half x.2) (half x.1.point) x.1.colour
  /-- The legs above are the ends of `N₀`. -/
  top : ∀ z : ℂ, ((∃ x ∈ 𝓛, x.1.point = z) ∧ z.im = 1) ↔
    ∃ i < L₀.length, z = ⟨abscissa L₀.length i, 1⟩
  /-- The vertices above. -/
  vertices : ∀ w₀ ∈ N₀.vertices, w₀.squeeze ∈ N.vertices
  /-- Other vertices are in the lower half. -/
  mem_vertices : ∀ w ∈ N.vertices, (∃ w₀ ∈ N₀.vertices, w = w₀.squeeze) ∨
    ∃ p ∈ openUnitSquare, w.point = half p

variable {S : Type s} [TopologicalSpace S] {G : GraphData C S} {g : ℂ → S} {N : SlicedNet C L}
  {N₀ : SlicedNet C L₀} {𝓛 : List (Leg C × ℂ)}

omit [TopologicalSpace S] in
/-- A picture reaches the bottom of the square at its ends only. -/
theorem exists_eq_bottomPoint (N : SlicedNet C L) {s : Segment C} (hs : s ∈ N.segments) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h0 : (s.path u).im = 0) :
    ∃ i < L.length, s.path u = SlicedNet.bottomPoint L.length i := by
  obtain ⟨top, htop, -, hseg, -⟩ := Collar.exists_bottom N
  rcases hseg s hs with h | ⟨i, rfl⟩
  · have := convex_Ici (1 / 4 : ℝ) h.1.2.1 h.2.2.1 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
    simp [Segment.path] at h0 this
    linarith
  · rw [endSegment_path] at h0 ⊢
    set r := cond (L.get i).2 u (1 - u)
    have hr : r = 1 := by
      have h : (1 - r) * (top i).im = 0 := by simpa [SlicedNet.bottomPoint] using h0
      exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
        ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (htop i i.2).2.1).ne')).symm
    exact ⟨i, i.2, by rw [hr]; simp⟩

omit [TopologicalSpace S] in
/-- The ends of a picture are ends of pieces. -/
theorem exists_path_eq_bottomPoint (N : SlicedNet C L) {i : ℕ} (hi : i < L.length) :
    ∃ s ∈ N.segments, ∃ u ∈ Icc (0 : ℝ) 1, s.path u = SlicedNet.bottomPoint L.length i := by
  obtain ⟨top, -, hbot, -, -⟩ := Collar.exists_bottom N
  refine ⟨_, hbot ⟨i, hi⟩, cond (L.get ⟨i, hi⟩).2 1 0, by cases (L.get ⟨i, hi⟩).2 <;> simp, ?_⟩
  rw [endSegment_path]
  cases (L.get ⟨i, hi⟩).2 <;> simp

/-- **The lower half of a picture consists of the pieces of the lowest slice.** -/
theorem IsBelow.isMadeOf (H : IsBelow N N₀ 𝓛) (hg : InjOn g unitSquare)
    (hp : (topData G).Presents g N) : IsMadeOf G (g ∘ half) (𝓛.map legPiece) := by
  constructor
  · intro s hs t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    have hsq := H.isDrawing.mem_unitSquare hx
    exact endSegment_path_mem hsq.2 hsq.1 _ ht
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    obtain ⟨e, φ, hc, hm, hcon, hI, he⟩ := hp.segment _ ((H.segments _).2 (.inr ⟨x, hx, rfl⟩))
    refine ⟨e, φ, ?_, hm, hcon, hI, fun t ht =>
      (he t ht).trans (congrArg g (half_path _ _ _ _).symm)⟩
    rw [← hc]
    obtain ⟨⟨q, X, _ | _⟩, p⟩ := x <;> rfl
  · rintro e t ht ⟨z, hz, hze⟩
    obtain ⟨s, hs, u, hu, hue⟩ := hp.edge_mem e t ht ⟨half z, half_mem hz, hze⟩
    have hsu := path_mem N hs hu
    have hzs : half z = s.path u := hg (half_mem hz) ⟨Ioo_subset_Icc_self hsu.1,
      Ico_subset_Icc_self hsu.2⟩ (hze.trans hue)
    suffices key : ∃ x ∈ 𝓛, ∃ u ∈ Icc (0 : ℝ) 1, z = (legPiece x).path u by
      obtain ⟨x, hx, u, hu, h⟩ := key
      exact ⟨_, List.mem_map_of_mem hx, u, hu, hze.symm.trans (congrArg (g ∘ half) h)⟩
    rcases (H.segments s).1 hs with ⟨s₀, hs₀, rfl⟩ | ⟨x, hx, rfl⟩
    · -- a point of the upper half is on the line between the halves
      have e₁ : s₀.squeeze.path u = SlicedNet.squeeze (s₀.path u) :=
        (Collar.squeeze_line _ _ _).symm
      have h0 : (s₀.path u).im = 0 := by
        refine le_antisymm ?_ (path_mem N₀ hs₀ hu).2.1
        have := congrArg Complex.im (hzs.trans e₁)
        rw [half_apply] at this
        simp only [SlicedNet.squeeze] at this
        linarith [hz.2.2]
      obtain ⟨i, hi, hp⟩ := exists_eq_bottomPoint N₀ hs₀ hu h0
      obtain ⟨⟨x, hx, hxp⟩, -⟩ := (H.top _).2 ⟨i, hi, rfl⟩
      refine ⟨x, hx, cond x.1.colour.2 1 0, by cases x.1.colour.2 <;> simp, ?_⟩
      have hx1 : (legPiece x).path (cond x.1.colour.2 1 0) = x.1.point := by
        rw [endSegment_path]
        cases x.1.colour.2 <;> simp
      rw [hx1, hxp]
      refine half_injective ((hzs.trans e₁).trans ?_)
      rw [hp, half_topPoint]
      simp [SlicedNet.squeeze, SlicedNet.bottomPoint, middlePoint]
    · rw [← half_path] at hzs
      exact ⟨x, hx, u, hu, half_injective hzs⟩

/-- **The upper half of a picture** is the picture without its lowest slice. -/
theorem IsBelow.presents (H : IsBelow N N₀ 𝓛) (hg : InjOn g unitSquare)
    (hp : (topData G).Presents g N) : (topData G).Presents (g ∘ SlicedNet.squeeze) N₀ := by
  have hsq : ∀ {z}, z ∈ unitSquare → SlicedNet.squeeze z ∈ unitSquare := fun {z} hz =>
    ⟨hz.1, by simp only [SlicedNet.squeeze]; linarith [hz.2.1],
      by simp only [SlicedNet.squeeze]; linarith [hz.2.2]⟩
  have hpath : ∀ (s₀ : Segment C) (t : ℝ), s₀.squeeze.path t = SlicedNet.squeeze (s₀.path t) :=
    fun s₀ t => (Collar.squeeze_line _ _ _).symm
  have hrun : ∀ {s₀ : Segment C} {e φ}, (topData G).RunsAlong g s₀.squeeze e φ →
      (topData G).RunsAlong (g ∘ SlicedNet.squeeze) s₀ e φ := fun {s₀ e φ} ⟨hc, hm, hcon, hI, h⟩ =>
    ⟨hc, hm, hcon, hI, fun t ht => (h t ht).trans (congrArg g (hpath s₀ t))⟩
  refine ⟨fun s₀ hs₀ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, φ, h⟩ := hp.segment _ ((H.segments _).2 (.inl ⟨s₀, hs₀, rfl⟩))
    exact ⟨e, φ, hrun h⟩
  · rintro e t ht ⟨z, hz, hze⟩
    obtain ⟨s, hs, u, hu, hue⟩ := hp.edge_mem e t ht ⟨_, hsq hz, hze⟩
    have hsu := path_mem N hs hu
    have hzs : SlicedNet.squeeze z = s.path u := hg (hsq hz) ⟨Ioo_subset_Icc_self hsu.1,
      Ico_subset_Icc_self hsu.2⟩ (hze.trans hue)
    rcases (H.segments s).1 hs with ⟨s₀, hs₀, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨s₀, hs₀, u, hu, hue.trans (congrArg g (hpath s₀ u))⟩
    · -- a point of the lower half is on the line between the halves
      rw [← half_path] at hzs hue
      have hsq := H.isDrawing.mem_unitSquare hx
      have hw := endSegment_path_mem hsq.2 hsq.1 x.1.colour hu
      have him : ((legPiece x).path u).im = 1 := by
        have := congrArg Complex.im hzs
        rw [half_apply] at this
        simp only [SlicedNet.squeeze] at this
        linarith [hz.2.1, hw.2.2]
      obtain ⟨y, hy, hyx, -⟩ := H.isDrawing.exists_leg (List.mem_map_of_mem hx) hu
        ⟨subset_closure hw, fun h => (interior_unitSquare ▸ h).2.2.ne him⟩
      obtain ⟨i, hi, hyi⟩ := (H.top _).1 ⟨⟨y, hy, rfl⟩, hyx ▸ him⟩
      obtain ⟨s, hs, t, ht, hst⟩ := exists_path_eq_bottomPoint N₀ hi
      refine ⟨s, hs, t, ht, hue.trans (congrArg g ?_)⟩
      rw [← hyx, hyi, half_topPoint, hst]
      simp [SlicedNet.squeeze, SlicedNet.bottomPoint, middlePoint]
  · intro w₀ hw₀
    obtain ⟨v, h1, h2, h3, h4⟩ := hp.vertex _ (H.vertices w₀ hw₀)
    refine ⟨v, h1, h2, h3, fun i => ?_⟩
    obtain ⟨a, φ, ha, h, hend⟩ := h4 i
    exact ⟨a, φ, ha, hrun h, hend⟩
  · rintro v ⟨z, hz, hze⟩
    obtain ⟨w, hw, hwe⟩ := hp.vertex_mem v ⟨_, hsq hz, hze⟩
    rcases H.mem_vertices w hw with ⟨w₀, hw₀, rfl⟩ | ⟨p, hp, hpw⟩
    · exact ⟨w₀, hw₀, hwe⟩
    · have h := congrArg Complex.im (hg (hsq hz) (half_mem (interior_subset
        (interior_unitSquare ▸ hp))) (hze.trans (hwe.trans (congrArg g hpw))))
      rw [half_apply] at h
      simp only [SlicedNet.squeeze] at h
      linarith [hz.2.1, hp.2.2]

end Links5.StringNet
