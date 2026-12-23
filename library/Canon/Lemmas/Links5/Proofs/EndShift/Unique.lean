/-
Moving the ends of a tangle off the marked points: the result exists and is unique up to isotopy.
-/
import Canon.Lemmas.Links5.Proofs.EndShift.ShiftedLift
import Canon.Lemmas.Published5.EndShift.Push
import Canon.Published5.EndShift

/-!
# The tangle with moved ends

The ends of every tangle of a marked surface can be moved off the marked points, and all ways to do
so give isotopic tangles of the punctured surface: by an isotopy of the surface, as in
`Published5.IsEndShift`, or by a smooth family of tangles, as in `Export.IsShiftedLift`.

## Main results

* `Links5.exists_isEndShift`: the ends can be moved.
* `Links5.isotopicB_of_isEndShift`: the result is unique up to isotopy.
* `Links5.isotopicB_of_isShiftedLift`: the two ways to move the ends agree.
-/

open scoped Manifold ContDiff
open Set Filter Skein MixedLemmas.Skein Published5 Published5.EndShift

namespace Links5

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {P : Set S}
  {U : TopologicalSpace.Opens S}

/-- The lemmas on moved ends apply to a punctured surface. -/
theorem isPunctured_of_isPuncturedSurface (h : IsPuncturedSurface P U) : IsPunctured P U := by
  have key : ∀ x ∉ U, x ∈ P ∪ {x ∈ (𝓡∂ 2).boundary S |
      Disjoint (connectedComponentIn ((𝓡∂ 2).boundary S) x) P} := fun x hx => h.compl_eq.subset hx
  exact ⟨h.finite, fun x hx => h.compl_eq.symm.subset (Or.inl hx), fun x hx =>
    (key x hx).elim (fun hP => h.subset_boundary hP) And.left, fun x hx hP =>
    ((key x hx).resolve_left hP).2.symm⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S)}

/-- An isotopy that moves the marked points slightly along the boundary moves them forward. -/
theorem movesForward_of_isEndPush (h : IsEndPush o P Φ) : MovesForward o P Φ := by
  obtain ⟨h1, h0, ψ, hψ, hd, -, hb⟩ := h
  have hzero : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := fun k => by
    change |(0 : ℝ)| ≤ 3
    norm_num
  refine ⟨h1, h0, fun b hbP t ht hP => ?_, fun b hbP => ⟨ψ ⟨b, hbP⟩, (hψ _).1, (hψ _).2, ?_⟩⟩
  · obtain ⟨y, hy, -, hy1, hyt⟩ := hb ⟨b, hbP⟩ t ht
    have hyt : (Φ (t, b)).2 = ψ ⟨b, hbP⟩ y := congrArg Prod.snd hyt
    have h2 : (⟨_, hP⟩ : P) = ⟨b, hbP⟩ := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨0, hzero, (hψ ⟨_, hP⟩).2⟩ ⟨y, hy, hyt.symm⟩
    have h3 : ψ ⟨b, hbP⟩ y = ψ ⟨b, hbP⟩ 0 :=
      hyt.symm.trans ((congrArg Subtype.val h2).trans (hψ ⟨b, hbP⟩).2.symm)
    rw [(hψ _).1.2.2.1 hy hzero h3] at hy1
    exact lt_irrefl _ hy1
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    obtain ⟨y, hy, hy0, hy1, hyt⟩ := hb ⟨b, hbP⟩ t ht
    exact ⟨y, hy, hy0, hy1, (congrArg Prod.snd hyt).symm⟩

variable [T2Space S]

/-- **The ends of every tangle can be moved off the marked points.** -/
theorem exists_isEndShift (o : Manifold.Orientation (𝓡∂ 2) S) (hU : IsPuncturedSurface P U)
    (T : MarkedTangle (𝓡∂ 2) P) : ∃ T' : StatedSurfaceTangle (𝓡∂ 2) U, IsEndShift o T T' := by
  obtain ⟨Φ, hΦ, h⟩ := exists_push o (isPunctured_of_isPuncturedSurface hU)
  obtain ⟨T', hT', he⟩ := h T
  exact ⟨T', hU, hT', Φ, hΦ, he⟩

/-- A tangle with moved ends is also a tangle of every other surface in which the marked points are
missing and which differs from the punctured surface by boundary components without marked
points. -/
theorem exists_isEndShift_and_image_eq (o : Manifold.Orientation (𝓡∂ 2) S)
    (hU : IsPuncturedSurface P U) {V : TopologicalSpace.Opens S} (hV : IsPunctured P V)
    (T : MarkedTangle (𝓡∂ 2) P) :
    ∃ (T' : StatedSurfaceTangle (𝓡∂ 2) U) (T₁ : StatedSurfaceTangle (𝓡∂ 2) V),
      IsEndShift o T T' ∧ Export.IsPlusStated T₁ ∧
        (fun p : V × ℝ => ((p.1 : S), p.2)) '' T₁.1.1 =
          (fun p : U × ℝ => ((p.1 : S), p.2)) '' T'.1.1 := by
  obtain ⟨Φ, hΦ, h⟩ := exists_push o (isPunctured_of_isPuncturedSurface hU)
  obtain ⟨T', hT', he⟩ := h T
  have hf := movesForward_of_isEndPush hΦ
  obtain ⟨n, κ, hκ⟩ := exists_isEndCharts o hV.finite fun x hx => hV.mem_boundary x (hV.notMem x hx)
  obtain ⟨T₁, hT₁, he₁⟩ := exists_isPlusStated_forward hV hκ hf hf 0 1 (fun i => by
    rw [hf.zero]
    exact forward_mem_edgeAfter hV hκ hf i ⟨one_pos, le_rfl⟩) T
  refine ⟨T', T₁, ⟨hU, hT', Φ, hΦ, he⟩, hT₁, he₁.trans (Eq.trans ?_ he.symm)⟩
  simp only [hf.zero]

/-- **The tangle with moved ends is unique up to isotopy**, and isotopic tangles give isotopic
tangles. -/
theorem isotopicB_of_isEndShift {T T₁ : MarkedTangle (𝓡∂ 2) P}
    {T' T₁' : StatedSurfaceTangle (𝓡∂ 2) U} (hT : T.IsotopicB T₁) (h : IsEndShift o T T')
    (h₁ : IsEndShift o T₁ T₁') : T'.IsotopicB T₁' := by
  obtain ⟨hU, hp, Φ, hΦ, he⟩ := h
  obtain ⟨-, hp₁, Ψ, hΨ, he₁⟩ := h₁
  exact (movesForward_of_isEndPush hΦ).isotopicB (isPunctured_of_isPuncturedSurface hU)
    (movesForward_of_isEndPush hΨ) hT hp hp₁ he he₁

/-- **The two ways to move the ends agree.**  A smooth family of tangles whose ends leave the marked
points forward along the boundary ends at the tangle with moved ends, up to isotopy. -/
theorem isotopicB_of_isShiftedLift {T : MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ}
    {T₁ T' : StatedSurfaceTangle (𝓡∂ 2) U} (h₁ : Export.IsShiftedLift o T T₁)
    (h : IsEndShift o T T') : T₁.IsotopicB T' := by
  obtain ⟨hU, hp, Φ, hΦ, he⟩ := h
  obtain ⟨hp₁, n, m, c, a, hd, h₀, hT, hu, hl, he₁⟩ := h₁
  exact isotopicB_of_leaving (isPunctured_of_isPuncturedSurface hU) (movesForward_of_isEndPush hΦ)
    hd h₀ (fun u hu' => (hu u hu').1) (fun j t ht => (hl j t ht).1) (fun j t ht => (hl j t ht).2)
    hp₁ hp he₁ (hT ▸ he)

end Links5
