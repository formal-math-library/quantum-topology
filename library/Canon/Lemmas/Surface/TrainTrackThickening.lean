import Canon.Surface.TrainTrack.Thickening

/-!
# Thickenings and ends

General properties of thickenings of train tracks, and the behaviour of an end of the complement
at a point near which a region of the complement is connected.

## Main results

* `Surface.TrainTrack.Thickening.closure_interior_carrier`
* `Surface.TrainTrack.IsEnd.eq_of_subset`, `Surface.TrainTrack.IsEnd.startsIn`
-/

open Filter Set Topology TopologicalSpace
open scoped Manifold

universe u

namespace Surface.TrainTrack

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}

namespace IsEnd

variable {A R : Set S} {x : S} {g g' : OpenNhdsOf x → Set S}

omit [T2Space S] [SecondCountableTopology S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]

/-- An end inside a region that is connected near its point holds all of that region near the
point. -/
theorem exists_inter_subset (hg : IsEnd A g) (hRA : R ⊆ A) {W₀ : OpenNhdsOf x}
    (h₀ : g W₀ ⊆ R)
    (hconn : ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R)) (W : OpenNhdsOf x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ R ⊆ g W := by
  obtain ⟨V, hVW, hV, hxV, hpre⟩ :=
    hconn _ ((W.isOpen.inter W₀.isOpen).mem_nhds ⟨W.mem, W₀.mem⟩)
  let N : OpenNhdsOf x := ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨y, hy, hgy⟩ := hg.1 N
  have hyR : y ∈ R := h₀ (hg.2 (show N ≤ W₀ from fun z hz => (hVW hz).2)
    (by rw [hgy]; exact mem_connectedComponentIn hy))
  refine ⟨V, hV, hxV, Subset.trans ?_ (hg.2 (show N ≤ W from fun z hz => (hVW hz).1))⟩
  rw [hgy]
  exact hpre.subset_connectedComponentIn ⟨hy.1, hyR⟩ (inter_subset_inter_right _ hRA)

/-- Two ends inside one region that is connected near their point are equal. -/
theorem eq_of_subset (hg : IsEnd A g) (hg' : IsEnd A g') (hRA : R ⊆ A) {W₀ W₁ : OpenNhdsOf x}
    (h₀ : g W₀ ⊆ R) (h₁ : g' W₁ ⊆ R)
    (hconn : ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R)) : g = g' := by
  funext W
  obtain ⟨V, hV, hxV, hsub⟩ := hg.exists_inter_subset hRA h₀ hconn W
  obtain ⟨V', hV', hxV', hsub'⟩ := hg'.exists_inter_subset hRA h₁ hconn W
  let N : OpenNhdsOf x :=
    ⟨⟨V ∩ V' ∩ (W₀ : Set S), (hV.inter hV').inter W₀.isOpen⟩, ⟨hxV, hxV'⟩, W₀.mem⟩
  obtain ⟨y, hy, hgy⟩ := hg.1 N
  have hyg : y ∈ g N := by rw [hgy]; exact mem_connectedComponentIn hy
  have hyR : y ∈ R := h₀ (hg.2 (show N ≤ W₀ from fun z hz => hz.2) hyg)
  obtain ⟨a, ha, hga⟩ := hg.1 W
  obtain ⟨b, hb, hgb⟩ := hg'.1 W
  have h := hsub ⟨hy.1.1.1, hyR⟩
  have h' := hsub' ⟨hy.1.1.2, hyR⟩
  rw [hga] at h ⊢
  rw [hgb] at h' ⊢
  exact (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm

/-- An end inside a region is at a point of the closure of the region. -/
theorem mem_closure (hg : IsEnd A g) {W : OpenNhdsOf x} (hW : g W ⊆ R) : x ∈ closure R := by
  refine mem_closure_iff.2 fun V hV hxV => ?_
  let N : OpenNhdsOf x := ⟨⟨V ∩ (W : Set S), hV.inter W.isOpen⟩, hxV, W.mem⟩
  obtain ⟨y, hy, hgy⟩ := hg.1 N
  exact ⟨y, hy.1.1, hW (hg.2 (show N ≤ W from fun z hz => hz.2)
    (by rw [hgy]; exact mem_connectedComponentIn hy))⟩

/-- A region that is connected near a point of its closure has an end there. -/
theorem exists_of_mem_closure (hRA : R ⊆ A) (hx : x ∈ closure R)
    (hconn : ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R)) :
    ∃ g : OpenNhdsOf x → Set S, IsEnd A g ∧ ∀ W, (g W ∩ R).Nonempty := by
  have hconn' (W : OpenNhdsOf x) := hconn W (W.isOpen.mem_nhds W.mem)
  choose V hVW hV hxV hpre using hconn'
  have hne (W : OpenNhdsOf x) := mem_closure_iff.1 hx (V W) (hV W) (hxV W)
  choose y hy using hne
  have hbig (W : OpenNhdsOf x) :
      V W ∩ R ⊆ connectedComponentIn ((W : Set S) ∩ A) (y W) :=
    (hpre W).subset_connectedComponentIn (hy W) (inter_subset_inter (hVW W) hRA)
  refine ⟨fun W => connectedComponentIn ((W : Set S) ∩ A) (y W),
    ⟨fun W => ⟨y W, ⟨hVW W (hy W).1, hRA (hy W).2⟩, rfl⟩, fun W W' hle => ?_⟩,
    fun W => ⟨y W, hbig W (hy W), (hy W).2⟩⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzR⟩ := mem_closure_iff.1 hx _ ((hV W).inter (hV W')) ⟨hxV W, hxV W'⟩
  show connectedComponentIn _ (y W) ⊆ connectedComponentIn _ (y W')
  rw [connectedComponentIn_eq (hbig W ⟨hz, hzR⟩), connectedComponentIn_eq (hbig W' ⟨hz', hzR⟩)]
  exact connectedComponentIn_mono z (inter_subset_inter_left _ hle)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- A segment that starts in a region starts in every end inside it. -/
theorem startsIn (hg : IsEnd A g) (hRA : R ⊆ A)
    {W₀ : OpenNhdsOf x} (h₀ : g W₀ ⊆ R)
    (hconn : ∀ W ∈ 𝓝 x, ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R)) {v : (EuclideanSpace ℝ (Fin 2))}
    (hv : TrackDouble.StartsIn (x, v) R) (W : OpenNhdsOf x) :
    TrackDouble.StartsIn (x, v) (g W) := by
  obtain ⟨V, hV, hxV, hsub⟩ := hg.exists_inter_subset hRA h₀ hconn W
  have hc : Tendsto (TrackDouble.ray (x, v)) (𝓝[>] 0) (𝓝 x) := by
    let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
    have h1 : Tendsto (fun t : ℝ => φ x + t • v) (𝓝[>] 0) (𝓝 (φ x)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      simpa using ((continuous_id.smul continuous_const).const_add (φ x)).tendsto (0 : ℝ)
    exact (φ.tendsto_symm (mem_chart_source _ x)).comp h1
  filter_upwards [hc.eventually (hV.mem_nhds hxV), hv] with t ht ht'
  exact hsub ⟨ht, ht'⟩

end IsEnd

namespace Thickening

variable (U : τ.Thickening)

/-- Only a compact track has a thickening. -/
theorem isCompact_track (U : τ.Thickening) : IsCompact τ.carrier :=
  U.isCompact_carrier.of_isClosed_subset τ.isGraph.1
    (U.carrier_subset_interior.trans interior_subset)

/-- A thickening is the closure of its interior, as a subsurface is. -/
theorem closure_interior_carrier : closure (interior U.carrier) = U.carrier := by
  refine Subset.antisymm (closure_minimal interior_subset U.isCompact_carrier.isClosed) fun x hx => ?_
  by_contra hcl
  obtain ⟨e, hxe, he⟩ := U.exists_halfPlane_chart x
    ⟨subset_closure hx, fun h => hcl (subset_closure h)⟩
  set O := e.source ∩ (closure (interior U.carrier))ᶜ with hO
  have hOo : IsOpen O := e.open_source.inter isClosed_closure.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (e.isOpen_image_of_subset_source hOo inter_subset_left) (e x) ⟨x, ⟨hxe, hcl⟩, rfl⟩
  let q : (EuclideanSpace ℝ (Fin 2)) := e x + (r / 2) • EuclideanSpace.single 1 (1 : ℝ)
  obtain ⟨y, hy, hyq⟩ := hball (show q ∈ Metric.ball (e x) r by
    simp [q, dist_eq_norm, norm_smul, abs_of_pos hr]; linarith)
  have hpos : IsOpen (e.source ∩ e ⁻¹' {p | 0 < p 1}) :=
    e.isOpen_inter_preimage (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hy1 : 0 < e y 1 := by
    rw [hyq]
    have h0 : 0 ≤ e x 1 := (he x hxe).1 hx
    simp [q]; linarith
  exact hy.2 (subset_closure
    (interior_maximal (fun z hz => (he z hz.1).2 (le_of_lt (α := ℝ) hz.2)) hpos ⟨hy.1, hy1⟩))

/-- Every component of a thickening meets the track. -/
theorem connectedComponentIn_inter_nonempty {u : S} (hu : u ∈ U.carrier) :
    (connectedComponentIn U.carrier u ∩ τ.carrier).Nonempty := by
  obtain ⟨H, h0, h1, -⟩ := U.exists_deformation
  refine ⟨H (1, ⟨u, hu⟩), ?_, h1 _⟩
  have hc : Continuous fun t => (H (t, ⟨u, hu⟩) : S) :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hpre := isPreconnected_range hc
  refine hpre.subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, rfl⟩
  · show (H (0, ⟨u, hu⟩) : S) = u
    rw [h0]
  · rintro _ ⟨t, rfl⟩
    exact (H (t, _)).2

end Thickening

end Surface.TrainTrack
