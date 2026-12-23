/-
The edges of a diagram in the disc.
-/
import Canon.Lemmas.Skein.Spider.A2.DrawingGraph
import Canon.Lemmas.Skein.Spider.PlaneGraph.Arcs

/-!
# The edges of a diagram in the disc

A diagram in the lower half plane is carried into the disc, whose faces and edges are those of the
half plane.

## Main results

* `Skein.WebDrawing.exists_face`: the internal faces in the disc.
* `Skein.WebDrawing.diskEdges_image`, `Skein.WebDrawing.mem_ends_iff`: the edges in the disc and
  their ends.
* `Skein.WebDrawing.six_le_ncard_diskEdges`: faces with six edges.
-/

open Set Metric Topology

namespace Skein.WebDrawing

/-- The components of a set in the source of a local homeomorphism. -/
theorem image_connectedComponentIn {φ : OpenPartialHomeomorph ℂ ℂ} {A : Set ℂ} (hA : A ⊆ φ.source)
    {x : ℂ} (hx : x ∈ A) :
    φ '' connectedComponentIn A x = connectedComponentIn (φ '' A) (φ x) := by
  refine ((φ.continuousOn.mono hA).image_connectedComponentIn_subset hx).antisymm fun y hy => ?_
  have hsub : connectedComponentIn (φ '' A) (φ x) ⊆ φ.target :=
    (connectedComponentIn_subset _ _).trans (image_subset_iff.2 fun z hz => φ.map_source (hA hz))
  have h : φ.symm '' connectedComponentIn (φ '' A) (φ x) ⊆ connectedComponentIn A x := by
    refine (isPreconnected_connectedComponentIn.image _
      (φ.continuousOn_symm.mono hsub)).subset_connectedComponentIn
      ⟨φ x, mem_connectedComponentIn (mem_image_of_mem φ hx), φ.left_inv (hA hx)⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hw
    rwa [φ.left_inv (hA hz)]
  exact ⟨φ.symm y, h (mem_image_of_mem _ hy), φ.right_inv (hsub hy)⟩

variable {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}

/-- The open half plane goes to the open disc. -/
theorem image_im_neg (hp : ‖p‖ = 1) (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) : φ '' {z | z.im < 0} = ball 0 1 := by
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz : z.im < 0 := hz
    have h : φ z ∈ closedBall (0 : ℂ) 1 \ {p} := hi ▸ mem_image_of_mem φ hz.le
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h.1).lt_of_ne
      fun h => hz.ne ((hr z hz.le).1 h))
  · intro hu
    obtain ⟨z, hz, rfl⟩ := hi.ge ⟨ball_subset_closedBall hu, fun h => by
      rw [h] at hu
      exact (mem_ball_zero_iff.1 hu).ne hp⟩
    exact ⟨z, lt_of_le_of_ne hz fun h => (mem_ball_zero_iff.1 hu).ne ((hr z hz).2 h), rfl⟩

variable {W : Numbers}

/-- The open disc without the drawing. -/
theorem ball_sdiff_image (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) (hG : W.drawing ⊆ {z | z.im ≤ 0}) :
    ball 0 1 \ φ '' W.drawing = φ '' ({z | z.im < 0} \ W.drawing) := by
  rw [← image_im_neg hp hi hr]
  ext u
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, fun h' => h ⟨z, h', rfl⟩⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, e⟩
    have hz : z.im < 0 := hz
    exact h (φ.injOn (hs (hG hw)) (hs hz.le) e ▸ hw)

/-- An internal face of the drawing in the disc comes from one in the half plane. -/
theorem exists_face (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) (hG : IsClosed W.drawing)
    (hG' : W.drawing ⊆ {z | z.im ≤ 0}) {x : ℂ} (hx : x ∈ ball 0 1 \ φ '' W.drawing)
    (hd : Disjoint (closure (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)) (sphere 0 1)) :
    ∃ q ∈ W.outside, Disjoint (W.face q) {z | z.im = 0} ∧
      connectedComponentIn (ball 0 1 \ φ '' W.drawing) x = φ '' W.face q := by
  have hle : {z : ℂ | z.im < 0} ⊆ {z | z.im ≤ 0} := fun z (hz : z.im < 0) => hz.le
  have hs' := hle.trans hs
  rw [ball_sdiff_image hs hp hi hr hG'] at hx hd ⊢
  obtain ⟨q, hq, rfl⟩ := hx
  have hq' : q ∈ W.outside := ⟨hle hq.1, hq.2⟩
  rw [← image_connectedComponentIn (sdiff_subset.trans hs') hq] at hd ⊢
  have ho : IsOpen ({z : ℂ | z.im < 0} \ W.drawing) :=
    (isOpen_lt Complex.continuous_im continuous_const).sdiff hG
  have hF : W.face q = connectedComponentIn ({z | z.im < 0} \ W.drawing) q := by
    refine Subset.antisymm ?_ (connectedComponentIn_mono _ (sdiff_subset_sdiff_left hle))
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      ho.connectedComponentIn ⟨q, mem_connectedComponentIn hq', mem_connectedComponentIn hq⟩ ?_
    rintro z ⟨hz, hzF⟩
    have hz' : z ∈ {z : ℂ | z.im < 0} \ W.drawing := by
      have h := connectedComponentIn_subset _ _ hzF
      refine ⟨lt_of_le_of_ne h.1 fun h0 => disjoint_left.1 hd ?_
        (mem_sphere_zero_iff_norm.2 ((hr z h.1).2 h0)), h.2⟩
      exact ((φ.continuousAt (hs h.1)).continuousWithinAt).mem_closure_image hz
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hz _
      (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz'))
    rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hz'
  refine ⟨q, hq', ?_, by rw [hF]⟩
  rw [hF, disjoint_left]
  exact fun z hz h => ((connectedComponentIn_subset _ _ hz).1 : z.im < 0).ne h

/-- The vertices of the drawing in the disc. -/
theorem vertices_image (hW : W.IsTrivalent) (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) :
    Kuperberg.vertices (φ '' W.drawing) = φ '' W.vertices := by
  have hT := isTrivalentDiskGraph_image hW hs hi hr
  have hD := hW.drawing_subset.trans hs
  have ht : φ '' W.drawing ⊆ φ.target := image_subset_iff.2 fun z hz => φ.map_source (hD hz)
  have hφ : φ.symm '' (φ '' W.drawing) = W.drawing := φ.leftInvOn.image_image' hD
  ext x
  constructor
  · intro hx
    obtain ⟨γ, hγ⟩ := Kuperberg.exists_isStar_of_mem_vertices hx
    obtain ⟨z, hz, rfl⟩ := hγ.mem
    obtain ⟨m, P, T, hP, h₁, h₂⟩ := hW.isGraph.exists_isCurveGerm hW.drawing_subset hz
    obtain ⟨δ, hδ⟩ := hP.exists_isStar
    have h := hγ.image hT.isCompact (φ.symm.continuousOn.mono ht) (φ.symm.injOn.mono ht)
    rw [hφ, φ.left_inv (hD hz)] at h
    refine ⟨z, by_contra fun hn => ?_, rfl⟩
    rcases (show z.im ≤ 0 from hW.drawing_subset hz).lt_or_eq with h0 | h0
    · exact absurd ((h.card_eq hδ).trans (h₁ hn h0)) (by norm_num)
    · exact absurd ((h.card_eq hδ).trans (h₂ h0)) (by norm_num)
  · rintro ⟨_, ⟨j, hj, hu, rfl⟩, rfl⟩
    have hl : W.lower j = 0 := by rcases hW j hj with h | h | h <;> omega
    obtain ⟨γ, hγ⟩ := Numbers.exists_isStar_point hj hl
    obtain ⟨m, δ, h₁, h₂, hδ⟩ := hT.exists_isStar (mem_image_of_mem φ hγ.mem)
    have h := (hγ.image hW.isCompact_drawing (φ.continuousOn.mono hD) (φ.injOn.mono hD)).card_eq hδ
    by_contra hn
    rcases (mem_closedBall_zero_iff.1 (hT.1 (mem_image_of_mem φ hγ.mem))).lt_or_eq with h0 | h0
    · exact absurd (hu.symm.trans (h.trans (h₁ hn h0))) (by norm_num)
    · exact absurd (hu.symm.trans (h.trans (h₂ h0))) (by norm_num)

/-- The edges of the drawing in the disc. -/
theorem diskEdges_image (hW : W.IsTrivalent) (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) :
    Kuperberg.diskEdges (φ '' W.drawing) = (fun E => φ '' E) '' W.edges := by
  have hG := hW.drawing_subset.trans hs
  have hVs : W.vertices ⊆ W.drawing := by
    rintro _ ⟨j, hj, -, rfl⟩
    exact ⟨j, hj, .inl rfl⟩
  have e : φ '' W.drawing \ Kuperberg.vertices (φ '' W.drawing) =
      φ '' (W.drawing \ W.vertices) := by
    rw [vertices_image hW hs hi hr]
    exact ((φ.injOn.mono hG).image_sdiff_subset hVs).symm
  have e' : Kuperberg.diskEdges (φ '' W.drawing) = {C | ∃ x ∈ φ '' (W.drawing \ W.vertices),
      C = connectedComponentIn (φ '' (W.drawing \ W.vertices)) x} := by
    rw [← e]
    rfl
  rw [e']
  ext C
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, image_connectedComponentIn (sdiff_subset.trans hG) hz⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, image_connectedComponentIn (sdiff_subset.trans hG) hz⟩

/-- The ends of an edge in the disc, at vertices and on the rim. -/
theorem mem_ends_iff (hW : W.IsTrivalent) (hs : {z | z.im ≤ 0} ⊆ φ.source)
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0)) {E : Set ℂ} (hE : E ∈ W.edges) {q : ℂ} :
    q ∈ closure (φ '' E) \ φ '' E ∪ φ '' E ∩ sphere 0 1 ↔
      (∃ j < W.length, W.upper j = 3 ∧ q = φ (W.point j) ∧
        ∃ r < 3, W.edge (j + 1, W.left j + r) = E) ∨
      ∃ k < W.width W.length, q = φ k ∧ W.edge (W.length, k) = E := by
  have hEG := Numbers.subset_drawing_of_mem_edges hE
  have hEs : E ⊆ φ.source := hEG.trans (hW.drawing_subset.trans hs)
  constructor
  · rintro (⟨hq, hq'⟩ | ⟨⟨z, hz, rfl⟩, hq⟩)
    · obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono hEG)
        (hW.isCompact_drawing.image_of_continuousOn
          (φ.continuousOn.mono (hW.drawing_subset.trans hs))).isClosed hq
      have hzs := hs (hW.drawing_subset hz)
      have hz' : z ∈ closure E := by
        have h := (φ.continuousAt_symm
          (φ.map_source hzs)).continuousWithinAt.mem_closure_image hq
        rwa [φ.left_inv hzs, φ.leftInvOn.image_image' hEs] at h
      obtain ⟨j, hj, hu, rfl, h⟩ := Numbers.exists_leg_of_mem_closure hW hE hz'
        fun h => hq' ⟨z, h, rfl⟩
      exact .inl ⟨j, hj, hu, rfl, h⟩
    · obtain ⟨k, hk, rfl, h⟩ := Numbers.exists_top_of_mem hW hE hz
        ((hr z (hW.drawing_subset (hEG hz))).1 (mem_sphere_zero_iff_norm.1 hq))
      exact .inr ⟨k, hk, rfl, h⟩
  · rintro (⟨j, hj, hu, rfl, i, hi, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · have hp : W.point j ∈ φ.source := hs (Numbers.height_add_one_nonpos hj)
      refine .inl ⟨(φ.continuousAt hp).continuousWithinAt.mem_closure_image
        (Numbers.point_mem_closure_edge hW hj hu hi), ?_⟩
      rintro ⟨z, hz, e⟩
      obtain rfl := φ.injOn (hEs hz) hp e
      exact (connectedComponentIn_subset _ _ hz).2 ⟨j, hj, hu, rfl⟩
    · have hmid : W.mid (W.length, k) = k := Complex.ext (by simp [Numbers.mid])
        (by simp [Numbers.mid, Numbers.height_length])
      refine .inr ⟨⟨k, hmid ▸ mem_connectedComponentIn (Numbers.mid_mem ⟨le_rfl, hk⟩), rfl⟩, ?_⟩
      exact mem_sphere_zero_iff_norm.2 ((hr k (by simp)).2 (by simp))

/-- When the internal faces in the half plane have six edges, so do those in the disc. -/
theorem six_le_ncard_diskEdges (hW : W.IsTrivalent) (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (h : ∀ q ∈ W.outside, Disjoint (W.face q) {z | z.im = 0} →
      6 ≤ {E ∈ W.edges | E ⊆ frontier (W.face q)}.ncard)
    {x : ℂ} (hx : x ∈ ball 0 1 \ φ '' W.drawing)
    (hd : Disjoint (closure (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)) (sphere 0 1)) :
    6 ≤ {C ∈ Kuperberg.diskEdges (φ '' W.drawing) |
      C ⊆ frontier (connectedComponentIn (ball 0 1 \ φ '' W.drawing) x)}.ncard := by
  obtain ⟨q, hq, hF, e⟩ := exists_face hs hp hi hr hW.isCompact_drawing.isClosed
    hW.drawing_subset hx hd
  rw [e, diskEdges_image hW hs hi hr]
  have hsrc {E : Set ℂ} (hE : E ∈ W.edges) : E ⊆ φ.source :=
    (Numbers.subset_drawing_of_mem_edges hE).trans (hW.drawing_subset.trans hs)
  refine (h q hq hF).trans (ncard_le_ncard_of_injOn (fun E => φ '' E) ?_ ?_
    ((((Numbers.finite_edges hW).image _)).subset fun _ h => h.1))
  · rintro E ⟨hE, hE'⟩
    refine ⟨⟨E, hE, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨((φ.continuousAt (hsrc hE hz)).continuousWithinAt).mem_closure_image (hE' hz).1,
      fun h' => ?_⟩
    obtain ⟨w, hw, e⟩ := interior_subset h'
    have hw := connectedComponentIn_subset _ _ hw
    exact hw.2 (φ.injOn (hs hw.1) (hsrc hE hz) e ▸ Numbers.subset_drawing_of_mem_edges hE hz)
  · rintro E ⟨hE, -⟩ E' ⟨hE', -⟩ h
    exact (φ.injOn.image_eq_image_iff (hsrc hE) (hsrc hE')).1 h

end Skein.WebDrawing
