import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Gaps
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Mesh
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath

/-!
# Carried edges of plain stages

If the stage `j` of meshed nested stages is plain and each of its gaps that starts on the next
edge ends on the edge `j`, then the loops of the next edge are carried into the edge `j` along
the gaps.

A point of the next edge is joined to a corner of its piece in a tetrahedron, and on along the gap
at this corner to the edge `j`; as tetrahedra are convex, the homotopy class of this path in the
space of the mesh is that of a segment, and plainness makes it unique up to a path in the edge
`j`.  Along a path in the next edge the segments change only by such paths, as the star of a point
is star convex.

## Main results

* `NormalSurfaces.TorusFiniteness.edgesCarried_of_gaps`
-/

noncomputable section

open Set Metric Filter Topology Geometry
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusFiniteness

open Canon Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {n j : ℕ}
  {s T : Finset E} {a b b' c c' p q : E}

/-- Two paths with common ends in a star convex part of a set are homotopic in the set. -/
private theorem mk_eq_of_starConvex {S R : Set E} {o : E} (hS : StarConvex ℝ o S) (ho : o ∈ S)
    (hSR : S ⊆ R) {u v : R} (w w' : Path u v) (hw : ∀ t, (w t : E) ∈ S)
    (hw' : ∀ t, (w' t : E) ∈ S) :
    Path.Homotopic.Quotient.mk w = Path.Homotopic.Quotient.mk w' := by
  refine Path.Homotopic.Quotient.eq.2 ?_
  have : ContractibleSpace S := hS.contractibleSpace ⟨o, ho⟩
  let lift : ∀ z : Path u v, (∀ t, (z t : E) ∈ S) →
      Path (X := S) ⟨u, by simpa using hw 0⟩ ⟨v, by simpa using hw 1⟩ := fun z hz =>
    { toFun := fun t => ⟨z t, hz t⟩
      continuous_toFun := (continuous_subtype_val.comp z.continuous).subtype_mk hz
      source' := Subtype.ext (show (z 0 : E) = u from congrArg Subtype.val z.source)
      target' := Subtype.ext (show (z 1 : E) = v from congrArg Subtype.val z.target) }
  exact (SimplyConnectedSpace.paths_homotopic (lift w hw) (lift w' hw')).map
    ⟨fun z : S => (⟨z.1, hSR z.2⟩ : R), continuous_subtype_val.subtype_mk _⟩

/-- The straight path between two points of a set which contains the segment between them. -/
private def straight {R : Set E} (u v : R) (huv : segment ℝ u.1 v.1 ⊆ R) : Path u v where
  toFun t := ⟨AffineMap.lineMap u.1 v.1 (t : ℝ),
    huv (segment_eq_image_lineMap ℝ u.1 v.1 ▸ mem_image_of_mem _ t.2)⟩
  continuous_toFun :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private theorem straight_mem {R C : Set E} {u v : R} (huv : segment ℝ u.1 v.1 ⊆ R)
    (hC : Convex ℝ C) (hu : u.1 ∈ C) (hv : v.1 ∈ C) (t : I) : (straight u v huv t).1 ∈ C :=
  hC.segment_subset hu hv (segment_eq_image_lineMap ℝ u.1 v.1 ▸ mem_image_of_mem _ t.2)

/-- The union of the faces through a point. -/
private def faceStar (K : SimplicialComplex ℝ E) (o : E) : Set E :=
  ⋃ s ∈ {s ∈ K.faces | o ∈ convexHull ℝ (s : Set E)}, convexHull ℝ (s : Set E)

private theorem starConvex_faceStar (K : SimplicialComplex ℝ E) (o : E) :
    StarConvex ℝ o (faceStar K o) :=
  starConvex_iUnion₂ fun _ hs => (convex_convexHull ℝ _).starConvex hs.2

variable [DecidableEq E]

omit [DecidableEq E] in
/-- The segment of an edge of a face lies in the face. -/
private theorem segment_subset_face (hp : p ∈ T) (hq : q ∈ T) :
    segment ℝ p q ⊆ convexHull ℝ (T : Set E) :=
  segment_subset_convexHull (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq)

/-- A gap from a point of the next edge on a segment of the mesh ends on this segment. -/
private theorem gap_mem_segment (hm : IsMeshed K φ h n) (hj : j < n)
    (hg : IsStageGap K (fun i => h i ∘ φ) j c b) (hc0 : h (j + 1) (φ c) = 0)
    (hpq : {p, q} ∈ K.faces) (hne : p ≠ q) (hc : c ∈ segment ℝ p q) : b ∈ segment ℝ p q := by
  obtain ⟨p', q', hne', hpq', hc', hb'⟩ := hg.1
  have := (hm.isTransverseTo (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩)).pair_eq hpq' hne' hpq hne
    hc' hc hc0
  rwa [← convexHull_pair, ← Finset.coe_pair, this, Finset.coe_pair, convexHull_pair] at hb'

variable [FiniteDimensional ℝ E]

omit [DecidableEq E] in
/-- A component of a trace on a triangle is joined. -/
private theorem joinedIn_trace {f : E → ℝ} (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hs : s ∈ K.faces) (h3 : s.card = 3)
    (hab : b ∈ connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a) :
    JoinedIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a b := by
  classical
  have ha := connectedComponentIn_nonempty_iff.1 ⟨b, hab⟩
  set C := connectedComponentIn ({z | f z = 0} ∩ convexHull ℝ (s : Set E)) a
  have : PathConnectedSpace C := by
    rcases hf.component hd hs h3 ha with ⟨e, -⟩ | ⟨⟨e⟩, -⟩
    · have : PathConnectedSpace (Icc (0 : ℝ) 1) :=
        isPathConnected_iff_pathConnectedSpace.1
          ((convex_Icc 0 1).isPathConnected (nonempty_Icc.2 zero_le_one))
      exact e.surjective.pathConnectedSpace e.continuous
    · exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  let w := PathConnectedSpace.somePath (⟨a, mem_connectedComponentIn ha⟩ : C) ⟨b, hab⟩
  exact ⟨w.map continuous_subtype_val, fun t => connectedComponentIn_subset _ _ (w t).2⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The ends on the edge `j` of the gaps at two corners of one piece are joined in that edge
within the tetrahedron. -/
private theorem joinedIn_gap_ends (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hplain : IsPlainStage K (fun i => h i ∘ φ) j)
    (hgap : ∀ a b, IsStageGap K (fun i => h i ∘ φ) j a b → h (j + 1) (φ a) = 0 → h j (φ b) = 0)
    (hT : T ∈ K.faces) (h4 : T.card = 4) {p' q' : E} (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q)
    (hcp : c ∈ segment ℝ p q) (hp' : p' ∈ T) (hq' : q' ∈ T) (hne' : p' ≠ q')
    (hcp' : c' ∈ segment ℝ p' q')
    (hcc : c' ∈ connectedComponentIn ({z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E)) c)
    (hg : IsStageGap K (fun i => h i ∘ φ) j c b) (hg' : IsStageGap K (fun i => h i ∘ φ) j c' b') :
    JoinedIn ({z | h j (φ z) = 0} ∩ convexHull ℝ (T : Set E)) b b' := by
  have hface : ∀ {u v}, u ∈ T → v ∈ T → ({u, v} : Finset E) ∈ K.faces := fun hu hv =>
    K.down_closed hT (by simp [Finset.insert_subset_iff, hu, hv]) (Finset.insert_nonempty _ _)
  have hedge : ∀ {u v z}, u ∈ T → v ∈ T → u ≠ v → z ∈ segment ℝ u v →
      ∃ t ∈ K.faces, t.card = 2 ∧ z ∈ convexHull ℝ (t : Set E) := fun {u v _} hu hv huv hz =>
    ⟨{u, v}, hface hu hv, Finset.card_pair huv, by rwa [Finset.coe_pair, convexHull_pair]⟩
  have hc0 : h (j + 1) (φ c) = 0 := (connectedComponentIn_nonempty_iff.1 ⟨c', hcc⟩).1
  have hchain := hc.reflTransGen_arePartners hm hD (Finset.mem_Icc.2 ⟨by omega, hj⟩) hT h4
    (hedge hp hq hne hcp) (hedge hp' hq' hne' hcp') hcc
  clear hcc hp' hq' hne' hcp'
  induction hchain generalizing b' with
  | refl =>
    obtain rfl := (hc.existsUnique_gap hm hj₀ hj hplain.1 (hface hp hq) hne hcp (.inr hc0)).unique
      hg hg'
    exact JoinedIn.refl ⟨hgap _ _ hg hc0, segment_subset_face hp hq
      (gap_mem_segment hm hj hg hc0 (hface hp hq) hne hcp)⟩
  | @tail x y _ hxy ih =>
    obtain ⟨s, hs, h3, hsT, hpart⟩ := hxy
    obtain ⟨hx0, hy0⟩ : h (j + 1) (φ x) = 0 ∧ h (j + 1) (φ y) = 0 := hpart.eq_zero
    obtain ⟨p₁, hp₁, q₁, hq₁, hne₁, hx⟩ := hpart.2.2.1
    obtain ⟨p₂, hp₂, q₂, hq₂, hne₂, hy⟩ := hpart.2.2.2
    have hpq₁ := hface (hsT hp₁) (hsT hq₁)
    obtain ⟨d, hd, -⟩ := hc.existsUnique_gap hm hj₀ hj hplain.1 hpq₁ hne₁ hx (.inr hx0)
    have hd0 := hgap _ _ hd hx0
    obtain ⟨d', hd', -⟩ := hc.existsUnique_partner hm (Finset.mem_Icc.2 ⟨hj₀, hj.le⟩) hs h3 hp₁
      hq₁ hne₁ ⟨hd0, gap_mem_segment hm hj hd hx0 hpq₁ hne₁ hx⟩
    obtain rfl := (hc.existsUnique_gap hm hj₀ hj hplain.1 (hface (hsT hp₂) (hsT hq₂)) hne₂ hy
      (.inr hy0)).unique hg' (hplain.2 s hs h3 x d hd (j + 1) j y d' (.inr rfl) (.inl rfl) hpart hd')
    exact (ih hd).trans ((joinedIn_trace (hm.isTransverseTo j (Finset.mem_Icc.2 ⟨hj₀, hj.le⟩))
      (hc.isSmoothNear hm hj.le) hs h3 hd'.2.1).mono
        (inter_subset_inter_right _ (convexHull_mono (Finset.coe_subset.2 hsT))))

omit [FiniteDimensional ℝ E] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A point `z` of the next edge in a tetrahedron whose piece has a corner with a gap to `b`. -/
private def IsTail (K : SimplicialComplex ℝ E) (φ : E → N) (h : ℕ → N → ℝ) (j : ℕ) (T : Finset E)
    (z b : E) : Prop :=
  T ∈ K.faces ∧ T.card = 4 ∧
    ∃ c ∈ connectedComponentIn ({z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E)) z,
      (∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ c ∈ segment ℝ p q) ∧ IsStageGap K (fun i => h i ∘ φ) j c b

omit [FiniteDimensional ℝ E] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Both ends of a tail lie in its tetrahedron. -/
private theorem IsTail.mem {z : E} (hm : IsMeshed K φ h n) (hj : j < n)
    (ht : IsTail K φ h j T z b) :
    z ∈ convexHull ℝ (T : Set E) ∧ b ∈ convexHull ℝ (T : Set E) := by
  obtain ⟨hT, -, c, hc, ⟨p, hp, q, hq, hne, hcp⟩, hg⟩ := ht
  refine ⟨(connectedComponentIn_nonempty_iff.1 ⟨c, hc⟩).2, segment_subset_face hp hq ?_⟩
  exact gap_mem_segment hm hj hg (connectedComponentIn_subset _ _ hc).1
    (K.down_closed hT (by simp [Finset.insert_subset_iff, hp, hq]) (Finset.insert_nonempty _ _))
    hne hcp

omit [FiniteDimensional ℝ E] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The segment of a tail lies in the space. -/
private theorem IsTail.segment_subset {z : E} (hm : IsMeshed K φ h n) (hj : j < n)
    (ht : IsTail K φ h j T z b) : segment ℝ z b ⊆ K.space :=
  ((convex_convexHull ℝ _).segment_subset (ht.mem hm hj).1 (ht.mem hm hj).2).trans
    (K.convexHull_subset_space ht.1)

/-- Every point of the next edge in a tetrahedron has a tail there. -/
private theorem exists_isTail (hc : IsNestedStages O h n) (hKO : φ '' K.space ⊆ O)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hplain : IsPlainStage K (fun i => h i ∘ φ) j) (hT : T ∈ K.faces) (h4 : T.card = 4) {z : E}
    (hz : z ∈ convexHull ℝ (T : Set E)) (hz0 : h (j + 1) (φ z) = 0) :
    ∃ b, IsTail K φ h j T z b := by
  obtain ⟨c, hcc, p, hp, q, hq, hne, hcp⟩ := hc.exists_mem_edge_tetrahedron hKO hm hD
    (Finset.mem_Icc.2 ⟨by omega, hj⟩) hT h4 ⟨hz0, hz⟩
  obtain ⟨b, hb, -⟩ := hc.existsUnique_gap hm hj₀ hj hplain.1
    (K.down_closed hT (by simp [Finset.insert_subset_iff, hp, hq]) (Finset.insert_nonempty _ _))
    hne hcp (.inr (connectedComponentIn_subset _ _ hcc).1)
  exact ⟨b, hT, h4, c, hcc, ⟨p, hp, q, hq, hne, hcp⟩, hb⟩

/-- Two tails at one point differ by a path in the edge `j`. -/
private theorem exists_path_of_tails (hc : IsNestedStages O h n) (hKO : φ '' K.space ⊆ O)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hplain : IsPlainStage K (fun i => h i ∘ φ) j)
    (hgap : ∀ a b, IsStageGap K (fun i => h i ∘ φ) j a b → h (j + 1) (φ a) = 0 → h j (φ b) = 0)
    {z u v : K.space} {T T' : Finset E} (hu : IsTail K φ h j T z u) (hv : IsTail K φ h j T' z v) :
    ∃ δ : Path u v, (∀ t, h j (φ (δ t)) = 0) ∧
      (Path.Homotopic.Quotient.mk (straight z u (hu.segment_subset hm hj))).trans (.mk δ) =
        .mk (straight z v (hv.segment_subset hm hj)) := by
  have same : ∀ {T : Finset E} {u v : K.space} (hu : IsTail K φ h j T z u)
      (hv : IsTail K φ h j T z v), ∃ δ : Path u v, (∀ t, h j (φ (δ t)) = 0) ∧
        (Path.Homotopic.Quotient.mk (straight z u (hu.segment_subset hm hj))).trans (.mk δ) =
          .mk (straight z v (hv.segment_subset hm hj)) := by
    intro T u v hu hv
    obtain ⟨hz, hu'⟩ := hu.mem hm hj
    have hv' := (hv.mem hm hj).2
    obtain ⟨hT, h4, c, hcc, ⟨p, hp, q, hq, hne, hcp⟩, hg⟩ := id hu
    obtain ⟨-, -, c', hcc', ⟨p', hp', q', hq', hne', hcp'⟩, hg'⟩ := id hv
    obtain ⟨w, hw⟩ := joinedIn_gap_ends hc hm hD hj₀ hj hplain hgap hT h4 hp hq hne hcp hp' hq'
      hne' hcp' ((connectedComponentIn_eq hcc).le hcc') hg hg'
    let δ : Path u v :=
      { toFun := fun t => ⟨w t, K.convexHull_subset_space hT (hw t).2⟩
        continuous_toFun := w.continuous.subtype_mk _
        source' := Subtype.ext w.source
        target' := Subtype.ext w.target }
    refine ⟨δ, fun t => (hw t).1, ?_⟩
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine mk_eq_of_starConvex ((convex_convexHull ℝ (T : Set E)).starConvex hz) hz
      (K.convexHull_subset_space hT) _ _ (fun t => ?_) (straight_mem _ (convex_convexHull ℝ _) hz hv')
    rw [Path.trans_apply]
    split_ifs
    exacts [straight_mem _ (convex_convexHull ℝ _) hz hu' _, (hw _).2]
  rcases eq_or_ne T T' with rfl | hTT
  · exact same hu hv
  obtain ⟨hT, h4, c, hcc, -, -⟩ := id hu
  obtain ⟨hT', h4', c', hcc', -, -⟩ := id hv
  set W : Finset E → Set E := fun T => {z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E)
  have hzW : z.1 ∈ W T := connectedComponentIn_nonempty_iff.1 ⟨c, hcc⟩
  have hzW' : z.1 ∈ W T' := connectedComponentIn_nonempty_iff.1 ⟨c', hcc'⟩
  have hzs := K.inter_subset_convexHull hT hT' ⟨hzW.2, hzW'.2⟩
  rw [← Finset.coe_inter] at hzs
  have hsne : (T ∩ T').Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨z, hzs⟩
  have hsK : T ∩ T' ∈ K.faces := K.down_closed hT Finset.inter_subset_left hsne
  have hs4 : (T ∩ T').card < 4 := h4 ▸ Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, fun e => hTT
      (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 e) (by omega))⟩)
  obtain ⟨e, he, he', p, hp, q, hq, hne, hep⟩ : ∃ e,
      e ∈ connectedComponentIn (W T) z ∧ e ∈ connectedComponentIn (W T') z ∧
        ∃ p ∈ T ∩ T', ∃ q ∈ T ∩ T', p ≠ q ∧ e ∈ segment ℝ p q := by
    have hpos := Finset.card_pos.2 hsne
    obtain h1 | h2 | h3 : (T ∩ T').card = 1 ∨ (T ∩ T').card = 2 ∨ (T ∩ T').card = 3 := by omega
    · obtain ⟨v, hv1⟩ := Finset.card_eq_one.1 h1
      rw [hv1, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzs
      exact absurd hzW.1 (hzs ▸ (hm.isTransverseTo (j + 1)
        (Finset.mem_Icc.2 ⟨by omega, hj⟩)).apply_vertex_ne_zero (hv1 ▸ hsK))
    · obtain ⟨p, q, hne, hpq⟩ := Finset.card_eq_two.1 h2
      rw [hpq, Finset.coe_pair, convexHull_pair] at hzs
      exact ⟨z, mem_connectedComponentIn hzW, mem_connectedComponentIn hzW', p,
        by simp [hpq], q, by simp [hpq], hne, hzs⟩
    · obtain ⟨e, he, hpq⟩ := hc.exists_mem_edge hKO hm hD (Finset.mem_Icc.2 ⟨by omega, hj⟩) hsK h3
        (x := z.1) ⟨hzW.1, hzs⟩
      exact ⟨e, connectedComponentIn_mono _ (inter_subset_inter_right _ (convexHull_mono
          (Finset.coe_subset.2 Finset.inter_subset_left))) he,
        connectedComponentIn_mono _ (inter_subset_inter_right _ (convexHull_mono
          (Finset.coe_subset.2 Finset.inter_subset_right))) he, hpq⟩
  obtain ⟨d, hd, -⟩ := hc.existsUnique_gap hm hj₀ hj hplain.1
    (K.down_closed hsK (by simp [Finset.insert_subset_iff, hp, hq]) (Finset.insert_nonempty _ _))
    hne hep (.inr (connectedComponentIn_subset _ _ he).1)
  have hdT : IsTail K φ h j T z d := ⟨hT, h4, e, he,
    ⟨p, Finset.inter_subset_left hp, q, Finset.inter_subset_left hq, hne, hep⟩, hd⟩
  have hdT' : IsTail K φ h j T' z d := ⟨hT', h4', e, he',
    ⟨p, Finset.inter_subset_right hp, q, Finset.inter_subset_right hq, hne, hep⟩, hd⟩
  let d₀ : K.space := ⟨d, K.convexHull_subset_space hT (hdT.mem hm hj).2⟩
  obtain ⟨δ, hδ, hδq⟩ := same (v := d₀) hu hdT
  obtain ⟨δ', hδ', hδq'⟩ := same (u := d₀) hdT' hv
  refine ⟨δ.trans δ', fun t => ?_, ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    exacts [hδ _, hδ' _]
  · rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, hδq, hδq']

/-- Near a point of the space each face through a point passes through it, and so does each piece
of the next edge. -/
private theorem eventually_piece (hc : IsNestedStages O h n) (hKO : φ '' K.space ⊆ O)
    (hm : IsMeshed K φ h n) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj : j < n) (o : E) :
    ∀ᶠ z in 𝓝 o, (∀ s ∈ K.faces, z ∈ convexHull ℝ (s : Set E) → o ∈ convexHull ℝ (s : Set E)) ∧
      ∀ T ∈ K.faces, T.card = 4 → h (j + 1) (φ z) = 0 → z ∈ convexHull ℝ (T : Set E) →
        o ∈ connectedComponentIn ({z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E)) z := by
  have hk : j + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, hj⟩
  have hf := hm.isTransverseTo (j + 1) hk
  have hd := hc.isSmoothNear hm (Nat.succ_le_of_lt hj)
  refine ((eventually_all_finite hm.finite).2 fun s _ => ?_).and
    ((eventually_all_finite hm.finite).2 fun T hT => ?_)
  · by_cases hos : o ∈ convexHull ℝ (s : Set E)
    · exact .of_forall fun _ _ => hos
    · filter_upwards [(s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.isOpen_compl.mem_nhds
        hos] with z hz hzs using absurd hzs hz
  by_cases h4 : T.card = 4
  swap
  · exact .of_forall fun _ h' => absurd h' h4
  set W := {z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E) with hW
  set C := {c ∈ W | ∃ t ∈ K.faces, t.card = 2 ∧ c ∈ convexHull ℝ (t : Set E)} with hC
  have hCf : C.Finite := by
    refine ((hm.finite.sep fun t => t.card = 2).biUnion fun t ht =>
      hf.finite_edge hd ht.1 ht.2).subset ?_
    rintro z ⟨hz, t, ht, ht2, hzt⟩
    exact mem_biUnion (show t ∈ {t ∈ K.faces | t.card = 2} from ⟨ht, ht2⟩) ⟨hz.1, hzt⟩
  have hWc : IsClosed W := by
    rw [hW, inter_comm]
    exact (hd.continuousOn.mono (K.convexHull_subset_space hT)).preimage_isClosed_of_isClosed
      (T.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed isClosed_singleton
  have hev : ∀ᶠ z in 𝓝 o, ∀ c ∈ C, z ∈ connectedComponentIn W c → o ∈ connectedComponentIn W c := by
    refine (eventually_all_finite hCf).2 fun c hcC => ?_
    by_cases hoc : o ∈ connectedComponentIn W c
    · exact .of_forall fun _ _ => hoc
    have hcl : IsClosed (connectedComponentIn W c) :=
      closure_subset_iff_isClosed.1 ((isPreconnected_connectedComponentIn.closure
        ).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hcC.1))
        (closure_minimal (connectedComponentIn_subset _ _) hWc))
    filter_upwards [hcl.isOpen_compl.mem_nhds hoc] with z hz hzc using absurd hzc hz
  filter_upwards [hev] with z hz _ hz0 hzT
  obtain ⟨c, hcc, p, hp, q, hq, hne, hcp⟩ :=
    hc.exists_mem_edge_tetrahedron hKO hm hD hk hT h4 ⟨hz0, hzT⟩
  have heq := connectedComponentIn_eq hcc
  rw [heq]
  exact hz c ⟨connectedComponentIn_subset _ _ hcc, {p, q},
    K.down_closed hT (by simp [Finset.insert_subset_iff, hp, hq]) (Finset.insert_nonempty _ _),
    Finset.card_pair hne, by rwa [Finset.coe_pair, convexHull_pair]⟩
    (heq ▸ mem_connectedComponentIn ⟨hz0, hzT⟩)

/-- **Carried edges.** If each gap of a plain stage from the next edge leads to the edge of the
stage, then the loops of the next edge are carried by the gaps to loops of this edge. -/
theorem edgesCarried_of_gaps (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n)
    (hKO : φ '' K.space ⊆ O) (hD : HasDiscPieces K (fun i => h i ∘ φ) n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hplain : IsPlainStage K (fun i => h i ∘ φ) j)
    (hgap : ∀ a b, IsStageGap K (fun i => h i ∘ φ) j a b → h (j + 1) (φ a) = 0 → h j (φ b) = 0) :
    EdgesCarried h j := by
  let f : C(K.space, N) :=
    ⟨_, hm.isMesh.isSmoothComplex.continuousOn.domRestrict⟩
  have hint : ∀ y, h (j + 1) y = 0 → y ∈ interior (φ '' K.space) := fun y hy =>
    hc.subset_interior hm (Nat.succ_le_of_lt hj) (show h (j + 1) y = 0 from hy).ge
  -- every point has a tail
  have hex : ∀ z : K.space, h (j + 1) (f z) = 0 →
      ∃ b : K.space, ∃ T, IsTail K φ h j T z b := by
    intro z hz
    obtain ⟨T, hT, h4, w, hw, hwz⟩ :=
      hm.isMesh.isSmoothComplex.exists_mem_tetrahedron (hint _ hz)
    obtain rfl : w = z.1 := hm.isMesh.injOn (K.convexHull_subset_space hT hw) z.2 hwz
    obtain ⟨b, hb⟩ := exists_isTail hc hKO hm hD hj₀ hj hplain hT h4 hw hz
    exact ⟨⟨b, K.convexHull_subset_space hT (hb.mem hm hj).2⟩, T, hb⟩
  choose e S hS using hex
  -- along paths in the next edge the tails change by paths in the edge `j`
  have hloop : ∀ {u v : K.space} (g : Path u v) (hg : ∀ t, h (j + 1) (f (g t)) = 0)
      (hu : h (j + 1) (f u) = 0) (hv : h (j + 1) (f v) = 0),
      ∃ δ : Path (e u hu) (e v hv), (∀ t, h j (f (δ t)) = 0) ∧
        (Path.Homotopic.Quotient.mk (straight u _ ((hS u hu).segment_subset hm hj))).trans (.mk δ) =
          (Path.Homotopic.Quotient.mk g).trans
            (.mk (straight v _ ((hS v hv).segment_subset hm hj))) := by
    intro u v g hg hu hv
    let q : ∀ t, Path.Homotopic.Quotient (g t) (e (g t) (hg t)) := fun t =>
      .mk (straight _ _ ((hS (g t) (hg t)).segment_subset hm hj))
    let P : I → I → Prop := fun t r => ∃ δ : Path (e (g t) (hg t)) (e (g r) (hg r)),
      (∀ i, h j (f (δ i)) = 0) ∧
        (q t).trans (.mk δ) = (Path.Homotopic.Quotient.mk (g.subpath t r)).trans (q r)
    have htrans : ∀ t r l, P t r → P r l → P t l := by
      rintro t r l ⟨δ, hδ, hδq⟩ ⟨δ', hδ', hδq'⟩
      refine ⟨δ.trans δ', fun i => ?_, ?_⟩
      · rw [Path.trans_apply]
        split_ifs
        exacts [hδ _, hδ' _]
      · rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, hδq,
          Path.Homotopic.Quotient.trans_assoc, hδq', ← Path.Homotopic.Quotient.trans_assoc,
          ← Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath g t r l⟩]
    have hsymm : ∀ t r, P t r → P r t := by
      rintro t r ⟨δ, hδ, hδq⟩
      refine ⟨δ.symm, fun i => hδ _, ?_⟩
      rw [← Path.symm_subpath g t r, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_symm]
      calc (q r).trans (Path.Homotopic.Quotient.symm (.mk δ))
          = (Path.Homotopic.Quotient.symm (.mk (g.subpath t r))).trans
              ((((Path.Homotopic.Quotient.mk (g.subpath t r)).trans (q r))).trans
                (Path.Homotopic.Quotient.symm (.mk δ))) := by
            simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
              Path.Homotopic.Quotient.refl_trans]
        _ = _ := by
            rw [← hδq, Path.Homotopic.Quotient.trans_assoc (q t),
              Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    have hlocal : ∀ t, ∀ᶠ r in 𝓝 t, P t r ∧ P r t := by
      intro t
      set o := (g t).1
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        ((continuous_subtype_val.comp g.continuous).continuousAt.eventually
          (eventually_piece hc hKO hm hD hj o))
      refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun r hr => ?_⟩
      suffices h' : P t r from ⟨h', hsymm _ _ h'⟩
      set T := S (g r) (hg r)
      have hTr := hS (g r) (hg r)
      obtain ⟨hrT, hbT⟩ := hTr.mem hm hj
      have hcomp := (hball hr).2 T hTr.1 hTr.2.1 (hg r) hrT
      have hTt : IsTail K φ h j T o (e (g r) (hg r)) := by
        obtain ⟨hT, h4, c, hcc, hpq⟩ := hTr
        exact ⟨hT, h4, c, (connectedComponentIn_eq hcomp).le hcc, hpq⟩
      obtain ⟨δ, hδ, hδq⟩ :=
        exists_path_of_tails hc hKO hm hD hj₀ hj hplain hgap (hS (g t) (hg t)) hTt
      refine ⟨δ, hδ, ?_⟩
      rw [show (q t).trans (.mk δ) = _ from hδq, ← Path.Homotopic.Quotient.mk_trans]
      have hmem : ∀ {s : Finset E}, s ∈ K.faces → o ∈ convexHull ℝ (s : Set E) →
          ∀ {z}, z ∈ convexHull ℝ (s : Set E) → z ∈ faceStar K o := fun hs ho _ hz =>
        mem_biUnion (show _ ∈ {s ∈ K.faces | o ∈ convexHull ℝ (s : Set E)} from ⟨hs, ho⟩) hz
      have hoT := (hTt.mem hm hj).1
      refine mk_eq_of_starConvex (starConvex_faceStar K o) (hmem hTr.1 hoT hoT) ?_ _ _ ?_ fun i => ?_
      · exact iUnion₂_subset fun s hs => K.convexHull_subset_space hs.1
      · exact fun i => hmem hTr.1 hoT (straight_mem _ (convex_convexHull ℝ _) hoT hbT i)
      have hsub : ∀ i, (g.subpath t r i : E) ∈ faceStar K o := fun i => by
        obtain ⟨l, hl, hle⟩ : g.subpath t r i ∈ g '' uIcc t r :=
          Path.range_subpath g t r ▸ mem_range_self i
        obtain ⟨s, hs, hls⟩ := SimplicialComplex.mem_space_iff.1 (g l).2
        rw [← hle]
        refine hmem hs ((hball ?_).1 s hs hls) hls
        rw [Subtype.dist_eq] at hr ⊢
        exact (Real.dist_le_of_mem_uIcc hl left_mem_uIcc).trans_lt (by rwa [dist_comm] at hr)
      rw [Path.trans_apply]
      split_ifs
      exacts [hsub _, hmem hTr.1 hoT (straight_mem _ (convex_convexHull ℝ _) hrT hbT _)]
    have hall : P 0 1 :=
      PreconnectedSpace.induction₂' P hlocal ⟨htrans⟩ 0 1
    obtain ⟨g, hg₀, hg₁⟩ := g
    subst hg₀ hg₁
    obtain ⟨δ, hδ, hδq⟩ := hall
    refine ⟨δ, hδ, hδq.trans ?_⟩
    congr 2
    ext i
    simp [Path.subpath]
  intro x hx
  obtain ⟨u, hu, rfl⟩ := interior_subset (hint x hx)
  lift u to K.space using hu
  obtain ⟨hTu, h4, c, hcc, ⟨p, hp, q, hq, hne, hcp⟩, hg⟩ := hS u hx
  obtain ⟨huT, hbT⟩ := (hS u hx).mem hm hj
  have hc0 := (connectedComponentIn_subset _ _ hcc).1
  set T := S u hx
  set b := e u hx
  -- a path to the edge in the stage
  obtain ⟨w, hw⟩ : JoinedIn ({z | 0 ≤ h j (φ z)} ∩ convexHull ℝ (T : Set E)) u.1 b.1 := by
    refine JoinedIn.trans (y := c) ?_ (JoinedIn.mono ?_ (subset_inter
      (hc.segment_gap_subset hg hj) ((convex_convexHull ℝ _).segment_subset
        (connectedComponentIn_subset _ _ hcc).2 hbT)))
    swap
    · exact JoinedIn.of_segment_subset Subset.rfl
    obtain ⟨d, -⟩ := hD (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩) T hTu h4 u.1
      (connectedComponentIn_nonempty_iff.1 ⟨c, hcc⟩)
    have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall 0 1).isPathConnected (nonempty_closedBall.2 zero_le_one))
    have : PathConnectedSpace
        (connectedComponentIn ({z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E)) u.1) :=
      d.surjective.pathConnectedSpace d.continuous
    let w := PathConnectedSpace.somePath
      (⟨u.1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨c, hcc⟩)⟩ :
        connectedComponentIn ({z | h (j + 1) (φ z) = 0} ∩ convexHull ℝ (T : Set E)) u.1) ⟨c, hcc⟩
    refine ⟨w.map continuous_subtype_val, fun t => ?_⟩
    obtain ⟨h0, hT'⟩ := connectedComponentIn_subset _ _ (w t).2
    exact ⟨(hc.pos_of_lt (Nat.lt_succ_self j) hj (show h (j + 1) (φ (w t)) = 0 from h0).ge).le, hT'⟩
  let π : Path u b :=
    { toFun := fun t => ⟨w t, K.convexHull_subset_space hTu (hw t).2⟩
      continuous_toFun := w.continuous.subtype_mk _
      source' := Subtype.ext w.source
      target' := Subtype.ext w.target }
  refine ⟨f b, hgap _ _ hg hc0, π.map f.continuous, fun t => (hw t).1, fun γ hγ => ?_⟩
  have : Nonempty E := ⟨0⟩
  have hγK : ∀ t, γ t ∈ φ '' K.space := fun t => interior_subset (hint _ (hγ t))
  have hinv : ∀ z : K.space, Function.invFunOn φ K.space (φ z) = z := fun z =>
    hm.isMesh.injOn.leftInvOn_invFunOn z.2
  let g : Path u u :=
    { toFun := fun t => ⟨Function.invFunOn φ K.space (γ t), Function.invFunOn_mem (hγK t)⟩
      continuous_toFun := ((Canon.continuousOn_invFunOn hm.isMesh.isSmoothComplex.isCompact_space
        hm.isMesh.isSmoothComplex.continuousOn hm.isMesh.injOn).comp_continuous γ.continuous
          hγK).subtype_mk _
      source' := Subtype.ext (by simp [hinv u])
      target' := Subtype.ext (by simp [hinv u]) }
  have hgγ : ∀ t, f (g t) = γ t := fun t => Function.invFunOn_eq (hγK t)
  obtain ⟨δ, hδ, hδq⟩ := hloop g (fun t => by rw [hgγ]; exact hγ t) hx hx
  rw [mk_eq_of_starConvex ((convex_convexHull ℝ (T : Set E)).starConvex huT) huT
    (K.convexHull_subset_space hTu) (straight u b _) π
    (straight_mem _ (convex_convexHull ℝ _) huT hbT) fun t => (hw t).2] at hδq
  refine ⟨δ.map f.continuous, hδ, ?_⟩
  have hhom : g.Homotopic (π.trans (δ.trans π.symm)) := Path.Homotopic.Quotient.eq.1 <| by
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc, hδq,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  have hmap := hhom.map f
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hmap
  rwa [show γ = g.map f.continuous from Path.ext (funext fun t => (hgγ t).symm)]

end NormalSurfaces.TorusFiniteness

end
