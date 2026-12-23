/-
The side left at the corners consists of balls.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.CornerZones
import Canon.NormalSurfaces.Closing.Proofs.Columns
import Canon.NormalSurfaces.Crushing.Proofs.Filling
import Canon.NormalSurfaces.Filling.Proofs.StateSides

/-!
# The side left at the corners

In a state that leaves corner zones the ball over the part at an uncoloured corner is the standard
ball at that corner, carried over by a map that keeps the faces and agrees on glued faces.  So the
balls at the corners of one vertex fit together as the standard ones do, to the ball round the
vertex, and the other side is a disjoint union of balls.

## Main results

* `NormalSurfaces.State.HasCornerZones.hasBallSide`: the other side consists of balls.
-/

open Set Topology NormalSurface BallCut TetrahedralGluing

namespace NormalSurfaces

/-- A map of the boundary part of the standard ball at a corner onto a part extends over the
balls. -/
private theorem exists_blockMap {a : Fin 4} {side : Bool → Set (stdSimplex ℝ (Fin 4))}
    (F : BallFilling simplexBoundary side) {i : F.index} (hi : F.colour i = false)
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)}
    (hc : ContinuousOn ψ (cornerBody a ∩ simplexBoundary))
    (hb : BijOn ψ (cornerBody a ∩ simplexBoundary) (F.part i))
    (hs : ∀ y ∈ cornerBody a ∩ simplexBoundary, ψ y ∈ side true ↔ y ∈ cornerFloor a) :
    ∃ Ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4), ContinuousOn Ψ (cornerBody a) ∧
      BijOn Ψ (cornerBody a) (F.block i) ∧ EqOn Ψ ψ (cornerBody a ∩ simplexBoundary) := by
  have := F.finite
  have hsub : cornerFloor a ∩ simplexBoundary ⊆ cornerBody a ∩ simplexBoundary :=
    inter_subset_inter_left _ (cornerFloor_subset a)
  have hcircle : IsConnected (cornerFloor a ∩ simplexBoundary) := by
    have h := isConnected_inter_of_isBallPair (isBallPair_cornerFloor a)
    rwa [← inter_assoc, inter_self] at h
  obtain ⟨j, hj⟩ := exists_subset_of_isConnected_of_subset_iUnion
    (F := fun j : {j // F.colour j = true} => F.part j) (fun j => F.isClosed_part j)
    (fun k l h => F.disjoint_part k l (fun e => h (Subtype.ext e)) (k.2.trans l.2.symm))
    (hcircle.image ψ (hc.mono hsub)) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [F.iUnion_part]
      exact (hs y (hsub hy)).2 hy.1)
  have hij : i ≠ j := fun e => by simp [e, j.2] at hi
  have hmeet : ∀ k, F.colour k = true →
      F.part i ∩ F.part k ⊆ ψ '' (cornerFloor a ∩ simplexBoundary) := by
    rintro k hk x ⟨hxi, hxk⟩
    obtain ⟨y, hy, rfl⟩ := hb.surjOn hxi
    exact mem_image_of_mem ψ ⟨(hs y hy).1 (F.iUnion_part true ▸ mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩), hy.2⟩
  have hseam : ψ '' (cornerFloor a ∩ simplexBoundary) = F.part i ∩ F.part j :=
    Subset.antisymm (subset_inter ((image_mono hsub).trans hb.image_eq.subset) hj) (hmeet j j.2)
  have hcap : IsBallPair (EuclideanSpace ℝ (Fin 2)) (F.block i ∩ F.block j)
      (F.part i ∩ F.part j) :=
    F.isBallPair_cap i j hij (hseam ▸ hcircle.nonempty.image ψ)
  have hrim : F.part i ∪ ⋃ k : {k // k ≠ i}, F.block i ∩ F.block k =
      F.part i ∪ F.block i ∩ F.block j := by
    refine congrArg (F.part i ∪ ·) (Subset.antisymm (iUnion_subset fun k => ?_)
      (subset_iUnion (fun k : {k // k ≠ i} => F.block i ∩ F.block k) ⟨j, hij.symm⟩))
    by_cases hkj : (k : F.index) = j
    · rw [hkj]
    intro x hx
    exfalso
    refine Set.disjoint_left.1 (F.disjoint_block i k k.2.symm ?_) hx.1 hx.2
    rw [Set.disjoint_left]
    intro z hzi hzk
    cases hk : F.colour k
    · exact Set.disjoint_left.1 (F.disjoint_part i k k.2.symm (hi.trans hk.symm)) hzi hzk
    · exact Set.disjoint_left.1 (F.disjoint_part k j hkj (hk.trans j.2.symm)) hzk
        (hj (hmeet k hk ⟨hzi, hzk⟩))
  obtain ⟨F₁, hF₁c, hF₁b, hF₁0, -⟩ := exists_extend_cells (ι := Unit)
    (E := EuclideanSpace ℝ (Fin 2))
    ((isBallPair_cornerBody a).isClosed.inter F.isClosed_sphere)
    (fun _ => isBallPair_cornerFloor a) (fun _ => hcap) (fun _ => by
      ext x
      exact ⟨fun h => ⟨h.1, h.1, h.2.2⟩, fun h => ⟨h.1, cornerFloor_subset a h.1, h.2.2⟩⟩)
    (fun _ => by
      ext x
      refine ⟨fun h => ⟨h.1, h.2, ?_⟩, fun h => ⟨h.1, h.2.1⟩⟩
      exact (F.block_inter j).subset ⟨h.1.2, F.part_subset i h.2⟩)
    (fun k l h => absurd rfl h) (fun k l h => absurd rfl h) hc hb (fun _ => by
      rw [inter_eq_right.2 inter_subset_left, hseam, inter_eq_right.2
        (inter_subset_inter (F.part_subset_block i) (F.part_subset_block j))])
  rw [iUnion_const] at hF₁c hF₁b
  have hT : cornerBody a ∩ (cornerBody a ∩ simplexBoundary ∪ cornerFloor a) =
      cornerBody a ∩ simplexBoundary ∪ cornerFloor a :=
    inter_eq_right.2 (union_subset inter_subset_left (cornerFloor_subset a))
  have hT' : F.block i ∩ (F.part i ∪ ⋃ k : {k // k ≠ i}, F.block i ∩ F.block k) =
      F.part i ∪ F.block i ∩ F.block j := by
    rw [hrim, inter_eq_right.2 (union_subset (F.part_subset_block i) inter_subset_left)]
  rw [iUnion_const] at hF₁b
  obtain ⟨Ψ, hΨc, hΨb, hΨe⟩ := exists_extend_ball (isBallPair_cornerBody a) (F.isBallPair_block i)
    (f := F₁) (by rwa [hT]) (by rwa [hT, hT'])
  exact ⟨Ψ, hΨc, hΨb, fun y hy => (hΨe (hT.superset (.inl hy))).trans (hF₁0 hy)⟩

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace State

variable {Q : State g N}

/-- The corners at one vertex have one colour. -/
private theorem corner_mem_congr {t t' : τ} {a a' : Fin 4}
    (h : g.endPair (t, a, a) = g.endPair (t', a', a')) :
    Point.corner N a ∈ Q.pts t ↔ Point.corner N a' ∈ Q.pts t' :=
  iff_of_eq (congrArg (Quot.lift (fun x : τ × Fin 4 × Fin 4 => Point.corner N x.2.1 ∈ Q.pts x.1)
    fun x y ⟨c, hc, _, he⟩ => propext (by
      subst he
      rw [← Point.map_corner]
      exact Q.mem_map (x.1, c) _ (by simp [Point.OnFace, Point.corner, hc]))) h)

/-- The uncoloured corners. -/
private abbrev OpenCorner (Q : State g N) := {x : τ × Fin 4 // Point.corner N x.2 ∉ Q.pts x.1}

/-- Maps of the standard balls onto the balls of a filling at the uncoloured corners, keeping the
faces and agreeing on glued faces. -/
private structure CornerBlocks (Q : State g N)
    (F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)) where
  /-- The ball at a corner. -/
  index : ∀ x : Q.OpenCorner, (F x.1.1).index
  /-- It is on the side left. -/
  colour : ∀ x, (F x.1.1).colour (index x) = false
  /-- Its part is the part at the corner. -/
  part_eq : ∀ x, (F x.1.1).part (index x) =
    Q.dual.boundaryPart x.1.1 (Point.corner N x.1.2)
  /-- The map. -/
  map : Q.OpenCorner → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)
  /-- It is continuous. -/
  continuousOn : ∀ x, ContinuousOn (map x) (cornerBody x.1.2)
  /-- It is onto the ball, one to one. -/
  bijOn : ∀ x, BijOn (map x) (cornerBody x.1.2) ((F x.1.1).block (index x))
  /-- It keeps the faces. -/
  eq_zero_iff : ∀ x, ∀ y ∈ cornerBody x.1.2, ∀ c,
    (map x y : Fin 4 → ℝ) c = 0 ↔ (y : Fin 4 → ℝ) c = 0
  /-- It agrees on glued faces. -/
  glue : ∀ (x : Q.OpenCorner) c, ∀ y ∈ cornerBody x.1.2, (y : Fin 4 → ℝ) c = 0 →
    ∃ x' : Q.OpenCorner, x'.1.1 = (g.partner (x.1.1, c)).1 ∧
      permPoint (g.vertexMap (x.1.1, c)) y ∈ cornerBody x'.1.2 ∧
      map x' (permPoint (g.vertexMap (x.1.1, c)) y) =
        permPoint (g.vertexMap (x.1.1, c)) (map x y)

/-- The maps of the boundaries extend over the balls. -/
private theorem HasCornerZones.exists_cornerBlocks (hz : Q.HasCornerZones)
    (F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)) : Nonempty (Q.CornerBlocks F) := by
  classical
  obtain ⟨ψ, hψ⟩ := hz.exists_boundaryMaps
  have hidx : ∀ x : Q.OpenCorner, ∃ i, (F x.1.1).colour i = false ∧
      (F x.1.1).part i = Q.dual.boundaryPart x.1.1 (Point.corner N x.1.2) := fun x =>
    exists_index_boundaryPart (F x.1.1) (b := false) x.2
  choose i hi hpart using hidx
  have hext : ∀ x : Q.OpenCorner, ∃ Ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
      ContinuousOn Ψ (cornerBody x.1.2) ∧
      BijOn Ψ (cornerBody x.1.2) ((F x.1.1).block (i x)) ∧
      EqOn Ψ (ψ x.1.1 x.1.2) (cornerBody x.1.2 ∩ simplexBoundary) := fun x => by
    obtain ⟨h1, h2, -, h4, -⟩ := hψ x.1.1 x.1.2 x.2
    exact exists_blockMap (F x.1.1) (hi x) h1 (hpart x ▸ h2) h4
  choose Ψ hΨc hΨb hΨe using hext
  refine ⟨⟨i, hi, hpart, Ψ, hΨc, hΨb, fun x y hy c => ?_, fun x c y hy hc => ?_⟩⟩
  · by_cases hy' : y ∈ simplexBoundary
    · rw [hΨe x ⟨hy, hy'⟩]
      exact (hψ _ _ x.2).2.2.1 y ⟨hy, hy'⟩ c
    refine ⟨fun h => absurd ?_ hy', fun h => absurd ⟨c, h⟩ hy'⟩
    have h' : Ψ x y ∈ (F x.1.1).part (i x) :=
      ((F x.1.1).block_inter (i x)).subset ⟨(hΨb x).mapsTo hy, c, h⟩
    obtain ⟨y', hy', e⟩ := (hψ _ _ x.2).2.1.surjOn (hpart x ▸ h')
    exact (hΨb x).injOn hy'.1 hy ((hΨe x hy').trans e) ▸ hy'.2
  · have hca : c ≠ x.1.2 := ne_of_mem_cornerBody_faceSet hy hc
    have hmem : permPoint (g.vertexMap (x.1.1, c)) y ∈
        cornerBody (g.vertexMap (x.1.1, c) x.1.2) := by
      show (3 : ℝ) / 4 ≤ (permPoint _ y : Fin 4 → ℝ) _
      rw [permPoint_apply]
      exact hy
    refine ⟨⟨((g.partner (x.1.1, c)).1, g.vertexMap (x.1.1, c) x.1.2),
      corner_notMem_map (f := (x.1.1, c)) hca.symm x.2⟩, rfl, hmem, ?_⟩
    rw [hΨe _ ⟨hmem, g.vertexMap (x.1.1, c) c, by rw [permPoint_apply]; exact hc⟩,
      hΨe x ⟨hy, c, hc⟩]
    exact (hψ _ _ x.2).2.2.2.2 c hca y ⟨hy, hc⟩

variable {F : ∀ t, BallFilling simplexBoundary (Q.faceSides t)}

/-- The balls at the corners of one tetrahedron are apart. -/
private theorem CornerBlocks.eq_of_map_eq (B : Q.CornerBlocks F) (hz : Q.HasCornerZones)
    {x x' : Q.OpenCorner} (hx : x.1.1 = x'.1.1) {y y' : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ cornerBody x.1.2) (hy' : y' ∈ cornerBody x'.1.2) (e : B.map x y = B.map x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨⟨t, a⟩, ha⟩ := x
  obtain ⟨⟨t', a'⟩, ha'⟩ := x'
  obtain rfl : t = t' := hx
  have hii : B.index ⟨(t, a), ha⟩ = B.index ⟨(t, a'), ha'⟩ := by
    by_contra hne
    exact Set.disjoint_left.1 ((F t).disjoint_block_of_colour hne
        ((B.colour ⟨(t, a), ha⟩).trans (B.colour ⟨(t, a'), ha'⟩).symm))
      ((B.bijOn ⟨(t, a), ha⟩).mapsTo hy) (e ▸ (B.bijOn ⟨(t, a'), ha'⟩).mapsTo hy')
  have hconn : Q.dual.Conn t (Point.corner N a) (Point.corner N a') := by
    by_contra hne
    have h := centre_mem_boundaryPart (Q := Q.dual) ha'
    exact Set.disjoint_left.1 (disjoint_boundaryPart hne)
      ((B.part_eq ⟨(t, a), ha⟩).subset ((congrArg (F t).part hii).superset
        ((B.part_eq ⟨(t, a'), ha'⟩).superset h))) h
  obtain rfl : a = a' :=
    hz.inCornerGap_unique ((hz.dual_conn_corner_iff ha).1 hconn) (inCornerGap_corner ha')
  exact ⟨rfl, (B.bijOn ⟨(t, a), ha⟩).injOn hy hy' e⟩

/-- The glued balls at the corners have the fibres of the standard balls. -/
private theorem CornerBlocks.mk_eq_iff (B : Q.CornerBlocks F) (hz : Q.HasCornerZones)
    (x x' : Q.OpenCorner) {y y' : stdSimplex ℝ (Fin 4)} (hy : y ∈ cornerBody x.1.2)
    (hy' : y' ∈ cornerBody x'.1.2) :
    (Quot.mk g.Glued ⟨x.1.1, B.map x y⟩ : g.space) = Quot.mk _ ⟨x'.1.1, B.map x' y'⟩ ↔
      (Quot.mk g.Glued ⟨x.1.1, y⟩ : g.space) = Quot.mk _ ⟨x'.1.1, y'⟩ := by
  constructor
  · intro h
    obtain ⟨w, hw, z, hz', e, he⟩ := mem_of_mk_eq
      (S := {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | ∃ w : Q.OpenCorner, w.1.1 = p.1 ∧
        ∃ z ∈ cornerBody w.1.2, p.2 = B.map w z ∧
          Quot.mk g.Glued ⟨p.1, z⟩ = (Quot.mk g.Glued ⟨x.1.1, y⟩ : g.space)})
      (fun p hp q hpq => by
        obtain ⟨w, hw, z, hz', e, he⟩ := hp
        obtain ⟨c, hc, hq, hq'⟩ := (g.glued_iff p q).1 hpq
        rw [e, B.eq_zero_iff w z hz'] at hc
        obtain ⟨w', hw', hmem, hΨ⟩ := B.glue w c z hz' hc
        rw [hw] at hw' hmem hΨ
        refine ⟨w', hw'.trans hq, _, hmem, by rw [hq', e, hΨ], ?_⟩
        rw [← he]
        exact (Quot.sound ((g.glued_iff ⟨p.1, z⟩
          ⟨q.1, permPoint (g.vertexMap (p.1, c)) z⟩).2 ⟨c, hc, hq, rfl⟩)).symm)
      ⟨x, rfl, y, hy, rfl, rfl⟩ h
    obtain ⟨rfl, rfl⟩ := B.eq_of_map_eq hz hw hz' hy' e.symm
    exact he.symm
  · intro h
    obtain ⟨w, hw, hwK, he⟩ := mem_of_mk_eq
      (S := {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | ∃ w : Q.OpenCorner, w.1.1 = p.1 ∧
        p.2 ∈ cornerBody w.1.2 ∧
          Quot.mk g.Glued ⟨p.1, B.map w p.2⟩ =
            (Quot.mk g.Glued ⟨x.1.1, B.map x y⟩ : g.space)})
      (fun p hp q hpq => by
        obtain ⟨w, hw, hwK, he⟩ := hp
        obtain ⟨c, hc, hq, hq'⟩ := (g.glued_iff p q).1 hpq
        obtain ⟨w', hw', hmem, hΨ⟩ := B.glue w c p.2 hwK hc
        rw [hw] at hw' hmem hΨ
        refine ⟨w', hw'.trans hq, hq' ▸ hmem, ?_⟩
        rw [← he, hq', hΨ]
        exact (Quot.sound ((g.glued_iff ⟨p.1, B.map w p.2⟩
          ⟨q.1, permPoint (g.vertexMap (p.1, c)) (B.map w p.2)⟩).2
            ⟨c, (B.eq_zero_iff w _ hwK c).2 hc, hq, rfl⟩)).symm)
      ⟨x, rfl, hy, rfl⟩ h
    have hx : w = x' :=
      Subtype.ext (Prod.ext hw (eq_of_three_quarters_le (y := y') hwK hy'))
    subst hx
    exact he.symm

/-- The glued balls at the corners of one vertex. -/
private def CornerBlocks.ball (B : Q.CornerBlocks F) (v : g.EndPair) : Set g.space :=
  (fun p : Σ x : Q.OpenCorner, cornerBody x.1.2 => Quot.mk g.Glued ⟨p.1.1.1, B.map p.1 p.2⟩) ''
    {p | g.endPair (p.1.1.1, p.1.1.2, p.1.1.2) = v}

/-- The balls at two vertices are apart. -/
private theorem CornerBlocks.disjoint_ball (B : Q.CornerBlocks F) (hz : Q.HasCornerZones)
    {v v' : g.EndPair} (hne : v ≠ v') : Disjoint (B.ball v) (B.ball v') := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  refine Set.disjoint_left.1 (disjoint_cornerCap hne)
    (show Quot.mk g.Glued ⟨p.1.1.1, p.2.1⟩ ∈ cornerCap g v from ⟨_, _, _, rfl, p.2.2, hp⟩) ?_
  rw [(B.mk_eq_iff hz p.1 q.1 p.2.2 q.2.2).1 e.symm]
  exact ⟨_, _, _, rfl, q.2.2, hq⟩

/-- The balls at the corners of one vertex make a ball. -/
private theorem CornerBlocks.exists_isBallPair [Finite τ] (B : Q.CornerBlocks F)
    (hM : TopManifold.IsClosedManifold 3 g.space) (hz : Q.HasCornerZones) (x₀ : Q.OpenCorner) :
    ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3))
      (B.ball (g.endPair (x₀.1.1, x₀.1.2, x₀.1.2))) R := by
  have := Fintype.ofFinite τ
  have : T2Space g.space := hM.2.1
  set vtx : Q.OpenCorner → g.EndPair := fun x => g.endPair (x.1.1, x.1.2, x.1.2)
  obtain ⟨T, hT⟩ := exists_isBallPair_vertexBall hM x₀.1.1 x₀.1.2
  rw [← cornerCap_eq_vertexBall] at hT
  let J := {x : Q.OpenCorner // vtx x = vtx x₀}
  let P := (x : J) × cornerBody x.1.1.2
  have : ∀ x : J, CompactSpace (cornerBody x.1.1.2) := fun x =>
    isCompact_iff_compactSpace.1 (isBallPair_cornerBody x.1.1.2).isCompact
  let G : P → g.space := fun p => Quot.mk g.Glued ⟨p.1.1.1.1, B.map p.1.1 p.2⟩
  let S : P → g.space := fun p => Quot.mk g.Glued ⟨p.1.1.1.1, p.2.1⟩
  have hG : Continuous G := continuous_sigma fun x => continuous_quot_mk.comp
    ((continuous_tetrahedronMk x.1.1.1).comp (B.continuousOn x.1).domRestrict)
  have hS : Continuous S := continuous_sigma fun x =>
    continuous_quot_mk.comp ((continuous_tetrahedronMk x.1.1.1).comp continuous_subtype_val)
  have hr : range S = cornerCap g (vtx x₀) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, _, _, rfl, p.2.2, p.1.2⟩
    · rintro ⟨t, a, y, rfl, hy, hv⟩
      exact ⟨⟨⟨⟨(t, a), fun h => x₀.2 ((corner_mem_congr hv).1 h)⟩, hv⟩, y, hy⟩, rfl⟩
  have hfib : ∀ p q : P, G p = G q ↔ S p = S q := fun p q =>
    B.mk_eq_iff hz p.1.1 q.1.1 p.2.2 q.2.2
  have h := isBallPair_of_fibres hG hS hfib hr hT (T' := G '' {p | S p ∈ T})
    fun p => ⟨fun ⟨q, hq, e⟩ => (hfib _ _).1 e ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  refine ⟨G '' {p | S p ∈ T}, ?_⟩
  convert h using 1
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, hx, rfl⟩
    exact ⟨⟨⟨x, hx⟩, y⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p.1.1, p.2⟩, p.1.2, rfl⟩

/-- **The side left at the corners is a disjoint union of balls.** -/
theorem HasCornerZones.hasBallSide [Finite τ] (hM : TopManifold.IsClosedManifold 3 g.space)
    (hz : Q.HasCornerZones) : HasBallSide g Q.faceSides false := by
  classical
  have := Fintype.ofFinite τ
  intro F
  obtain ⟨B⟩ := hz.exists_cornerBlocks F
  let vtx : Q.OpenCorner → g.EndPair := fun x => g.endPair (x.1.1, x.1.2, x.1.2)
  have : Finite (range vtx) := (finite_range vtx).to_subtype
  refine ⟨range vtx, inferInstance, fun v => B.ball v.1,
    fun v v' hne => B.disjoint_ball hz fun e => hne (Subtype.ext e), ?_, ?_⟩
  · rintro ⟨_, x₀, rfl⟩
    exact B.exists_isBallPair hM hz x₀
  refine Subset.antisymm (iUnion_subset ?_) fun z hz' => ?_
  · rintro v _ ⟨⟨x, y, hy⟩, -, rfl⟩
    exact mem_iUnion.2 ⟨x.1.1, B.map x y,
      mem_iUnion.2 ⟨⟨B.index x, B.colour x⟩, (B.bijOn x).mapsTo hy⟩, rfl⟩
  obtain ⟨t, w, hw, rfl⟩ := mem_iUnion.1 hz'
  obtain ⟨⟨j, hj⟩, hwj⟩ := mem_iUnion.1 hw
  obtain ⟨p, hp, hjp⟩ := exists_part_eq_boundaryPart (F t) j
  rw [hj] at hp hjp
  obtain ⟨a, ha⟩ := hz.1 t p hp
  have hconn := (hz.dual_conn_corner_iff ha.corner_notMem).2 ha
  let x : Q.OpenCorner := ⟨(t, a), ha.corner_notMem⟩
  have hij : B.index x = j := by
    by_contra hne
    have h := centre_mem_boundaryPart (Q := Q.dual) hp
    exact Set.disjoint_left.1 ((F t).disjoint_part (B.index x) j hne ((B.colour x).trans hj.symm))
      ((B.part_eq x).superset (boundaryPart_congr hconn ▸ h)) (hjp.superset h)
  obtain ⟨y, hy, rfl⟩ :=
    (B.bijOn x).surjOn (show w ∈ (F t).block (B.index x) by rw [hij]; exact hwj)
  exact mem_iUnion.2 ⟨⟨_, mem_range_self x⟩, ⟨x, y, hy⟩, rfl, rfl⟩

end State

end NormalSurfaces
