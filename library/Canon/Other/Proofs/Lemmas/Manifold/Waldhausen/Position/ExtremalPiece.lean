import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap

/-!
# The extremal piece of a moved surface

A homeomorphism that fixes the path classes of a set `E` moves a collared set. In the tree of the
collared set, the pieces of a component of its image that meets `E` have vertices at bounded
distance from the edge through `E`. A piece of greatest distance is on one side of the set along
the whole of its frontier, and the paths in its closure between frontier points are homotopic into
the set. The same holds for a connected set moved by a homeomorphism with a track along which
loops go back to their classes, the distance being from an edge to the edges of its image.

## Main results

* `Canon.TwoSidedCut.exists_extremal_piece`
* `Canon.TwoSidedCut.exists_piece_homotopic_into_surface`
* `Canon.TwoSidedCut.exists_piece_homotopic_of_loopTrack`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

namespace TreePotential

variable {V : Type*} {T : SimpleGraph V}

/-- A vertex has at most one neighbour nearer to a given vertex. -/
theorem eq_of_adj_of_dist_lt (hT : T.IsTree) {u v w w' : V} (hw : T.Adj v w) (hw' : T.Adj v w')
    (h : T.dist u w < T.dist u v) (h' : T.dist u w' < T.dist u v) : w = w' := by
  have key : ∀ {z}, T.Adj v z → T.dist u z < T.dist u v →
      ∃ q : T.Walk u z, ∀ hz : T.Adj z v, (q.concat hz).IsPath := fun {z} hz hlt => by
    obtain ⟨q, hq⟩ := (hT.1.preconnected u z).exists_walk_length_eq_dist
    refine ⟨q, fun hz' => (q.concat hz').isPath_of_length_eq_dist ?_⟩
    rw [SimpleGraph.Walk.length_concat, hq]
    rcases hT.dist_eq_dist_add_one_of_adj u hz with h1 | h1 <;> omega
  obtain ⟨q, hq⟩ := key hw h
  obtain ⟨q', hq'⟩ := key hw' h'
  have e : (⟨_, hq hw.symm⟩ : T.Path u v) = ⟨_, hq' hw'.symm⟩ :=
    (hT.2.subsingleton_path _ _).elim _ _
  simpa [SimpleGraph.Walk.penultimate_concat] using
    congrArg (fun p : T.Path u v => p.1.penultimate) e

/-- Two neighbours of a vertex that are no farther from an edge are equal. -/
theorem eq_of_adj_of_min_dist_le (hT : T.IsTree) {m p v w w' : V} (hmp : T.Adj m p)
    (hw : T.Adj v w) (hw' : T.Adj v w')
    (h : min (T.dist m w) (T.dist p w) ≤ min (T.dist m v) (T.dist p v))
    (h' : min (T.dist m w') (T.dist p w') ≤ min (T.dist m v) (T.dist p v)) : w = w' := by
  wlog hv : T.dist m v ≤ T.dist p v generalizing m p
  · exact this hmp.symm (by rwa [min_comm, min_comm (T.dist p v)])
      (by rwa [min_comm, min_comm (T.dist p v)]) (le_of_not_ge hv)
  have hpv : T.dist p v = T.dist m v + 1 := by
    have := hT.dist_eq_dist_add_one_of_adj v hmp
    rw [SimpleGraph.dist_comm (u := v) (v := m), SimpleGraph.dist_comm (u := v) (v := p)] at this
    omega
  rw [min_eq_left hv] at h h'
  by_cases h0 : T.dist m v = 0
  · obtain rfl := (hT.1.preconnected m v).dist_eq_zero_iff.1 h0
    have key : ∀ {z}, T.Adj m z → min (T.dist m z) (T.dist p z) ≤ T.dist m m → z = p :=
      fun {z} hz hle => by
        rw [SimpleGraph.dist_self, Nat.le_zero, Nat.min_eq_zero_iff] at hle
        rcases hle with e | e
        · exact absurd ((hT.1.preconnected m z).dist_eq_zero_iff.1 e) hz.ne
        · exact ((hT.1.preconnected p z).dist_eq_zero_iff.1 e).symm
    rw [key hw h, key hw' h']
  -- both are nearer to the near end of the edge
  obtain ⟨z, hz, hzm⟩ : ∃ z, T.Adj v z ∧ T.dist m z < T.dist m v := by
    obtain ⟨q, hq⟩ := (hT.1.preconnected v m).exists_walk_length_eq_dist
    cases q with
    | nil => exact absurd (SimpleGraph.dist_self) h0
    | @cons _ z _ hvz q =>
      refine ⟨z, hvz, ?_⟩
      have := SimpleGraph.dist_le q
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm (u := v)] at hq
      rw [SimpleGraph.dist_comm (u := z)] at this
      omega
  have hzp : T.dist p z < T.dist p v := by
    have := hT.1.dist_triangle (u := p) (v := m) (w := z)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hmp.symm] at this
    omega
  have key : ∀ {w}, T.Adj v w → min (T.dist m w) (T.dist p w) ≤ T.dist m v → w = z :=
    fun {w} hw hle => by
      rcases min_le_iff.1 hle with e | e
      · refine eq_of_adj_of_dist_lt hT hw hz (lt_of_le_of_ne e ?_) hzm
        exact (hT.dist_ne_of_adj m hw).symm
      · exact eq_of_adj_of_dist_lt hT hw hz (by omega) hzp
  rw [key hw h, key hw' h']

end TreePotential

namespace TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (C : TwoSidedCut M) {E : Set M} {b : M}
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- Heights of one sign have one vertex. -/
theorem side_eq_side {a a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : 0 < a * a')
    (e : Piece b C.surface) : C.side ha e = C.side ha' e := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  exact C.side_of_out ha ha' h ⟨x, hx⟩ p

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- A point of the set has its own piece as edge in the collar. -/
theorem collarLabelling_of_mem {x : M} (hx : x ∈ C.surface) (hxR : x ∈ range C.collar)
    (p : Quotient b x) : C.collarLabelling.toFun x hxR p = Piece.of hx p :=
  C.edgeAt_of_mem (hx := hx) (C.isOpenEmbedding.injective
    ((C.collar_coord ⟨x, hxR⟩).trans (C.collar_zero ⟨x, hx⟩).symm)) (C.collar_coord ⟨x, hxR⟩) p

include hloc

/-- Edges with a common end and no other end farther from a given edge are equal and run the same
way from the common end. -/
private theorem eq_of_side_eq {e₀ e e' : Piece b C.surface} {a a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hv : C.side ha e = C.side ha' e')
    (hw : ∀ {c : ℝ} (hc : c ≠ 0),
      min ((C.graph b).dist (C.minus e₀) (C.side hc e))
          ((C.graph b).dist (C.plus e₀) (C.side hc e)) ≤
        min ((C.graph b).dist (C.minus e₀) (C.side ha e))
          ((C.graph b).dist (C.plus e₀) (C.side ha e)))
    (hw' : ∀ {c : ℝ} (hc : c ≠ 0),
      min ((C.graph b).dist (C.minus e₀) (C.side hc e'))
          ((C.graph b).dist (C.plus e₀) (C.side hc e')) ≤
        min ((C.graph b).dist (C.minus e₀) (C.side ha e))
          ((C.graph b).dist (C.plus e₀) (C.side ha e))) :
    e = e' ∧ 0 < a * a' := by
  have hadj : ∀ {c : ℝ} (hc : c ≠ 0) (d : Piece b C.surface),
      (C.graph b).Adj (C.side hc d) (C.side (neg_ne_zero.2 hc) d) := fun {c} hc d => by
    rcases hc.lt_or_gt with h | h
    · rw [C.side_eq_side hc (neg_ne_zero.2 one_ne_zero) (by linarith),
        C.side_eq_side (neg_ne_zero.2 hc) one_ne_zero (by linarith)]
      exact C.adj_ends hloc d
    · rw [C.side_eq_side hc one_ne_zero (by linarith),
        C.side_eq_side (neg_ne_zero.2 hc) (neg_ne_zero.2 one_ne_zero) (by linarith)]
      exact (C.adj_ends hloc d).symm
  have hother : C.side (neg_ne_zero.2 ha) e = C.side (neg_ne_zero.2 ha') e' :=
    TreePotential.eq_of_adj_of_min_dist_le (C.isTree_graph hloc) (C.adj_ends hloc e₀) (hadj ha e)
      (hv ▸ hadj ha' e') (hw _) (hw' _)
  -- so the ends agree, in one order or the other
  have key : ∀ {e e' : Piece b C.surface} {a a' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0),
      0 < a → C.side ha e = C.side ha' e' →
      C.side (neg_ne_zero.2 ha) e = C.side (neg_ne_zero.2 ha') e' → e = e' ∧ 0 < a' := by
    intro e e' a a' ha ha' hpos h1 h2
    rw [C.side_eq_side ha one_ne_zero (by linarith)] at h1
    rw [C.side_eq_side (neg_ne_zero.2 ha) (neg_ne_zero.2 one_ne_zero) (by linarith)] at h2
    rcases ha'.lt_or_gt with hn | hp
    · rw [C.side_eq_side ha' (neg_ne_zero.2 one_ne_zero) (by linarith)] at h1
      rw [C.side_eq_side (neg_ne_zero.2 ha') one_ne_zero (by linarith)] at h2
      exact absurd ⟨h2, h1⟩ (C.minus_ne_plus hloc e e')
    · rw [C.side_eq_side ha' one_ne_zero (by linarith)] at h1
      rw [C.side_eq_side (neg_ne_zero.2 ha') (neg_ne_zero.2 one_ne_zero) (by linarith)] at h2
      exact ⟨C.ends_injective hloc h2 h1, hp⟩
  rcases ha.lt_or_gt with hn | hp
  · obtain ⟨he, hs⟩ := key (neg_ne_zero.2 ha) (neg_ne_zero.2 ha') (neg_pos.2 hn) hother
      (by rwa [C.side_eq_side (neg_ne_zero.2 (neg_ne_zero.2 ha)) ha (by nlinarith),
        C.side_eq_side (neg_ne_zero.2 (neg_ne_zero.2 ha')) ha'
          (by nlinarith [sq_pos_of_ne_zero ha'])])
    exact ⟨he, mul_pos_of_neg_of_neg hn (neg_pos.1 hs)⟩
  · obtain ⟨he, hs⟩ := key ha ha' hp hv hother
    exact ⟨he, mul_pos hp hs⟩

/-- Classes of paths into a compact set `T`, closed under paths in it, differ over one point by
loops that fix an edge. Near the points where they reach the collared set `T` goes to both sides of
it or they give that edge. Then some piece of `T` off the set is on one side of it along its
frontier, with each path in its closure between frontier points homotopic into the set; if the
classes reach a crossing in an open set, so does the frontier, or it has another edge. -/
theorem exists_extremal_piece {T O : Set M} (hTc : IsCompact T) [LocallyPathConnectedSpace T]
    (hO : IsOpen O) (e₀ : Piece b C.surface) {Reach : ∀ x, Quotient b x → Prop}
    (hT : ∀ {x p}, Reach x p → x ∈ T)
    (hReach : ∀ {x y} {p : Quotient b x} (η : Path x y), (∀ t, η t ∈ T) →
      (Reach y (p.trans (qmk η)) ↔ Reach x p))
    (hjoin : ∀ {x y p q}, Reach x p → Reach y q → JoinedIn T x y)
    (hstab : ∀ {x} {p p' : Quotient b x}, Reach x p → Reach x p' →
      ∃ g : FundamentalGroup M b, g • e₀ = e₀ ∧ p' = g⁻¹.toPath.trans p)
    (hflip : ∀ {z} (hz : z ∈ C.surface) {p : Quotient b z}, Reach z p →
      (∀ c : ℝ, c ≠ 0 → ∃ᶠ y in 𝓝[T] z,
        ∃ h : y ∈ range C.collar, 0 < c * (C.coord ⟨y, h⟩).2) ∨ Piece.of hz p = e₀)
    {z₀ : M} {q₀ : Quotient b z₀} (hz₀ : z₀ ∈ C.surface) (hq₀ : Reach z₀ q₀)
    {y' : M} {p' : Quotient b y'} (hy' : y' ∉ C.surface) (hp' : Reach y' p') :
    ∃ y₀, y₀ ∉ C.surface ∧ (∃ p, Reach y₀ p) ∧
      let K := closure (pathComponentIn (T \ C.surface) y₀)
      (∃ a : ℝ, a ≠ 0 ∧ ∀ z (hz : z ∈ K ∩ C.surface),
        ∀ᶠ q : C.surface × ℝ in 𝓝 (⟨z, hz.2⟩, 0),
          C.collar q ∈ pathComponentIn (T \ C.surface) y₀ → 0 < a * q.2) ∧
      (∀ z ∈ K ∩ C.surface, ∀ z' ∈ K ∩ C.surface, ∀ θ : Path z z', (∀ t, θ t ∈ K) →
        ∃ η : Path z z', (∀ t, η t ∈ C.surface) ∧ θ.Homotopic η) ∧
      (K ∩ C.surface).Nonempty ∧
      ((∃ z ∈ O ∩ C.surface, (∃ p, Reach z p) ∧ ∀ c : ℝ, c ≠ 0 →
          ∃ᶠ y in 𝓝[T] z, ∃ h : y ∈ range C.collar, 0 < c * (C.coord ⟨y, h⟩).2) →
        ∃ z ∈ K ∩ C.surface, z ∈ O ∨
          ∃ (hz : z ∈ C.surface) (p : Quotient b z), Reach z p ∧ Piece.of hz p ≠ e₀) := by
  classical
  let S := C.surface
  have := C.locallyPathConnectedSpace_surface
  have hTcl : IsClosed T := hTc.isClosed
  let D : Piece b Sᶜ → ℕ := fun v =>
    min ((C.graph b).dist (C.minus e₀) v) ((C.graph b).dist (C.plus e₀) v)
  have hD : ∀ {g : FundamentalGroup M b}, g • e₀ = e₀ → ∀ v, D (g • v) = D v := by
    intro g hg v
    have h1 : g • C.minus e₀ = C.minus e₀ := by rw [← C.minus_smul, hg]
    have h2 : g • C.plus e₀ = C.plus e₀ := by rw [← C.plus_smul, hg]
    show min _ _ = min _ _
    conv_lhs => rw [← h1, ← h2]
    rw [TreePotential.dist_smul (C.isTree_graph hloc) C.preservesAdj,
      TreePotential.dist_smul (C.isTree_graph hloc) C.preservesAdj]
  have hD₀ : ∀ {c : ℝ} (hc : c ≠ 0), D (C.side hc e₀) = 0 := fun {c} hc => by
    rcases hc.lt_or_gt with h | h
    · rw [C.side_eq_side hc (neg_ne_zero.2 one_ne_zero) (by linarith)]; simp [D]
    · rw [C.side_eq_side hc one_ne_zero (by linarith)]; simp [D]
  -- the distance at a point off the set
  let d : M → ℕ := fun y =>
    if h : y ∉ S ∧ ∃ p, Reach y p then D (Piece.of (W := Sᶜ) h.1 h.2.choose) else 0
  have hd : ∀ {y} (hy : y ∉ S) {p}, Reach y p → d y = D (Piece.of (W := Sᶜ) hy p) := by
    intro y hy p hp
    simp only [d, dif_pos (show y ∉ S ∧ ∃ p, Reach y p from ⟨hy, p, hp⟩)]
    obtain ⟨g, hg, e⟩ := hstab hp (Exists.choose_spec (⟨p, hp⟩ : ∃ p, Reach y p))
    rw [e, ← Piece.smul_of, hD hg]
  -- near a point of the set, the ends of its edge
  have hnear : ∀ z ∈ S, ∀ O ∈ 𝓝 z, ∃ U ∈ 𝓝 z, ∀ y ∈ U ∩ T, z ∈ T →
      ∃ η : Path z y, (∀ t, η t ∈ range C.collar ∩ T) ∧ ∀ t, η t ∈ O := by
    intro z hz O hO
    by_cases hzT : z ∈ T
    · have hR : (Subtype.val ⁻¹' (range C.collar ∩ O) : Set T) ∈ 𝓝 (⟨z, hzT⟩ : T) :=
        continuous_subtype_val.continuousAt (inter_mem
          (C.isOpenEmbedding.isOpen_range.mem_nhds (C.surface_subset_range hz)) hO)
      obtain ⟨N, ⟨hN, hNc⟩, hNR⟩ := (path_connected_basis (⟨z, hzT⟩ : T)).mem_iff.1 hR
      rw [nhds_subtype] at hN
      obtain ⟨U, hU, hUN⟩ := hN
      refine ⟨U, hU, fun y hy _ => ?_⟩
      obtain ⟨η, hη⟩ := hNc.joinedIn ⟨z, hzT⟩
        (hUN (show z ∈ U from mem_of_mem_nhds hU)) ⟨y, hy.2⟩
        (hUN hy.1)
      exact ⟨η.map continuous_subtype_val, fun t => ⟨(hNR (hη t)).1, (η t).2⟩,
        fun t => (hNR (hη t)).2⟩
    · exact ⟨O, hO, fun _ _ h => absurd h hzT⟩
  have hvert : ∀ {z} (hz : z ∈ S) {p : Quotient b z}, Reach z p → ∀ {y} (η : Path z y),
      (∀ t, η t ∈ range C.collar ∩ T) → ∀ (hy : y ∉ S) (hyR : y ∈ range C.collar),
      ∀ {c : ℝ} (hc : c ≠ 0), 0 < c * (C.coord ⟨y, hyR⟩).2 →
        d y = D (C.side hc (Piece.of hz p)) := by
    intro z hz p hp y η hη hy hyR c hc hpos
    rw [hd hy ((hReach η fun t => (hη t).2).2 hp), ← C.endLabelling_eq_of hc hyR hy hpos,
      endLabelling_apply, C.collarLabelling.map_path z y (C.surface_subset_range hz) hyR p η
        fun t => (hη t).1]
    rw [C.collarLabelling_of_mem hz]
  -- a point of greatest distance
  set A : Set M := {y | ∃ p, Reach y p}
  have hAT : A ⊆ T := fun y ⟨p, hp⟩ => hT hp
  have hReachA : ∀ {y}, y ∈ A → ∃ p, Reach y p := id
  have hAcl : IsClosed A := by
    refine isClosed_iff_nhds.2 fun y hy => ?_
    obtain ⟨w, -, hwA⟩ := hy univ univ_mem
    have hyT : y ∈ T := hTcl.closure_subset
      (closure_mono hAT (mem_closure_iff_nhds.2 fun U hU => hy U hU))
    obtain ⟨N, ⟨hN, hNc⟩, -⟩ := (path_connected_basis (⟨y, hyT⟩ : T)).mem_iff.1 univ_mem
    rw [nhds_subtype] at hN
    obtain ⟨U, hU, hUN⟩ := hN
    obtain ⟨x, hxU, hx⟩ := hy U hU
    obtain ⟨η, -⟩ := hNc.joinedIn ⟨x, hAT hx⟩ (hUN hxU) ⟨y, hyT⟩
      (hUN (show y ∈ U from mem_of_mem_nhds hU))
    obtain ⟨p, hp⟩ := hx
    exact ⟨_, (hReach (η.map continuous_subtype_val) fun t => (η t).2).2 hp⟩
  have hbd : ∀ z ∈ A, ∃ U ∈ 𝓝[A] z, ∃ n, ∀ y ∈ U, d y ≤ n := by
    intro z hz
    by_cases hzS : z ∈ S
    · obtain ⟨U, hU, hUη⟩ := hnear z hzS univ univ_mem
      obtain ⟨p, hp⟩ := hReachA hz
      refine ⟨U ∩ A, inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin,
        max (D (C.minus (Piece.of hzS p))) (D (C.plus (Piece.of hzS p))), fun y hy => ?_⟩
      by_cases hyS : y ∈ S
      · simp [d, hyS]
      obtain ⟨η, hη, -⟩ := hUη y ⟨hy.1, hAT hy.2⟩ (hAT hz)
      have hyR : y ∈ range C.collar := by simpa using (hη 1).1
      have ht : (C.coord ⟨y, hyR⟩).2 ≠ 0 := fun h => hyS (by
        have e := C.collar_coord ⟨y, hyR⟩
        rw [← show _ = y from e, ← Prod.mk.eta (p := C.coord ⟨y, hyR⟩)]
        exact C.collar_mem_surface_iff.2 h)
      rw [hvert hzS hp η hη hyS hyR ht (mul_self_pos.2 ht)]
      rcases ht.lt_or_gt with h | h
      · rw [C.side_eq_side ht (neg_ne_zero.2 one_ne_zero) (by linarith)]
        exact le_max_left _ _
      · rw [C.side_eq_side ht one_ne_zero (by linarith)]
        exact le_max_right _ _
    · obtain ⟨p, hp⟩ := hReachA hz
      have hO : Subtype.val ⁻¹' Sᶜ ∈ 𝓝 (⟨z, hAT hz⟩ : T) :=
        continuous_subtype_val.continuousAt (C.isCompact.isClosed.isOpen_compl.mem_nhds hzS)
      obtain ⟨N, ⟨hN, hNc⟩, hNS⟩ := (path_connected_basis (⟨z, hAT hz⟩ : T)).mem_iff.1 hO
      rw [nhds_subtype] at hN
      obtain ⟨U, hU, hUN⟩ := hN
      refine ⟨U ∩ A, inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin, d z, fun y hy => ?_⟩
      obtain ⟨η, hη⟩ := hNc.joinedIn ⟨z, hAT hz⟩
        (hUN (show z ∈ U from mem_of_mem_nhds hU)) ⟨y, hAT hy.2⟩
        (hUN hy.1)
      set η' := η.map continuous_subtype_val
      have hη' : ∀ t, η' t ∈ Sᶜ := fun t => hNS (hη t)
      have hyS : y ∉ S := by simpa using hη' 1
      rw [hd hyS ((hReach η' fun t => (η t).2).2 hp), hd hzS hp, Piece.of_trans hzS hyS p η' hη']
  obtain ⟨N, hN⟩ : ∃ n, ∀ y ∈ A, d y ≤ n := by
    refine hTc.of_isClosed_subset hAcl hAT |>.induction_on
      ⟨0, fun _ h => absurd h (notMem_empty _)⟩
      (fun s t hst ⟨n, hn⟩ => ⟨n, fun y hy => hn y (hst hy)⟩)
      (fun s t ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m, fun y hy => hy.elim
        (fun h => (hn y h).trans (le_max_left _ _)) fun h => (hm y h).trans (le_max_right _ _)⟩)
      fun z hz => ?_
    obtain ⟨U, hU, n, hn⟩ := hbd z hz
    exact ⟨U, hU, n, hn⟩
  obtain ⟨y₁, hy₁, hmax⟩ : ∃ y ∈ A \ S, ∀ y' ∈ A \ S, d y' ≤ d y := by
    obtain ⟨m, ⟨y, hy, rfl⟩, hm⟩ := Set.exists_max_image (d '' (A \ S)) id
      ((finite_Iic N).subset (by rintro _ ⟨y, hy, rfl⟩; exact hN y hy.1))
      ((show (A \ S).Nonempty from ⟨y', ⟨p', hp'⟩, hy'⟩).image d)
    exact ⟨y, hy, fun y' hy' => hm _ (mem_image_of_mem d hy')⟩
  -- edges along the image have ends no farther
  have hle : ∀ {z} (hz : z ∈ S) {p : Quotient b z}, z ∈ T → Reach z p →
      ∀ {c : ℝ} (hc : c ≠ 0), D (C.side hc (Piece.of hz p)) ≤ d y₁ := by
    intro z hz p hzT hp c hc
    rcases hflip hz hp with hz' | h0
    swap
    · simp [h0, hD₀ hc]
    obtain ⟨U, hU, hUη⟩ := hnear z hz univ univ_mem
    obtain ⟨y, ⟨hyR, hpos⟩, hy⟩ := ((hz' c hc).and_eventually
      (show ∀ᶠ y in 𝓝[T] z, y ∈ U ∩ T from
        inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin)).exists
    obtain ⟨η, hη, -⟩ := hUη y hy hzT
    have hyS : y ∉ S := fun h => right_ne_zero_of_mul hpos.ne' <| C.collar_mem_surface_iff.1 <| by
      rw [Prod.mk.eta, C.collar_coord ⟨y, hyR⟩]; exact h
    rw [← hvert hz hp η hη hyS hyR hc hpos]
    exact hmax y ⟨⟨_, (hReach η fun t => (hη t).2).2 hp⟩, hyS⟩
  -- where a path first meets the set, its piece ends
  have hfirst : ∀ {y z} (η : Path y z), (∀ t, η t ∈ T) → y ∉ S → z ∈ S →
      ∃ t₀, η t₀ ∈ closure (pathComponentIn (T \ S) y) ∩ S := by
    intro y z η hη hy hz
    have hcl : IsClosed (η ⁻¹' S) := C.isCompact.isClosed.preimage η.continuous
    obtain ⟨t₀, ht₀, hmin⟩ :=
      hcl.isCompact.exists_isMinOn ⟨1, by simpa using hz⟩ continuousOn_id
    have hlt : 0 < t₀ := lt_of_le_of_ne t₀.2.1 fun e => hy (by
      have := ht₀; rwa [mem_preimage, ← e, Path.source] at this)
    refine ⟨t₀, map_mem_closure (s := Iio t₀) η.continuous ?_ fun t (ht : t < t₀) => ?_, ht₀⟩
    · rw [closure_Iio' (show (Iio t₀).Nonempty from ⟨0, hlt⟩)]; exact self_mem_Iic
    refine ⟨(η.subpath 0 t).cast η.source.symm rfl, fun u => ?_⟩
    have hu : η.subpath 0 t u ∈ range (η.subpath 0 t) := mem_range_self u
    rw [Path.range_subpath, uIcc_of_le (show (0 : I) ≤ t from t.2.1)] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    show η.subpath 0 t u ∈ T \ S
    rw [← hwu]
    exact ⟨hη _, fun h => (lt_of_le_of_lt hw.2 ht).not_ge (hmin h)⟩
  -- the piece: of greatest distance, or beside a crossing when the distance is constant
  obtain ⟨y₀, hy₀, hdy₀, hy₀O⟩ : ∃ y₀ ∈ A \ S, d y₀ = d y₁ ∧
      (d y₁ = 0 → (∃ z ∈ O ∩ S, (∃ p, Reach z p) ∧ ∀ c : ℝ, c ≠ 0 →
          ∃ᶠ y in 𝓝[T] z, ∃ h : y ∈ range C.collar, 0 < c * (C.coord ⟨y, h⟩).2) →
        ∃ z ∈ closure (pathComponentIn (T \ S) y₀) ∩ S, z ∈ O) := by
    by_cases h : d y₁ = 0 ∧ ∃ z ∈ O ∩ S, (∃ p, Reach z p) ∧ ∀ c : ℝ, c ≠ 0 →
        ∃ᶠ y in 𝓝[T] z, ∃ h : y ∈ range C.collar, 0 < c * (C.coord ⟨y, h⟩).2
    · obtain ⟨h0, z, ⟨hzO, hzS⟩, ⟨p, hp⟩, hzflip⟩ := h
      obtain ⟨U, hU, hUη⟩ := hnear z hzS O (hO.mem_nhds hzO)
      obtain ⟨y, ⟨hyR, hpos⟩, hy⟩ := ((hzflip 1 one_ne_zero).and_eventually
        (show ∀ᶠ y in 𝓝[T] z, y ∈ U ∩ T from
          inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin)).exists
      obtain ⟨η, hη, hηO⟩ := hUη y hy (hT hp)
      have hyS : y ∉ S := fun h => right_ne_zero_of_mul hpos.ne' <| C.collar_mem_surface_iff.1 <| by
        rw [Prod.mk.eta, C.collar_coord ⟨y, hyR⟩]; exact h
      have hyA : y ∈ A \ S := ⟨⟨_, (hReach η fun t => (hη t).2).2 hp⟩, hyS⟩
      obtain ⟨t₀, ht₀⟩ := hfirst η.symm (fun t => (hη _).2) hyS hzS
      exact ⟨y, hyA, le_antisymm (hmax y hyA) (h0 ▸ Nat.zero_le _),
        fun _ _ => ⟨η.symm t₀, ht₀, hηO _⟩⟩
    · exact ⟨y₁, hy₁, rfl, fun h0 hz => absurd ⟨h0, hz⟩ h⟩
  refine ⟨y₀, hy₀.2, hy₀.1, ?_⟩
  intro K
  have hP : pathComponentIn (T \ S) y₀ ⊆ A \ S := by
    rintro y ⟨θ, hθ⟩
    obtain ⟨p, hp⟩ := hy₀.1
    exact ⟨⟨_, (hReach θ fun t => (hθ t).1).2 hp⟩, by simpa using (hθ 1).2⟩
  have hKA : K ⊆ A := hAcl.closure_subset_iff.2 fun y hy => (hP hy).1
  -- the piece is closed off the set
  have hKP : K \ S ⊆ pathComponentIn (T \ S) y₀ := by
    rintro x ⟨hxK, hxS⟩
    have hxT : x ∈ T := hAT (hKA hxK)
    have hO : (Subtype.val ⁻¹' Sᶜ : Set T) ∈ 𝓝 (⟨x, hxT⟩ : T) :=
      continuous_subtype_val.continuousAt (C.isCompact.isClosed.isOpen_compl.mem_nhds hxS)
    obtain ⟨W, ⟨hW, hWc⟩, hWS⟩ := (path_connected_basis (⟨x, hxT⟩ : T)).mem_iff.1 hO
    rw [nhds_subtype] at hW
    obtain ⟨U, hU, hUW⟩ := hW
    obtain ⟨y, hyU, hyP⟩ := mem_closure_iff_nhds.1 hxK U hU
    obtain ⟨η, hη⟩ := hWc.joinedIn ⟨y, hAT (hP hyP).1⟩ (hUW hyU) ⟨x, hxT⟩
      (hUW (show x ∈ U from mem_of_mem_nhds hU))
    exact (pathComponentIn_congr hyP) ▸
      ⟨η.map continuous_subtype_val, fun t => ⟨(η t).2, hWS (hη t)⟩⟩
  obtain ⟨p₀, hp₀⟩ := hReachA hy₀.1
  set v : Piece b Sᶜ := Piece.of (W := Sᶜ) hy₀.2 p₀
  have hDv : D v = d y₁ := by rw [← hdy₀, hd hy₀.2 hp₀]
  have hcoord : ∀ {y}, y ∉ S → ∀ hyR : y ∈ range C.collar,
      (C.coord ⟨y, hyR⟩).2 ≠ 0 := fun {y} hy hyR h => hy (by
    rw [← show _ = y from C.collar_coord ⟨y, hyR⟩, ← Prod.mk.eta (p := C.coord ⟨y, hyR⟩)]
    exact C.collar_mem_surface_iff.2 h)
  -- a point of the piece near the frontier gives an edge at the vertex of the piece
  have hedge : ∀ {z y} (hz : z ∈ S), z ∈ T → y ∈ pathComponentIn (T \ S) y₀ → ∀ η : Path z y,
      (∀ t, η t ∈ range C.collar ∩ T) →
      ∃ (p : Quotient b z) (hyR : y ∈ range C.collar) (ht : (C.coord ⟨y, hyR⟩).2 ≠ 0),
        Reach z p ∧ C.side ht (Piece.of hz p) = v := by
    rintro z y hz hzT ⟨θ, hθ⟩ η hη
    have hyS : y ∉ S := by simpa using (hθ 1).2
    have hyR : y ∈ range C.collar := by simpa using (hη 1).1
    have ht := hcoord hyS hyR
    have hq : Reach y (p₀.trans (qmk θ)) := (hReach θ fun t => (hθ t).1).2 hp₀
    set p := (p₀.trans (qmk θ)).trans (qmk η.symm)
    have hp : Reach z p := (hReach η.symm fun t => (hη _).2).2 hq
    have hpη : p.trans (qmk η) = p₀.trans (qmk θ) := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    refine ⟨p, hyR, ht, hp, ?_⟩
    rw [show v = Piece.of (W := Sᶜ) hyS (p.trans (qmk η)) by
        rw [hpη, Piece.of_trans hy₀.2 hyS p₀ θ fun t => (hθ t).2],
      ← C.endLabelling_eq_of ht hyR hyS (mul_self_pos.2 ht), endLabelling_apply,
      C.collarLabelling.map_path z y (C.surface_subset_range hz) hyR p η fun t => (hη t).1]
    rw [C.collarLabelling_of_mem hz]
  have hrim : ∀ z ∈ K ∩ S, ∀ U ∈ 𝓝 z, ∃ y, y ∈ U ∩ T ∧ y ∈ pathComponentIn (T \ S) y₀ :=
    fun z hz U hU => by
      obtain ⟨y, hyU, hyP⟩ := mem_closure_iff_nhds.1 hz.1 U hU
      exact ⟨y, ⟨hyU, hAT (hP hyP).1⟩, hyP⟩
  obtain ⟨zb, hzb⟩ : (K ∩ S).Nonempty := by
    obtain ⟨p, hp⟩ := hy₀.1
    obtain ⟨η, hη⟩ := hjoin hp hq₀
    obtain ⟨t₀, ht₀⟩ := hfirst η hη hy₀.2 hz₀
    exact ⟨_, ht₀⟩
  obtain ⟨a, ha, e₁, hv, he₁⟩ : ∃ (a : ℝ) (ha : a ≠ 0) (e : Piece b S), C.side ha e = v ∧
      ∀ {c : ℝ} (hc : c ≠ 0), D (C.side hc e) ≤ D v := by
    obtain ⟨U, hU, hUη⟩ := hnear zb hzb.2 univ univ_mem
    obtain ⟨y, hy, hyP⟩ := hrim zb hzb U hU
    obtain ⟨η, hη, -⟩ := hUη y hy (hAT (hKA hzb.1))
    obtain ⟨p, hyR, ht, hp, h⟩ := hedge hzb.2 (hAT (hKA hzb.1)) hyP η hη
    exact ⟨_, ht, _, h, fun hc => hDv ▸ hle hzb.2 (hAT (hKA hzb.1)) hp hc⟩
  -- only one edge with an end no farther leaves the vertex
  have huniq : ∀ {z} (hz : z ∈ S) {p : Quotient b z}, z ∈ T → Reach z p →
      ∀ {c : ℝ} (hc : c ≠ 0), C.side hc (Piece.of hz p) = v →
        Piece.of hz p = e₁ ∧ 0 < a * c := by
    intro z hz p hzT hp c hc h
    obtain ⟨e, hs⟩ := C.eq_of_side_eq hloc (e₀ := e₀) ha hc (hv.trans h.symm)
      (fun hc' => by rw [hv]; exact he₁ hc')
      fun hc' => (hle hz hzT hp hc').trans_eq (by rw [hv]; exact hDv.symm)
    exact ⟨e.symm, hs⟩
  have hside : ∀ z ∈ K ∩ S, ∀ᶠ y in 𝓝 z, y ∈ pathComponentIn (T \ S) y₀ →
      ∃ h : y ∈ range C.collar, 0 < a * (C.coord ⟨y, h⟩).2 := by
    intro z hz
    obtain ⟨U, hU, hUη⟩ := hnear z hz.2 univ univ_mem
    filter_upwards [hU] with y hy hyP
    obtain ⟨η, hη, -⟩ := hUη y ⟨hy, hAT (hP hyP).1⟩ (hAT (hKA hz.1))
    obtain ⟨p, hyR, ht, hp, h⟩ := hedge hz.2 (hAT (hKA hz.1)) hyP η hη
    exact ⟨hyR, (huniq hz.2 (hAT (hKA hz.1)) hp ht h).2⟩
  refine ⟨⟨a, ha, fun z hz => ?_⟩, fun z hz z' hz' θ hθ => ?_, ⟨zb, hzb⟩, fun hz => ?_⟩
  · filter_upwards [(C.isOpenEmbedding.continuous.tendsto' (⟨z, hz.2⟩, 0) z
      (C.collar_zero _)).eventually (hside z hz)] with q hq hqP
    obtain ⟨hR, h⟩ := hq hqP
    rwa [C.isOpenEmbedding.injective (C.collar_coord ⟨C.collar q, hR⟩)] at h
  · -- along a path in the closure the edge or the vertex stays
    let lab : ∀ x ∈ K, Quotient b x → Prop := fun x _ p =>
      Reach x p ∧ if h : x ∈ S then Piece.of h p = e₁ else Piece.of (W := Sᶜ) h p = v
    have hlab : ∀ w ∈ K, ∃ O ∈ 𝓝 w, ∀ (x y : M) (hx : x ∈ K) (hy : y ∈ K)
        (p : Quotient b x) (η : Path x y), (∀ t, η t ∈ O ∩ K) →
        lab y hy (p.trans (qmk η)) = lab x hx p := by
      intro w hw
      by_cases hwS : w ∈ S
      · obtain ⟨U, hU, hUη⟩ := hnear w hwS univ univ_mem
        refine ⟨U ∩ range C.collar ∩ {y | y ∈ pathComponentIn (T \ S) y₀ →
            ∃ h : y ∈ range C.collar, 0 < a * (C.coord ⟨y, h⟩).2},
          inter_mem (inter_mem hU (C.isOpenEmbedding.isOpen_range.mem_nhds
            (C.surface_subset_range hwS))) (hside w ⟨hw, hwS⟩), fun x y hx hy p η hη => ?_⟩
        have key : ∀ x (hx : x ∈ K) (hxR : x ∈ range C.collar), x ∈ U →
            (x ∈ pathComponentIn (T \ S) y₀ →
              ∃ h : x ∈ range C.collar, 0 < a * (C.coord ⟨x, h⟩).2) →
            ∀ q, lab x hx q ↔ Reach x q ∧ C.collarLabelling.toFun x hxR q = e₁ := by
          intro x hx hxR hxU hxs q
          refine and_congr_right fun hq => ?_
          obtain ⟨ζ, hζ, -⟩ := hUη x ⟨hxU, hAT (hKA hx)⟩ (hAT (hKA hw))
          set q' := q.trans (qmk ζ.symm)
          have hq' : Reach w q' := (hReach ζ.symm fun t => (hζ _).2).2 hq
          have hqe : C.collarLabelling.toFun x hxR q = Piece.of hwS q' := by
            have h := C.collarLabelling.map_path w x (C.surface_subset_range hwS) hxR q' ζ
              fun t => (hζ t).1
            rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
              Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] at h
            exact h.trans (C.collarLabelling_of_mem hwS _ q')
          by_cases hxS : x ∈ S
          · rw [dif_pos hxS, C.collarLabelling_of_mem hxS]
          · rw [dif_neg hxS]
            have hxP : x ∈ pathComponentIn (T \ S) y₀ := hKP ⟨hx, hxS⟩
            obtain ⟨hR', hpos⟩ := hxs hxP
            rw [← C.endLabelling_eq_of ha hxR hxS hpos, endLabelling_apply]
            refine ⟨fun h => ?_, fun h => by rw [h, hv]⟩
            rw [hqe] at h ⊢
            exact (huniq hwS (hAT (hKA hw)) hq' ha h).1
        have hxO := η.source ▸ (hη 0).1
        have hyO := η.target ▸ (hη 1).1
        refine propext ?_
        rw [key y hy hyO.1.2 hyO.1.1 hyO.2, key x hx hxO.1.2 hxO.1.1 hxO.2,
          hReach η fun t => hAT (hKA (hη t).2),
          C.collarLabelling.map_path x y hxO.1.2 hyO.1.2 p η fun t => (hη t).1.1.2]
      · refine ⟨Sᶜ, C.isCompact.isClosed.isOpen_compl.mem_nhds hwS,
          fun x y hx hy p η hη => ?_⟩
        have hxS : x ∉ S := η.source ▸ (hη 0).1
        have hyS : y ∉ S := η.target ▸ (hη 1).1
        simp only [lab, dif_neg hxS, dif_neg hyS, hReach η fun t => hAT (hKA (hη t).2),
          Piece.of_trans (W := Sᶜ) hxS hyS p η fun t => (hη t).1]
    obtain ⟨U, hU, hUη⟩ := hnear z hz.2 univ univ_mem
    obtain ⟨y, hy, hyP⟩ := hrim z hz U hU
    obtain ⟨η, hη, -⟩ := hUη y hy (hAT (hKA hz.1))
    obtain ⟨p, hyR, ht, hp, h⟩ := hedge hz.2 (hAT (hKA hz.1)) hyP η hη
    have he : lab z hz.1 p := ⟨hp, by
      rw [dif_pos hz.2]; exact (huniq hz.2 (hAT (hKA hz.1)) hp ht h).1⟩
    have he' : lab z' hz'.1 (p.trans (qmk θ)) :=
      (apply_trans_eq_of_local lab hlab hz.1 hz'.1 p θ hθ).symm ▸ he
    have e := he'.2
    have e' := he.2
    rw [dif_pos hz'.2] at e
    rw [dif_pos hz.2] at e'
    obtain ⟨ζ, hζ, hh⟩ := Piece.of_eq_of_iff.1 (e'.trans e.symm)
    refine ⟨ζ, hζ, (Path.Homotopic.Quotient.eq).1 ?_⟩
    have := congrArg p.symm.trans hh
    simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] using this
  · by_cases h0 : d y₁ = 0
    · obtain ⟨z, hzK, hzO⟩ := hy₀O h0 hz
      exact ⟨z, hzK, .inl hzO⟩
    obtain ⟨U, hU, hUη⟩ := hnear zb hzb.2 univ univ_mem
    obtain ⟨y, hy, hyP⟩ := hrim zb hzb U hU
    obtain ⟨η, hη, -⟩ := hUη y hy (hAT (hKA hzb.1))
    obtain ⟨p, hyR, ht, hp, h⟩ := hedge hzb.2 (hAT (hKA hzb.1)) hyP η hη
    refine ⟨zb, hzb, .inr ⟨hzb.2, p, hp, fun e => h0 ?_⟩⟩
    rw [← hDv, ← h, e, hD₀ ht]


/-- Let a homeomorphism fix the path classes of `E` and let the image of a collared set cross the
set away from `E`. A component of the image through a point of the set in `E`, unless it lies in
the set, has a piece off the set that is on one side of it along its frontier, with each path in
its closure between frontier points homotopic into the set, and with frontier off `E` if the
component meets the set off `E`. -/
theorem exists_piece_homotopic_into_surface (f : M ≃ₜ M)
    (hf : FixesPathClasses E (f : C(M, M))) (hb : b ∈ C.surface) (hbE : b ∈ E)
    (hE : IsClosed E) (hflip : ∀ z ∈ C.surface ∩ f '' C.surface, z ∉ E → ∀ c : ℝ, c ≠ 0 →
      ∃ᶠ y in 𝓝[f '' C.surface] z,
        ∃ h : y ∈ range C.collar, 0 < c * (C.coord ⟨y, h⟩).2)
    (hne : (pathComponentIn (f '' C.surface) b \ C.surface).Nonempty) :
    ∃ y₀ ∈ pathComponentIn (f '' C.surface) b \ C.surface,
      let K := closure (pathComponentIn (f '' C.surface \ C.surface) y₀)
      (∃ a : ℝ, a ≠ 0 ∧ ∀ z (hz : z ∈ K ∩ C.surface),
        ∀ᶠ q : C.surface × ℝ in 𝓝 (⟨z, hz.2⟩, 0),
          C.collar q ∈ pathComponentIn (f '' C.surface \ C.surface) y₀ → 0 < a * q.2) ∧
      (∀ z ∈ K ∩ C.surface, ∀ z' ∈ K ∩ C.surface, ∀ θ : Path z z', (∀ t, θ t ∈ K) →
        ∃ η : Path z z', (∀ t, η t ∈ C.surface) ∧ θ.Homotopic η) ∧
      ((∃ z ∈ pathComponentIn (f '' C.surface) b ∩ C.surface, z ∉ E) →
        ∃ z ∈ K ∩ C.surface, z ∉ E) := by
  classical
  set S := C.surface
  set T := f '' S
  have hfb : f b = b := hf.apply_eq hbE
  have hbT : b ∈ T := ⟨b, hb, hfb⟩
  have := C.locallyPathConnectedSpace_surface
  have hTlp : LocallyPathConnectedSpace T :=
    (f.image S).symm.isOpenEmbedding.locallyPathConnectedSpace
  set e₀ : Piece b S := Piece.of hb (.refl b)
  let Reach : ∀ x, Quotient b x → Prop := fun x p => ∃ η : Path b x, (∀ t, η t ∈ T) ∧ qmk η = p
  have hReach : ∀ {x y} {p : Quotient b x} (η : Path x y), (∀ t, η t ∈ T) →
      (Reach y (p.trans (qmk η)) ↔ Reach x p) := by
    intro x y p η hη
    constructor
    · rintro ⟨γ, hγ, e⟩
      refine ⟨γ.trans η.symm, fun t => ?_, ?_⟩
      · rw [Path.trans_apply]; split_ifs
        exacts [hγ _, hη _]
      · rw [Path.Homotopic.Quotient.mk_trans, e, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨γ.trans η, fun t => ?_, by rw [Path.Homotopic.Quotient.mk_trans]⟩
      rw [Path.trans_apply]; split_ifs
      exacts [hγ _, hη _]
  -- classes of paths in the image to one point differ by loops in the set
  have hstab : ∀ {x} {p p' : Quotient b x}, Reach x p → Reach x p' →
      ∃ g : FundamentalGroup M b, g • e₀ = e₀ ∧ p' = g⁻¹.toPath.trans p := by
    rintro x _ _ ⟨η, hη, rfl⟩ ⟨η', hη', rfl⟩
    set l : Path b b := η'.trans η.symm
    have hl : ∀ t, l t ∈ T := fun t => by
      simp only [l, Path.trans_apply]; split_ifs
      exacts [hη' _, hη _]
    have hsb : f.symm b = b := (f.symm_apply_eq).2 hfb.symm
    set l₀ : Path b b := (l.map f.symm.continuous).cast hsb.symm hsb.symm
    have hl₀ : ∀ t, l₀ t ∈ S := fun t => by
      obtain ⟨s, hs, e⟩ := hl t
      show f.symm (l t) ∈ S
      rw [← e, f.symm_apply_apply]; exact hs
    obtain ⟨hx, hy, hh⟩ := hf b hbE b hbE l₀
    have hll : l.Homotopic l₀ := by
      rwa [show (l₀.map f.continuous).cast hx.symm hy.symm = l from
        Path.ext (funext fun t => f.apply_symm_apply (l t))] at hh
    refine ⟨(FundamentalGroup.fromPath (qmk l))⁻¹, ?_, ?_⟩
    · rw [Piece.smul_of, inv_inv, Path.Homotopic.Quotient.trans_refl]
      refine (Eq.trans ?_ (Piece.of_trans hb hb (.refl b) l₀ hl₀))
      rw [Path.Homotopic.Quotient.refl_trans]
      exact congrArg _ ((Path.Homotopic.Quotient.eq).2 hll)
    · rw [inv_inv]
      show qmk η' = (qmk (η'.trans η.symm)).trans (qmk η)
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  -- the edge at a point in `E` is the given one
  have hrimE : ∀ {z} (hz : z ∈ S) {p : Quotient b z}, z ∈ E → Reach z p →
      Piece.of hz p = e₀ := by
    rintro z hz _ hzE ⟨η, hη, rfl⟩
    have hsb : f.symm b = b := (f.symm_apply_eq).2 hfb.symm
    have hsz : f.symm z = z := (f.symm_apply_eq).2 (hf.apply_eq hzE).symm
    set η₀ : Path b z := (η.map f.symm.continuous).cast hsb.symm hsz.symm
    obtain ⟨hx, hy, hh⟩ := hf b hbE z hzE η₀
    rw [show (η₀.map f.continuous).cast hx.symm hy.symm = η from
      Path.ext (funext fun t => f.apply_symm_apply (η t))] at hh
    rw [(Path.Homotopic.Quotient.eq).2 hh]
    refine (congrArg _ (Path.Homotopic.Quotient.refl_trans _).symm).trans
      (Piece.of_trans hb hz (.refl b) η₀ fun t => ?_)
    obtain ⟨s, hs, e⟩ := hη t
    show f.symm (η t) ∈ S
    rw [← e, f.symm_apply_apply]; exact hs
  have hReachA : ∀ {y}, y ∈ pathComponentIn T b → ∃ p, Reach y p :=
    fun ⟨η, hη⟩ => ⟨qmk η, η, hη, rfl⟩
  have hA : ∀ {y p}, Reach y p → y ∈ pathComponentIn T b := fun ⟨η, hη, _⟩ => ⟨η, hη⟩
  obtain ⟨y', hy'A, hy'⟩ := hne
  obtain ⟨p', hp'⟩ := hReachA hy'A
  obtain ⟨y₀, hy₀, ⟨p₀, hp₀⟩, hside, hpaths, -, hoff⟩ :=
    C.exists_extremal_piece hloc (C.isCompact.image f.continuous) hE.isOpen_compl e₀
      (Reach := Reach) (fun h => pathComponentIn_subset (hA h)) hReach
      (fun h h' => (hA h).symm.trans (hA h')) hstab (fun {z} hz {p} hp => by
        by_cases hzE : z ∈ E
        exacts [.inr (hrimE hz hzE hp),
          .inl (hflip z ⟨hz, pathComponentIn_subset (hA hp)⟩ hzE)])
      hb (q₀ := .refl b) ⟨Path.refl b, fun _ => hbT, rfl⟩ hy' hp'
  refine ⟨y₀, ⟨hA hp₀, hy₀⟩, hside, hpaths, fun ⟨z, ⟨hzA, hzS⟩, hzE⟩ => ?_⟩
  obtain ⟨w, hwK, hw⟩ := hoff ⟨z, ⟨hzE, hzS⟩, hReachA hzA,
    hflip z ⟨hzS, pathComponentIn_subset hzA⟩ hzE⟩
  exact ⟨w, hwK, hw.elim id fun ⟨hwS, p, hp, hne⟩ hwE => hne (hrimE hwS hwE hp)⟩

/-- Let a homeomorphism that has a track along which loops go back to their classes move a
connected collared set to one that crosses it. The moved set has a piece off the set that is on one
side of it along its frontier, with each path in its closure between frontier points homotopic into
the set. -/
theorem exists_piece_homotopic_of_loopTrack [ConnectedSpace C.surface] (f : M ≃ₜ M)
    {p : Quotient b (f b)} (hp : IsLoopTrack (f : C(M, M)) p)
    (hflip : ∀ z ∈ C.surface ∩ f '' C.surface, ∀ c : ℝ, c ≠ 0 →
      ∃ᶠ y in 𝓝[f '' C.surface] z,
        ∃ h : y ∈ range C.collar, 0 < c * (C.coord ⟨y, h⟩).2)
    (hmeet : (C.surface ∩ f '' C.surface).Nonempty) (hne : (f '' C.surface \ C.surface).Nonempty) :
    ∃ y₀ ∈ f '' C.surface \ C.surface,
      let K := closure (pathComponentIn (f '' C.surface \ C.surface) y₀)
      (∃ a : ℝ, a ≠ 0 ∧ ∀ z (hz : z ∈ K ∩ C.surface),
        ∀ᶠ q : C.surface × ℝ in 𝓝 (⟨z, hz.2⟩, 0),
          C.collar q ∈ pathComponentIn (f '' C.surface \ C.surface) y₀ → 0 < a * q.2) ∧
      (∀ z ∈ K ∩ C.surface, ∀ z' ∈ K ∩ C.surface, ∀ θ : Path z z', (∀ t, θ t ∈ K) →
        ∃ η : Path z z', (∀ t, η t ∈ C.surface) ∧ θ.Homotopic η) ∧
      (K ∩ C.surface).Nonempty := by
  have := C.locallyPathConnectedSpace_surface
  have : PathConnectedSpace C.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hTlp : LocallyPathConnectedSpace (f '' C.surface) :=
    (f.image C.surface).symm.isOpenEmbedding.locallyPathConnectedSpace
  have hTpc : IsPathConnected (f '' C.surface) :=
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance).image f.continuous
  obtain ⟨z₀, hz₀S, hz₀T⟩ := hmeet
  obtain ⟨y', hy'T, hy'⟩ := hne
  obtain ⟨s⟩ := (inferInstance : Nonempty C.surface)
  obtain ⟨q⟩ := PathConnectedSpace.joined b (s : M)
  set e₀ : Piece b C.surface := Piece.of s.2 (qmk q)
  set e₁ := Piece.push hp (mapsTo_image f C.surface) e₀
  let Reach : ∀ x, Quotient b x → Prop :=
    fun x r => ∃ h : x ∈ f '' C.surface, Piece.of h r = e₁
  have hreach : ∀ {x y} {r : Quotient b x} (η : Path x y), (∀ t, η t ∈ f '' C.surface) →
      (Reach y (r.trans (qmk η)) ↔ Reach x r) := fun {x y r} η hη => by
    have hx : x ∈ f '' C.surface := η.source ▸ hη 0
    have hy : y ∈ f '' C.surface := η.target ▸ hη 1
    constructor <;> rintro ⟨_, h⟩
    · exact ⟨hx, by rwa [← Piece.of_trans hx hy r η hη]⟩
    · exact ⟨hy, by rwa [Piece.of_trans hx hy r η hη]⟩
  have hall : ∀ x ∈ f '' C.surface, ∃ r, Reach x r := fun x hx => by
    obtain ⟨η, hη⟩ := hTpc.joinedIn _ (mem_image_of_mem f s.2) _ hx
    exact ⟨_, (hreach η hη).2 ⟨_, rfl⟩⟩
  obtain ⟨q₀, hq₀⟩ := hall z₀ hz₀T
  obtain ⟨p', hp'⟩ := hall y' hy'T
  obtain ⟨y₀, hy₀, ⟨p₀, hy₀T, -⟩, hside, hpaths, hrim, -⟩ :=
    C.exists_extremal_piece hloc (C.isCompact.image f.continuous) isOpen_empty e₀
      (Reach := Reach) (fun h => h.1) hreach (fun h h' => hTpc.joinedIn _ h.1 _ h'.1)
      (fun {x r r'} ⟨hx, h⟩ ⟨_, h'⟩ => by
        refine ⟨(FundamentalGroup.fromPath (r'.trans r.symm))⁻¹,
          (Piece.bijective_push hp rfl).1 ?_, ?_⟩
        · rw [Piece.push_smul]
          show _ • e₁ = e₁
          rw [← h, Piece.smul_of, inv_inv]
          exact (congrArg (Piece.of hx) (by simp [Path.Homotopic.Quotient.trans_assoc])).trans
            (h'.trans h.symm)
        · rw [inv_inv]
          exact (by simp [Path.Homotopic.Quotient.trans_assoc] :
            r' = (r'.trans r.symm).trans r))
      (fun {z} hz {r} hr => .inl (hflip z ⟨hz, hr.1⟩)) hz₀S hq₀ hy' hp'
  exact ⟨y₀, ⟨hy₀T, hy₀⟩, hside, hpaths, hrim⟩

end TwoSidedCut

end Canon

end
