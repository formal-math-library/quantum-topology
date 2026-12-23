import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.ExtremalPiece
import Mathlib.Topology.Homotopy.Lifting

/-!
# Enclosed sets stay at one vertex of the tree

In a covering of a space with a collared set let the loops fix an edge of the tree, so that each
point off the set has a distance from an end of that edge. An open set with compact closure that
changes only across a set lying at the edge or at that end has no greatest distance but zero when
every vertex has two neighbours, as it would go on across another edge. So it lies off the set and
at that end, hence on one side of the edge. In the tree of a connected π₁-injective surface that
is no sphere in a closed 3-manifold every vertex has two neighbours, as none is fixed.

Route: the tree replaces the boundary, which the surfaces of a side reach and a closed surface
does not.

## Main results

* `Canon.TwoSidedCut.exists_adj_ne`
* `Canon.TwoSidedCut.enclosed_at_vertex`
-/

noncomputable section

open Set Topology Filter MulAction
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

/-- In the tree of a connected π₁-injective surface that is no sphere in a closed 3-manifold each
vertex has two neighbours. -/
theorem exists_adj_ne {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] (C : TwoSidedCut M) [ConnectedSpace C.surface]
    (hM : manifoldInterior 3 M = univ) (hS : manifoldInterior 2 C.surface = univ)
    (hinj : IsPi1Injective C.surface)
    (hsph : IsEmpty (C.surface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {x₀ : M}
    {v w : Piece x₀ C.surfaceᶜ} (hvw : (C.graph x₀).Adj v w) :
    ∃ w', (C.graph x₀).Adj v w' ∧ w' ≠ w := by
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hS).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace C.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  by_contra! hleaf
  have hinv : ∀ g : FundamentalGroup M x₀, g • v = w → g • w = v → False := fun g h h' =>
    C.noInversion hloc g hvw h h'
  -- vertices closed under neighbours are all of them
  have hall : ∀ Z : Set (Piece x₀ C.surfaceᶜ), v ∈ Z →
      (∀ a ∈ Z, ∀ b, (C.graph x₀).Adj a b → b ∈ Z) → ∀ u, u ∈ Z := fun Z hv hZ u => by
    obtain ⟨q⟩ := (C.isTree_graph hloc).1.preconnected v u
    have : ∀ {a b} (q : (C.graph x₀).Walk a b), a ∈ Z → b ∈ Z := fun {a b} q => by
      induction q with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hZ _ ha _ h)
    exact this q hv
  by_cases hw : ∀ u, (C.graph x₀).Adj w u → u = v
  · obtain ⟨g, hg⟩ := C.exists_smul_ne hM hS hinj hsph v
    have hZ := hall {v, w} (.inl rfl) fun a ha b hab => by
      rcases ha with rfl | rfl
      exacts [.inr (hleaf b hab), .inl (hw b hab)]
    rcases hZ (g • v) with h | h
    · exact hg h
    · rcases hZ (g • w) with h' | h'
      · exact hinv g h h'
      · exact hvw.ne (smul_left_cancel g (h.trans h'.symm))
  -- the edges at the other end are translates of the given one
  have hN : ∀ u, (C.graph x₀).Adj w u → ∃ g : FundamentalGroup M x₀, g • v = u ∧ g • w = w :=
    fun u hu => by
      obtain ⟨g, hg⟩ := C.exists_smul_sym2_eq hloc hvw hu.symm
      rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨g, h1, h2⟩
      refine absurd (fun u' hu' => ?_) hw
      have key : ∀ u', (C.graph x₀).Adj w u' → u' = u := fun u' hu' => by
        rw [← h1] at hu'
        have := hleaf (g⁻¹ • u') (by
          have := C.preservesAdj g⁻¹ hu'
          rwa [inv_smul_smul] at this)
        rw [← h2, ← this, smul_inv_smul]
      rw [key u' hu', key v hvw.symm]
  obtain ⟨g, hg⟩ := C.exists_smul_ne hM hS hinj hsph w
  have hZ := hall {u | u = w ∨ (C.graph x₀).Adj w u} (.inr hvw.symm) fun a ha b hab => by
    rcases ha with rfl | ha
    · exact .inr hab
    · obtain ⟨k, rfl, hk⟩ := hN a ha
      have := hleaf (k⁻¹ • b) (by
        have := C.preservesAdj k⁻¹ hab
        rwa [inv_smul_smul] at this)
      exact .inl (by rw [← hk, ← this, smul_inv_smul])
  obtain ⟨k, hk, hkw⟩ := hN _ ((hZ (g • w)).resolve_left hg)
  refine hw fun u hu => ?_
  have key : ∀ u, (C.graph x₀).Adj w u → u = g⁻¹ • k • w := fun u hu => by
    have := hleaf (k⁻¹ • g • u) (by
      have := C.preservesAdj k⁻¹ (C.preservesAdj g hu)
      rwa [← hk, inv_smul_smul] at this)
    rw [← this, smul_inv_smul, inv_smul_smul]
  rw [key u hu, key v hvw.symm]

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (C : TwoSidedCut M) [TopologicalSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  {π : X → M} (hπ : IsCoveringMap π) {x₁ : X}

include hloc

/-- In a covering whose loops fix an edge, an open set with compact closure that changes only
across a set lying at the edge or at its end on one side is off the collared set, at that end, and
on that side of the collared set, when each vertex has two neighbours. -/
theorem enclosed_at_vertex {e₀ : Piece (π x₁) C.surface} {a : ℝ} (ha : a ≠ 0)
    (hbig : ∀ {v w : Piece (π x₁) C.surfaceᶜ}, (C.graph (π x₁)).Adj v w →
      ∃ w', (C.graph (π x₁)).Adj v w' ∧ w' ≠ w)
    (hloops : ∀ Γ : Path x₁ x₁,
      (FundamentalGroup.fromPath (qmk (Γ.map hπ.continuous))) • e₀ = e₀)
    {Δ Sig : Set X} (hΔc : IsCompact (closure Δ)) (hdis : Disjoint Δ Sig) (hSig : IsClosed Sig)
    (hΔloc : ∀ x ∉ Sig, ∀ᶠ w in 𝓝 x, w ∈ Δ ↔ x ∈ Δ)
    (hedge : ∀ x ∈ Sig, ∀ (h : π x ∈ C.surface) (Γ : Path x₁ x),
      Piece.of h (qmk (Γ.map hπ.continuous)) = e₀)
    (hvertex : ∀ x ∈ Sig, ∀ (h : π x ∉ C.surface) (Γ : Path x₁ x),
      Piece.of (W := C.surfaceᶜ) h (qmk (Γ.map hπ.continuous)) = C.side ha e₀) :
    (∀ x ∈ Δ, ∃ h : π x ∉ C.surface, ∀ Γ : Path x₁ x,
      Piece.of (W := C.surfaceᶜ) h (qmk (Γ.map hπ.continuous)) = C.side ha e₀) ∧
    ∀ q, π q ∈ C.surface → ∀ᶠ x in 𝓝 q, x ∈ Δ →
      ∀ h : π x ∈ range C.collar, 0 < a * (C.coord ⟨π x, h⟩).2 := by
  classical
  have hπc := hπ.continuous
  set v₀ := C.side ha e₀
  let cls : ∀ {x}, Path x₁ x → Quotient (π x₁) (π x) := fun Γ => qmk (Γ.map hπc)
  have hcls : ∀ {x y} (Γ : Path x₁ x) (δ : Path x y),
      cls (Γ.trans δ) = (cls Γ).trans (qmk (δ.map hπc)) := fun Γ δ => by
    simp only [cls]
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
  -- the classes over a point differ by loops that fix the edge
  have hdiff : ∀ {x} (Γ Γ' : Path x₁ x), ∃ g : FundamentalGroup M (π x₁),
      g • e₀ = e₀ ∧ cls Γ' = g⁻¹.toPath.trans (cls Γ) := fun {x} Γ Γ' => by
    refine ⟨(FundamentalGroup.fromPath (qmk ((Γ'.trans Γ.symm).map hπc)))⁻¹, ?_, ?_⟩
    · exact inv_smul_eq_iff.2 (hloops _).symm
    · rw [inv_inv]
      show cls Γ' = (cls (Γ'.trans Γ.symm)).trans (cls Γ)
      rw [hcls, Path.Homotopic.Quotient.trans_assoc, show qmk (Γ.symm.map hπc) = (cls Γ).symm by
          rw [← Path.Homotopic.Quotient.mk_symm, Path.map_symm],
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have htree := C.isTree_graph (x₀ := π x₁) hloc
  let D : Piece (π x₁) C.surfaceᶜ → ℕ := (C.graph (π x₁)).dist v₀
  have hD0 : ∀ {v}, D v = 0 → v = v₀ := fun {v} h =>
    ((htree.1.preconnected v₀ v).dist_eq_zero_iff.1 h).symm
  let d : X → ℕ := fun x =>
    if h : π x ∉ C.surface then D (Piece.of (W := C.surfaceᶜ) h (cls
      (PathConnectedSpace.somePath x₁ x))) else 0
  have hd : ∀ {x} (h : π x ∉ C.surface) (Γ : Path x₁ x),
      d x = D (Piece.of (W := C.surfaceᶜ) h (cls Γ)) := fun {x} h Γ => by
    obtain ⟨g, hg, e⟩ := hdiff Γ (PathConnectedSpace.somePath x₁ x)
    simp only [d, dif_pos h]
    rw [e, ← Piece.smul_of]
    show (C.graph _).dist v₀ _ = _
    conv_lhs => rw [show v₀ = g • v₀ by rw [← C.smul_side, hg]]
    exact TreePotential.dist_smul htree C.preservesAdj g _ _
  -- along paths in the collar the edge stays, and an end of it is the vertex off the set
  have hlabel : ∀ {x y} (Γ : Path x₁ x) (δ : Path x y) (hx : π x ∈ range C.collar)
      (hy : π y ∈ range C.collar), (∀ t, π (δ t) ∈ range C.collar) →
      C.collarLabelling.toFun _ hy (cls (Γ.trans δ)) =
        C.collarLabelling.toFun _ hx (cls Γ) := fun Γ δ hx hy hδ => by
    rw [hcls, C.collarLabelling.map_path _ _ hx hy (cls Γ) (δ.map hπc) hδ]
  have hside : ∀ {y} (Γ : Path x₁ y) (hyS : π y ∉ C.surface) (hy : π y ∈ range C.collar) {c : ℝ}
      (hc : c ≠ 0), 0 < c * (C.coord ⟨π y, hy⟩).2 →
      Piece.of (W := C.surfaceᶜ) hyS (cls Γ) =
        C.side hc (C.collarLabelling.toFun _ hy (cls Γ)) := fun Γ hyS hy c hc h => by
    rw [← C.endLabelling_eq_of hc hy hyS h, endLabelling_apply]
  have hcoord : ∀ {u}, u ∉ C.surface → ∀ h : u ∈ range C.collar, (C.coord ⟨u, h⟩).2 ≠ 0 :=
    fun {u} hu h h0 => hu (by
      rw [← show _ = u from C.collar_coord ⟨u, h⟩, ← Prod.mk.eta (p := C.coord ⟨u, h⟩)]
      exact C.collar_mem_surface_iff.2 h0)
  have hnbhd : ∀ q, π q ∈ C.surface → ∃ U ∈ 𝓝 q, ∀ x ∈ U, π x ∈ range C.collar ∧
      ∃ δ : Path q x, ∀ t, π (δ t) ∈ range C.collar := fun q hq => by
    obtain ⟨U, ⟨hU, hUc⟩, hUR⟩ := (path_connected_basis q).mem_iff.1
      (hπc.continuousAt.preimage_mem_nhds
        (C.isOpenEmbedding.isOpen_range.mem_nhds (C.surface_subset_range hq)))
    refine ⟨U, hU, fun x hx => ⟨hUR hx, ?_⟩⟩
    obtain ⟨δ, hδ⟩ := hUc.joinedIn q (mem_of_mem_nhds hU) x hx
    exact ⟨δ, fun t => hUR (hδ t)⟩
  have hends : ∀ {q x} (hq : π q ∈ C.surface) (Γ : Path x₁ q) (δ : Path q x),
      (∀ t, π (δ t) ∈ range C.collar) → ∀ (hx : π x ∈ range C.collar) (hxS : π x ∉ C.surface),
      Piece.of (W := C.surfaceᶜ) hxS (cls (Γ.trans δ)) =
        C.side (hcoord hxS hx) (Piece.of hq (cls Γ)) := fun {q x} hq Γ δ hδ hx hxS => by
    rw [hside _ hxS hx (hcoord hxS hx) (mul_self_pos.2 (hcoord hxS hx)),
      hlabel Γ δ (C.surface_subset_range hq) hx hδ, C.collarLabelling_of_mem hq]
  have hconst : ∀ {Z : Set X}, IsPreconnected Z → (∀ x ∈ Z, x ∉ Sig) → (Z ∩ Δ).Nonempty → Z ⊆ Δ :=
    fun {Z} hZ hZs hne => hZ.subset_left_of_subset_union (u := Δ) (v := {x | x ∉ Sig ∧ x ∉ Δ})
      (isOpen_iff_mem_nhds.2 fun x hx => by
        filter_upwards [hΔloc x (disjoint_left.1 hdis hx)] with w hw using hw.2 hx)
      (isOpen_iff_mem_nhds.2 fun x hx => by
        filter_upwards [hΔloc x hx.1, hSig.isOpen_compl.mem_nhds hx.1] with w hw hws
        exact ⟨hws, fun h => hx.2 (hw.1 h)⟩)
      (disjoint_left.2 fun x hx h => h.2 hx)
      (fun x hx => (em (x ∈ Δ)).imp id fun h => ⟨hZs x hx, h⟩) hne
  have hother : ∀ {c : ℝ} (hc : c ≠ 0) (e : Piece (π x₁) C.surface),
      C.side hc e ≠ C.side (neg_ne_zero.2 hc) e := fun {c} hc e => by
    rcases hc.lt_or_gt with h | h
    · rw [C.side_eq_side hc (neg_ne_zero.2 one_ne_zero) (by linarith),
        C.side_eq_side (neg_ne_zero.2 hc) one_ne_zero (by linarith)]
      exact C.minus_ne_plus_self hloc e
    · rw [C.side_eq_side hc one_ne_zero (by linarith),
        C.side_eq_side (neg_ne_zero.2 hc) (neg_ne_zero.2 one_ne_zero) (by linarith)]
      exact (C.minus_ne_plus_self hloc e).symm
  -- the distance is bounded on the compact closure
  obtain ⟨B, hB⟩ : ∃ n, ∀ x ∈ closure Δ, d x ≤ n := by
    refine hΔc.induction_on ⟨0, fun _ h => absurd h (notMem_empty _)⟩
      (fun s t hst ⟨n, hn⟩ => ⟨n, fun y hy => hn y (hst hy)⟩)
      (fun s t ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m, fun y hy => hy.elim
        (fun h => (hn y h).trans (le_max_left _ _)) fun h => (hm y h).trans (le_max_right _ _)⟩)
      fun z _ => ?_
    let Γ := PathConnectedSpace.somePath x₁ z
    by_cases hz : π z ∈ C.surface
    · obtain ⟨U, hU, hUδ⟩ := hnbhd z hz
      refine ⟨U, nhdsWithin_le_nhds hU,
        max (D (C.minus (Piece.of hz (cls Γ)))) (D (C.plus (Piece.of hz (cls Γ)))), fun x hx => ?_⟩
      by_cases hxS : π x ∈ C.surface
      · simp [d, hxS]
      obtain ⟨hxR, δ, hδ⟩ := hUδ x hx
      rw [hd hxS (Γ.trans δ), hends hz Γ δ hδ hxR hxS]
      rcases (hcoord hxS hxR).lt_or_gt with h | h
      · rw [C.side_eq_side _ (neg_ne_zero.2 one_ne_zero) (by linarith)]
        exact le_max_left _ _
      · rw [C.side_eq_side _ one_ne_zero (by linarith)]
        exact le_max_right _ _
    · obtain ⟨U, ⟨hU, hUc⟩, hUS⟩ := (path_connected_basis z).mem_iff.1
        (hπc.continuousAt.preimage_mem_nhds (C.isCompact.isClosed.isOpen_compl.mem_nhds hz))
      refine ⟨U, nhdsWithin_le_nhds hU, d z, fun x hx => ?_⟩
      obtain ⟨δ, hδ⟩ := hUc.joinedIn z (mem_of_mem_nhds hU) x hx
      rw [hd (hUS hx) (Γ.trans δ), hd hz Γ, hcls,
        Piece.of_trans (W := C.surfaceᶜ) hz (hUS hx) _ (δ.map hπc) fun t => hUS (hδ t)]
  -- so every point of the set off the collared set is at the end of the edge
  have hzero : ∀ x ∈ Δ, π x ∉ C.surface → d x = 0 := by
    by_contra! hpos
    obtain ⟨x', hx', hx'S, hx'0⟩ := hpos
    obtain ⟨m, ⟨x, ⟨hxΔ, hxS⟩, rfl⟩, hmax⟩ := Set.exists_max_image
      (d '' {x | x ∈ Δ ∧ π x ∉ C.surface}) id
      ((finite_Iic B).subset (by rintro _ ⟨y, hy, rfl⟩; exact hB y (subset_closure hy.1)))
      ⟨_, x', ⟨hx', hx'S⟩, rfl⟩
    have hN : 0 < d x := lt_of_lt_of_le (Nat.pos_of_ne_zero hx'0)
      (hmax _ ⟨x', ⟨hx', hx'S⟩, rfl⟩)
    let Γ := PathConnectedSpace.somePath x₁ x
    set v := Piece.of (W := C.surfaceᶜ) hxS (cls Γ)
    have hdv : d x = D v := hd hxS Γ
    have hvv₀ : v ≠ v₀ := fun h => by simp [hdv, h, D] at hN
    -- a neighbour farther away
    obtain ⟨w, hvw, hw⟩ : ∃ w, (C.graph _).Adj v w ∧ D v < D w := by
      obtain ⟨q, hq⟩ := (htree.1.preconnected v v₀).exists_walk_length_eq_dist
      have hstep : ∀ {b b'} (q : (C.graph (π x₁)).Walk b b'), b ≠ b' →
          ∃ z, (C.graph (π x₁)).Adj b z ∧ (C.graph (π x₁)).dist z b' < q.length :=
        fun {b b'} q => by
        cases q with
        | nil => exact fun h => absurd rfl h
        | @cons _ z _ hbz q => exact fun _ => ⟨z, hbz, Nat.lt_succ_of_le (SimpleGraph.dist_le q)⟩
      obtain ⟨z, hvz, hz'⟩ := hstep q hvv₀
      have hz : D z < D v := by
        show (C.graph _).dist v₀ z < (C.graph _).dist v₀ v
        rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := v₀) (v := v), ← hq]
        exact hz'
      obtain ⟨w, hvw, hwz⟩ := hbig hvz
      refine ⟨w, hvw, ?_⟩
      rcases lt_trichotomy (D w) (D v) with h | h | h
      · exact absurd (TreePotential.eq_of_adj_of_dist_lt htree hvw hvz h hz) hwz
      · exact absurd h.symm (htree.dist_ne_of_adj v₀ hvw)
      · exact h
    obtain ⟨c, hc, e₂, hcv, hcw⟩ : ∃ (c : ℝ) (hc : c ≠ 0) (e : Piece (π x₁) C.surface),
        C.side hc e = v ∧ C.side (neg_ne_zero.2 hc) e = w := by
      rcases (C.graph_adj_iff hloc).1 hvw with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · exact ⟨-1, by norm_num, e, h1,
          (C.side_eq_side _ one_ne_zero (by norm_num) e).trans h2⟩
      · exact ⟨1, one_ne_zero, e, h2, h1⟩
    have hne : e₂ ≠ e₀ := by
      rintro rfl
      rcases lt_trichotomy (a * c) 0 with h | h | h
      · refine absurd hw (?_ : ¬ _)
        rw [← hcw, C.side_eq_side (neg_ne_zero.2 hc) ha (by nlinarith)]
        simp [D, v₀]
      · exact mul_ne_zero ha hc h
      · exact hvv₀ (by rw [← hcv, C.side_eq_side hc ha (by linarith)])
    have hne' : w ≠ v₀ := fun h => by simp [h, D] at hw
    obtain ⟨s, hs, p, rfl⟩ := e₂.exists_of
    rw [C.side_of] at hcv
    obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 hcv.symm
    obtain ⟨δ, hδ, hδ0⟩ := hπ.exists_path_lifts η x η.source
    let δ' : Path x (δ 1) := ⟨δ, hδ0, rfl⟩
    have hδπ : ∀ t, π (δ t) = η t := fun t => congrFun hδ t
    have hδS : ∀ t, π (δ t) ∉ C.surface := fun t => hδπ t ▸ hη t
    have hδsig : ∀ t, δ t ∉ Sig := fun t ht => by
      let δt : Path x (δ t) := (δ'.subpath 0 t).cast δ'.source.symm rfl
      have h := hvertex _ ht (hδS t) (Γ.trans δt)
      refine hvv₀ (h ▸ ?_)
      show v = Piece.of _ (cls (Γ.trans δt))
      rw [hcls, Piece.of_trans (W := C.surfaceᶜ) hxS (hδS t) _ (δt.map hπc) fun u => by
        obtain ⟨r, -, hr⟩ := (Path.range_subpath δ' 0 t) ▸
          mem_range_self (f := δ'.subpath 0 t) u
        show π (δ'.subpath 0 t u) ∈ C.surfaceᶜ
        rw [← hr]
        exact hδS r]
    have hδΔ : δ 1 ∈ Δ := hconst (isConnected_range δ.continuous).isPreconnected
      (by rintro _ ⟨t, rfl⟩; exact hδsig t) ⟨x, ⟨0, hδ0⟩, hxΔ⟩ ⟨1, rfl⟩
    -- across the edge
    have hend : π (δ 1) = C.collar (⟨s, hs⟩, c) := by rw [hδπ, η.target]
    obtain ⟨γ, hγ, hγ0⟩ :=
      hπ.exists_path_lifts (C.fibrePath ⟨s, hs⟩ c (-c)) (δ 1) (by rw [hend]; simp)
    let γ' : Path (δ 1) (γ 1) := ⟨γ, hγ0, rfl⟩
    have hγR : ∀ t, π (γ t) ∈ range C.collar := fun t =>
      by
      rw [show π (γ t) = C.fibrePath ⟨s, hs⟩ c (-c) t from congrFun hγ t, C.fibrePath_apply]
      exact mem_range_self _
    have hR1 : π (δ 1) ∈ range C.collar := hend ▸ mem_range_self _
    have hlab : C.collarLabelling.toFun _ hR1 (cls (Γ.trans δ')) = Piece.of hs p := by
      have key : ∀ {u} (hu : u = C.collar (⟨s, hs⟩, c)) (hR : u ∈ range C.collar)
          (r : Quotient (π x₁) u), r.cast rfl hu.symm = p.trans (C.out ⟨s, hs⟩ c) →
          C.collarLabelling.toFun u hR r = Piece.of hs p := by
        rintro _ rfl hR r hr
        simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hr
        rw [C.collarLabelling_collar, hr, edgeAt, Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
      refine key hend hR1 _ ?_
      rw [hcls, hh, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun u => by
        simp only [Path.cast_coe, Path.trans_apply]
        split_ifs with hu
        · rfl
        · exact hδπ _))
    have hlabt : ∀ t, ∃ Γt : Path x₁ (γ t),
        C.collarLabelling.toFun _ (hγR t) (cls Γt) = Piece.of hs p := fun t => by
      let γt : Path (δ 1) (γ t) := (γ'.subpath 0 t).cast γ'.source.symm rfl
      refine ⟨(Γ.trans δ').trans γt, ?_⟩
      rw [hlabel (Γ.trans δ') γt hR1 (hγR t) fun u => ?_, hlab]
      obtain ⟨r, -, hr⟩ := (Path.range_subpath γ' 0 t) ▸ mem_range_self (f := γ'.subpath 0 t) u
      show π (γ'.subpath 0 t u) ∈ _
      rw [← hr]
      exact hγR r
    have hγsig : ∀ t, γ t ∉ Sig := fun t ht => by
      obtain ⟨Γt, hΓt⟩ := hlabt t
      by_cases hS : π (γ t) ∈ C.surface
      · rw [C.collarLabelling_of_mem hS] at hΓt
        exact hne ((hΓt.symm.trans (hedge _ ht hS Γt)))
      · have h := hvertex _ ht hS Γt
        rw [hside Γt hS (hγR t) (hcoord hS (hγR t)) (mul_self_pos.2 (hcoord hS (hγR t))), hΓt] at h
        rcases lt_trichotomy (c * (C.coord ⟨_, hγR t⟩).2) 0 with h' | h' | h'
        · exact hne' (hcw ▸ (C.side_eq_side (neg_ne_zero.2 hc) _ (by linarith) _).trans h)
        · exact mul_ne_zero hc (hcoord hS (hγR t)) h'
        · refine hvv₀ ?_
          rw [← h, C.side_eq_side _ hc (by linarith), C.side_of, ← hcv]
    have hγΔ : γ 1 ∈ Δ := hconst (isConnected_range γ.continuous).isPreconnected
      (by rintro _ ⟨t, rfl⟩; exact hγsig t) ⟨δ 1, ⟨0, hγ0⟩, hδΔ⟩ ⟨1, rfl⟩
    obtain ⟨Γ₁, hΓ₁⟩ := hlabt 1
    have hπ1 : π (γ 1) = C.collar (⟨s, hs⟩, -c) := by
      rw [show π (γ 1) = _ from congrFun hγ 1]; simp
    have h1S : π (γ 1) ∉ C.surface := by
      rw [hπ1, C.collar_mem_surface_iff]; exact neg_ne_zero.2 hc
    have hc1 : 0 < -c * (C.coord ⟨_, hγR 1⟩).2 := by
      rw [show C.coord ⟨_, hγR 1⟩ = (⟨s, hs⟩, -c) from C.isOpenEmbedding.injective
        ((C.collar_coord ⟨_, hγR 1⟩).trans hπ1)]
      exact mul_self_pos.2 (neg_ne_zero.2 hc)
    have hd1 : d (γ 1) = D w := by
      rw [hd h1S Γ₁, hside Γ₁ h1S (hγR 1) (neg_ne_zero.2 hc) hc1, hΓ₁, hcw]
    exact (hmax _ ⟨γ 1, ⟨hγΔ, h1S⟩, rfl⟩).not_gt (show d x < d (γ 1) by rw [hd1, hdv]; exact hw)
  have hvert : ∀ x ∈ Δ, ∀ (h : π x ∉ C.surface) (Γ : Path x₁ x),
      Piece.of (W := C.surfaceᶜ) h (cls Γ) = v₀ := fun x hx h Γ =>
    hD0 ((hd h Γ).symm.trans (hzero x hx h))
  have hoff : ∀ x ∈ Δ, π x ∉ C.surface := fun x hx hxS => by
    obtain ⟨U, hU, hUδ⟩ := hnbhd x hxS
    let Γ := PathConnectedSpace.somePath x₁ x
    have hU' := hπ.isLocalHomeomorph.isOpenMap.image_mem_nhds (inter_mem hU
      (show Δ ∈ 𝓝 x by
        filter_upwards [hΔloc x (disjoint_left.1 hdis hx)] with w hw using hw.2 hx))
    have hlim := (Continuous.tendsto' (f := fun t : ℝ => C.collar (⟨π x, hxS⟩, t))
      (C.isOpenEmbedding.continuous.comp (by fun_prop)) 0 (π x) (C.collar_zero _)).eventually hU'
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hlim
    have key : ∀ (t : ℝ) (ht : t ≠ 0), dist t 0 < r →
        C.side ht (Piece.of hxS (cls Γ)) = v₀ := fun t ht htr => by
      obtain ⟨y, ⟨hyU, hyΔ⟩, hy⟩ := hr' htr
      obtain ⟨hyR, δ, hδ⟩ := hUδ y hyU
      have hyS : π y ∉ C.surface := by rw [hy, C.collar_mem_surface_iff]; exact ht
      rw [← hvert y hyΔ hyS (Γ.trans δ), hends hxS Γ δ hδ hyR hyS]
      refine C.side_eq_side _ _ ?_ _
      rw [show (C.coord ⟨π y, hyR⟩).2 = t from congrArg Prod.snd (C.isOpenEmbedding.injective
        ((C.collar_coord ⟨π y, hyR⟩).trans hy))]
      exact mul_self_pos.2 ht
    have h2 : (r / 2 : ℝ) ≠ 0 := (half_pos hr).ne'
    exact hother h2 _ ((key _ h2 (by simp [abs_of_pos hr]; linarith)).trans
      (key _ (neg_ne_zero.2 h2) (by simp [abs_of_pos hr]; linarith)).symm)
  refine ⟨fun x hx => ⟨hoff x hx, hvert x hx _⟩, fun q hq => ?_⟩
  by_cases hqs : q ∈ Sig
  · obtain ⟨U, hU, hUδ⟩ := hnbhd q hq
    let Γ := PathConnectedSpace.somePath x₁ q
    filter_upwards [hU] with x hxU hxΔ hR
    obtain ⟨-, δ, hδ⟩ := hUδ x hxU
    have h := hvert x hxΔ (hoff x hxΔ) (Γ.trans δ)
    rw [hends hq Γ δ hδ hR (hoff x hxΔ), hedge q hqs hq Γ] at h
    by_contra! hle
    refine hother ha e₀ (h.symm.trans (C.side_eq_side _ _ ?_ _))
    have := lt_of_le_of_ne hle (mul_ne_zero ha (hcoord (hoff x hxΔ) hR))
    linarith
  · filter_upwards [hΔloc q hqs] with x hx hxΔ
    exact absurd hq (hoff q (hx.1 hxΔ))

end Canon.TwoSidedCut

end
