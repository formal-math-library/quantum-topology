/-
The gluing of the triangulations of the pieces of a surface cut along one edge.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.PieceTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.PuncturedNeighbourhood
import Canon.QuantumTrace.Gluing

/-!
# Gluing the triangulations of the pieces

A marked surface cut along one edge of a triangulation is glued from one piece with two boundary
edges over the cut or, if it is connected and there are two pieces, from one boundary edge of each.
The smooth triangulations of the pieces are glued accordingly.

## Main results

* `Links5.exists_edges_over_cut`: the two edges over the cut.
* `Links5.exists_selfGluing`: one piece.
* `Links5.exists_gluing`: two pieces.
-/

open Set Function Canon Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

/-- A connected open part of a surface stays connected when a point is removed. -/
theorem isPreconnected_sdiff_singleton {S : MarkedSurface} {U : Set S.carrier} (hU : IsOpen U)
    (hc : IsPreconnected U) (p : S.carrier) : IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hp]
  obtain ⟨W, hW, hWU, hWc⟩ := MarkedSurface.exists_nhds_preconnected_diff p (hU.mem_nhds hp)
  have key : ∀ A B : Set S.carrier, IsOpen A → IsOpen B → U \ {p} ⊆ A ∪ B →
      U \ {p} ∩ (A ∩ B) = ∅ → W \ {p} ⊆ A → U \ {p} ⊆ A := fun A B hA hB hAB hd hWA => by
    have h := (isPreconnected_iff_subset_of_disjoint.1 hc) (A ∪ interior W) (B \ {p})
      (hA.union isOpen_interior) (hB.sdiff isClosed_singleton) (fun x hx => ?_) ?_
    · rcases h with h | h
      · exact fun x hx => (h hx.1).elim id fun hw => hWA ⟨interior_subset hw, hx.2⟩
      · exact absurd rfl (h hp).2
    · by_cases hxp : x = p
      · exact .inl (.inr (hxp ▸ mem_interior_iff_mem_nhds.2 hW))
      · exact (hAB ⟨hx, hxp⟩).imp .inl fun hb => ⟨hb, hxp⟩
    · refine eq_empty_of_forall_notMem fun x ⟨hx, ha, hb⟩ => ?_
      have hxA : x ∈ A := ha.elim id fun hw => hWA ⟨interior_subset hw, hb.2⟩
      exact hd.subset ⟨⟨hx, hb.2⟩, hxA, hb.1⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun A B hA hB hAB hd => ?_
  have hWd : W \ {p} ⊆ U \ {p} := sdiff_subset_sdiff_left hWU
  rcases (isPreconnected_iff_subset_of_disjoint.1 hWc) A B hA hB (hWd.trans hAB)
    (subset_eq_empty (inter_subset_inter_left _ hWd) hd) with h | h
  · exact .inl (key A B hA hB hAB hd h)
  · exact .inr (key B A hB hA (union_comm A B ▸ hAB) (inter_comm A B ▸ hd) h)

/-- A connected marked surface stays connected when its marked points are removed. -/
theorem preconnectedSpace_punctured (S : MarkedSurface) [PreconnectedSpace S.carrier] :
    PreconnectedSpace S.punctured := by
  have key : ∀ s : Set S.carrier, s.Finite → IsPreconnected sᶜ := fun s hs => by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using isPreconnected_univ
    | @insert a s _ hs ih =>
      rw [← union_singleton, compl_union]
      exact isPreconnected_sdiff_singleton hs.isClosed.isOpen_compl ih a
  exact isPreconnected_iff_preconnectedSpace.1 (key _ S.marked.finite_toSet)

/-- A nonempty marked surface has points that are not marked. -/
theorem nonempty_punctured (S : MarkedSurface) [Nonempty S.carrier] : Nonempty S.punctured := by
  obtain ⟨p⟩ := ‹Nonempty S.carrier›
  have := MarkedSurface.neBot_nhdsWithin_compl p
  have hp : ((S.marked : Set S.carrier) \ {p})ᶜ ∈ 𝓝 p :=
    (S.marked.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨x, hx, hxp⟩ := Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hp)
    (self_mem_nhdsWithin : _ ∈ 𝓝[≠] p))
  exact ⟨⟨x, fun hm => hx ⟨hm, hxp⟩⟩⟩

variable {S : MarkedSurface} {T : Canon.IdealTriangulation S} {G : SurfaceGluing S}
  {Tp : ∀ k, Canon.IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **The edges over the cut.**  When the surface is cut along one edge, two edges of the pieces go
to the same edge exactly when they are equal or are the two edges over the cut. -/
theorem exists_edges_over_cut (h : G.IsCompatible T Tp π) (hc : G.numCuts = 1) :
    ∃ p₁ p₂ : Σ k, Fin (Tp k).numEdges, p₁ ≠ p₂ ∧
      (∀ p, p = p₁ ∨ p = p₂ → ((Tp p.1).edge p.2).IsBoundary) ∧
      ∀ p q, π p.1 p.2 = π q.1 q.2 ↔ p = q ∨ (p = p₁ ∧ q = p₂) ∨ (p = p₂ ∧ q = p₁) := by
  have huniq : ∀ (k : Fin G.numPieces) {e e' : Fin (Tp k).numEdges} {x : (G.piece k).carrier},
      x ∈ ((Tp k).edge e).inner → x ∈ ((Tp k).edge e').inner → e = e' := fun k e e' x hx hx' =>
    by_contra fun hne => disjoint_left.1 ((Tp k).edge_disjoint hne) hx hx'
  have huniq' : ∀ {e e' : Fin T.numEdges} {x : S.carrier},
      x ∈ (T.edge e).inner → x ∈ (T.edge e').inner → e = e' := fun {e e' x} hx hx' =>
    by_contra fun hne => disjoint_left.1 (T.edge_disjoint hne) hx hx'
  have hcu : ∀ c c' : Fin G.numCuts, c = c' := fun c c' => Fin.ext (by omega)
  let c : Fin G.numCuts := ⟨0, by omega⟩
  obtain ⟨i, hi⟩ := h.2.2 c
  obtain ⟨_, t, ht, rfl⟩ := (T.edge i).inner_nonempty
  let y : S.punctured := ⟨T.edge i t, (T.edge i).notMem_marked t ht⟩
  have hyi : (y : S.carrier) ∈ (T.edge i).inner := mem_image_of_mem _ ht
  have hyc : ∃ c, (y : S.carrier) ∈ (G.cutArc c).inner := ⟨c, hi ▸ hyi⟩
  obtain ⟨⟨k₁, x₁⟩, ⟨k₂, x₂⟩, hne, hset⟩ := Set.ncard_eq_two.1 (G.fibre_cut y hyc).1
  have h₁ : G.proj k₁ x₁ = y := hset.superset (.inl rfl)
  have h₂ : G.proj k₂ x₂ = y := hset.superset (.inr rfl)
  obtain ⟨e₁, he₁, hb₁⟩ := (Tp k₁).exists_boundaryEdge_of_isBoundaryPoint
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 ((G.fibre_cut y hyc).2 ⟨k₁, x₁⟩ h₁))
  obtain ⟨e₂, he₂, hb₂⟩ := (Tp k₂).exists_boundaryEdge_of_isBoundaryPoint
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 ((G.fibre_cut y hyc).2 ⟨k₂, x₂⟩ h₂))
  have hover : ∀ p : Σ k, Fin (Tp k).numEdges, π p.1 p.2 = i → p = ⟨k₁, e₁⟩ ∨ p = ⟨k₂, e₂⟩ := by
    rintro ⟨k, e⟩ hp
    obtain ⟨x, hx, hxy⟩ := (h.1 k e).superset (hp ▸ hyi)
    rcases hset.subset (show (⟨k, x⟩ : Σ k, (G.piece k).punctured) ∈ _ from Subtype.ext hxy) with
      hx' | hx'
    · cases hx'
      exact .inl (congrArg _ (huniq _ hx he₁))
    · cases hx'
      exact .inr (congrArg _ (huniq _ hx he₂))
  have hi₁ : π k₁ e₁ = i := huniq' ((h.1 k₁ e₁).subset ⟨x₁, he₁, congrArg Subtype.val h₁⟩) hyi
  have hi₂ : π k₂ e₂ = i := huniq' ((h.1 k₂ e₂).subset ⟨x₂, he₂, congrArg Subtype.val h₂⟩) hyi
  refine ⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩, fun he => ?_, ?_, fun p q => ⟨fun hpq => ?_, ?_⟩⟩
  · cases he
    exact hne (congrArg _ (eq_of_proj_eq h he₁ he₂ (h₁.trans h₂.symm)))
  · rintro _ (rfl | rfl)
    exacts [hb₁, hb₂]
  · by_cases hpi : π p.1 p.2 = i
    · rcases hover p hpi with hp | hp <;> rcases hover q (hpq ▸ hpi) with hq | hq
      exacts [.inl (hp.trans hq.symm), .inr (.inl ⟨hp, hq⟩), .inr (.inr ⟨hp, hq⟩),
        .inl (hp.trans hq.symm)]
    · obtain ⟨k, e⟩ := p
      obtain ⟨k', e'⟩ := q
      obtain ⟨z, hz⟩ := (T.edge (π k e)).inner_nonempty
      obtain ⟨x, hx, hxz⟩ := (h.1 k e).superset hz
      obtain ⟨x', hx', hxz'⟩ := (h.1 k' e').superset (hpq ▸ hz)
      have hoff : ∀ c, (G.proj k x : S.carrier) ∉ (G.cutArc c).inner := fun c' hc' => by
        rw [hcu c' c, hi] at hc'
        exact hpi (huniq' hz (hxz ▸ hc'))
      cases G.injective_off_cut ⟨k, x⟩ ⟨k', x'⟩ (Subtype.ext (hxz.trans hxz'.symm)) hoff
      exact .inl (congrArg _ (huniq k hx hx'))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [rfl, hi₁.trans hi₂.symm, hi₂.trans hi₁.symm]

/-- An edge that is a boundary arc is a boundary edge. -/
theorem isBoundaryEdge_of_isBoundary {M : MarkedSurface} {F E : Type*}
    (μ : Surface.IdealTriangulation M.punctured F E) {e : E} {a : IdealArc M}
    (he : Subtype.val '' μ.edgeSet e = a.inner) (ha : a.IsBoundary) : μ.IsBoundaryEdge e :=
  (μ.forall_coe_mem_boundary_iff e).1 fun _ hx => ha (he.subset (mem_image_of_mem _ hx))

/-- **One piece.**  A surface cut along one edge into one piece is glued from this piece along the
two edges over the cut. -/
theorem exists_selfGluing (h : G.IsCompatible T Tp π) (hc : G.numCuts = 1) {k : Fin G.numPieces}
    (hk : ∀ j, j = k)
    {lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges)}
    {μ : Surface.IdealTriangulation (G.piece k).punctured (Fin (Tp k).numFaces)
      (Fin (Tp k).numEdges)}
    (he : ∀ e, Subtype.val '' μ.edgeSet e = ((Tp k).edge e).inner)
    (φ : (Σ k, Fin (Tp k).numFaces) ≃ Fin T.numFaces)
    (hs : ∀ f l, π k (μ.side f l) = lam.side (φ ⟨k, f⟩) l)
    (hf : ∀ f x, G.proj k (μ.faceMap f x) = lam.faceMap (φ ⟨k, f⟩) x) :
    ∃ H : Surface.IdealTriangulation.SelfGluing μ lam, H.map = G.proj k ∧ H.edgeMap = π k := by
  obtain ⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩, hne, hb, hiff⟩ := exists_edges_over_cut h hc
  obtain rfl := hk k₁
  obtain rfl := hk k₂
  have hsig : ∀ {a b : Fin (Tp k₂).numEdges},
      ((⟨k₂, a⟩ : Σ k, Fin (Tp k).numEdges) = ⟨k₂, b⟩) ↔ a = b := by simp
  exact ⟨{
    edge₁ := e₁
    edge₂ := e₂
    faceMap := fun f => φ ⟨k₂, f⟩
    edgeMap := π k₂
    map := G.proj k₂
    edge_ne := fun he => hne (hsig.2 he)
    faceMap_bijective := φ.bijective.comp ⟨sigma_mk_injective, fun ⟨j, f⟩ => by
      obtain rfl := hk j
      exact ⟨f, rfl⟩⟩
    side_faceMap := fun f l => (hs f l).symm
    edgeMap_eq_iff := fun a b => by
      rw [hiff ⟨k₂, a⟩ ⟨k₂, b⟩, hsig, hsig, hsig, hsig, hsig]
    isBoundaryEdge₁ := isBoundaryEdge_of_isBoundary μ (he e₁) (hb _ (.inl rfl))
    isBoundaryEdge₂ := isBoundaryEdge_of_isBoundary μ (he e₂) (hb _ (.inr rfl))
    map_faceMap := hf }, rfl, rfl⟩

/-- Two pieces of a connected surface cut along one edge both meet the cut. -/
theorem exists_edges_over_cut_of_ne [PreconnectedSpace S.carrier]
    (hG : ∀ k, Nonempty (G.piece k).carrier) (h : G.IsCompatible T Tp π) (hc : G.numCuts = 1)
    {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂) (hk : ∀ j, j = k₁ ∨ j = k₂) :
    ∃ (e₁ : Fin (Tp k₁).numEdges) (e₂ : Fin (Tp k₂).numEdges),
      ((Tp k₁).edge e₁).IsBoundary ∧ ((Tp k₂).edge e₂).IsBoundary ∧
      ∀ p q : Σ k, Fin (Tp k).numEdges, π p.1 p.2 = π q.1 q.2 ↔
        p = q ∨ (p = ⟨k₁, e₁⟩ ∧ q = ⟨k₂, e₂⟩) ∨ (p = ⟨k₂, e₂⟩ ∧ q = ⟨k₁, e₁⟩) := by
  obtain ⟨⟨a, ea⟩, ⟨b, eb⟩, hab, hb, hiff⟩ := exists_edges_over_cut h hc
  by_cases he : a = b
  · subst he
    exfalso
    -- the other piece is open and closed in the surface
    obtain ⟨j, hj, hja⟩ : ∃ j, j ≠ a ∧ ∀ i, i = a ∨ i = j := by
      rcases hk a with rfl | rfl
      exacts [⟨k₂, hne.symm, hk⟩, ⟨k₁, hne, fun i => (hk i).symm⟩]
    have hdisj : Disjoint (range (G.proj a)) (range (G.proj j)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
      by_cases hcut : ∃ c, (G.proj a x : S.carrier) ∈ (G.cutArc c).inner
      · have hbd : ∀ i (z : (G.piece i).punctured), G.proj i z = G.proj a x →
            ∃ e, (z : (G.piece i).carrier) ∈ ((Tp i).edge e).inner := fun i z hz =>
          ((Tp i).exists_boundaryEdge_of_isBoundaryPoint
            (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
              ((G.fibre_cut _ hcut).2 ⟨i, z⟩ hz))).imp fun _ h => h.1
        obtain ⟨e, he⟩ := hbd a x rfl
        obtain ⟨e', he'⟩ := hbd j x' hx'
        have hπ : π a e = π j e' := by_contra fun hne' => disjoint_left.1 (T.edge_disjoint hne')
          ((h.1 a e).subset ⟨x, he, rfl⟩) ((h.1 j e').subset ⟨x', he', congrArg Subtype.val hx'⟩)
        rcases (hiff ⟨a, e⟩ ⟨j, e'⟩).1 hπ with h | ⟨-, h⟩ | ⟨-, h⟩
        exacts [hj (congrArg Sigma.fst h).symm, hj (congrArg Sigma.fst h),
          hj (congrArg Sigma.fst h)]
      · push Not at hcut
        exact hj (congrArg Sigma.fst (G.injective_off_cut ⟨a, x⟩ ⟨j, x'⟩ hx'.symm hcut)).symm
    have hclosed : ∀ i, IsClosed (range (G.proj i)) := fun i => by
      have h := G.isClosedMap_proj _ (isClosedMap_sigmaMk (i := i) _ isClosed_univ)
      rwa [image_univ, ← range_comp] at h
    have hun : range (G.proj a) ∪ range (G.proj j) = univ := eq_univ_of_forall fun y => by
      obtain ⟨⟨i, x⟩, rfl⟩ := G.isQuotientMap.surjective y
      rcases hja i with rfl | rfl
      exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]
    have := preconnectedSpace_punctured S
    obtain ⟨xa⟩ := nonempty_punctured (G.piece a)
    obtain ⟨xj⟩ := nonempty_punctured (G.piece j)
    obtain ⟨y, -, hya, hyj⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _ (hclosed a)
      (hclosed j) hun.superset ⟨_, trivial, xa, rfl⟩ ⟨_, trivial, xj, rfl⟩
    exact disjoint_left.1 hdisj hya hyj
  · rcases hk a with rfl | rfl <;> rcases hk b with rfl | rfl
    · exact absurd rfl he
    · exact ⟨ea, eb, hb _ (.inl rfl), hb _ (.inr rfl), hiff⟩
    · exact ⟨eb, ea, hb _ (.inr rfl), hb _ (.inl rfl), fun p q =>
        (hiff p q).trans (or_congr_right or_comm)⟩
    · exact absurd rfl he

/-- **Two pieces.**  A connected surface cut along one edge into two pieces is glued from them along
their edges over the cut. -/
theorem exists_gluing [PreconnectedSpace S.carrier] (hG : ∀ k, Nonempty (G.piece k).carrier)
    (h : G.IsCompatible T Tp π) (hc : G.numCuts = 1) {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂)
    (hk : ∀ j, j = k₁ ∨ j = k₂)
    {lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges)}
    {μ : ∀ k, Surface.IdealTriangulation (G.piece k).punctured (Fin (Tp k).numFaces)
      (Fin (Tp k).numEdges)}
    (he : ∀ k e, Subtype.val '' (μ k).edgeSet e = ((Tp k).edge e).inner)
    (φ : (Σ k, Fin (Tp k).numFaces) ≃ Fin T.numFaces)
    (hs : ∀ k f l, π k ((μ k).side f l) = lam.side (φ ⟨k, f⟩) l)
    (hf : ∀ k f x, G.proj k ((μ k).faceMap f x) = lam.faceMap (φ ⟨k, f⟩) x) :
    ∃ H : Surface.IdealTriangulation.Gluing (μ k₁) (μ k₂) lam, H.map₁ = G.proj k₁ ∧
      H.map₂ = G.proj k₂ ∧ H.edgeMap₁ = π k₁ ∧ H.edgeMap₂ = π k₂ := by
  obtain ⟨e₁, e₂, hb₁, hb₂, hiff⟩ := exists_edges_over_cut_of_ne hG h hc hne hk
  have hsig : ∀ {k} {a b : Fin (Tp k).numEdges},
      ((⟨k, a⟩ : Σ k, Fin (Tp k).numEdges) = ⟨k, b⟩) ↔ a = b := by simp
  have hsig' : ∀ {k k'} {a : Fin (Tp k).numEdges} {b : Fin (Tp k').numEdges}, k ≠ k' →
      ((⟨k, a⟩ : Σ k, Fin (Tp k).numEdges) ≠ ⟨k', b⟩) := fun h h' => h (congrArg Sigma.fst h')
  exact ⟨{
    edge₁ := e₁
    edge₂ := e₂
    faceMap₁ := fun f => φ ⟨k₁, f⟩
    faceMap₂ := fun f => φ ⟨k₂, f⟩
    edgeMap₁ := π k₁
    edgeMap₂ := π k₂
    map₁ := G.proj k₁
    map₂ := G.proj k₂
    faceMap_bijective := by
      have hb : Bijective (Sum.elim (fun f => ⟨k₁, f⟩) fun f => ⟨k₂, f⟩ :
          Fin (Tp k₁).numFaces ⊕ Fin (Tp k₂).numFaces → Σ k, Fin (Tp k).numFaces) := by
        refine ⟨?_, fun ⟨j, f⟩ => ?_⟩
        · rintro (a | a) (b | b) hab
          · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj hab).2)
          · exact absurd (congrArg Sigma.fst hab) hne
          · exact absurd (congrArg Sigma.fst hab) hne.symm
          · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj hab).2)
        · rcases hk j with rfl | rfl
          exacts [⟨.inl f, rfl⟩, ⟨.inr f, rfl⟩]
      convert φ.bijective.comp hb using 1
      funext x
      cases x <;> rfl
    side_faceMap₁ := fun f l => (hs k₁ f l).symm
    side_faceMap₂ := fun f l => (hs k₂ f l).symm
    edgeMap₁_injective := fun a b hab => by
      rcases (hiff ⟨k₁, a⟩ ⟨k₁, b⟩).1 hab with h | ⟨-, h⟩ | ⟨h, -⟩
      exacts [hsig.1 h, absurd h (hsig' hne), absurd h (hsig' hne)]
    edgeMap₂_injective := fun a b hab => by
      rcases (hiff ⟨k₂, a⟩ ⟨k₂, b⟩).1 hab with h | ⟨h, -⟩ | ⟨-, h⟩
      exacts [hsig.1 h, absurd h (hsig' hne.symm), absurd h (hsig' hne.symm)]
    edgeMap_eq_iff := fun a b => by
      refine (hiff ⟨k₁, a⟩ ⟨k₂, b⟩).trans ⟨?_, ?_⟩
      · rintro (h | ⟨h, h'⟩ | ⟨h, -⟩)
        exacts [absurd h (hsig' hne), ⟨hsig.1 h, hsig.1 h'⟩, absurd h (hsig' hne)]
      · rintro ⟨rfl, rfl⟩
        exact .inr (.inl ⟨rfl, rfl⟩)
    isBoundaryEdge₁ := isBoundaryEdge_of_isBoundary _ (he k₁ e₁) hb₁
    isBoundaryEdge₂ := isBoundaryEdge_of_isBoundary _ (he k₂ e₂) hb₂
    map₁_faceMap := hf k₁
    map₂_faceMap := hf k₂ }, rfl, rfl, rfl, rfl⟩

end Links5
