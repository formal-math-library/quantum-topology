import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Seam
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# The balls of a tight carving

Each ball of a carving is what lies off the open slabs in one piece of the body, so there are
finitely many. When the carving is tight and the manifold has boundary, each piece of the band has
boundary, and each ball has a face of a slab on its sphere unless it is the whole manifold.

## Main results

* `Canon.Carving.connectedComponentIn_balls`, `Canon.Carving.finite_ballComponents`
* `Canon.Carving.IsTight.nonempty_component_inter_boundary`
* `Canon.Carving.IsTight.exists_face_or_nonempty_homeomorph_ball`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- A ball is what lies off the open slabs in a piece of the body. -/
theorem connectedComponentIn_balls {z : W} (hz : z ∈ K.balls) :
    connectedComponentIn K.balls z = connectedComponentIn K.body z ∩ K.balls :=
  subset_antisymm (subset_inter (connectedComponentIn_mono z balls_subset_body)
    (connectedComponentIn_subset _ _)) (K.subset_ball z hz)

/-- The balls. -/
def ballComponents (K : Carving W) : Set (Set W) := connectedComponentIn K.balls '' K.balls

theorem slab_mem_balls_iff {i : Fin K.numSlabs}
    {w : closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1} :
    K.slab i w ∈ K.balls ↔ ∃ b, w.2 = faceLevel b :=
  slab_mem_slabComplement_iff K.slabsInBody.isEmbedding K.slabsInBody.range_subset
    K.slabsInBody.disjoint

theorem slabFace_mem_balls (p : Fin K.numSlabs × Bool) (w : closedBall (0 : E2) 1) :
    slabFace K.slab p w ∈ K.balls :=
  slab_mem_balls_iff.2 ⟨p.2, rfl⟩

theorem isPreconnected_range_slab (i : Fin K.numSlabs) : IsPreconnected (range (K.slab i)) := by
  have : PreconnectedSpace (closedBall (0 : E2) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact isPreconnected_range (K.slabsInBody.isEmbedding i).continuous

variable [T2Space W]

omit [T2Space W] in
theorem isPreconnected_range_slabFace (p : Fin K.numSlabs × Bool) :
    IsPreconnected (range (slabFace K.slab p)) :=
  K.slabsInBody.isPreconnected_range_slabFace p

/-- The pieces of the body are closed and relatively open. -/
theorem exists_isOpen_inter_body (x : W) :
    IsClosed (connectedComponentIn K.body x) ∧
      ∃ O, IsOpen O ∧ connectedComponentIn K.body x = O ∩ K.body := by
  by_cases hx : x ∈ K.body
  swap
  · rw [connectedComponentIn_eq_empty hx]
    exact ⟨isClosed_empty, ∅, isOpen_empty, (empty_inter _).symm⟩
  have : LocallyPathConnectedSpace K.body := K.slabsInBody.isManifold.locallyPathConnectedSpace
  have hop : IsOpen (connectedComponent (⟨x, hx⟩ : K.body)) := isOpen_connectedComponent
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hop
  rw [connectedComponentIn_eq_image hx]
  refine ⟨isClosed_body.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent,
    O, hO, ?_⟩
  rw [← hOeq]
  exact Subtype.image_preimage_coe _ _ |>.trans (inter_comm _ _)

omit [T2Space W] in
theorem finite_ballComponents : K.ballComponents.Finite := by
  have : CompactSpace K.body := isCompact_iff_compactSpace.1 K.slabsInBody.isCompact
  have hm : IsTopologicalManifoldWithBoundary 3 K.body := K.slabsInBody.isManifold
  have := hm.finite_connectedComponents
  have hfin : (connectedComponentIn K.body '' K.body).Finite := by
    let f : ConnectedComponents K.body → Set W := fun c =>
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
    refine (finite_range f).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
    rw [connectedComponentIn_eq_image hx]
    exact congrArg (Subtype.val '' ·) connectedComponents_preimage_singleton
  refine (hfin.image (· ∩ K.balls)).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, mem_image_of_mem _ (balls_subset_body hz), (connectedComponentIn_balls hz).symm⟩

theorem isClosed_ballComponent {C : Set W} (hC : C ∈ K.ballComponents) : IsClosed C := by
  obtain ⟨z, hz, rfl⟩ := hC
  rw [connectedComponentIn_balls hz]
  exact (exists_isOpen_inter_body z).1.inter isClosed_balls

omit [T2Space W] in
theorem ballComponent_subset {C : Set W} (hC : C ∈ K.ballComponents) : C ⊆ K.balls := by
  obtain ⟨z, -, rfl⟩ := hC
  exact connectedComponentIn_subset _ _

omit [T2Space W] in
theorem eq_ballComponent_of_mem {C : Set W} (hC : C ∈ K.ballComponents) {x : W} (hx : x ∈ C) :
    connectedComponentIn K.balls x = C := by
  obtain ⟨z, -, rfl⟩ := hC
  exact (connectedComponentIn_eq hx).symm

omit [T2Space W] in
theorem ballComponent_unique {C C' : Set W} (hC : C ∈ K.ballComponents)
    (hC' : C' ∈ K.ballComponents) {x : W} (hx : x ∈ C) (hx' : x ∈ C') : C = C' :=
  (eq_ballComponent_of_mem hC hx).symm.trans (eq_ballComponent_of_mem hC' hx')

omit [T2Space W] in
/-- A face that meets a ball lies in it. -/
theorem range_slabFace_subset {C : Set W} (hC : C ∈ K.ballComponents)
    {p : Fin K.numSlabs × Bool} {w : closedBall (0 : E2) 1} (h : slabFace K.slab p w ∈ C) :
    range (slabFace K.slab p) ⊆ C :=
  eq_ballComponent_of_mem hC h ▸ (isPreconnected_range_slabFace p).subset_connectedComponentIn
    (mem_range_self w) (range_subset_iff.2 (slabFace_mem_balls p))

/-- The sphere of a ball is made of the two colours and faces of slabs. -/
theorem exists_ball_sphere {C : Set W} (hC : C ∈ K.ballComponents) :
    ∃ ψ : C ≃ₜ closedBall (0 : E3) 1, ∀ x : C, ‖(ψ x : E3)‖ = 1 ↔
      ((x : W) ∈ K.outer ∪ K.bandSides ∨ ∃ p, (x : W) ∈ range (slabFace K.slab p)) := by
  obtain ⟨z, hz, rfl⟩ := hC
  obtain ⟨ψ⟩ := K.nonempty_homeomorph_ball z hz
  exact ⟨ψ, K.slabsInBody.norm_apply_eq_one_iff ψ⟩

theorem isPreconnected_ball_sphere {C : Set W} (hC : C ∈ K.ballComponents) :
    IsPreconnected {x ∈ C | x ∈ K.outer ∪ K.bandSides ∨
      ∃ p, x ∈ range (slabFace K.slab p)} := by
  obtain ⟨ψ, hψ⟩ := exists_ball_sphere hC
  have : PreconnectedSpace Sphere2 := Subtype.preconnectedSpace
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one).isPreconnected
  have he : Continuous fun u : Sphere2 => (ψ.symm (inclusion sphere_subset_closedBall u) : W) :=
    continuous_subtype_val.comp (ψ.symm.continuous.comp (continuous_inclusion _))
  convert isPreconnected_range he using 1
  ext x
  constructor
  · rintro ⟨hxC, hx⟩
    refine ⟨⟨(ψ ⟨x, hxC⟩).1, mem_sphere_zero_iff_norm.2 ((hψ _).2 hx)⟩, ?_⟩
    exact congrArg Subtype.val (ψ.symm_apply_apply ⟨x, hxC⟩)
  · rintro ⟨u, rfl⟩
    exact ⟨(ψ.symm _).2, (hψ _).1 (by simp)⟩

omit [T2Space W] in
/-- Without slabs on it a ball is a piece of the body. -/
private theorem eq_bodyComponent {C : Set W} (hC : C ∈ K.ballComponents)
    (hno : ∀ p w, slabFace K.slab p w ∉ C) :
    ∀ x ∈ C, connectedComponentIn K.body x = C := by
  intro x hx
  have hxB := ballComponent_subset hC hx
  rw [← eq_ballComponent_of_mem hC hx] at hno ⊢
  rw [connectedComponentIn_balls hxB] at hno ⊢
  refine (inter_eq_left.2 ?_).symm
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy, fun hm => ?_⟩
  obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 hm
  refine hno (i, true) w.1 ⟨?_, slabFace_mem_balls _ _⟩
  rw [connectedComponentIn_eq hy]
  exact (isPreconnected_range_slab i).subset_connectedComponentIn ⟨w, hw⟩
    (K.slabsInBody.range_subset i) (mem_range_self _)

/-- The part of the band sides over a piece of the surface without boundary is the whole sphere of
a ball which is a piece of the body. -/
private theorem closed_piece_ball (hK : K.IsTight) {g : K.surface}
    (hg : connectedComponent g ∩ manifoldBoundary 2 K.surface = ∅) (b : Bool) :
    ∃ C ∈ K.ballComponents, (∀ x ∈ C, connectedComponentIn K.body x = C) ∧
      K.band (g, faceLevel b) ∈ C ∧
      ∀ x ∈ C, x ∈ K.outer ∪ K.bandSides →
        ∃ g' ∈ connectedComponent g, x = K.band (g', faceLevel b) := by
  have := K.isSurface.locallyPathConnectedSpace
  set G := connectedComponent g
  set P : Set W := (fun g' => K.band (g', faceLevel b)) '' G
  have hPc : IsClosed P := ((isClosed_connectedComponent.isCompact).image
    (K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  have hPside : P ⊆ K.bandSides := image_subset_iff.2 fun g' _ => ⟨_, abs_faceLevel b, rfl⟩
  set R : Set W := K.band '' {q | |(q.2 : ℝ)| = 1 ∧ ¬(q.1 ∈ G ∧ q.2 = faceLevel b)}
  have hRc : IsClosed R := by
    refine ((IsClosed.isCompact ?_).image K.isEmbedding_band.continuous).isClosed
    have : {q : K.surface × Icc (-1 : ℝ) 1 | |(q.2 : ℝ)| = 1 ∧ ¬(q.1 ∈ G ∧ q.2 = faceLevel b)} =
        (Gᶜ ×ˢ {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| = 1}) ∪ (univ ×ˢ {faceLevel (!b)}) := by
      ext ⟨x, t⟩
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨c, rfl⟩ := exists_eq_faceLevel h1
        by_cases hx : x ∈ G
        · refine Or.inr ⟨mem_univ _, ?_⟩
          have : c ≠ b := fun h => h2 ⟨hx, congrArg faceLevel h⟩
          exact congrArg faceLevel (Bool.eq_not.2 this)
        · exact Or.inl ⟨hx, h1⟩
      · rintro (⟨hx, ht⟩ | ⟨-, rfl⟩)
        · exact ⟨ht, fun h => hx h.1⟩
        · refine ⟨abs_faceLevel _, fun h => ?_⟩
          have hb : (!b) = b := faceLevel_injective h.2
          cases b <;> simp at hb
    rw [this]
    exact ((isOpen_connectedComponent.isClosed_compl).prod
      (isClosed_eq (by fun_prop) continuous_const)).union (isClosed_univ.prod isClosed_singleton)
  have hRP : ∀ x ∈ P, x ∉ R := by
    rintro _ ⟨g', hg', rfl⟩ ⟨q, ⟨-, hq⟩, he⟩
    rw [K.isEmbedding_band.injective he] at hq
    exact hq ⟨hg', rfl⟩
  have hPR : ∀ x ∈ K.bandSides, x ∈ P ∨ x ∈ R := by
    rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    by_cases h : x ∈ G ∧ t = faceLevel b
    · exact Or.inl ⟨x, h.1, by rw [h.2]⟩
    · exact Or.inr ⟨_, ⟨ht, h⟩, rfl⟩
  have hPout : ∀ x ∈ P, x ∉ K.outer := by
    rintro _ ⟨g', hg', rfl⟩ h
    exact eq_empty_iff_forall_notMem.1 hg g' ⟨hg', (K.band_mem_boundary_iff _).1 h.1⟩
  have hPpre : IsPreconnected P := isPreconnected_connectedComponent.image _
    (K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  -- no slab meets it
  have hslab : ∀ i w, K.slab i w ∉ P := by
    intro i w hw
    have hn : ‖(w.1 : E2)‖ = 1 := (K.slabsInBody.mem_iff _ _).1 (Or.inr (hPside hw))
    obtain ⟨z, hz⟩ : (K.crossings i).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by have := hK.four_le_crossings i; omega)
    have : PreconnectedSpace (sphere (0 : E2) 1) := Subtype.preconnectedSpace
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        0 zero_le_one).isPreconnected
    let r : sphere (0 : E2) 1 → W := fun u =>
      K.slab i (inclusion sphere_subset_closedBall u, w.2)
    have hr : Continuous r := (K.slabsInBody.isEmbedding i).continuous.comp
      ((continuous_inclusion _).prodMk continuous_const)
    have hrF : range r ⊆ P ∪ (K.outer ∪ R) := by
      rintro _ ⟨u, rfl⟩
      rcases (K.slabsInBody.mem_iff i (inclusion sphere_subset_closedBall u, w.2)).2
        (by simp) with h | h
      · exact Or.inr (Or.inl h)
      · exact (hPR _ h).imp_right Or.inr
    have hsub : range r ⊆ P := (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_range hr) P (K.outer ∪ R) hPc (isClosed_outer.union hRc) hrF
      (eq_empty_of_forall_notMem fun x ⟨_, hxP, hxR⟩ =>
        hxR.elim (hPout x hxP) (hRP x hxP))).resolve_right fun h =>
      (h ⟨⟨w.1, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩).elim (hPout _ hw) (hRP _ hw)
    exact hPout _ (hsub ⟨⟨z, mem_sphere_zero_iff_norm.2 hz.1⟩, rfl⟩)
      (seam_subset_outer ((hK.isTransverse.slab_mem_iff (w := (⟨z, _⟩, w.2))).2 hz))
  have hgP : K.band (g, faceLevel b) ∈ P := ⟨g, mem_connectedComponent, rfl⟩
  have hPb : P ⊆ K.balls := fun x hx => ⟨bandSides_subset_body (hPside hx), fun hm => by
    obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 hm
    exact hslab i w hx⟩
  set C := connectedComponentIn K.balls (K.band (g, faceLevel b))
  have hC : C ∈ K.ballComponents := mem_image_of_mem _ (hPb hgP)
  have hPC : P ⊆ C := hPpre.subset_connectedComponentIn hgP hPb
  set T : Set W := ⋃ p, range (slabFace K.slab p)
  have hT : IsClosed T := isClosed_iUnion_of_finite fun p =>
    (isCompact_range ((K.slabsInBody.isEmbedding p.1).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hS := (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_ball_sphere hC) P
    (K.outer ∪ R ∪ T) hPc ((isClosed_outer.union hRc).union hT) (fun x ⟨_, hx⟩ => by
      rcases hx with (h | h) | h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact (hPR x h).imp_right fun h' => Or.inl (Or.inr h')
      · exact Or.inr (Or.inr (mem_iUnion.2 h)))
    (eq_empty_of_forall_notMem fun x ⟨_, hxP, hxR⟩ => by
      rcases hxR with (h | h) | h
      · exact hPout x hxP h
      · exact hRP x hxP h
      · obtain ⟨p, w, rfl⟩ := mem_iUnion.1 h
        exact hslab _ _ hxP)).resolve_right fun h => by
      rcases h ⟨hPC hgP, Or.inl (Or.inr (hPside hgP))⟩ with (h' | h') | h'
      · exact hPout _ hgP h'
      · exact hRP _ hgP h'
      · obtain ⟨p, w, hw⟩ := mem_iUnion.1 h'
        refine hslab p.1 (w, faceLevel p.2) ?_
        show slabFace K.slab p w ∈ P
        rw [hw]
        exact hgP
  refine ⟨C, hC, eq_bodyComponent hC fun p w hw => ?_, hPC hgP, fun x hx hxc => ?_⟩
  · exact hslab _ _ (hS ⟨hw, Or.inr ⟨p, mem_range_self w⟩⟩)
  · obtain ⟨g', hg', rfl⟩ := hS ⟨hx, Or.inl hxc⟩
    exact ⟨g', hg', rfl⟩

/-- In a tight carving of a connected manifold with boundary each piece of the surface has
boundary. -/
theorem IsTight.nonempty_component_inter_boundary [PreconnectedSpace W]
    (hbd : (manifoldBoundary 3 W).Nonempty) (hK : K.IsTight) (g : K.surface) :
    (connectedComponent g ∩ manifoldBoundary 2 K.surface).Nonempty := by
  by_contra hg
  rw [not_nonempty_iff_eq_empty] at hg
  have := K.isSurface.locallyPathConnectedSpace
  choose C hC hCB hgC hCP using closed_piece_ball hK hg
  set G := connectedComponent g
  have hPC : ∀ b, ∀ g' ∈ G, K.band (g', faceLevel b) ∈ C b := fun b g' hg' => by
    refine (hCB b _ (hgC b)).le ?_
    exact (isPreconnected_connectedComponent.image (fun g' => K.band (g', faceLevel b))
      (K.isEmbedding_band.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨g, mem_connectedComponent, rfl⟩
      (show _ ⊆ K.body from image_subset_iff.2 fun g' _ =>
        band_mem_body_iff.2 (abs_faceLevel b))
      (mem_image_of_mem _ hg')
  set X : Set W := (⋃ b, C b) ∪ K.band '' (Prod.fst ⁻¹' G)
  set Y : Set W := (K.body \ ⋃ b, C b) ∪ K.band '' (Prod.fst ⁻¹' Gᶜ)
  have hband : ∀ {A : Set K.surface}, IsClosed A → IsClosed (K.band '' (Prod.fst ⁻¹' A)) :=
    fun hA => ((hA.preimage continuous_fst).isCompact.image K.isEmbedding_band.continuous).isClosed
  have hX : IsClosed X := (isClosed_iUnion_of_finite fun b => isClosed_ballComponent (hC b)).union
    (hband isClosed_connectedComponent)
  have hY : IsClosed Y := by
    refine IsClosed.union ?_ (hband isOpen_connectedComponent.isClosed_compl)
    choose O hO hOeq using fun b =>
      (exists_isOpen_inter_body (K := K) (K.band (g, faceLevel b))).2
    have : K.body \ ⋃ b, C b = K.body ∩ (⋃ b, O b)ᶜ := by
      ext x
      refine and_congr_right fun hx => ?_
      simp only [mem_iUnion, mem_compl_iff, ← hCB _ _ (hgC _), hOeq, mem_inter_iff, hx, and_true]
    rw [this]
    exact isClosed_body.inter (isOpen_iUnion hO).isClosed_compl
  have hun : ∀ x, x ∈ X ∨ x ∈ Y := fun x => by
    by_cases hb : x ∈ K.body
    · by_cases hx : x ∈ ⋃ b, C b
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl ⟨hb, hx⟩)
    · obtain ⟨q, -, rfl⟩ := not_not.1 hb
      by_cases hq : q.1 ∈ G
      · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
      · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
  have hdisj : ∀ x ∈ X, x ∉ Y := by
    have key : ∀ {b q}, q.1 ∉ G → K.band q ∉ C b := fun {b q} hq hx => by
      have hs := band_mem_body_iff.1 (balls_subset_body (ballComponent_subset (hC b) hx))
      obtain ⟨g', hg', he⟩ := hCP b _ hx (Or.inr ⟨q, hs, rfl⟩)
      rw [K.isEmbedding_band.injective he] at hq
      exact hq hg'
    rintro x (hx | ⟨q, hq, rfl⟩) (hy | ⟨q', hq', he⟩)
    · exact hy.2 hx
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hx
      exact key hq' (he ▸ hb)
    · obtain ⟨b, hb⟩ := exists_eq_faceLevel (band_mem_body_iff.1 hy.1)
      refine hy.2 (mem_iUnion.2 ⟨b, ?_⟩)
      rw [show q = (q.1, faceLevel b) from Prod.ext rfl hb]
      exact hPC b q.1 hq
    · exact hq' (K.isEmbedding_band.injective he ▸ hq)
  have hXo : IsClopen X := ⟨hX, by
    rw [show X = Yᶜ from subset_antisymm hdisj fun x hx => (hun x).resolve_right hx]
    exact hY.isOpen_compl⟩
  obtain ⟨x, hx⟩ := hbd
  have hxX : x ∈ X := by
    rw [hXo.eq_univ ⟨_, Or.inr ⟨(g, faceLevel true), mem_connectedComponent, rfl⟩⟩]
    exact mem_univ x
  have hno : ∀ q : K.surface × Icc (-1 : ℝ) 1, q.1 ∈ G → K.band q ∉ manifoldBoundary 3 W :=
    fun q hq h => eq_empty_iff_forall_notMem.1 hg q.1 ⟨hq, (K.band_mem_boundary_iff q).1 h⟩
  rcases hxX with hxC | ⟨q, hq, rfl⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hxC
    have hxo : x ∈ K.outer := ⟨hx, balls_subset_body (ballComponent_subset (hC b) hb)⟩
    obtain ⟨g', hg', rfl⟩ := hCP b x hb (Or.inl hxo)
    exact hno _ hg' hx
  · exact hno q hq hx

/-- A ball of a tight carving has a face of a slab on its sphere, or is the whole manifold. -/
theorem IsTight.exists_face_or_nonempty_homeomorph_ball [PreconnectedSpace W]
    (hbd : (manifoldBoundary 3 W).Nonempty) (hK : K.IsTight) {C : Set W}
    (hC : C ∈ K.ballComponents) :
    (∃ p w, slabFace K.slab p w ∈ C) ∨ Nonempty (W ≃ₜ closedBall (0 : E3) 1) := by
  by_cases hno : ∀ p w, slabFace K.slab p w ∉ C
  swap
  · push Not at hno
    exact Or.inl hno
  have hCB := eq_bodyComponent hC hno
  have hCs : C ⊆ K.balls := ballComponent_subset hC
  have hseam : ∀ x ∈ C, x ∉ K.seam := fun x hx hs => by
    obtain ⟨y, hy, hm⟩ := hK.seam_meets_slab x hs
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hm
    have hyC : K.slab i w ∈ C := hCB x hx ▸ connectedComponentIn_mono x seam_subset_body hy
    obtain ⟨b, hb⟩ := exists_slabFace_of_mem_balls (hCs hyC)
    exact hno (i, b) w.1 (hb ▸ hyC)
  obtain ⟨ψ, hψ⟩ := exists_ball_sphere hC
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_ball_sphere hC) K.bandSides
    K.outer isCompact_bandSides.isClosed isClosed_outer (fun x ⟨hxC, hx⟩ => by
      rcases hx with (h | h) | ⟨p, w, rfl⟩
      exacts [Or.inr h, Or.inl h, absurd hxC (hno p w)])
    (eq_empty_of_forall_notMem fun x ⟨hx, hxs⟩ => hseam x hx.1 (bandSides_inter_outer.le hxs))
    with hdark | hlight
  · -- a sphere of band sides is a piece without boundary
    exfalso
    set u := ψ.symm ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨⟨g, t⟩, ht, hgu⟩ := hdark ⟨u.2, (hψ u).1 (by simp [u])⟩
    obtain ⟨g', hg', hg'b⟩ := hK.nonempty_component_inter_boundary hbd g
    refine hseam (K.band (g', t)) ?_ ⟨(g', t), ⟨ht, hg'b⟩, rfl⟩
    rw [← hCB u u.2]
    exact (isPreconnected_connectedComponent.image (fun g' => K.band (g', t))
      (K.isEmbedding_band.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn).subset_connectedComponentIn
      ⟨g, mem_connectedComponent, hgu⟩ (show _ ⊆ K.body from
        image_subset_iff.2 fun g' _ => band_mem_body_iff.2 ht)
      (mem_image_of_mem _ hg')
  · -- the ball is open
    refine Or.inr ?_
    obtain ⟨z, hz, rfl⟩ := hC
    obtain ⟨O, hO, hOeq⟩ := (exists_isOpen_inter_body (K := K) z).2
    rw [← hCB z (mem_connectedComponentIn hz), hOeq] at hlight hCs
    have heq : connectedComponentIn K.balls z = O ∩ (range K.band)ᶜ := by
      rw [← hCB z (mem_connectedComponentIn hz), hOeq]
      ext x
      refine ⟨fun hx => ⟨hx.1, fun ⟨q, hq⟩ => ?_⟩, fun hx => ⟨hx.1, ?_⟩⟩
      · have hside : x ∈ K.bandSides := ⟨q, band_mem_body_iff.1 (hq ▸ hx.2), hq⟩
        refine hseam x ?_ (bandSides_inter_outer.le ⟨hside, hlight ⟨hx, Or.inl (Or.inr hside)⟩⟩)
        rw [← hCB z (mem_connectedComponentIn hz), hOeq]
        exact hx
      · exact fun hm => hx.2 (image_subset_range _ _ hm)
    have hcl : IsClopen (connectedComponentIn K.balls z) :=
      ⟨isClosed_ballComponent (mem_image_of_mem _ hz), heq ▸ hO.inter
        (isCompact_range K.isEmbedding_band.continuous).isClosed.isOpen_compl⟩
    exact ⟨(Homeomorph.Set.univ W).symm.trans ((Homeomorph.setCongr
      (hcl.eq_univ ⟨z, mem_connectedComponentIn hz⟩).symm).trans ψ)⟩

end Canon.Carving
