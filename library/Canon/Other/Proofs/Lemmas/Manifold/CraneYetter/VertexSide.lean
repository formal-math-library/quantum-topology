import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.EdgeDiscs
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Levels
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Regions

/-!
# The vertex side of the level set

The level set of a height `c`, `0 < c < 1`, of an oriented combinatorial 4-manifold is the union of
the chambers of its vertices. So it is glued from one three-sphere for each vertex, the link
carried onto the sphere, less one open ball at each end of each edge, along the boundary spheres of
the balls of each edge, with the same parameters.

## Main definitions

* `Canon.CraneYetter.EdgeBalls`: the two balls of each edge;
* `Canon.CraneYetter.EdgeBalls.chamberMap`: a sphere less its open balls as a chamber.

## Main results

* `Canon.CraneYetter.iUnion_chamber_eq_levelSet`;
* `Canon.CraneYetter.nonempty_edgeBalls`;
* `Canon.CraneYetter.EdgeBalls.iUnion_image_chamberMap`, `chamberMap_eq_iff`.
-/

open Set Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open PLSmoothing

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Level

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {K : AbstractSimplicialComplex V}
  {c : ℝ}

/-- Where the weight at `v` leads, the height is that weight and the spread of the others. -/
theorem height_eq_add_spread (hV : 3 ≤ Fintype.card V) {x : V → ℝ} (hx : ∀ u, 0 ≤ x u) {v : V}
    (hv : ∀ u, x u ≤ x v) : height x = x v + spread (update x v 0) := by
  have hne : (Finset.univ.erase v).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
  obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image _ x hne
  rw [Finset.mem_erase] at hw
  have hne' : ((Finset.univ.erase v).erase w).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_erase_of_mem (by simp [hw.1]), Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
    omega)
  obtain ⟨m, hm, hmmax⟩ := Finset.exists_max_image _ x hne'
  simp only [Finset.mem_erase] at hm
  have hw' : ∀ u, u ≠ v → x u ≤ x w := fun u hu ↦ hwmax u (by simp [hu])
  have hm' : ∀ u, u ≠ v → u ≠ w → x u ≤ x m := fun u hu hu' ↦ hmmax u (by simp [hu, hu'])
  have hs : spread (update x v 0) = x w - 2 * x m := by
    rw [spread_eq_of_forall_le (w := w) (by rw [update_of_ne hw.1]; exact hx w) fun u ↦ ?_,
      update_of_ne hw.1, show rest w (update x v 0) = x m from ?_]
    · refine le_antisymm ((rest_le_iff (hx m)).2 fun u hu ↦ ?_) ?_
      · rcases eq_or_ne u v with rfl | hu'
        · simpa using hx m
        · rw [update_of_ne hu']; exact hm' u hu' hu
      · have := le_rest hm.1 (update x v 0)
        rwa [update_of_ne hm.2.1] at this
    · rcases eq_or_ne u v with rfl | hu
      · simpa [hw.1] using hx w
      · rw [update_of_ne hu, update_of_ne hw.1]; exact hw' u hu
  rw [hs]
  refine le_antisymm ((height_le_iff hV).2 fun a b hab ↦ ?_)
    ((le_height_iff hV).2 ⟨v, w, hw.1.symm, fun u hu hu' ↦ by linarith [hm' u hu hu']⟩)
  have htwo : x a + x b ≤ x v + x w := by
    rcases eq_or_ne a v with rfl | ha
    · linarith [hw' b hab.symm]
    · linarith [hw' a ha, hv b]
  by_cases hma : m = a ∨ m = b
  · obtain ⟨y, hy, hym⟩ : ∃ y, x a + x b ≤ x m + x y ∧ m ≠ y ∧ (m = a ∧ y = b ∨ m = b ∧ y = a) := by
      rcases hma with rfl | rfl
      · exact ⟨b, le_rfl, hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, by linarith, hab.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hav : ∀ z, z ≠ m → z ≠ y → z ≠ a ∧ z ≠ b := fun z h₁ h₂ ↦ by
      rcases hym.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨‹_›, ‹_›⟩
    have hmw : x m ≤ x w := hw' m hm.2.1
    rcases eq_or_ne y v with rfl | hyv
    · exact ⟨w, (hav w (Ne.symm hm.1) hw.1).1, (hav w (Ne.symm hm.1) hw.1).2, by linarith⟩
    · exact ⟨v, (hav v (Ne.symm hm.2.1) (Ne.symm hyv)).1, (hav v (Ne.symm hm.2.1) (Ne.symm hyv)).2,
        by linarith [hw' y hyv, hv w]⟩
  · rw [not_or] at hma
    exact ⟨m, hma.1, hma.2, by linarith⟩

/-- The chamber of a vertex is where its weight leads in the level set. -/
theorem mem_chamber_iff (hV : 3 ≤ Fintype.card V) {v : V} {x : V → ℝ} :
    x ∈ chamber c K v ↔ x ∈ levelSet K c ∧ ∀ u, x u ≤ x v := by
  constructor
  · exact fun ⟨hx, hv, h⟩ ↦ ⟨⟨hx, (height_eq_add_spread hV (nonneg_of_mem hx) hv).trans h⟩, hv⟩
  · exact fun ⟨⟨hx, h⟩, hv⟩ ↦
      ⟨hx, hv, (height_eq_add_spread hV (nonneg_of_mem hx) hv).symm.trans h⟩

/-- The chambers cover the level set. -/
theorem iUnion_chamber_eq_levelSet (hV : 3 ≤ Fintype.card V) :
    ⋃ v, chamber c K v = levelSet K c := by
  refine Subset.antisymm (iUnion_subset fun v x hx ↦ ((mem_chamber_iff hV).1 hx).1) fun x hx ↦ ?_
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  exact mem_iUnion.2 ⟨v, (mem_chamber_iff hV).2 ⟨hx, fun u ↦ hv u (Finset.mem_univ u)⟩⟩

end Level

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V} {c : ℝ}

/-- The cells at the two ends of each edge as discs of space, the second the first with the two
vertices exchanged. -/
structure EdgeBalls (W : OrientedCombinatorialFourManifold V) (c : ℝ) where
  /-- The disc in the link of the first end. -/
  first : ∀ e : W.Simplex 1, E → ↥(vertexLink W.toAbstractSimplicialComplex (e.1 0))
  /-- The disc in the link of the second end. -/
  second : ∀ e : W.Simplex 1, E → ↥(vertexLink W.toAbstractSimplicialComplex (e.1 1))
  isOpenEmbedding_first : ∀ e, IsOpenEmbedding (first e)
  isOpenEmbedding_second : ∀ e, IsOpenEmbedding (second e)
  image_first : ∀ e, first e '' closedBall 0 1 = {y | y.1 ∈ cell c (e.1 1)}
  image_second : ∀ e, second e '' closedBall 0 1 = {y | y.1 ∈ cell c (e.1 0)}
  second_eq : ∀ e z, (second e z).1 = (first e z).1 ∘ Equiv.swap (e.1 0) (e.1 1)

/-- The cells are balls. -/
theorem nonempty_edgeBalls (h0 : 0 < c) (h1 : c < 1) : Nonempty (EdgeBalls W c) := by
  have h := fun e : W.Simplex 1 ↦ exists_cellDisc (v := e.1 0) (w := e.1 1) W h0 h1
    (fun h ↦ one_ne_zero (e.injective h))
    (W.mem_of_rel (e.2.1 0 1 (by decide)))
  choose d hd hr hb using h
  choose d' hd' hr' hb' hswap using fun e ↦ exists_swappedDisc W (hd e) (hr e) (hb e) h0 h1
  exact ⟨⟨d, d', hd, hd', hb, hb', hswap⟩⟩

namespace EdgeBalls

variable (D : EdgeBalls W c)

/-- The vertex at an end of an edge. -/
def piece (e : W.Simplex 1) (b : Bool) : V := e.1 (if b then 0 else 1)

/-- The disc at an end of an edge. -/
def linkDisc (e : W.Simplex 1) :
    ∀ b, E → ↥(vertexLink W.toAbstractSimplicialComplex (piece e b))
  | true => D.first e
  | false => D.second e

theorem isOpenEmbedding_linkDisc (e : W.Simplex 1) : ∀ b, IsOpenEmbedding (D.linkDisc e b)
  | true => D.isOpenEmbedding_first e
  | false => D.isOpenEmbedding_second e

theorem image_linkDisc (e : W.Simplex 1) :
    ∀ b, D.linkDisc e b '' closedBall 0 1 = {y | y.1 ∈ cell c (piece e (!b))}
  | true => D.image_first e
  | false => D.image_second e

theorem linkDisc_not (e : W.Simplex 1) (z : E) : ∀ b,
    (D.linkDisc e (!b) z).1 = (D.linkDisc e b z).1 ∘ Equiv.swap (piece e b) (piece e (!b))
  | true => D.second_eq e z
  | false => funext fun u ↦ by
      show (D.first e z).1 u = (D.second e z).1 (Equiv.swap (e.1 1) (e.1 0) u)
      rw [D.second_eq, Function.comp_apply, Equiv.swap_comm (e.1 1), Equiv.swap_apply_self]

/-- The disc at an end of an edge in the sphere of that end. -/
def disc (e : W.Simplex 1) (b : Bool) : E → SphereThree :=
  W.sphereOfLink (piece e b) ∘ D.linkDisc e b

theorem isOpenEmbedding_disc (e : W.Simplex 1) (b : Bool) : IsOpenEmbedding (D.disc e b) :=
  (W.sphereOfLink _).isOpenEmbedding.comp (D.isOpenEmbedding_linkDisc e b)

/-- The sphere of a vertex without the open balls. -/
def exterior (v : V) : Set SphereThree :=
  {q | ∀ e b, piece e b = v → q ∉ D.disc e b '' ball 0 1}

theorem piece_ne (e : W.Simplex 1) (b : Bool) : piece e b ≠ piece e (!b) := fun h ↦ by
  cases b <;> simpa [piece] using e.injective h

/-- An edge and an end with a given vertex there and a given one at the other. -/
theorem exists_piece {v w : V} (hwv : w ≠ v) (he : {v, w} ∈ W.faces) :
    ∃ e b, piece (W := W) e b = v ∧ piece e (!b) = w := by
  rcases W.rel_or_rel he v (by simp) w (by simp) hwv.symm with h | h
  · refine ⟨⟨![v, w], fun i j hij ↦ ?_, ?_⟩, true, rfl, rfl⟩
    · fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
    · rwa [show Finset.univ.image ![v, w] = {v, w} by ext; simp [Fin.exists_fin_two, eq_comm]]
  · refine ⟨⟨![w, v], fun i j hij ↦ ?_, ?_⟩, false, rfl, rfl⟩
    · fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
    · rwa [show Finset.univ.image ![w, v] = {v, w} by
        ext; simp [Fin.exists_fin_two, eq_comm, or_comm]]

theorem eq_of_piece_eq {e e' : W.Simplex 1} {b b' : Bool} (h : piece e b = piece e' b')
    (h' : piece e (!b) = piece e' (!b')) : e = e' ∧ b = b' := by
  have he : e = e' := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq (by
    have key : ∀ (f : W.Simplex 1) (a : Bool), f.vertices = {piece f a, piece f (!a)} :=
      fun f a ↦ by
      ext u
      cases a <;>
        simp [OrderedSimplicialComplex.Simplex.vertices, piece, Fin.exists_fin_two, eq_comm,
          or_comm]
    rw [key e b, key e' b', h, h'])
  subst he
  refine ⟨rfl, by_contra fun hb ↦ piece_ne e b ?_⟩
  rw [h]
  exact congrArg _ (by cases b <;> cases b' <;> simp_all)

/-- The closed balls are disjoint. -/
theorem disjoint_disc (h0 : 0 < c) : Pairwise fun p p' : W.Simplex 1 × Bool ↦ Disjoint
    (Sigma.mk (β := fun _ : V ↦ SphereThree) (piece p.1 p.2) '' (D.disc p.1 p.2 '' closedBall 0 1))
    (Sigma.mk (piece p'.1 p'.2) '' (D.disc p'.1 p'.2 '' closedBall 0 1)) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ hne
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨z', hz', rfl⟩, he⟩
  obtain ⟨hv, hq⟩ := Sigma.mk.inj he
  have hy : (D.linkDisc e' b' z').1 = (D.linkDisc e b z).1 := by
    have key : ∀ {u u' : V}, u = u' → ∀ (a : ↥(vertexLink W.toAbstractSimplicialComplex u))
        (a' : ↥(vertexLink W.toAbstractSimplicialComplex u')),
        W.sphereOfLink u a ≍ W.sphereOfLink u' a' → a.1 = a'.1 := by
      rintro u _ rfl a a' h
      exact congrArg _ ((W.sphereOfLink u).injective (eq_of_heq h))
    exact key hv _ _ hq
  have hw : (D.linkDisc e b z).1 ∈ cell c (piece e (!b)) :=
    (D.image_linkDisc e b).subset (mem_image_of_mem _ hz)
  have hw' : (D.linkDisc e b z).1 ∈ cell c (piece e' (!b')) :=
    hy ▸ (D.image_linkDisc e' b').subset (mem_image_of_mem _ hz')
  by_cases hv' : piece e (!b) = piece e' (!b')
  · obtain ⟨rfl, rfl⟩ := eq_of_piece_eq hv.symm hv'
    exact hne rfl
  · exact notMem_cell h0 (nonneg_of_mem (D.linkDisc e b z).2.1) hw (Ne.symm hv') hw'

/-- An open ball lies in the open cell. -/
theorem lt_of_mem_ball (h0 : 0 < c) (h1 : c < 1) {e : W.Simplex 1} {b : Bool}
    {y : ↥(vertexLink W.toAbstractSimplicialComplex (piece e b))}
    (hy : y ∈ D.linkDisc e b '' ball 0 1) :
    c + 2 * rest (piece e (!b)) y.1 < (2 - c) * y.1 (piece e (!b)) :=
  lt_of_mem_interior_cell W h0 h1 (piece_ne e b) (by
    rw [← D.image_linkDisc e b]
    exact interior_maximal (image_mono ball_subset_closedBall)
      ((D.isOpenEmbedding_linkDisc e b).isOpenMap _ isOpen_ball) hy)

/-- The open balls cut out of a link what is outside the chamber. -/
theorem mem_exterior_iff (h0 : 0 < c) (h1 : c < 1) {v : V}
    (y : ↥(vertexLink W.toAbstractSimplicialComplex v)) :
    W.sphereOfLink v y ∈ D.exterior v ↔ y.1 ∈ offCells c := by
  constructor
  · intro hy w
    by_contra! hlt
    have hn := nonneg_of_mem y.2.1
    have hw0 : 0 < y.1 w := by nlinarith [rest_nonneg w y.1, hn w]
    have hwv : w ≠ v := fun e ↦ hw0.ne' (by rw [e]; exact y.2.2.1)
    obtain ⟨e, b, rfl, rfl⟩ := exists_piece (W := W) hwv
      ((W.toAbstractSimplicialComplex.isRelLowerSet_faces y.2.2.2).2
        (Finset.insert_subset (Finset.mem_insert_self _ _) (Finset.singleton_subset_iff.2
          (Finset.mem_insert_of_mem (mem_positiveSupport.2 hw0)))) (Finset.insert_nonempty _ _))
    obtain ⟨z, hz, rfl⟩ : y ∈ D.linkDisc e b '' closedBall 0 1 :=
      (D.image_linkDisc e b).symm.subset hlt.le
    refine hy e b rfl ⟨z, ?_, rfl⟩
    -- the points near a point of the open cell are in the cell
    have hopen : IsOpen ((fun q ↦ (D.linkDisc e b q).1) ⁻¹'
        {y | c + 2 * rest (piece e (!b)) y < (2 - c) * y (piece e (!b))}) :=
      (isOpen_lt ((continuous_rest (piece e (!b))).const_mul 2 |>.const_add c)
        ((continuous_const (y := 2 - c)).mul (continuous_apply (piece e (!b))))).preimage
        (continuous_subtype_val.comp (D.isOpenEmbedding_linkDisc e b).continuous)
    rw [← interior_closedBall (0 : E) one_ne_zero]
    refine interior_maximal (fun q hq ↦ ?_) hopen hlt
    obtain ⟨q', hq', he⟩ : D.linkDisc e b q ∈ D.linkDisc e b '' closedBall 0 1 :=
      (D.image_linkDisc e b).symm.subset (show _ ∈ cell c _ from le_of_lt (α := ℝ) hq)
    exact (D.isOpenEmbedding_linkDisc e b).injective he ▸ hq'
  · rintro hy e b rfl hq
    rw [disc, image_comp] at hq
    obtain ⟨y', hy', he⟩ := hq
    rw [(W.sphereOfLink _).injective he] at hy'
    exact (hy _).not_gt (D.lt_of_mem_ball h0 h1 hy')

/-- A sphere less its open balls as the chamber. -/
def chamberMap (_ : EdgeBalls W c) (v : V) (q : SphereThree) : V → ℝ :=
  have : Nonempty V := ⟨v⟩
  chamberPoint c v ((W.sphereOfLink v).symm q).1

variable (h0 : 0 < c) (h1 : c < 1)
include h0 h1

theorem bijOn_chamberMap [Nonempty V] (v : V) :
    BijOn (D.chamberMap v) (D.exterior v) (chamber c W.toAbstractSimplicialComplex v) := by
  have hmem : ∀ q, q ∈ D.exterior v ↔ ((W.sphereOfLink v).symm q).1 ∈ offCells c := fun q ↦ by
    rw [← D.mem_exterior_iff h0 h1, Homeomorph.apply_symm_apply]
  refine ⟨fun q hq ↦ (chamberPoint_mem h0 h1 ((W.sphereOfLink v).symm q).2 ((hmem q).1 hq)).1,
    fun q hq q' hq' e ↦ (W.sphereOfLink v).symm.injective (Subtype.ext ?_), fun x hx ↦ ?_⟩
  · rw [← (chamberPoint_mem h0 h1 ((W.sphereOfLink v).symm q).2 ((hmem q).1 hq)).2,
      ← (chamberPoint_mem h0 h1 ((W.sphereOfLink v).symm q').2 ((hmem q').1 hq')).2]
    exact congrArg (linkPoint v) e
  · obtain ⟨hL, ho, he⟩ := linkPoint_mem_offCells h0 h1 hx
    refine ⟨W.sphereOfLink v ⟨_, hL⟩, (D.mem_exterior_iff h0 h1 _).2 ho, ?_⟩
    rw [chamberMap, Homeomorph.symm_apply_apply]
    exact he

theorem continuousOn_chamberMap [Nonempty V] (v : V) :
    ContinuousOn (D.chamberMap v) (D.exterior v) := by
  have hmem : ∀ q : D.exterior v, ((W.sphereOfLink v).symm q).1 ∈
      vertexLink W.toAbstractSimplicialComplex v ∩ offCells c := fun q ↦
    ⟨((W.sphereOfLink v).symm q).2, (D.mem_exterior_iff h0 h1 _).1
      (by rw [Homeomorph.apply_symm_apply]; exact q.2)⟩
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  exact continuous_subtype_val.comp ((chamberHomeo (K := W.toAbstractSimplicialComplex) h0 h1
    v).continuous.comp ((continuous_subtype_val.comp
      ((W.sphereOfLink v).symm.continuous.comp continuous_subtype_val)).subtype_mk hmem))

/-- The spheres less their open balls fill the level set. -/
theorem iUnion_image_chamberMap (hV : 3 ≤ Fintype.card V) :
    ⋃ v, D.chamberMap v '' D.exterior v = levelSet W.toAbstractSimplicialComplex c := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [← iUnion_chamber_eq_levelSet hV]
  exact iUnion_congr fun v ↦ (D.bijOn_chamberMap h0 h1 v).image_eq

/-- Two points of the spheres less their open balls go to one point exactly when they are equal or
are the two points of an edge with the same parameter. -/
theorem chamberMap_eq_iff {v w : V} {q : SphereThree} (hq : q ∈ D.exterior v) {q' : SphereThree}
    (hq' : q' ∈ D.exterior w) :
    D.chamberMap v q = D.chamberMap w q' ↔ (v = w ∧ q = q') ∨
      ∃ e b, ∃ z ∈ sphere (0 : E) 1, piece e b = v ∧ piece e (!b) = w ∧ q = D.disc e b z ∧
        q' = D.disc e (!b) z := by
  have : Nonempty V := ⟨v⟩
  constructor
  · intro he
    rcases eq_or_ne v w with rfl | hvw
    · exact Or.inl ⟨rfl, (D.bijOn_chamberMap h0 h1 v).injOn hq hq' he⟩
    right
    have hxv := (D.bijOn_chamberMap h0 h1 v).mapsTo hq
    have hxw := (D.bijOn_chamberMap h0 h1 w).mapsTo hq'
    rw [← he] at hxw
    have hlink : ∀ (u : V) {r : SphereThree}, r ∈ D.exterior u →
        linkPoint u (D.chamberMap u r) = ((W.sphereOfLink u).symm r).1 := fun u r hr ↦
      (chamberPoint_mem h0 h1 ((W.sphereOfLink u).symm r).2 ((D.mem_exterior_iff h0 h1 _).1
        (by rw [Homeomorph.apply_symm_apply]; exact hr))).2
    set x := D.chamberMap v q
    have e : x w = x v := le_antisymm (hxv.2.1 w) (hxw.2.1 v)
    set y := (W.sphereOfLink v).symm q with hy
    have hcell : y.1 ∈ cell c w := hlink v hq ▸ (linkPoint_mem_cell_iff h0 h1 hvw hxv).2 e
    have hwpos : 0 < y.1 w := ((mem_cell_iff_bound W y.2.1 h0 h1).1 hcell).1
    obtain ⟨f, b, rfl, rfl⟩ := exists_piece (W := W) hvw.symm
      ((W.toAbstractSimplicialComplex.isRelLowerSet_faces y.2.2.2).2
        (Finset.insert_subset (Finset.mem_insert_self _ _) (Finset.singleton_subset_iff.2
          (Finset.mem_insert_of_mem (mem_positiveSupport.2 hwpos)))) (Finset.insert_nonempty _ _))
    obtain ⟨z, hz, hzy⟩ : y ∈ D.linkDisc f b '' closedBall 0 1 :=
      (D.image_linkDisc f b).symm.subset hcell
    have hqz : q = D.disc f b z := by
      show q = W.sphereOfLink _ (D.linkDisc f b z)
      rw [hzy, hy, Homeomorph.apply_symm_apply]
    refine ⟨f, b, z, ?_, rfl, rfl, hqz, ?_⟩
    · refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 fun hlt ↦ hq f b rfl ⟨z, mem_ball_zero_iff.2 hlt, hqz.symm⟩))
    · show q' = W.sphereOfLink _ (D.linkDisc f (!b) z)
      have hlp := hlink _ hq'
      rw [← he, linkPoint_comp_swap e, hlink _ hq, ← hy, ← hzy, ← D.linkDisc_not f z b] at hlp
      rw [Subtype.ext hlp, Homeomorph.apply_symm_apply]
  · rintro (⟨rfl, rfl⟩ | ⟨f, b, z, hz, rfl, rfl, rfl, rfl⟩)
    · rfl
    set x := D.chamberMap (piece f b) (D.disc f b z)
    have hxv : x ∈ chamber c W.toAbstractSimplicialComplex (piece f b) :=
      (D.bijOn_chamberMap h0 h1 _).mapsTo hq
    have hlp : linkPoint (piece f b) x = (D.linkDisc f b z).1 := by
      have hy : (W.sphereOfLink (piece f b)).symm (D.disc f b z) = D.linkDisc f b z :=
        Homeomorph.symm_apply_apply _ _
      rw [← hy]
      exact (chamberPoint_mem h0 h1 ((W.sphereOfLink _).symm _).2 ((D.mem_exterior_iff h0 h1 _).1
        (by rw [Homeomorph.apply_symm_apply]; exact hq))).2
    have hcell : linkPoint (piece f b) x ∈ cell c (piece f (!b)) := hlp ▸
      (D.image_linkDisc f b).subset (mem_image_of_mem _ (sphere_subset_closedBall hz))
    have e := (linkPoint_mem_cell_iff h0 h1 (piece_ne f b) hxv).1 hcell
    have hxw := mem_chamber_of_eq h1 hxv e
    obtain ⟨-, -, hinv⟩ := linkPoint_mem_offCells h0 h1 hxw
    rw [linkPoint_comp_swap e, hlp, ← D.linkDisc_not f z b] at hinv
    show x = chamberPoint c _ ((W.sphereOfLink _).symm (W.sphereOfLink _ _)).1
    rw [Homeomorph.symm_apply_apply]
    exact hinv.symm

end EdgeBalls

end Canon.CraneYetter

end
