/-
The cells of a vertex link as the cells of the map of the positive flags.
-/
import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Lemmas.Checks.NormalSurface.DiscBoundary
import Canon.Lemmas.NormalSurface.Skeleton.Descent
import Canon.Lemmas.NormalSurface.Skeleton.TraceComponents
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots

/-!
# Vertex links and the maps of their flags

The proofs count the cells of the link of a vertex in a gluing of tetrahedra through a combinatorial
map, whose darts are the positive flags at the vertex. Here the map is found in every vertex-linking
surface: its faces are the triangles of the surface, its edges the arcs in which the surface meets
the faces of the tetrahedra, and its vertices the points in which it meets their edges.

## Main results

* `Published3.Links.VertexLinkMap.exists_cells_linkMap`
-/

open Set Equiv Equiv.Perm NormalSurface Canon.TetrahedralGluing

namespace Published3.Links.VertexLinkMap

/-- A triangle at the corner `a` has a point with given vanishing coordinates, if they are not that
at `a` and not all others. -/
theorem exists_mem_disc {a b : Fin 4} {D : Set (stdSimplex ℝ (Fin 4))} (h : IsDiscSeparating {a} D)
    {Z : Finset (Fin 4)} (ha : a ∉ Z) (hba : b ≠ a) (hb : b ∉ Z) :
    ∃ y ∈ D, ∀ i, (y : Fin 4 → ℝ) i = 0 ↔ i ∈ Z := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  have hca : c a < 0 := hneg a (Finset.mem_singleton_self a)
  have hc : ∀ i, i ≠ a → 0 < c i := fun i hi => hpos i (by simpa using hi)
  set s : ℝ := ∑ i ∈ Finset.univ.erase a, if i ∈ Z then 0 else c i with hs
  have hspos : 0 < s := Finset.sum_pos' (fun i hi => by
    split_ifs
    exacts [le_rfl, (hc i (Finset.ne_of_mem_erase hi)).le])
    ⟨b, Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩, by rw [if_neg hb]; exact hc b hba⟩
  let w : Fin 4 → ℝ := fun i => if i = a then s else if i ∈ Z then 0 else -c a
  have hwa : w a = s := if_pos rfl
  have hw : ∀ i, i ≠ a → w i = if i ∈ Z then 0 else -c a := fun i hi => if_neg hi
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [w]
    split_ifs
    exacts [hspos.le, le_rfl, by linarith]
  have hN : 0 < ∑ i, w i := Finset.sum_pos' (fun i _ => hw0 i) ⟨a, Finset.mem_univ a, hwa ▸ hspos⟩
  have hval : ∑ i, c i * w i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hwa, hs, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hw i (Finset.ne_of_mem_erase hi)]
    split_ifs <;> ring
  let x : stdSimplex ℝ (Fin 4) := ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (hw0 i) hN.le, by
    rw [← Finset.sum_div, div_self hN.ne']⟩
  refine ⟨φ x, ⟨x, ?_, rfl⟩, fun i => (hφ x i).trans ?_⟩
  · show ∑ i, c i * (w i / ∑ j, w j) = 0
    simp only [← mul_div_assoc, ← Finset.sum_div, hval, zero_div]
  · show w i / ∑ j, w j = 0 ↔ _
    rw [div_eq_zero_iff, or_iff_left hN.ne']
    by_cases hi : i = a
    · subst hi
      exact iff_of_false (hwa ▸ hspos.ne') ha
    · rw [hw i hi]
      split_ifs with hiZ
      exacts [iff_of_true rfl hiZ, iff_of_false (by linarith) hiZ]

variable {G : Canon.TetrahedralGluing} {σ : G.Tetrahedron → ℤˣ} {c : G.Vertex}
  {S : Set G.plain.space} {D : G.Tetrahedron → Fin 4 → Set (stdSimplex ℝ (Fin 4))}

/-- Two positive flags at a vertex are in one cycle of a pair of moves exactly when they are in one
cell over the moves. -/
theorem sameCycle_pairPerm_iff (hσ : G.IsSigned σ) {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (x y : G.PosFlag σ c) :
    SameCycle (pairPerm hσ c hj hk) x y ↔ G.cell {j, k} x.1 = G.cell {j, k} y.1 := by
  set r := pairPerm hσ c hj hk with hr
  constructor
  · have hstep : ∀ x, G.cell {j, k} (r x).1 = G.cell {j, k} x.1 := fun x => by
      rw [coe_pairPerm, G.cell_move (by simp), G.cell_move (by simp)]
    rintro ⟨i, rfl⟩
    induction i with
    | zero => simp
    | succ i ih => rw [ih, add_comm, zpow_add, Perm.mul_apply, zpow_one, hstep]
    | pred i ih =>
      rw [ih, sub_eq_neg_add, zpow_add, Perm.mul_apply, ← hstep ((r ^ (-1 : ℤ)) _), zpow_neg_one,
        Perm.inv_def, r.apply_symm_apply]
  · let P : G.Flag → Prop := fun z => ∀ hz : G.orderVertex z = c, SameCycle r x (posRep hσ hk z hz)
    have hP : ∀ i ∈ ({j, k} : Finset (Fin 4)), ∀ z, P z → P (G.move i z) := by
      intro i hi z h hz
      have hi0 : i ≠ 0 := by
        rcases Finset.mem_insert.1 hi with rfl | h
        exacts [hj, Finset.mem_singleton.1 h ▸ hk]
      have hz' := (G.orderVertex_move hi0 z).symm.trans hz
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rcases posRep_move' hσ hj hk z hz' hz with e | e
        · exact sameCycle_apply_right.1 (e ▸ h hz')
        · exact e ▸ sameCycle_apply_right.2 (h hz')
      · obtain rfl := Finset.mem_singleton.1 hi
        rw [posRep_move hσ hk z hz' hz]
        exact h hz'
    intro h
    have := congrArg (Cell.lift P fun i hi z => propext
      ⟨fun h => G.move_move i z ▸ hP i hi _ h, hP i hi z⟩) h
    change P x.1 = P y.1 at this
    rw [← posRep_of_pos hσ hk y]
    exact this.mp (fun hz => (posRep_of_pos hσ hk x).symm ▸ SameCycle.refl r x) y.2.1

variable (c S D) in
/-- The triangles `D t a` at the corners of the vertex `c` make up the surface `S`. -/
structure IsLinkDiscs : Prop where
  /-- They are triangles. -/
  separating : ∀ t a, G.vertex t a = c → IsDiscSeparating {a} (D t a)
  /-- There are no others. -/
  empty : ∀ t a, G.vertex t a ≠ c → D t a = ∅
  /-- They are disjoint. -/
  disjoint : ∀ t, Pairwise fun a b => Disjoint (D t a) (D t b)
  /-- They make up the surface. -/
  iUnion : ∀ t, G.plain.tetrahedronPart t S = ⋃ a, D t a

/-- A linking surface is made up of triangles. -/
theorem exists_isLinkDiscs {t₀ : G.Tetrahedron} {a₀ : Fin 4}
    (h : G.plain.IsVertexLink (G.plain.vertex t₀ a₀) S) :
    ∃ D, IsLinkDiscs (G.vertex t₀ a₀) S D := by
  have hv : ∀ t a, G.plain.vertex t a = G.plain.vertex t₀ a₀ ↔ G.vertex t a = G.vertex t₀ a₀ :=
    fun t a => (G.plain.vertex_eq_vertex_iff (t, a) (t₀, a₀)).trans
      (G.cornerClass_eq_iff (t, a) (t₀, a₀))
  choose D hD using h.2
  exact ⟨D, fun t a ht => (hD t).1 a ((hv t a).2 ht), fun t a ht => (hD t).2.1 a (mt (hv t a).1 ht),
    fun t => (hD t).2.2.1, fun t => (hD t).2.2.2⟩

namespace IsLinkDiscs

/-- A point of a triangle lies at a corner of the vertex. -/
theorem vertex_eq (h : IsLinkDiscs c S D) {t : G.Tetrahedron} {a : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D t a) : G.vertex t a = c := by
  by_contra hne
  exact notMem_empty y (h.empty t a hne ▸ hy)

/-- A triangle misses the face opposite its corner. -/
theorem ne_zero (h : IsLinkDiscs c S D) {t : G.Tetrahedron} {a : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D t a) : (y : Fin 4 → ℝ) a ≠ 0 := fun h0 =>
  notMem_empty y (Checks.NormalDisc.inter_faceSet_eq_empty (h.separating t a (h.vertex_eq hy))
    (Or.inr fun i hi => by simpa using hi) ▸ ⟨hy, h0⟩)

/-- **Triangles at glued corners are glued.** -/
theorem glue (h : IsLinkDiscs c S D) {t : G.Tetrahedron} {a i : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ D t a) (hi : (y : Fin 4 → ℝ) i = 0) :
    permPoint (G.vertexMap (t, i)) y ∈ D (G.partner (t, i)).1 (G.vertexMap (t, i) a) := by
  have hai : a ≠ i := fun e => h.ne_zero hy (e ▸ hi)
  set s := G.vertexMap (t, i)
  have hA : IsCornerArc i a (D t a ∩ faceSet i) :=
    Checks.NormalDisc.isCornerArc_of_alone (h.separating t a (h.vertex_eq hy)) hai
      fun j _ hj => by simp [hj]
  have hAc : IsConnected (D t a ∩ faceSet i) := ⟨⟨y, hy, hi⟩, hA.isPreconnected⟩
  have hcpt : ∀ b, IsCompact (D (G.partner (t, i)).1 b) := fun b => by
    by_cases hb : G.vertex (G.partner (t, i)).1 b = c
    · exact ((h.separating _ b hb).isNormalDisc (Finset.singleton_nonempty b) fun e => by
        have := congrArg Finset.card e
        simp at this).isClosed.isCompact
    · rw [h.empty _ b hb]
      exact isCompact_empty
  obtain ⟨b, hb⟩ := exists_subset_of_isConnected hcpt (h.disjoint _)
    (hAc.image (permPoint s) (permPoint s).continuous.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [← h.iUnion]
      have hmk : Quot.mk G.plain.Glued ⟨t, z⟩ =
          Quot.mk G.plain.Glued ⟨(G.partner (t, i)).1, permPoint s z⟩ :=
        Quot.sound ((G.plain.glued_iff _ _).2 ⟨i, hz.2, rfl, rfl⟩)
      show Quot.mk _ _ ∈ S
      rw [← hmk]
      exact (h.iUnion t).ge (mem_iUnion.2 ⟨a, hz.1⟩))
  have hmem : permPoint s y ∈ D (G.partner (t, i)).1 b := hb ⟨y, ⟨hy, hi⟩, rfl⟩
  have key : ∀ p, p ≠ i → p ≠ a → b = s a ∨ b = s p := fun p hpi hpa => by
    obtain ⟨u, hu, hue⟩ := (hA.existsUnique_end hpi hpa).exists
    have := ((h.separating _ b (h.vertex_eq hmem)).inter_edgeOf_nonempty_iff
      (s.injective.ne hpa.symm)).1 ⟨_, hb ⟨u, hu, rfl⟩, (permPoint_mem_edgeOf_iff s u a p).2 hue⟩
    by_contra hne
    push Not at hne
    simp [hne.1.symm, hne.2.symm] at this
  obtain ⟨p, q, hpi, hpa, hqi, hqa, hpq⟩ := (by decide : ∀ i a : Fin 4, a ≠ i →
    ∃ p q, p ≠ i ∧ p ≠ a ∧ q ≠ i ∧ q ≠ a ∧ p ≠ q) i a hai
  rcases key p hpi hpa with hb' | hbp
  · exact hb' ▸ hmem
  rcases key q hqi hqa with hb' | hbq
  · exact hb' ▸ hmem
  exact absurd (s.injective (hbp.symm.trans hbq)) hpq

end IsLinkDiscs

/-- The moves `J` that keep a flag at one cell of a linking surface: the places `Z` of its order are
those where the coordinates of the cell vanish. -/
def IsPlace (J Z : Finset (Fin 4)) : Prop :=
  J = {2, 3} ∧ Z = {2, 3} ∨ J = {1, 3} ∧ Z = {3} ∨ J = {1, 2} ∧ Z = ∅

/-- Reorderings that keep the first vertex and the places of a cell keep the cell. -/
theorem IsPlace.cell_mul {J Z : Finset (Fin 4)} (h : IsPlace J Z) (t : G.Tetrahedron)
    (π e : Perm (Fin 4)) (h0 : e 0 = 0) (hZ : ∀ j ∈ Z, e j ∈ Z) :
    G.cell J (t, π * e) = G.cell J (t, π) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have key : ∀ e : Perm (Fin 4), e 0 = 0 → (∀ j ∈ ({2, 3} : Finset (Fin 4)), e j ∈
        ({2, 3} : Finset (Fin 4))) → e 1 = 1 := by decide +kernel
    exact G.cell_eq_of_firstTwo (congrArg π h0) (congrArg π (key e h0 hZ))
  · have key : ∀ e : Perm (Fin 4), e 0 = 0 → (∀ j ∈ ({3} : Finset (Fin 4)), e j ∈
        ({3} : Finset (Fin 4))) → e = 1 ∨ e = Equiv.swap 1 2 := by decide +kernel
    rcases key e h0 hZ with rfl | rfl
    · rw [mul_one]
    · rw [← G.cell_move (j := 1) (by simp) (t, π), G.move_of_ne (by decide)]
      rfl
  · exact G.cornerEquiv.injective (Prod.ext rfl (congrArg π h0))

/-- A place at which a cell lies in a face can be moved to the end of the order. -/
theorem IsPlace.exists_last {J Z : Finset (Fin 4)} (h : IsPlace J Z) {j : Fin 4} (hj : j ∈ Z) :
    3 ∈ J ∧ ∃ e : Perm (Fin 4), e 0 = 0 ∧ e 3 = j ∧ ∀ k ∈ Z, e k ∈ Z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · revert hj
    revert j
    decide +kernel
  · revert hj
    revert j
    decide +kernel
  · simp at hj

/-- Gluing is symmetric. -/
theorem glued_symm {p q : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4)} (h : G.plain.Glued p q) :
    G.plain.Glued q p := by
  obtain ⟨t, y⟩ := p
  obtain ⟨u, z⟩ := q
  obtain ⟨i, hi, rfl, hz⟩ := h
  refine ⟨(G.partner (t, i)).2, ?_, congrArg Prod.fst (G.partner_partner (t, i)), fun k => ?_⟩
  · exact (congrArg z (G.vertexMap_opposite (t, i)).symm).trans ((hz i).trans hi)
  · obtain ⟨k, rfl⟩ := (G.vertexMap (t, i)).surjective k
    refine Eq.trans (congrArg y ?_) (hz k).symm
    exact (DFunLike.congr_fun (G.vertexMap_partner (t, i)) _).trans (Equiv.symm_apply_apply _ k)

/-- The vanishing coordinates of a point. -/
noncomputable def zeros (y : stdSimplex ℝ (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun i => (y : Fin 4 → ℝ) i = 0

namespace IsLinkDiscs

/-- **Flags whose cells share an inner point are in one cell.** -/
theorem cell_eq (h : IsLinkDiscs c S D) {J Z : Finset (Fin 4)} (hJ : IsPlace J Z) {x x' : G.Flag}
    {y y' : stdSimplex ℝ (Fin 4)} (hy : y ∈ D x.1 (x.2 0)) (hy' : y' ∈ D x'.1 (x'.2 0))
    (hZ : ∀ i, (y : Fin 4 → ℝ) i = 0 ↔ i ∈ Z.map x.2.toEmbedding)
    (hZ' : ∀ j ∈ Z, (y' : Fin 4 → ℝ) (x'.2 j) = 0)
    (e : Quot.mk G.plain.Glued ⟨x.1, y⟩ = Quot.mk G.plain.Glued ⟨x'.1, y'⟩) :
    G.cell J x' = G.cell J x := by
  let P : (Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4)) → Prop := fun q =>
    (zeros q.2).card = Z.card ∧ ∀ π : Perm (Fin 4), q.2 ∈ D q.1 (π 0) →
      (∀ j ∈ Z, (q.2 : Fin 4 → ℝ) (π j) = 0) → G.cell J (q.1, π) = G.cell J x
  have hP : ∀ p q, G.plain.Glued p q → P q → P p := by
    rintro ⟨t, y⟩ ⟨u, z⟩ hpq ⟨hcard, hq⟩
    obtain ⟨i, hi, rfl, rfl⟩ := (G.plain.glued_iff _ _).1 hpq
    change (y : Fin 4 → ℝ) i = 0 at hi
    have hzero : (zeros y).map (G.vertexMap (t, i)).toEmbedding =
        zeros (permPoint (G.vertexMap (t, i)) y) := by
      ext k
      obtain ⟨k, rfl⟩ := (G.vertexMap (t, i)).surjective k
      simp [zeros, permPoint_apply]
    have hcard' : (zeros y).card = Z.card := by
      rw [← hcard]
      exact (Finset.card_map _).symm.trans (congrArg Finset.card hzero)
    refine ⟨hcard', fun π hπ hπZ => ?_⟩
    have hmap : Z.map π.toEmbedding = zeros y := Finset.eq_of_subset_of_card_le (fun k hk => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hπZ j hj⟩)
      (by rw [hcard', Finset.card_map])
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 (hmap.ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))
    obtain ⟨h3, e, he0, he3, heZ⟩ := hJ.exists_last hj
    have hlast : (π * e) 3 = i := (congrArg π he3).trans hji
    rw [← hJ.cell_mul t π e he0 heZ, ← G.cell_move h3, move_three]
    simp only [hlast]
    refine hq _ ?_ fun k hk => ?_
    · show permPoint _ y ∈ D _ (G.vertexMap (t, i) (π (e 0)))
      rw [he0]
      exact h.glue hπ hi
    · exact (permPoint_apply _ y _).trans (hπZ _ (heZ k hk))
  have hPx : P ⟨x.1, y⟩ := by
    have hzero : zeros y = Z.map x.2.toEmbedding := by
      ext i
      simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and, hZ]
    refine ⟨by rw [hzero, Finset.card_map], fun π hπ hπZ => ?_⟩
    have h0 : π 0 = x.2 0 := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint x.1 hne) hπ hy
    have := hJ.cell_mul x.1 x.2 (x.2⁻¹ * π) (by simp [h0]) fun j hj => by
      obtain ⟨k, hk, hkj⟩ := Finset.mem_map.1 ((hZ _).1 (hπZ j hj))
      have : x.2⁻¹ (π j) = k := by
        rw [← hkj]
        exact x.2.symm_apply_apply k
      exact this ▸ hk
    rwa [mul_inv_cancel_left] at this
  have := congrArg (Quot.lift P fun p q hpq => propext
    ⟨hP q p (glued_symm hpq), hP p q hpq⟩) e
  exact (this.mp hPx).2 x'.2 hy' hZ'

end IsLinkDiscs

variable (D) in
/-- The part of the triangle at a flag where the coordinates at the places `Z` of its order vanish,
in the glued space: the triangle itself, its arc in the face of the flag or its point on the edge of
the flag. -/
def cut (Z : Finset (Fin 4)) (x : G.Flag) : Set G.plain.space :=
  (fun y => Quot.mk G.plain.Glued ⟨x.1, y⟩) ''
    {y ∈ D x.1 (x.2 0) | ∀ j ∈ Z, (y : Fin 4 → ℝ) (x.2 j) = 0}

namespace IsLinkDiscs

/-- The moves of a cell keep its part of the surface. -/
theorem cut_move (h : IsLinkDiscs c S D) {J Z : Finset (Fin 4)} (hJ : IsPlace J Z) {j : Fin 4}
    (hj : j ∈ J) (x : G.Flag) : cut D Z (G.move j x) = cut D Z x := by
  by_cases h3 : j = 3
  · subst h3
    have hsub : ∀ x : G.Flag, cut D Z x ⊆ cut D Z (G.move 3 x) := by
      rintro ⟨t, π⟩ _ ⟨y, ⟨hy, hyZ⟩, rfl⟩
      have h3Z : 3 ∈ Z := by
        rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · decide
        · decide
        · exact absurd hj (by decide)
      rw [move_three]
      refine ⟨permPoint (G.vertexMap (t, π 3)) y, ⟨h.glue hy (hyZ 3 h3Z), fun k hk => ?_⟩, ?_⟩
      · exact (permPoint_apply _ y _).trans (hyZ k hk)
      · exact (Quot.sound ((G.plain.glued_iff _ _).2 ⟨π 3, hyZ 3 h3Z, rfl, rfl⟩)).symm
    refine Subset.antisymm ?_ (hsub x)
    have := hsub (G.move 3 x)
    rwa [move_move] at this
  · have hkey : (Equiv.swap j (j + 1)) 0 = 0 ∧
        ∀ k, Equiv.swap j (j + 1) k ∈ Z ↔ k ∈ Z := by
      rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert h3 hj <;> revert j <;> decide
    have hZ : ∀ y : stdSimplex ℝ (Fin 4), (∀ k ∈ Z, (y : Fin 4 → ℝ)
        (x.2 (Equiv.swap j (j + 1) k)) = 0) ↔ ∀ k ∈ Z, (y : Fin 4 → ℝ) (x.2 k) = 0 := fun y => by
      refine ⟨fun hy k hk => ?_, fun hy k hk => hy _ ((hkey.2 k).2 hk)⟩
      simpa using hy _ ((hkey.2 k).2 hk)
    rw [G.move_of_ne h3]
    simp only [cut, Perm.mul_apply, hkey.1, hZ]

/-- **Flags have one part of the surface exactly when they are in one cell.** -/
theorem cut_eq_iff (h : IsLinkDiscs c S D) {J Z : Finset (Fin 4)} (hJ : IsPlace J Z) {x y : G.Flag}
    (hx : G.orderVertex x = c) : cut D Z x = cut D Z y ↔ G.cell J x = G.cell J y := by
  refine ⟨fun e => ?_, fun e => congrArg (Cell.lift (cut D Z) fun j hj z => h.cut_move hJ hj z) e⟩
  have h01 : (0 : Fin 4) ∉ Z ∧ (1 : Fin 4) ∉ Z := by
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨z, hz, hzZ⟩ := exists_mem_disc (h.separating x.1 (x.2 0) hx) (Z := Z.map x.2.toEmbedding)
    (b := x.2 1) (by simpa using h01.1) (x.2.injective.ne (by decide)) (by simpa using h01.2)
  obtain ⟨w, ⟨hw, hwZ⟩, hwz⟩ := e.subset ⟨z, ⟨hz, fun j hj => (hzZ _).2
    (Finset.mem_map_of_mem _ hj)⟩, rfl⟩
  exact (h.cell_eq hJ hz hw hzZ hwZ hwz.symm).symm

/-- The parts of the surface at the positive flags make up its intersection with the simplices of
the right dimension. -/
theorem iUnion_cut (h : IsLinkDiscs c S D) {J Z : Finset (Fin 4)} (hJ : IsPlace J Z) :
    ⋃ x : G.PosFlag σ c, cut D Z x.1 =
      S ∩ ⋃ (t : G.Tetrahedron) (F : Finset (Fin 4)) (_ : F.card + Z.card = 4),
        G.plain.simplexSet t F := by
  refine Subset.antisymm (iUnion_subset ?_) ?_
  · rintro ⟨⟨t, π⟩, hx⟩ _ ⟨y, ⟨hy, hyZ⟩, rfl⟩
    refine ⟨(h.iUnion t).ge (mem_iUnion.2 ⟨_, hy⟩), ?_⟩
    simp only [mem_iUnion]
    refine ⟨t, (Z.map π.toEmbedding)ᶜ, ?_, y, fun i hi => ?_, rfl⟩
    · rw [Finset.card_compl, Finset.card_map, Fintype.card_fin]
      have := Finset.card_le_univ Z
      rw [Fintype.card_fin] at this
      omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 (Finset.notMem_compl.1 hi)
      exact hyZ j hj
  · rintro _ ⟨hS, hF⟩
    simp only [mem_iUnion] at hF
    obtain ⟨t, F, hF, y, hy, rfl⟩ := hF
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((h.iUnion t).le hS)
    have haF : a ∈ F := by
      by_contra haF
      exact h.ne_zero ha (hy a haF)
    obtain ⟨π, rfl, hπF, hπ⟩ : ∃ π : Perm (Fin 4), π 0 = a ∧ (∀ j ∈ Z, π j ∉ F) ∧
        Perm.sign π = σ t := by
      rcases hJ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> generalize σ t = u <;> clear * - hF haF <;>
        revert haF hF <;> revert a F u <;> decide +kernel
    refine mem_iUnion.2 ⟨⟨(t, π), h.vertex_eq ha, ?_⟩, y, ⟨ha, fun j hj => hy _ (hπF j hj)⟩, rfl⟩
    show σ t * Perm.sign π = 1
    rw [hπ, Int.units_mul_self]

end IsLinkDiscs

/-- **A linking surface has the cells of the map of the positive flags.** The flags at the vertex
`c` have triangles, arcs and points of the surface; these make up the surface and its intersections
with the faces and the edges of the tetrahedra, and two flags have one triangle, arc or point
exactly when the map has one face, edge or vertex at them. -/
theorem exists_cells_linkMap (hσ : G.IsSigned σ) (t₀ : G.Tetrahedron) (a₀ : Fin 4)
    (hS : G.plain.IsVertexLink (G.plain.vertex t₀ a₀) S) :
    ∃ D : G.Tetrahedron → Fin 4 → Set (stdSimplex ℝ (Fin 4)),
      (∀ t a, G.vertex t a = G.vertex t₀ a₀ → IsDiscSeparating {a} (D t a)) ∧
      ⋃ x : (linkMap hσ (G.vertex t₀ a₀)).Dart, cut D ∅ x.1 = S ∧
      ⋃ x : (linkMap hσ (G.vertex t₀ a₀)).Dart, cut D {3} x.1 =
        S ∩ ⋃ (t) (F : Finset (Fin 4)) (_ : F.card = 3), G.plain.simplexSet t F ∧
      ⋃ x : (linkMap hσ (G.vertex t₀ a₀)).Dart, cut D {2, 3} x.1 =
        S ∩ ⋃ (t) (F : Finset (Fin 4)) (_ : F.card = 2), G.plain.simplexSet t F ∧
      ∀ x y : (linkMap hσ (G.vertex t₀ a₀)).Dart,
        (cut D ∅ x.1 = cut D ∅ y.1 ↔
          (linkMap hσ (G.vertex t₀ a₀)).faceOf x = (linkMap hσ (G.vertex t₀ a₀)).faceOf y) ∧
        (cut D {3} x.1 = cut D {3} y.1 ↔
          (linkMap hσ (G.vertex t₀ a₀)).edgeOf x = (linkMap hσ (G.vertex t₀ a₀)).edgeOf y) ∧
        (cut D {2, 3} x.1 = cut D {2, 3} y.1 ↔
          (linkMap hσ (G.vertex t₀ a₀)).vertexOf x =
            (linkMap hσ (G.vertex t₀ a₀)).vertexOf y) := by
  obtain ⟨D, hD⟩ := exists_isLinkDiscs hS
  have h1 : IsPlace {2, 3} {2, 3} := Or.inl ⟨rfl, rfl⟩
  have h2 : IsPlace {1, 3} {3} := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h3 : IsPlace {1, 2} ∅ := Or.inr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨D, hD.separating, (hD.iUnion_cut h3).trans (inter_eq_left.2 fun z _ => ?_),
    (hD.iUnion_cut h2).trans ?_, (hD.iUnion_cut h1).trans ?_, fun x y => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep z
    simp only [mem_iUnion]
    exact ⟨t, Finset.univ, rfl, y, fun i hi => absurd (Finset.mem_univ i) hi, rfl⟩
  · simp only [Finset.card_singleton, Nat.reduceEqDiff]
  · simp only [show ({2, 3} : Finset (Fin 4)).card = 2 from rfl, Nat.reduceEqDiff]
  · refine (hD.cut_eq_iff h3 x.2.1).trans ?_
    have hface : (linkMap hσ (G.vertex t₀ a₀)).facePerm =
        pairPerm hσ _ (j := 2) (k := 1) (by decide) (by decide) :=
      Equiv.ext fun x => Subtype.ext (by
        show G.move 2 (G.move 3 (G.move 1 (G.move 3 x.1))) = _
        rw [← move_one_three_comm, move_move]
        rfl)
    refine Iff.trans ?_ ((Sum.inl_injective.eq_iff.trans Quotient.eq).symm)
    show _ ↔ SameCycle (linkMap hσ (G.vertex t₀ a₀)).facePerm x y
    rw [hface, Finset.pair_comm]
    exact (sameCycle_pairPerm_iff hσ (by decide) (by decide) x y).symm
  · refine (hD.cut_eq_iff h2 x.2.1).trans (Iff.trans ?_ Quotient.eq.symm)
    exact (sameCycle_pairPerm_iff hσ (by decide) (by decide) x y).symm
  · refine (hD.cut_eq_iff h1 x.2.1).trans
      (Iff.trans ?_ ((Sum.inl_injective.eq_iff.trans Quotient.eq).symm))
    exact (sameCycle_pairPerm_iff hσ (by decide) (by decide) x y).symm

end Published3.Links.VertexLinkMap
