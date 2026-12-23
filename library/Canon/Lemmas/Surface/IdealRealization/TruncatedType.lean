/-
The type of a closed connected glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.CornerPush
import Canon.Lemmas.Surface.IdealRealization.TruncatedBand
import Canon.Lemmas.Surface.IdealRealization.TruncatedBoundary
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.DiscSystemCount
import Canon.Lemmas.Surface.InteriorType

/-!
# The type of a glued space of ideal triangles without boundary

Let `side : F → Fin 3 → E` label the sides of finitely many ideal triangles, every label being
used exactly twice, and let the glued space `Surface.IdealRealization side` be connected.  Then
the glued space is an orientable surface of finite type without boundary: it has type
`(g, 0, p)`, where `p` is the number of its ideal vertices (the classes of the corners of the
triangles under `Surface.CornerGlued`) and the genus `g` is given by
`2 g + p + #E = 2 #F + 2` (`Surface.IdealRealization.exists_isOfType`).

No chart around the ideal vertices is used.  The truncated surface, in which a neighbourhood of
every corner is cut off every triangle, is the union of one hexagon in every triangle and one
band across every edge; the hexagons are pairwise disjoint, so are the bands, and a band meets a
hexagon in their common sides.  So the truncated surface is a compact surface of some type
`(g, n, 0)` with `2 g + n + #E + #F = 3 #F + 2` (`Surface.exists_isOfType_iUnion_discs`); its
boundary circles are counted by the ideal vertices
(`Surface.IdealRealization.card_connectedComponents_not_isPlanarAt_truncated`), and the glued
space is homeomorphic to the set of its planar points
(`Surface.IdealRealization.truncatedInteriorHomeomorph`).
-/

open Set Function Topology

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### Hexagons and trapezoids -/

/-- A trapezoid meets a hexagon only in the triangle of the hexagon, along the side of the
hexagon that is parallel to the side of the trapezoid. -/
theorem mem_trapSet_inter_hexagon_iff (hs : SideLeTwo side) {f f' : F} {k : Fin 3}
    {z : IdealRealization side} :
    z ∈ trapSet side f' k ∩ hexagon side f ↔ f' = f ∧ z ∈ range (attachArc side f k) := by
  constructor
  · rintro ⟨⟨x', hx', rfl⟩, ⟨x, hx, h⟩⟩
    obtain ⟨rfl, rfl⟩ := mk_eq_mk_of_pos hs h fun i => by linarith [(hx i).1]
    refine ⟨rfl, ?_⟩
    obtain ⟨s, d, hs0, hs1, -, -, hd, hsd⟩ := exists_trapPoint_eq x.2 hx'
    have hd' : d = 1 / 16 := by
      rw [hd]
      exact le_antisymm hx'.1 (hx _).1
    subst hd'
    exact ⟨⟨s, hs0, hs1⟩, congrArg (mk side f) (Subtype.ext hsd)⟩
  · rintro ⟨rfl, s, rfl⟩
    exact ⟨⟨_, inTrap_trapPoint k s.2.1 s.2.2 (by norm_num) le_rfl, rfl⟩,
      attachArc_mem_hexagon f' k s⟩

/-- A point all of whose coordinates exceed `1 / 16` lies in no trapezoid. -/
theorem mk_notMem_trapSet (hs : SideLeTwo side) {f f' : F} {k : Fin 3} {x : idealTriangle}
    (hx : ∀ i, 1 / 16 < (x : Fin 3 → ℝ) i) : mk side f x ∉ trapSet side f' k := by
  rintro ⟨x', hx', h⟩
  obtain ⟨-, rfl⟩ := mk_eq_mk_of_pos hs h.symm fun i => by linarith [hx i]
  linarith [hx'.1, hx (k + 2)]

/-- Two trapezoids that meet lie along sides with the same label. -/
theorem side_eq_of_mem_trapSet (hs : SideLeTwo side) {f f' : F} {k k' : Fin 3}
    {z : IdealRealization side} (hz : z ∈ trapSet side f k) (hz' : z ∈ trapSet side f' k') :
    side f k = side f' k' := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨x', hx', h⟩ := hz'
  rcases mk_eq_mk_of_inTrap hs hx hx' h.symm with ⟨rfl, -, rfl⟩ | ⟨-, h2, -⟩
  · rfl
  · exact h2

/-- The trapezoids lie in the truncated surface. -/
theorem trapSet_subset_truncated (hs : SideLeTwo side) (f : F) (k : Fin 3) :
    trapSet side f k ⊆ truncated side := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mk_mem_truncated_iff hs).2 hx.le

/-- The hexagons lie in the truncated surface. -/
theorem hexagon_subset_truncated (hs : SideLeTwo side) (f : F) :
    hexagon side f ⊆ truncated side := by
  rintro _ ⟨x, hx, rfl⟩
  exact (mk_mem_truncated_iff hs).2 fun i => (hx i).2

/-- The hexagons of two different triangles do not meet. -/
theorem disjoint_hexagon (hs : SideLeTwo side) {f f' : F} (h : f ≠ f') :
    Disjoint (hexagon side f) (hexagon side f') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', -, h'⟩
  exact h (mk_eq_mk_of_pos hs h'.symm fun i => by linarith [(hx i).1]).1

/-- The sides of a hexagon along two different sides of its triangle are different arcs. -/
theorem attachArc_injective (hs : SideLeTwo side) (f : F) :
    Injective (attachArc side f) := by
  intro k k' h
  have h' := congrArg (fun c : C(unitInterval, IdealRealization side) => c 0) h
  simp only [attachArc_apply] at h'
  rcases mk_eq_mk_of_inTrap hs
    (inTrap_trapPoint k (s := ((0 : unitInterval) : ℝ)) le_rfl (by simp) (by norm_num) le_rfl)
    (inTrap_trapPoint k' (s := ((0 : unitInterval) : ℝ)) le_rfl (by simp) (by norm_num) le_rfl)
    h' with ⟨-, -, hk⟩ | ⟨-, -, h0, -⟩
  · exact hk
  · simp [trapPoint] at h0

/-! ### The type of the truncated surface -/

/-- **The truncated surface is a compact surface.**  For finitely many ideal triangles whose
sides are glued in pairs to a connected space, the truncated surface is a compact orientable
surface of some genus `g` with `n` boundary circles, and `2 g + n + #E = 2 #F + 2`. -/
theorem exists_isOfType_truncated [Fintype F] [Fintype E] (hs : SideLeTwo side)
    (hsurj : ∀ e, ∃ f k, side f k = e)
    (hclosed : ∀ p : F × Fin 3, ∃ q, q ≠ p ∧ side q.1 q.2 = side p.1 p.2)
    [ConnectedSpace (IdealRealization side)] :
    ∃ g n : ℕ, IsOfType ↥(truncated side) g n 0 ∧
      2 * g + n + Fintype.card E = 2 * Fintype.card F + 2 := by
  classical
  have : T2Space (IdealRealization side) := (IdealTriangulation.ofSide side hsurj hs).t2Space
  -- the two sides of every edge
  have hex : ∀ e : E, ∃ p q : F × Fin 3, p ≠ q ∧ side p.1 p.2 = e ∧ side q.1 q.2 = e := by
    intro e
    obtain ⟨f, k, hfk⟩ := hsurj e
    obtain ⟨q, hq, hside⟩ := hclosed (f, k)
    exact ⟨(f, k), q, hq.symm, hfk, hside.trans hfk⟩
  choose pe qe hne hpe hqe using hex
  have hside : ∀ e, side (pe e).1 (pe e).2 = side (qe e).1 (qe e).2 :=
    fun e => (hpe e).trans (hqe e).symm
  have hcases : ∀ (f : F) (k : Fin 3), (f, k) = pe (side f k) ∨ (f, k) = qe (side f k) := by
    intro f k
    rcases hs (f, k) (pe (side f k)) (qe (side f k)) (hpe _).symm (hside _) with h | h | h
    · exact Or.inl h
    · exact absurd h (hne _)
    · exact Or.inr h
  -- the bands and the hexagons
  let P : E → Set (IdealRealization side) := fun e => range (band (hne e) (hside e))
  let lP : E → List C(unitInterval, IdealRealization side) := fun e =>
    bandChain (hne e) (hside e)
  have hPeq : ∀ e, P e = trapSet side (pe e).1 (pe e).2 ∪ trapSet side (qe e).1 (qe e).2 :=
    fun e => range_band _ _
  have htrapP : ∀ f k, trapSet side f k ⊆ P (side f k) := by
    intro f k
    rw [hPeq]
    rcases hcases f k with h | h
    · rw [← h]
      exact subset_union_left
    · rw [← h]
      exact subset_union_right
  have hPmem : ∀ e z, z ∈ P e → ∃ f k, side f k = e ∧ z ∈ trapSet side f k := by
    intro e z hz
    rw [hPeq] at hz
    rcases hz with hz | hz
    · exact ⟨_, _, hpe e, hz⟩
    · exact ⟨_, _, hqe e, hz⟩
  have hrevP : ∀ f k, reverseArc (attachArc side f k) ∈ lP (side f k) := by
    intro f k
    rcases hcases f k with h | h
    · have e1 : reverseArc (attachArc side f k) =
          reverseArc (attachArc side (pe (side f k)).1 (pe (side f k)).2) := by rw [← h]
      rw [e1]
      exact reverseArc_attachArc_fst_mem _ _
    · have e1 : reverseArc (attachArc side f k) =
          reverseArc (attachArc side (qe (side f k)).1 (qe (side f k)).2) := by rw [← h]
      rw [e1]
      exact reverseArc_attachArc_snd_mem _ _
  have hP : ∀ e, IsMarked (P e) (lP e) 0 0 := fun e => isMarked_range_band hs (hne e) (hside e)
  have hQ : ∀ f, IsMarked (hexagon side f) (hexChain side f) 0 0 := isMarked_hexagon hs
  have hPP : Pairwise fun e e' => Disjoint (P e) (P e') := by
    intro e e' hee'
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨f, k, rfl, h1⟩ := hPmem e z hz
    obtain ⟨f', k', rfl, h2⟩ := hPmem _ z hz'
    exact hee' (side_eq_of_mem_trapSet hs h1 h2)
  have hQQ : Pairwise fun f f' => Disjoint (hexagon side f) (hexagon side f') :=
    fun f f' h => disjoint_hexagon hs h
  have hPQ : ∀ e f, P e ∩ hexagon side f =
      ⋃ c ∈ {c | c ∈ hexChain side f ∧ reverseArc c ∈ lP e}, range c := by
    intro e f
    ext z
    constructor
    · rintro ⟨hzP, hzQ⟩
      obtain ⟨f', k, rfl, hz'⟩ := hPmem e z hzP
      obtain ⟨rfl, hzr⟩ := (mem_trapSet_inter_hexagon_iff hs).1 ⟨hz', hzQ⟩
      exact mem_biUnion (show attachArc side f' k ∈ {c | c ∈ hexChain side f' ∧
        reverseArc c ∈ lP (side f' k)} from ⟨mem_hexChain_iff.2 (Or.inl ⟨k, rfl⟩), hrevP f' k⟩)
        hzr
    · intro hz
      obtain ⟨c, ⟨hc, hrc⟩, hzc⟩ := mem_iUnion₂.1 hz
      refine ⟨?_, (hQ f).subset c hc hzc⟩
      have h1 := (hP e).subset _ hrc
      rw [range_reverseArc] at h1
      exact h1 hzc
  -- a side of a hexagon that cuts off a vertex is a side of no band
  have hfree : ∀ f k e, reverseArc (freeArc side f k) ∉ lP e := by
    intro f k e hmem
    have h1 := (hP e).subset _ hmem
    rw [range_reverseArc] at h1
    have hz : freeArc side f k ⟨1 / 2, by norm_num, by norm_num⟩ ∈ P e := h1 ⟨_, rfl⟩
    obtain ⟨f', k', -, hz'⟩ := hPmem e _ hz
    rw [freeArc_apply] at hz'
    refine mk_notMem_trapSet hs (fun i => ?_) hz'
    simp only [freePoint]
    rcases fin3_eq_or k i with rfl | rfl | rfl
    · rw [cycPoint_self]
      norm_num
    · rw [cycPoint_add_one]
      norm_num
    · rw [cycPoint_add_two]
      norm_num
  have hadj : ∀ (f : F) (a : ℕ) (ha : a < (hexChain side f).length),
      ¬ ((∃ e, reverseArc ((hexChain side f)[a]) ∈ lP e) ∧
        ∃ e, reverseArc ((hexChain side f)[(a + 1) % (hexChain side f).length]'
          (Nat.mod_lt _ (by omega))) ∈ lP e) := by
    rintro f a ha ⟨⟨e, h1⟩, ⟨e', h2⟩⟩
    have ha' : a < 6 := ha
    interval_cases a
    all_goals first | exact hfree _ _ _ h1 | exact hfree _ _ _ h2
  -- the union is the truncated surface
  have hunion : (⋃ e, P e) ∪ ⋃ f, hexagon side f = truncated side := by
    apply Subset.antisymm
    · rintro z (hz | hz)
      · obtain ⟨e, hz⟩ := mem_iUnion.1 hz
        obtain ⟨f, k, -, hz'⟩ := hPmem e z hz
        exact trapSet_subset_truncated hs f k hz'
      · obtain ⟨f, hz⟩ := mem_iUnion.1 hz
        exact hexagon_subset_truncated hs f hz
    · intro z hz
      obtain ⟨f, x, rfl⟩ := exists_rep z
      rw [mk_mem_truncated_iff hs] at hz
      by_cases hall : ∀ i, 1 / 16 ≤ (x : Fin 3 → ℝ) i
      · exact Or.inr (mem_iUnion.2 ⟨f, x, fun i => ⟨hall i, hz i⟩, rfl⟩)
      · push Not at hall
        obtain ⟨j, hj⟩ := hall
        refine Or.inl (mem_iUnion.2 ⟨side f (j + 1), htrapP f (j + 1) ⟨x, ⟨?_, hz _, hz _⟩, rfl⟩⟩)
        rw [fin3_add_one_add_two]
        exact hj.le
  have hconn : IsConnected ((⋃ e, P e) ∪ ⋃ f, hexagon side f) := by
    rw [hunion]
    exact isConnected_truncated hs
  obtain ⟨g, n, htype, hcount⟩ := exists_isOfType_iUnion_discs P lP (hexagon side)
    (hexChain side) hP hQ hPP hQQ hPQ hadj hconn
  -- every hexagon has three sides in common with the bands
  have hthree : ∀ f, {c | c ∈ hexChain side f ∧ ∃ e, reverseArc c ∈ lP e}.ncard = 3 := by
    intro f
    have hset : {c | c ∈ hexChain side f ∧ ∃ e, reverseArc c ∈ lP e} =
        {attachArc side f 0, attachArc side f 1, attachArc side f 2} := by
      ext c
      constructor
      · rintro ⟨hc, e, he⟩
        rcases mem_hexChain_iff.1 hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · fin_cases k <;> simp
        · exact absurd he (hfree f k e)
      · intro hc
        simp only [mem_insert_iff, mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl <;>
          exact ⟨mem_hexChain_iff.2 (Or.inl ⟨_, rfl⟩), _, hrevP f _⟩
    rw [hset]
    refine Set.ncard_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · exact fun h => absurd (attachArc_injective hs f h) (by decide)
    · exact fun h => absurd (attachArc_injective hs f h) (by decide)
    · exact fun h => absurd (attachArc_injective hs f h) (by decide)
  rw [hunion] at htype
  refine ⟨g, n, htype, ?_⟩
  simp only [hthree, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcount
  omega

/-! ### The type of the glued space -/

/-- **The type of a glued space of ideal triangles without boundary.**  Let the sides of finitely
many ideal triangles be glued in pairs to a connected space.  Then this space is an orientable
surface of finite type without boundary: it has type `(g, 0, p)`, where `p` is the number of
its ideal vertices and `2 g + p + #E = 2 #F + 2`. -/
theorem exists_isOfType [Fintype F] [Fintype E] (hs : SideLeTwo side)
    (hsurj : ∀ e, ∃ f k, side f k = e)
    (hclosed : ∀ p : F × Fin 3, ∃ q, q ≠ p ∧ side q.1 q.2 = side p.1 p.2)
    [ConnectedSpace (IdealRealization side)] :
    ∃ g : ℕ, IsOfType (IdealRealization side) g 0 (Nat.card (Quot (CornerGlued side))) ∧
      2 * g + Nat.card (Quot (CornerGlued side)) + Fintype.card E = 2 * Fintype.card F + 2 := by
  have : T2Space (IdealRealization side) := (IdealTriangulation.ofSide side hsurj hs).t2Space
  obtain ⟨g, n, htype, hcount⟩ := exists_isOfType_truncated hs hsurj hclosed
  -- the boundary circles are counted by the ideal vertices
  have hn : Nat.card (Quot (CornerGlued side)) = n := by
    rw [← card_connectedComponents_not_isPlanarAt_truncated hs hclosed]
    obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := htype
    exact card_connectedComponents_not_isPlanarAt_of_homeomorph (M := standard g) D
      (P : Set (standard g)) (fun x => StandardModel.exists_chart g x)
      (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP e
  subst hn
  refine ⟨g, ?_, hcount⟩
  -- the glued space is the set of the planar points of the truncated surface
  let e₁ : {x : ↥(truncated side) // IsPlanarAt x} ≃ₜ ↥(truncatedInterior side) :=
    { toFun := fun a => ⟨a.1.1, by
        by_contra h
        exact (not_isPlanarAt_truncated_iff hs hclosed a.1).2 h a.2⟩
      invFun := fun z => ⟨⟨z.1, truncatedInterior_subset_truncated hs z.2⟩, by
        by_contra h
        exact (not_isPlanarAt_truncated_iff hs hclosed _).1 h z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact htype.setOf_isPlanarAt.of_homeomorph (e₁.trans (truncatedInteriorHomeomorph hs).symm)

end IdealRealization

end Surface
