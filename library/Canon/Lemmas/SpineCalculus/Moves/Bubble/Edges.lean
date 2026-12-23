/-
The corners and the edges of a triangulation with a bubble.
-/
import Canon.Lemmas.SpineCalculus.Moves.Bubble.Triangulation
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners

/-!
# The edges after a bubble

After a bubble the old corners and edges are where they were. There is one new vertex, the centre
of the face, and three new edges, the spokes from the centre to the corners of the face.

## Main definitions

* `SpineCalculus.bubbleEdge`: an old edge after the bubble.
* `SpineCalculus.bubbleSpoke`: the spoke to a corner of the face.
* `SpineCalculus.bubbleCentre`: the new vertex.

## Main results

* `SpineCalculus.edgeEnds_bubbleEdge`, `SpineCalculus.edgeSet_bubbleEdge`: old edges stay.
* `SpineCalculus.edgeEnds_bubbleSpoke`: the ends of a spoke.
-/

noncomputable section

open TuraevViro

namespace SpineCalculus

open Bubble

namespace Bubble

/-- Some vertex avoids three given ones. -/
theorem exists_ne_three : ∀ a x y : Fin 4, ∃ o, o ≠ a ∧ o ≠ x ∧ o ≠ y := by decide

/-- A corner off the vertex `a` is where it was in the tent. -/
theorem tent_single {a o : Fin 4} (h : o ≠ a) : tent a (Pi.single o 1) = Pi.single o 1 := by
  obtain ⟨i, hia, hio⟩ : ∃ i, i ≠ a ∧ i ≠ o := by revert a o h; decide
  simp [tent, offMin_eq_zero (single_mem_stdSimplex ℝ o) hia (Pi.single_eq_of_ne hio _),
    Pi.single_eq_of_ne h.symm]

/-- Every corner is where it was after pushing. -/
theorem lift_single (a o : Fin 4) : lift a (Pi.single o 1) = Pi.single o 1 := by
  obtain ⟨i, hia, hio⟩ : ∃ i, i ≠ a ∧ i ≠ o := by revert a o; decide
  exact lift_eq_self (single_mem_stdSimplex ℝ o) hia (Pi.single_eq_of_ne hio _)

end Bubble

variable {M : Type*} [TopologicalSpace M] [T2Space M] {T : GluedTetrahedra M}
  (hT : T.IsQuasiRegular) (f : T.Face)

/-- The corners of the old tetrahedra are where they were. -/
theorem cornerPoint_bubble_inl (t : T.Tet) (o : Fin 4) :
    cornerPoint (isQuasiRegular_bubbleTri hT f) (.inl t) o = cornerPoint hT t o := by
  refine congrArg (T.tetrahedronMap t) (Subtype.ext ?_)
  show bubbleCoord f (.inl t) (Pi.single o 1) = Pi.single o 1
  simp only [bubbleCoord]
  split_ifs
  exacts [lift_single _ _, rfl]

/-- The corners of the new tetrahedra at the face are those of the face. -/
theorem cornerPoint_bubble_inr (b : Bool) {o : Fin 4} (h : o ≠ bubbleApex f b) :
    cornerPoint (isQuasiRegular_bubbleTri hT f) (.inr b) o =
      cornerPoint hT (bubbleBase f b) o := by
  refine congrArg (T.tetrahedronMap _) (Subtype.ext ?_)
  exact tent_single h

/-- The new vertex. -/
def bubbleCentre : M :=
  cornerPoint (isQuasiRegular_bubbleTri hT f) (.inr false) (bubbleApex f false)

/-- The new vertex is a corner of both new tetrahedra. -/
theorem cornerPoint_bubble_apex (b : Bool) :
    cornerPoint (isQuasiRegular_bubbleTri hT f) (.inr b) (bubbleApex f b) = bubbleCentre hT f := by
  cases b
  · rfl
  · obtain ⟨o, ho⟩ := exists_ne (bubbleApex f false)
    have h := cornerPoint_perm (isQuasiRegular_bubbleTri hT f) (.inr (.inr ⟨o, ho⟩))
      (b := bubbleApex f false) (Ne.symm ho)
    refine Eq.trans ?_ h
    exact congrArg (cornerPoint (isQuasiRegular_bubbleTri hT f) (.inr true)) (T.perm_apex f).symm

/-- The new vertex is no old vertex. -/
theorem bubbleCentre_ne (t : T.Tet) (o : Fin 4) : bubbleCentre hT f ≠ cornerPoint hT t o := by
  intro h
  obtain ⟨⟨u, x, hx⟩, hu⟩ : ∃ p : Σ u : T.Tet, {x : stdSimplex ℝ (Fin 4) //
      (x : Fin 4 → ℝ) = tent (bubbleApex f false) (Pi.single (bubbleApex f false) 1)},
      tetMap hT p.1 p.2.1 = bubbleCentre hT f :=
    ⟨⟨bubbleBase f false, ⟨_, tent_mem (single_mem_stdSimplex ℝ _) _⟩, rfl⟩, rfl⟩
  have h' := QuotInvariant.iff_of_mk_eq
    (S := fun p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t) =>
      ∃ b, (p.2 : Fin 4 → ℝ) = Pi.single b 1) ?_
    (a := ⟨u, simplexPoint hT u x⟩) (b := ⟨t, simplexPoint hT t ⟨_, single_mem_stdSimplex ℝ o⟩⟩)
    (T.homeo.injective (hu.trans h))
  · obtain ⟨b, hb⟩ := h'.2 ⟨o, rfl⟩
    set a := bubbleApex f false
    have hb' : tent a (Pi.single a 1) = Pi.single b 1 := hx.symm.trans hb
    obtain ⟨i, hia, hib, -⟩ := exists_ne_three a b b
    have := congrFun hb' i
    rw [tent, shift_of_ne hia, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib,
      offMin_eq_zero (single_mem_stdSimplex ℝ a) hia (Pi.single_eq_of_ne hia _),
      Pi.single_eq_same] at this
    norm_num at this
  · rintro p q ⟨g, -, -, -, hq⟩
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨T.perm g b, funext fun c => by
        simp [hq, hb, Pi.single_apply, Equiv.symm_apply_eq]⟩
    · rintro ⟨b, hb⟩
      refine ⟨(T.perm g).symm b, funext fun c => ?_⟩
      have := congrFun hq (T.perm g c)
      rw [hb, Function.comp_apply, Equiv.symm_apply_apply] at this
      simp [← this, Pi.single_apply, Equiv.eq_symm_apply]

/-- An old edge after the bubble. -/
def bubbleEdge : T.Edge → (bubbleTri hT f).Edge :=
  Quot.lift (fun p => (bubbleTri hT f).edge (.inl p.1) p.2) fun p q ⟨g, hp, hs, hq, hq'⟩ => by
    obtain ⟨t, s⟩ := p
    obtain ⟨u, s'⟩ := q
    dsimp only at hp hs hq hq' ⊢
    subst hp hq
    rcases eq_or_ne g f with rfl | hg
    · obtain ⟨o, hoa, hos⟩ : ∃ o, o ≠ bubbleApex g false ∧ o ∉ s.1 := by
        obtain ⟨x, y, -, hxy⟩ := Finset.card_eq_two.1 s.2
        obtain ⟨o, h1, h2, h3⟩ := exists_ne_three (bubbleApex g false) x y
        exact ⟨o, h1, by simp [hxy, h2, h3]⟩
      have hi : bubbleApex g true ∉ s'.1 := by
        rw [hq']
        intro hm
        obtain ⟨c, hc, hc'⟩ := Finset.mem_image.1 hm
        exact hs ((T.perm g).injective (hc'.trans (T.perm_apex g).symm) ▸ hc)
      have h1 : (bubbleTri hT g).edge (.inl (bubbleBase g false)) s =
          (bubbleTri hT g).edge (.inr false) s :=
        Quot.sound ⟨.inr (.inl false), rfl, hs, rfl, Finset.image_id.symm⟩
      have h2 : (bubbleTri hT g).edge (.inr false) s = (bubbleTri hT g).edge (.inr true) s' :=
        Quot.sound ⟨.inr (.inr ⟨o, hoa⟩), rfl, hos, rfl, hq'⟩
      have h3 : (bubbleTri hT g).edge (.inl (bubbleBase g true)) s' =
          (bubbleTri hT g).edge (.inr true) s' :=
        Quot.sound ⟨.inr (.inl true), rfl, hi, rfl, Finset.image_id.symm⟩
      exact h1.trans (h2.trans h3.symm)
    · exact Quot.sound ⟨.inl ⟨g, hg⟩, rfl, hs, rfl, hq'⟩

/-- An old edge between two corners of an old tetrahedron. -/
theorem bubbleEdge_edgeOf (t : T.Tet) (a b : Fin 4) :
    bubbleEdge hT f (edgeOf T t a b) = edgeOf (bubbleTri hT f) (.inl t) a b := by
  rcases eq_or_ne a b with rfl | h
  · simp only [edgeOf, ne_eq, not_true_eq_false, dif_neg, not_false_iff]
    rfl
  · rw [edgeOf_eq h, edgeOf_eq h]
    rfl

/-- The old edge at an edge of a tetrahedron after the bubble, if it is one. -/
def bubbleEdgeBackFun : (T.Tet ⊕ Bool) × TetEdge → Option T.Edge
  | (.inl t, s) => some (T.edge t s)
  | (.inr b, s) => if bubbleApex f b ∈ s.1 then none else some (T.edge (bubbleBase f b) s)

/-- The old edge of an edge after the bubble, if it is one. -/
def bubbleEdgeBack : (bubbleTri hT f).Edge → Option T.Edge :=
  Quot.lift (bubbleEdgeBackFun f) fun p q ⟨g, hp, hs, hq, hq'⟩ => by
    obtain ⟨u, s⟩ := p
    obtain ⟨v, s'⟩ := q
    dsimp only at hp hs hq hq' ⊢
    subst hp hq
    rcases g with g | b | o
    · exact congrArg some (Quot.sound ⟨g.1, rfl, hs, rfl, hq'⟩)
    · have hse : s' = s := Subtype.ext (hq'.trans Finset.image_id)
      subst hse
      exact (if_neg hs).symm
    · show (if _ then _ else _) = (if _ then _ else _)
      by_cases ha : bubbleApex f false ∈ s.1
      · rw [if_pos ha, if_pos]
        rw [hq', show bubbleApex f true = T.perm f (bubbleApex f false) from (T.perm_apex f).symm]
        exact Finset.mem_image_of_mem _ ha
      · rw [if_neg ha, if_neg]
        · exact congrArg some (Quot.sound ⟨f, rfl, ha, rfl, hq'⟩)
        · rw [hq', show bubbleApex f true = T.perm f (bubbleApex f false) from (T.perm_apex f).symm]
          exact fun h => ha (((T.perm f).injective.mem_finset_image).1 h)

/-- An old edge is recognised. -/
theorem bubbleEdgeBack_bubbleEdge (e : T.Edge) :
    bubbleEdgeBack hT f (bubbleEdge hT f e) = some e := by
  induction e using Quot.ind
  rfl

/-- Different old edges stay different. -/
theorem bubbleEdge_injective : Function.Injective (bubbleEdge hT f) := fun e e' h =>
  Option.some_injective _ (by rw [← bubbleEdgeBack_bubbleEdge hT f, h, bubbleEdgeBack_bubbleEdge])

/-- The spoke from the centre to a corner of the face. -/
def bubbleSpoke (o : Fin 4) : (bubbleTri hT f).Edge :=
  edgeOf (bubbleTri hT f) (.inr false) (bubbleApex f false) o

/-- A spoke is no old edge. -/
theorem bubbleSpoke_ne_bubbleEdge {o : Fin 4} (h : o ≠ bubbleApex f false) (e : T.Edge) :
    bubbleSpoke hT f o ≠ bubbleEdge hT f e := by
  intro he
  have h' : bubbleEdgeBack hT f (bubbleSpoke hT f o) = none := by
    rw [bubbleSpoke, edgeOf_eq h.symm]
    exact if_pos (Finset.mem_insert_self _ _)
  rw [he, bubbleEdgeBack_bubbleEdge] at h'
  exact Option.some_ne_none _ h'

/-- The ends of an old edge are the old ones. -/
theorem edgeEnds_bubbleEdge (e : T.Edge) :
    edgeEnds (isQuasiRegular_bubbleTri hT f) (bubbleEdge hT f e) = edgeEnds hT e := by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  rw [bubbleEdge_edgeOf, edgeEnds_edgeOf _ hab, edgeEnds_edgeOf _ hab, cornerPoint_bubble_inl,
    cornerPoint_bubble_inl]

/-- The ends of a spoke. -/
theorem edgeEnds_bubbleSpoke {o : Fin 4} (h : o ≠ bubbleApex f false) :
    edgeEnds (isQuasiRegular_bubbleTri hT f) (bubbleSpoke hT f o) =
      s(bubbleCentre hT f, cornerPoint hT (bubbleBase f false) o) := by
  rw [bubbleSpoke, edgeEnds_edgeOf _ h.symm, cornerPoint_bubble_inr hT f false h]
  rfl

/-- An old edge is the old set of points. -/
theorem edgeSet_bubbleEdge (e : T.Edge) :
    (bubbleTri hT f).edgeSet (bubbleEdge hT f e) = T.edgeSet e := by
  have hzero : ∀ (s : TetEdge) (a : Fin 4), ∃ i, i ≠ a ∧ i ∉ s.1 := fun s a => by
    obtain ⟨x, y, -, hxy⟩ := Finset.card_eq_two.1 s.2
    obtain ⟨i, h1, h2, h3⟩ := exists_ne_three a x y
    exact ⟨i, h1, by simp [hxy, h2, h3]⟩
  have hinl : ∀ t (s : TetEdge) (x : stdSimplex ℝ (Fin 4)), (∀ c ∉ s.1, (x : Fin 4 → ℝ) c = 0) →
      bubbleCoord f (.inl t) x.1 = x.1 := fun t s x hx => by
    simp only [bubbleCoord]
    split_ifs with h
    · obtain ⟨i, hi, his⟩ := hzero s (bubbleApex f h.choose)
      exact lift_eq_self x.2 hi (hx i his)
    · rfl
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨u, s, x, hu, hx, rfl⟩
    have hb : bubbleEdgeBack hT f ((bubbleTri hT f).edge u s) = some e := by
      rw [hu, bubbleEdgeBack_bubbleEdge]
    rw [bubbleTri_tetrahedronMap, bubbleTetMap]
    rcases u with t | b
    · refine ⟨t, s, simplexPoint hT t ⟨_, bubbleCoord_mem f x.2.1 (.inl t)⟩,
        Option.some_injective _ hb, fun c hc => ?_, rfl⟩
      show bubbleCoord f (.inl t) x.1 c = 0
      rw [hinl t s ⟨x.1, x.2.1⟩ hx]
      exact hx c hc
    · have hb' : (if bubbleApex f b ∈ s.1 then none else some (T.edge (bubbleBase f b) s)) =
          some e := hb
      split_ifs at hb' with ha
      refine ⟨bubbleBase f b, s, simplexPoint hT _ ⟨_, bubbleCoord_mem f x.2.1 (.inr b)⟩,
        Option.some_injective _ hb', fun c hc => ?_, rfl⟩
      show tent (bubbleApex f b) x.1 c = 0
      obtain ⟨i, hi, his⟩ := hzero s (bubbleApex f b)
      rw [tent_eq_lift (hx _ ha), lift_eq_self x.2.1 hi (hx i his)]
      exact hx c hc
  · rintro _ ⟨t, s, x, rfl, hx, rfl⟩
    refine ⟨.inl t, s, ⟨x.1, x.2.1, fun _ h => h.elim⟩, rfl, hx, ?_⟩
    rw [bubbleTri_tetrahedronMap, bubbleTetMap]
    exact congrArg (T.tetrahedronMap t) (Subtype.ext (hinl t s ⟨x.1, x.2.1⟩ hx))

end SpineCalculus

end
