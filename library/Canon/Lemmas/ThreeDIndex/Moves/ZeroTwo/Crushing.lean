/-
The triangulation after a 0–2 move crushes to the one before it, given a pressing of the pillow.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Compact
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.SameFibres
import Canon.Lemmas.SpineCalculus.BubbleMoveSpace
import Canon.Lemmas.SpineCalculus.Peripheral.FluxClass
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Columns
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Pillow
import Canon.SpineCalculus.HMoves

/-!
# From a pressing of the pillow to the homeomorphism of a 0–2 move

A pressing of the space after a 0–2 move that crushes exactly the columns of the pillow identifies
the points of the old tetrahedra as the triangulation before the move does.  So the two spaces are
homeomorphic, and the triangulation after the move crushes to the one before it.

## Main results

* `SpineCalculus.exists_crushesTo`: a deformation of the glued space that identifies points as
  another triangulation does gives a crushing.
* `SpineCalculus.Pillow.exists_crushesTo_of_column`: the same for the columns of the pillow.
* `SpineCalculus.Pillow.exists_crushesTo_of_pressings`: two pressings that crush it together.
-/

noncomputable section

open Set Topology unitInterval
open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

/-- The last map of a family of maps onto a compact Hausdorff space is onto. -/
theorem surjective_of_forall_lt {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : C(I × X, X)) (h : ∀ r : I, r < 1 → Function.Surjective fun x => F (r, x)) :
    Function.Surjective fun x => F (1, x) := by
  intro y
  have hc : IsCompact {p : I × X | F p = y} :=
    (isClosed_singleton.preimage F.continuous).isCompact
  have hcl : IsClosed (Prod.fst '' {p : I × X | F p = y}) := (hc.image continuous_fst).isClosed
  have hsub : Iio (1 : I) ⊆ Prod.fst '' {p : I × X | F p = y} := fun r hr => by
    obtain ⟨x, hx⟩ := h r hr y
    exact ⟨(r, x), hx, rfl⟩
  have h1 : (1 : I) ∈ closure (Iio (1 : I)) := by
    rw [closure_Iio' ⟨0, by simp⟩]
    exact self_mem_Iic
  obtain ⟨⟨r, x⟩, hx, rfl⟩ := closure_minimal hsub hcl h1
  exact ⟨x, hx⟩

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- Suppose that a deformation of the space of `T'` through homeomorphisms presses some of its
tetrahedra onto the whole space and identifies their points as the triangulation `T` does. Then the
two spaces are homeomorphic and `T'` crushes to `T`. -/
theorem exists_crushesTo {T : GluedTetrahedra M} {T' : GluedTetrahedra M'} (keep : T.Tet → T'.Tet)
    (hI : ∀ t a, T.ideal t a)
    (F : C(I × GluedSpace T'.side T'.perm T'.ideal, GluedSpace T'.side T'.perm T'.ideal))
    (h0 : ∀ x, F (0, x) = x) (hF : ∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x))
    (hfib : ∀ t x u y, F (1, gluedPoint T' (keep t) x) = F (1, gluedPoint T' (keep u) y) ↔
      gluedPoint T t x = gluedPoint T u y)
    (honto : ∀ y, ∃ t x, F (1, gluedPoint T' (keep t) x) = F (1, y)) :
    ∃ f : M ≃ₜ M', CrushesTo (transport T' f.symm) T keep := by
  have := T.fintypeTet
  have := t2Space T
  have := t2Space T'
  have := T'.homeo.symm.t2Space
  have : CompactSpace (GluedSpace T'.side T'.perm T'.ideal) :=
    ComparisonTheorems.IdealTriangulation.compactSpace_gluedSpace
  have : CompactSpace IdealPiece :=
    ComparisonTheorems.IdealTriangulation.compactSpace_truncatedTetrahedron _
  let g : (Σ _ : T.Tet, IdealPiece) → M := fun p => T.homeo (gluedPoint T p.1 p.2)
  let q : (Σ _ : T.Tet, IdealPiece) → M' := fun p => T'.homeo (F (1, gluedPoint T' (keep p.1) p.2))
  have hg : Continuous g :=
    T.homeo.continuous.comp (continuous_sigma fun t => continuous_gluedPoint T t)
  have hq : Continuous q := T'.homeo.continuous.comp (F.continuous.comp (continuous_const.prodMk
    (continuous_sigma fun t => continuous_gluedPoint T' (keep t))))
  have hgu : range g = univ := eq_univ_of_forall fun y => by
    obtain ⟨⟨t, x⟩, hx⟩ := Quot.exists_rep (T.homeo.symm y)
    refine ⟨⟨t, x.1, x.2.1, fun a _ => x.2.2 a (hI t a)⟩, ?_⟩
    exact (congrArg T.homeo hx).trans (T.homeo.apply_symm_apply y)
  have hqu : range q = univ := eq_univ_of_forall fun y => by
    obtain ⟨z, hz⟩ := surjective_of_forall_lt F (fun r hr => (hF r hr).surjective)
      (T'.homeo.symm y)
    obtain ⟨t, x, hx⟩ := honto z
    exact ⟨⟨t, x⟩, (congrArg T'.homeo (hx.trans hz)).trans (T'.homeo.apply_symm_apply y)⟩
  obtain ⟨e, he⟩ := ComparisonTheorems.IdealTriangulation.exists_range_homeomorph hg hq fun a b =>
    T.homeo.injective.eq_iff.trans ((hfib _ _ _ _).symm.trans T'.homeo.injective.eq_iff.symm)
  let f : M ≃ₜ M' := (Homeomorph.Set.univ M).symm.trans ((Homeomorph.setCongr hgu.symm).trans
    (e.trans ((Homeomorph.setCongr hqu).trans (Homeomorph.Set.univ M'))))
  have hf : ∀ p, f (g p) = q p := fun p => congrArg Subtype.val (he p)
  refine ⟨f, ⟨fun p => f.symm (T'.homeo (F (p.1, T'.homeo.symm (f p.2)))), by fun_prop⟩,
    fun x => ?_, fun r hr => ?_, fun t p p' h => ?_⟩
  · simp [h0]
  · exact f.symm.isHomeomorph.comp (T'.homeo.isHomeomorph.comp
      ((hF r hr).comp (T'.homeo.symm.isHomeomorph.comp f.isHomeomorph)))
  · let x : IdealPiece := ⟨p.1, p.2.1, fun a _ => p.2.2 a (hI t a)⟩
    have h1 : (⟨keep t, p'⟩ : Σ u : T'.Tet, TuraevViro.truncatedTetrahedron (T'.ideal u)) =
        ⟨keep t, x.1, x.2.1, fun a _ => x.2.2 a trivial⟩ :=
      congrArg (Sigma.mk _) (Subtype.ext h)
    have h2 : T.tetrahedronMap t p = g ⟨t, x⟩ := rfl
    have h3 : (transport T' f.symm).tetrahedronMap (keep t) p' =
        f.symm (T'.homeo (gluedPoint T' (keep t) x)) :=
      congrArg (fun z => f.symm (T'.homeo (Quot.mk _ z))) h1
    rw [h2, h3]
    show f.symm (T'.homeo (F (1, T'.homeo.symm (f (f.symm _))))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_eq, hf]

variable {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}

/-- The point of the edge at a corner that has the coordinate `l` at the end of the corner. -/
def edgePoint (l : Icc (1 / 3 : ℝ) (2 / 3)) (x : T.Corner) : GluedSpace T.side T.perm T.ideal :=
  gluedPoint T x.1.1 ⟨Pi.single x.1.2.1 l.1 + Pi.single x.1.2.2 (1 - l.1), by
    obtain ⟨⟨t, a, c⟩, h⟩ := x
    obtain ⟨l, h1, h2⟩ := l
    refine ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · simp [Finset.sum_add_distrib]
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs with h3 h4
      · exact absurd (h3.symm.trans h4) h
      all_goals linarith⟩

/-- Corners on one edge have the same points. -/
theorem edgePoint_eq_of_vertexAt_eq {x y : T.Corner} (h : T.vertexAt x = T.vertexAt y)
    (l : Icc (1 / 3 : ℝ) (2 / 3)) : edgePoint l x = edgePoint l y := by
  refine congrArg (Quot.lift (edgePoint l) ?_) h
  rintro ⟨⟨t, a, c⟩, hx⟩ ⟨y, hy⟩ ⟨f, rfl, ha, hc, rfl⟩
  refine Quot.sound ⟨f, rfl, ?_, rfl, funext fun i => ?_⟩
  · simp [Ne.symm ha, Ne.symm hc]
  · obtain ⟨j, rfl⟩ := (T.perm f).surjective i
    simp [Pi.single_apply]

namespace Pillow

variable (m : ZeroTwoMove T T')

/-- The point of the face `i` before the move, seen from the side of the new tetrahedron `p`. -/
def facePoint (p i : Fin 2) (v : IdealPiece) : GluedSpace T.side T.perm T.ideal :=
  gluedPoint T (m.cutSide p i).1 (permPoint (m.cutMap p i) v)

/-- A point of a cut face is the same seen from both sides. -/
theorem facePoint_eq (p p' i : Fin 2) {v : IdealPiece} (hv : v.1 (cavityApex i) = 0) :
    facePoint m p i v = facePoint m p' i v := by
  have h : facePoint m 0 i v = facePoint m 1 i v := by
    rw [facePoint, gluedPoint_neighbourSide T _ (m.cutSide 0 i).2, m.neighbourSide_cutSide,
      permPoint_permPoint, m.gluingPerm_cutSide]
    · rfl
    · rw [← m.cutMap_apex, permPoint_apply_apply, hv]
  fin_cases p <;> fin_cases p'
  exacts [rfl, h, h.symm, rfl]

/-- A point of the common edge is the same in both faces. -/
theorem facePoint_zero_eq_one {v : IdealPiece} (h2 : v.1 2 = 0) (h3 : v.1 3 = 0) :
    facePoint m 0 0 v = facePoint m 0 1 v := by
  have hs : v.1 0 + v.1 1 = 1 := by linarith [sum_four' v]
  have h0 := v.2.2 0 trivial
  have h1 := v.2.2 1 trivial
  have h : ∀ i, facePoint m 0 i v = edgePoint (T := T) ⟨v.1 0, by constructor <;> linarith⟩
      ⟨((m.outerSide i).1, m.outerMap i 0, m.outerMap i 1),
        (m.outerMap i).injective.ne (by decide)⟩ := fun i => by
    refine congrArg (gluedPoint T _) (Subtype.ext (funext fun a => ?_))
    obtain ⟨b, rfl⟩ := (m.outerMap i).surjective a
    refine (permPoint_apply_apply (m.outerMap i) v b).trans ?_
    fin_cases b
    all_goals simp [h2, h3]
    linarith
  rw [h, h]
  exact edgePoint_eq_of_vertexAt_eq m.common_ends _

/-- A point of an outer side of the pillow is a point of an old tetrahedron. -/
theorem pillowPoint_outer (p i : Fin 2) {v : IdealPiece} (hv : v.1 (cavityApex i) = 0) :
    pillowPoint m p v =
      gluedPoint T' (m.keep (m.cutSide p i).1).1 (permPoint (m.cutMap p i) v) := by
  obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
  rw [pillowPoint, gluedPoint_neighbourSide T' _ (m.label p (cavityApex i)), h1, h2,
    permPoint_permPoint, inv_mul_cancel_right]
  rw [permPoint_apply_apply, hv]

open Classical in
/-- The point of the two cut faces with the coordinates `v` at the named vertices. -/
def landing (v : IdealPiece) : GluedSpace T.side T.perm T.ideal :=
  if v.1 3 = 0 then facePoint m 0 0 v else facePoint m 0 1 v

/-- A point of the two cut faces, seen from any side. -/
theorem landing_eq (p i : Fin 2) {v : IdealPiece} (hv : v.1 (cavityApex i) = 0) :
    landing m v = facePoint m p i v := by
  rw [facePoint_eq m p 0 i hv, landing]
  split_ifs with h
  · fin_cases i
    · rfl
    · exact facePoint_zero_eq_one m hv h
  · fin_cases i
    · exact absurd hv h
    · rfl

/-- The lower end of the segment through a point. -/
def foot (v : IdealPiece) : IdealPiece :=
  piece (placeZ v.1) (placeW v.1) (bot (placeW v.1))

/-- A point of an outer side is the lower end of its segment. -/
theorem foot_eq_self {v : IdealPiece} (i : Fin 2) (hv : v.1 (cavityApex i) = 0) : foot v = v := by
  obtain ⟨-, -, hb, ht⟩ := place_mem v
  have h1 := ht.trans (top_le_one _)
  have h : height v.1 = bot (placeW v.1) := by
    rw [← colPoint_place v] at hv
    fin_cases i
    exacts [((colPoint_three hb h1).1 hv).1, ((colPoint_two hb h1).1 hv).1]
  rw [foot, ← h, piece_place]

/-- The lower end of a segment lies on an outer side. -/
theorem exists_piece_bot {z w : ℝ} (hb : (z, w) ∈ base) :
    ∃ i, (piece z w (bot w)).1 (cavityApex i) = 0 := by
  obtain ⟨hz, hw, hl⟩ := hb
  have ht : bot w ≤ top z := sub_nonneg.1 hl
  rw [piece_val hz hw le_rfl ht]
  rcases le_total w (1 / 2) with h | h
  exacts [⟨0, (colPoint_three le_rfl (ht.trans (top_le_one z))).2 ⟨rfl, h⟩⟩,
    ⟨1, (colPoint_two le_rfl (ht.trans (top_le_one z))).2 ⟨rfl, h⟩⟩]

open Classical in
/-- The old tetrahedra stay as they are and a point of the pillow goes to the lower end of its
segment, in one of the two cut faces. -/
def collapse (t : T'.Tet) (x : IdealPiece) : GluedSpace T.side T.perm T.ideal :=
  if h : t ∈ Set.range m.pillow then landing m (foot (permPoint (m.label h.choose)⁻¹ x))
  else gluedPoint T (m.keep.symm ⟨t, h⟩) x

/-- On an old tetrahedron the collapse is the identity. -/
theorem collapse_keep (t : T.Tet) (x : IdealPiece) :
    collapse m (m.keep t).1 x = gluedPoint T t x := by
  rw [collapse, dif_neg (m.keep t).2]
  simp

/-- On a new tetrahedron the collapse takes a point to the lower end of its segment. -/
theorem collapse_pillow (p : Fin 2) (v : IdealPiece) :
    collapse m (m.pillow p) (permPoint (m.label p) v) = landing m (foot v) := by
  have h : m.pillow p ∈ Set.range m.pillow := ⟨p, rfl⟩
  rw [collapse, dif_pos h, m.pillow_injective h.choose_spec, permPoint_permPoint,
    inv_mul_cancel, permPoint_one]

/-- The collapse respects every gluing after the move. -/
theorem collapse_neighbourSide (t : T'.Tet) (a : Fin 4) (x : IdealPiece) (hx : x.1 a = 0) :
    collapse m t x =
      collapse m (T'.neighbourSide t a).1 (permPoint (T'.gluingPerm t a) x) := by
  have hp : ∀ (g : Equiv.Perm (Fin 4)) (x : IdealPiece), ∃ v, x = permPoint g v := fun g x =>
    ⟨permPoint g⁻¹ x, by rw [permPoint_permPoint, mul_inv_cancel, permPoint_one]⟩
  obtain ⟨p, rfl⟩ | ⟨t, rfl⟩ := m.tet_cases t
  · obtain ⟨o, rfl⟩ := (m.label p).surjective a
    obtain ⟨v, rfl⟩ := hp (m.label p) x
    rw [permPoint_apply_apply] at hx
    obtain ho | ⟨i, rfl⟩ := ZeroTwoMove.apex_cases o
    · obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
      rw [h1, h2, permPoint_permPoint, inv_mul_cancel_right, collapse_pillow, collapse_pillow]
    · obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
      rw [h1, h2, permPoint_permPoint, inv_mul_cancel_right, collapse_pillow, collapse_keep,
        foot_eq_self i hx, landing_eq m p i hx, facePoint]
  · rw [collapse_keep]
    obtain ⟨p, i, hpi⟩ | ⟨h1, h2⟩ := m.cut_or_glue_keep t a
    · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
      obtain rfl : a = (m.cutSide p i).2 := congrArg Prod.snd hpi
      obtain ⟨h1, h2⟩ := m.glue_cutSide p i
      obtain ⟨v, rfl⟩ := hp (m.cutMap p i) x
      rw [← m.cutMap_apex, permPoint_apply_apply] at hx
      rw [h1, h2, permPoint_permPoint, inv_mul_cancel_right, collapse_pillow, foot_eq_self i hx,
        landing_eq m p i hx, facePoint]
    · rw [h1, h2, collapse_keep, gluedPoint_neighbourSide T t a x hx]

include m in
/-- All vertices after the move are ideal if those before it are. -/
theorem ideal_target (hT : ∀ t a, T.ideal t a) (t : T'.Tet) (a : Fin 4) : T'.ideal t a := by
  obtain ⟨p, rfl⟩ | ⟨t, rfl⟩ := m.tet_cases t
  · obtain ⟨v, rfl⟩ := (m.label p).surjective a
    obtain ⟨i, hi⟩ := (by decide : ∀ v : Fin 4, ∃ i, v ≠ cavityApex i) v
    obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
    have h := BubbleMove.ideal_gluingPerm_iff T' (t := m.pillow p) ((m.label p).injective.ne hi)
    rw [h1] at h
    exact h.1 ((m.ideal_keep _ _).2 (hT _ _))
  · exact (m.ideal_keep t a).2 (hT t a)

/-- The collapse of the space after the move onto the one before it. -/
def collapseMap (hT : ∀ t a, T.ideal t a) :
    GluedSpace T'.side T'.perm T'.ideal → GluedSpace T.side T.perm T.ideal :=
  Quot.lift (fun p => collapse m p.1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a
      (ideal_target m hT _ a)⟩) fun p q h => by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨f, rfl, h0, rfl, hxy⟩ := h
    rw [collapse_neighbourSide m _ (T'.side (f, false)).2 _ h0, neighbourSide_side_false,
      gluingPerm_side_false]
    exact congrArg _ (Subtype.ext hxy.symm)

/-- The collapse at a point of a tetrahedron. -/
theorem collapseMap_gluedPoint (hT : ∀ t a, T.ideal t a) (t : T'.Tet) (x : IdealPiece) :
    collapseMap m hT (gluedPoint T' t x) = collapse m t x :=
  rfl

/-- The lower end of the segment over given places. -/
theorem foot_piece {z w s : ℝ} (hb : (z, w) ∈ base) (h0 : bot w ≤ s) (h1 : s ≤ top z) :
    foot (piece z w s) = piece z w (bot w) := by
  obtain ⟨e1, e2, -⟩ := place_colPoint (z := z) (w := w) ((bot_nonneg w).trans h0)
    (h1.trans (top_le_one z))
  rw [foot, piece_val hb.1 hb.2.1 h0 h1, e1, e2]

/-- The collapse takes a whole column of the pillow to one point. -/
theorem collapseMap_column (hT : ∀ t a, T.ideal t a) {z w h : ℝ} (hb : (z, w) ∈ base)
    (hh : h ∈ Icc 0 (2 * len z w)) :
    collapseMap m hT (column m z w h) = landing m (piece z w (bot w)) := by
  have hl : bot w + len z w = top z := by unfold len; ring
  rcases le_total h (len z w) with h1 | h1
  · rw [column, if_pos h1, pillowPoint, collapseMap_gluedPoint, collapse_pillow,
      foot_piece hb (by linarith [hh.1]) (by linarith)]
  · rw [column_of_ge m hb h1, pillowPoint, collapseMap_gluedPoint, collapse_pillow,
      foot_piece hb (by linarith [hh.2]) (by linarith)]

/-- Every point of the pillow lies on a column. -/
theorem exists_eq_column (p : Fin 2) (v : IdealPiece) : ∃ h ∈ Icc 0 (2 * len (placeZ v.1)
    (placeW v.1)), pillowPoint m p v = column m (placeZ v.1) (placeW v.1) h := by
  obtain ⟨hz, hw, hb, ht⟩ := place_mem v
  have hl : bot (placeW v.1) + len (placeZ v.1) (placeW v.1) = top (placeZ v.1) := by
    unfold len; ring
  fin_cases p
  · refine ⟨len (placeZ v.1) (placeW v.1) + (top (placeZ v.1) - height v.1),
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [column_of_ge m (place_mem_base v) (by linarith), add_sub_cancel_left, sub_sub_cancel,
      piece_place]
    rfl
  · refine ⟨height v.1 - bot (placeW v.1), ⟨by linarith, by linarith⟩, ?_⟩
    rw [column, if_pos (by linarith), add_sub_cancel, piece_place]
    rfl

/-- **A pressing that crushes exactly the columns of the pillow** gives a homeomorphism of the
spaces before and after the move under which the triangulation after it crushes to the one before
it. -/
theorem exists_crushesTo_of_column (hT : ∀ t a, T.ideal t a)
    (F : C(I × GluedSpace T'.side T'.perm T'.ideal, GluedSpace T'.side T'.perm T'.ideal))
    (hF : IsPressing F)
    (hc : ∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) →
      F (1, column m z w h) = F (1, column m z w 0))
    (hf : ∀ p q, F (1, p) = F (1, q) → p = q ∨ ∃ z w h h', (z, w) ∈ base ∧
      h ∈ Icc 0 (2 * len z w) ∧ h' ∈ Icc 0 (2 * len z w) ∧ p = column m z w h ∧
        q = column m z w h') :
    ∃ f : M ≃ₜ M', CrushesTo (transport T' f.symm) T fun t => (m.keep t).1 := by
  have hfoot : ∀ p v, F (1, pillowPoint m p v) = F (1, pillowPoint m 1 (foot v)) := fun p v => by
    obtain ⟨h, hh, he⟩ := exists_eq_column m p v
    rw [he, hc _ _ _ (place_mem_base v) hh, column, if_pos (place_mem_base v).2.2, add_zero, foot]
  have hp : ∀ (g : Equiv.Perm (Fin 4)) (x : IdealPiece), ∃ v, x = permPoint g v := fun g x =>
    ⟨permPoint g⁻¹ x, by rw [permPoint_permPoint, mul_inv_cancel, permPoint_one]⟩
  have hglue : ∀ t a (x : IdealPiece), x.1 a = 0 → F (1, gluedPoint T' (m.keep t).1 x) =
      F (1, gluedPoint T' (m.keep (T.neighbourSide t a).1).1 (permPoint (T.gluingPerm t a) x)) := by
    intro t a x hx
    obtain ⟨p, i, hpi⟩ | ⟨h1, h2⟩ := m.cut_or_glue_keep t a
    · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
      obtain rfl : a = (m.cutSide p i).2 := congrArg Prod.snd hpi
      obtain ⟨v, rfl⟩ := hp (m.cutMap p i) x
      rw [← m.cutMap_apex, permPoint_apply_apply] at hx
      rw [permPoint_permPoint, m.gluingPerm_cutSide, m.neighbourSide_cutSide,
        ← pillowPoint_outer m p i hx, ← pillowPoint_outer m (p + 1) i hx, hfoot, hfoot (p + 1)]
    · rw [gluedPoint_neighbourSide T' _ a x hx, h1, h2]
  refine exists_crushesTo _ hT F hF.zero hF.isHomeomorph (fun t x u y => ⟨fun h => ?_, fun h => ?_⟩)
    fun y => ?_
  · have key : collapseMap m hT (gluedPoint T' (m.keep t).1 x) =
        collapseMap m hT (gluedPoint T' (m.keep u).1 y) := by
      obtain h | ⟨z, w, a, b, hb, ha, hb', h1, h2⟩ := hf _ _ h
      · rw [h]
      · rw [h1, h2, collapseMap_column m hT hb ha, collapseMap_column m hT hb hb']
    rwa [collapseMap_gluedPoint, collapseMap_gluedPoint, collapse_keep, collapse_keep] at key
  · refine congrArg (Quot.lift (fun p : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t) =>
      F (1, gluedPoint T' (m.keep p.1).1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a (hT _ a)⟩))
      fun p q h => ?_) h
    obtain ⟨t, x⟩ := p
    obtain ⟨t', y⟩ := q
    obtain ⟨f, rfl, h0, rfl, hxy⟩ := h
    rw [hglue _ (T.side (f, false)).2 _ h0, neighbourSide_side_false, gluingPerm_side_false]
    exact congrArg (fun z => F (1, gluedPoint T' _ z)) (Subtype.ext hxy.symm)
  · obtain ⟨⟨t', x⟩, rfl⟩ := Quot.exists_rep y
    obtain ⟨p, rfl⟩ | ⟨t, rfl⟩ := m.tet_cases t'
    · obtain ⟨v, hv⟩ := hp (m.label p) ⟨x.1, x.2.1, fun a _ => x.2.2 a (ideal_target m hT _ a)⟩
      obtain ⟨i, hi⟩ := exists_piece_bot (place_mem_base v)
      refine ⟨_, _, (congrArg (fun z => F (1, z)) (pillowPoint_outer m 1 i hi).symm).trans
        ((hfoot p v).symm.trans (congrArg (fun z => F (1, z)) ?_))⟩
      rw [pillowPoint, ← hv]
      rfl
    · exact ⟨t, ⟨x.1, x.2.1, fun a _ => x.2.2 a (ideal_target m hT _ a)⟩, rfl⟩

/-- Two pressings one after the other. -/
theorem IsPressing.comp {S : Type*} [TopologicalSpace S] {A C : C(I × S, S)} (hA : IsPressing A)
    (hC : IsPressing C) : IsPressing ⟨fun p => A (p.1, C p), by fun_prop⟩ where
  zero p := (congrArg (fun q => A (0, q)) (hC.zero p)).trans (hA.zero p)
  isHomeomorph r hr := (hA.isHomeomorph r hr).comp (hC.isHomeomorph r hr)

/-- **Two pressings that crush the pillow together**: the first crushes each column but for its
lower part near the edge `01`, the second crushes what is left. -/
theorem exists_crushesTo_of_pressings (hT : ∀ t a, T.ideal t a)
    {A C : C(I × GluedSpace T'.side T'.perm T'.ideal, GluedSpace T'.side T'.perm T'.ideal)}
    (hC : IsPressing C)
    (hCc : ∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w) →
      C (1, column m z w h) = column m z w (min h (2 * len z w * thin w)))
    (hCf : ∀ p q, C (1, p) = C (1, q) → p = q ∨ ∃ z w h h', (z, w) ∈ base ∧
      h ∈ Icc 0 (2 * len z w) ∧ h' ∈ Icc 0 (2 * len z w) ∧ p = column m z w h ∧
        q = column m z w h')
    (hCi : ∀ p z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w * thin w) →
      C (1, p) = column m z w h → ∃ h' ∈ Icc 0 (2 * len z w), p = column m z w h')
    (hA : IsPressing A)
    (hAc : ∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w * thin w) →
      A (1, column m z w h) = A (1, column m z w 0))
    (hAf : ∀ p q, A (1, p) = A (1, q) → p = q ∨ ∃ z w h h', (z, w) ∈ base ∧
      h ∈ Icc 0 (2 * len z w * thin w) ∧ h' ∈ Icc 0 (2 * len z w * thin w) ∧ p = column m z w h ∧
        q = column m z w h') :
    ∃ f : M ≃ₜ M', CrushesTo (transport T' f.symm) T fun t => (m.keep t).1 := by
  have hthin : ∀ z w, (z, w) ∈ base → 0 ≤ 2 * len z w * thin w := fun z w hb =>
    mul_nonneg (mul_nonneg zero_le_two hb.2.2) (le_max_left _ _)
  refine exists_crushesTo_of_column m hT _ (hA.comp hC) (fun z w h hb hh => ?_) fun p q h => ?_
  · show A (1, C (1, _)) = A (1, C (1, _))
    rw [hCc z w h hb hh, hCc z w 0 hb ⟨le_rfl, hh.1.trans hh.2⟩, min_eq_left (hthin z w hb)]
    exact hAc z w _ hb ⟨le_min hh.1 (hthin z w hb), min_le_right _ _⟩
  · obtain h | ⟨z, w, a, b, hb, ha, hb', h1, h2⟩ := hAf _ _ h
    · exact hCf p q h
    · obtain ⟨a', ha', h1⟩ := hCi p z w a hb ha h1
      obtain ⟨b', hb'', h2⟩ := hCi q z w b hb hb' h2
      exact .inr ⟨z, w, a', b', hb, ha', hb'', h1, h2⟩

end Pillow

end SpineCalculus

end
