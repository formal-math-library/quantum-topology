/-
The formal angles of B2 webs.
-/
import Canon.Lemmas.Skein.Spider.B2.DoubleEdges
import Canon.Lemmas.Skein.Spider.B2.Faces
import Canon.Lemmas.Skein.Spider.Drawing.Corners

/-!
# The formal angles of B2 webs

At a trivalent vertex of a B2 web the formal angles are `135°` beside the double leg and `90°`
between the single legs, and at a tetravalent vertex they are `90°`. A web is non-elliptic exactly
when each double edge of its drawing has an end on the real line and the exterior angles of each
internal face add up to at least `360°` (Kuperberg, *Spiders for rank 2 Lie algebras*, Section 4).

An internal face meets no double leg, for this leg would lead to the real line, so its exterior
angles are right angles.

## Main definitions

* `Skein.B2.formalAngle`: the formal angles.

## Main results

* `Skein.B2.isNonElliptic_iff_exteriorAngle`: non-elliptic webs and their drawings.
-/

namespace Skein.B2

open PlanarWebSignature WebDrawing Strand

/-- The formal angle, in degrees, at a vertex between its leg number `r` and the leg before it:
`135` at a double leg and `90` between single legs. -/
def formalAngle (v : extendedSignature.Vertex) (r : ℕ) : ℕ :=
  if (extendedSignature.legs v)[r]? = some double ∨
    (extendedSignature.legs v)[(r + (extendedSignature.legs v).length - 1) %
      (extendedSignature.legs v).length]? = some double then 135 else 90

/-- Formal angles are turned with the vertices. -/
theorem formalAngle_turn : ∀ v, ∀ r < (extendedSignature.legs v).length,
    formalAngle (extendedSignature.turn v) r =
      formalAngle v ((r + 1) % (extendedSignature.legs v).length) := by
  decide

/-- The exterior angles of the corners are a weight. -/
instance : IsWeight (S := extendedSignature) (Piece.corners fun v r => 180 - formalAngle v r) :=
  isWeight_corners fun v r hr => by rw [formalAngle_turn v r hr]

variable {s : List extendedSignature.Colour} (d : extendedSignature.Web [] s) {g : ℕ → ℕ → Bool}

/-- A strand is double and lies beside a shaded gap. -/
def DoubleBeside (g : ℕ → ℕ → Bool) (L i : ℕ) : Prop :=
  (levelWord [] d.1 L)[i]? = some double ∧ (g L i = true ∨ g L (i + 1) = true)

/-- Double strands beside shaded regions go on. -/
theorem isEdgeColouring_doubleBeside (hg : (numbers d).IsColouring g) :
    (numbers d).IsEdgeColouring id (DoubleBeside d g) := by
  intro j hj
  obtain ⟨h₁, h₂⟩ := hg j hj
  have hx := List.getElem?_eq_getElem (l := d.1) hj
  have h₃ := h₁ _ le_rfl
  have h₄ := h₂ _ le_rfl
  have hv (v : extendedSignature.Vertex) : (extendedSignature.legs v).length ≠ 2 := by
    revert v
    decide
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun hu => ?_, fun hl => ?_⟩
  · rw [DoubleBeside, DoubleBeside, levelWord_succ_getElem? d hj (.inl ⟨rfl, hi⟩), h₁ i hi.le,
      h₁ (i + 1) hi]
  · rw [DoubleBeside, DoubleBeside, levelWord_succ_getElem? d hj (.inr ⟨i, hi, rfl, rfl⟩), h₂ i hi,
      Nat.add_right_comm, h₂ (i + 1) (by omega), Nat.add_right_comm]
  · rw [hu] at h₄
    simp only [numbers, hx, Option.elim_some] at hu h₃ h₄ ⊢
    simp only [DoubleBeside, levelWord, hx, Option.elim_some, id]
    generalize d.1[j] = x at *
    obtain ⟨l, c | c | v, r⟩ := x
    · simp only [Piece.dom, List.length_nil, Nat.add_zero, Piece.cod] at h₄ ⊢
      simp [Nat.add_assoc, h₃, h₄, or_comm]
    · simp [Piece.cod] at hu
    · exact absurd hu (hv v)
  · rw [hl] at h₄
    have hw := levelWord_eq d.2 hx
    simp only [numbers, hx, Option.elim_some] at hl h₃ h₄ ⊢
    simp only [DoubleBeside, hw, id]
    generalize d.1[j] = x at *
    obtain ⟨l, c | c | v, r⟩ := x
    · simp [Piece.dom] at hl
    · simp only [Piece.cod, List.length_nil, Nat.add_zero, Piece.dom] at h₄ ⊢
      simp [Nat.add_assoc, ← h₃, ← h₄, or_comm]
    · simp [Piece.dom] at hl

/-- The legs of a vertex in the word above it. -/
theorem levelWord_getElem?_leg {S : PlanarWebSignature} {t : List S.Colour} (d : S.Web [] t)
    {j : ℕ} {x : S.Layer} (hx : d.1[j]? = some x) {v : S.Vertex} (hv : x.2.1 = .vertex v) {q : ℕ}
    {c : S.Colour} (hq : (S.legs v)[q]? = some c) :
    (levelWord [] d.1 (j + 1))[x.1.length + q]? = some c := by
  rw [levelWord, hx, Option.elim_some, hv, List.append_assoc,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, Piece.cod,
    List.getElem?_append_left (List.getElem?_eq_some_iff.1 hq).1, hq]

/-- A vertex at a shaded region has a right angle there when no double strand lies beside it. -/
theorem touch_le_corners (hg : (numbers d).IsColouring g)
    (h : ∀ L ≤ (numbers d).length, ∀ i, ¬ DoubleBeside d g L i)
    (j : Fin (slicesOf d.1).length) :
    90 * (slicesOf d.1)[j].2.touch (slicesOf d.1)[j].1 (g (j + 1)) ≤
      (slicesOf d.1)[j].2.corners (fun v r => 180 - formalAngle v r) (slicesOf d.1)[j].1
        (g (j + 1)) := by
  obtain ⟨x, hx, e⟩ := getElem_slicesOf j
  have hc := (isColouring_iff d).1 hg j
  have hj : (j : ℕ) + 1 ≤ (numbers d).length := lt_of_lt_of_eq j.2 (List.length_map ..)
  rw [e] at hc ⊢
  refine Piece.mul_touch_le_corners fun v hv => ?_
  have hn : 0 < (extendedSignature.legs v).length :=
    (by decide : ∀ v, 0 < (extendedSignature.legs v).length) v
  have hturn : g (j + 1) (x.1.length + (extendedSignature.legs v).length) =
      g (j + 1) x.1.length := by
    rw [hv] at hc
    exact (hc.2 _ le_rfl).trans (hc.1 _ le_rfl).symm
  refine ⟨hn, hturn, fun r hr hg' => ?_⟩
  rw [formalAngle, if_neg]
  rintro (hd | hd)
  · exact h _ hj _ ⟨levelWord_getElem?_leg d hx hv hd, .inl hg'⟩
  · refine h _ hj _ ⟨levelWord_getElem?_leg d hx hv hd, .inr ?_⟩
    obtain - | r := r
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.add_assoc, Nat.sub_add_cancel hn, hturn]
      exact hg'
    · rw [Nat.add_right_comm r, Nat.add_sub_cancel, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact hg'

/-- **Non-elliptic B2 webs and their drawings.** A web with tetravalent vertices allowed is
non-elliptic exactly when it has no internal double edge, which means that each component of the
double strands of its drawing reaches the real line, and the exterior angles of each internal face
add up to at least `360°`. The internal faces are the components of the half plane without the
drawing that do not touch the real line, and an exterior angle is `180°` less the formal angle. -/
theorem isNonElliptic_iff_exteriorAngle : IsNonElliptic (Quot.mk _ d) ↔
    (∀ z ∈ strandsOf double d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf double d.1) z) {z | z.im = 0}) ∧
    ∀ p ∈ {z : ℂ | z.im ≤ 0} \ drawing d.1,
      Disjoint (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) {z | z.im = 0} →
        360 ≤ totalAngle (fun v r => 180 - formalAngle v r) d.1
          (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) := by
  have key (p : ℂ) : totalAngle (fun v r => 180 - formalAngle v r) d.1
      (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) =
        ∑ j : Fin (slicesOf d.1).length, (slicesOf d.1)[j].2.corners
          (fun v r => 180 - formalAngle v r) (slicesOf d.1)[j].1 ((numbers d).colour
            (connectedComponentIn ({z : ℂ | z.im ≤ 0} \ drawing d.1) p) (j + 1)) := by
    rw [drawing_eq]
    exact totalAngle_face _ d p
  constructor
  · intro h
    have hd := h.double_edges
    refine ⟨hd, fun p hp hF => ?_⟩
    have h₁ := ((isNonElliptic_iff_four_vertices d).1 h).2 p hp hF
    rw [key]
    rw [drawing_eq] at hp hF h₁ ⊢
    have h₁ := Nat.cast_le.1 (h₁.trans_eq (encard_nodes_eq d hp hF))
    obtain ⟨-, h₂, -⟩ := WebDrawing.Numbers.colour_face hp hF
    have hg := WebDrawing.Numbers.isColouring_face (W := numbers d) (p := p)
    have h₃ := not_of_isEdgeColouring (by decide) hd (isEdgeColouring_doubleBeside d hg)
      (fun _ _ h => h.1) fun i h => h.2.elim (by simp [h₂]) (by simp [h₂])
    calc 360 ≤ 90 * _ := Nat.mul_le_mul_left 90 h₁
      _ = _ := Finset.mul_sum ..
      _ ≤ _ := Finset.sum_le_sum fun j _ => touch_le_corners d hg h₃ j
  · rintro ⟨h₁, h₂⟩ d' hd
    have h₃ := (forall_shaded_iff_sum (τ := Piece.corners fun v r => 180 - formalAngle v r) d 360).2
      fun p hp hF => (h₂ p hp hF).trans_eq (key p)
    have hi : Isotopic d d' := .symm _ _ (Quot.eqvGen_exact hd)
    have tr {s' t' : List extendedSignature.Colour} {w : extendedSignature.Web s' t'} :
        Contains d' w → Contains d w := fun ⟨l, r, below, above, z, h₃, h₄, e, hz⟩ =>
      ⟨l, r, below, above, z, h₃, h₄, e, .trans _ _ _ hi hz⟩
    have no {s' t' : List extendedSignature.Colour} {w : extendedSignature.Web s' t'} :
        (∃ n < 360, Shaded (Piece.corners fun v r => 180 - formalAngle v r) (slicesOf w.1)
          (fun _ => false) (fun _ => false) n True) → ¬ Contains d' w := fun ⟨n, hn, hs⟩ hc =>
      absurd (h₃ n _ (hs.of_contains (tr hc)) trivial) (by omega)
    refine ⟨fun h => not_contains_doubleEdge h₁ (tr h),
      fun l => no (exists_shaded_of_shadedGaps [[], [1]] ?_),
      fun a => no (exists_shaded_of_shadedGaps [[], [1]] ?_),
      fun a b => no (exists_shaded_of_shadedGaps [[], [(cornerOuter a).length + 1],
        [(cornerOuter a).length + 1, (cornerOuter a).length + 3], [(cornerOuter a).length + 1]] ?_),
      fun a b c => no (exists_shaded_of_shadedGaps [[], [(cornerOuter a).length + 1],
        [(cornerOuter a).length + 1, (cornerOuter a).length + 3], [(cornerOuter a).length + 1],
        [(cornerOuter a).length + 1, (cornerOuter a).length + (cornerOuter b).length + 3],
        [(cornerOuter a).length + (cornerOuter b).length + 1]] ?_)⟩
    · revert l
      decide
    · revert a
      decide
    · revert a b
      decide
    · revert a b c
      decide

end Skein.B2
