import Canon.Other.Proofs.Knot.Tangle.MapColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationDrawing

/-!
# The colours that a closed diagram draws

A point of space is drawn in one colour only, on a coupon in that of one of its ends, and a change
of colours changes what is drawn only in its colours.

## Main results

* `Canon.SlicedTangle.colour_eq_of_point_eq`
* `Canon.SlicedTangle.colour_mem_of_point_eq_couponBox`
* `Canon.SlicedTangle.drawnStrands_mapColours`, `Canon.SlicedTangle.drawnCoupons_mapColours`
-/

noncomputable section

open Set

namespace Canon.SlicedTangle

universe u u' v v'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {d : SlicedTangle κ Coupon [] []} {q q' : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}

/-- The three families of branches of a slice are separated by its walls. -/
private lemma Slice.position_bounds (x : Slice κ Coupon) (k : ℕ) {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = k + t) :
    (∀ j, p = (x.leftBranch j).point k t → p 0 < x.left.length + 1 / 8) ∧
      (∀ i, t ∈ Icc (x.gen.branches x.left.length i).lo (x.gen.branches x.left.length i).hi →
        p = (x.gen.branches x.left.length i).point k t →
        (x.left.length : ℝ) + 1 / 8 < p 0 ∧ p 0 < x.gen.rightWall x.left.length t) ∧
      ∀ j, p = (x.rightBranch j).point k t → x.gen.rightWall x.left.length t < p 0 := by
  refine ⟨fun j e => ?_, fun i ht e => ?_, fun j e => ?_⟩ <;> subst e <;> simp [Branch.point]
  · rw [x.leftBranch_pos]
    have : ((j : ℕ) : ℝ) + 1 ≤ x.left.length := by exact_mod_cast j.isLt
    linarith
  · obtain ⟨-, h1, h2, -⟩ := x.gen.branches_mem _ i ht
    exact ⟨by linarith, h2⟩
  · rw [x.rightBranch_pos]
    linarith [(j : ℕ).cast_nonneg (α := ℝ)]

/-- A point of space is drawn in one colour. -/
theorem colour_eq_of_point_eq (hq : q ∈ d.drawnStrands) (hq' : q' ∈ d.drawnStrands)
    (h : q.2.1 = q'.2.1) : q.1 = q'.1 := by
  obtain ⟨k, x, hx, hqx⟩ := d.mem_drawnStrands_iff_slice.1 hq
  have hz := x.drawn_height k hqx
  have key : ∀ {a b : Branch κ}, a.Shows k q → b.Shows k q' →
      ∃ t, t ∈ Icc a.lo a.hi ∧ t ∈ Icc b.lo b.hi ∧ q.2.1 2 = k + t ∧ q.2.1 = a.point k t ∧
        q.2.1 = b.point k t ∧ q.1 = a.orientedEnd.1 ∧ q'.1 = b.orientedEnd.1 := by
    rintro a b ⟨t, ht, e, hc, -⟩ ⟨t', ht', e', hc', -⟩
    obtain rfl : t' = t := by
      have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) (e.symm.trans (h.trans e'))
      simpa [Branch.point] using this.symm
    exact ⟨t', ht, ht', by rw [e]; simp [Branch.point], e, h.trans e', hc, hc'⟩
  rcases exists_shows_of_mem_layer hx hq hz with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases exists_shows_of_mem_layer hx hq' (h ▸ hz) with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    obtain ⟨t, hta, htb, hp, ea, eb, hca, hcb⟩ := key ha hb <;>
    obtain ⟨hl, hg, hr⟩ := x.position_bounds k hp <;>
    have hw := x.gen.lt_rightWall x.left.length t
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (ea.symm.trans eb)
    simp [Branch.point, x.leftBranch_pos] at this
    rw [hca, hcb, Fin.ext this]
  · linarith [hl _ ea, (hg _ htb eb).1]
  · linarith [hl _ ea, hr _ eb]
  · linarith [hl _ eb, (hg _ hta ea).1]
  · rw [hca, hcb]
    exact (x.gen.branches_eq_of_point_eq k x.left.length hta htb (ea.symm.trans eb)).1
  · linarith [(hg _ hta ea).2, hr _ eb]
  · linarith [hl _ eb, hr _ ea]
  · linarith [(hg _ htb eb).2, hr _ ea]
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (ea.symm.trans eb)
    simp [Branch.point, x.rightBranch_pos] at this
    rw [hca, hcb, Fin.ext this]

/-- A point of a coupon is drawn only in the colour of one of its ends. -/
theorem colour_mem_of_point_eq_couponBox (hq : q ∈ d.drawnStrands) {k : ℕ}
    {x : Slice κ Coupon} (hx : d.slices[k]? = some x) {s t : List (TangleEnd κ)}
    {box : Coupon s t} (hg : x.gen = .coupon box) {u : ℝ × ℝ} (hu : u ∈ Icc (0 : ℝ × ℝ) 1)
    (h : q.2.1 = couponBox k x.left.length u) : ∃ a ∈ s ++ t, a.1 = q.1 := by
  obtain ⟨l, g, rt⟩ := x
  subst hg
  have u0 : (0 : ℝ) ≤ u.1 ∧ u.1 ≤ 1 := ⟨hu.1.1, hu.2.1⟩
  have u1 : (0 : ℝ) ≤ u.2 ∧ u.2 ≤ 1 := ⟨hu.1.2, hu.2.2⟩
  have h0 : q.2.1 0 = l.length + 1 / 4 + u.1 / 2 := by rw [h]; simp [couponBox]
  have hz : q.2.1 2 ∈ Icc (k : ℝ) (k + 1) := by
    rw [h]
    simp [couponBox]
    constructor <;> linarith
  rcases exists_shows_of_mem_layer hx hq hz with
    ⟨j, v, -, e, -⟩ | ⟨i, v, -, -, hc, -⟩ | ⟨j, v, -, e, -⟩
  · rw [e] at h0
    simp [Branch.point, Slice.leftBranch, risingBranch] at h0
    have : ((j : ℕ) : ℝ) + 1 ≤ l.length := by exact_mod_cast j.isLt
    linarith
  · rw [hc]
    revert i
    refine Fin.addCases (fun j _ => ⟨s[j], List.mem_append_left _ (List.getElem_mem _), ?_⟩)
      fun j _ => ⟨t[j], List.mem_append_right _ (List.getElem_mem _), ?_⟩ <;>
      simp [Generator.branches, lowerLeg, upperLeg]
  · rw [e] at h0
    simp only [Branch.point, Slice.rightBranch_pos] at h0
    have hr := (Generator.coupon box).le_rightWall l.length v
    simp at h0
    linarith [(j : ℕ).cast_nonneg (α := ℝ)]

variable {κ' : Type u'} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'}
  (f : κ → κ') (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))

/-- The pieces of a slice with new colours. -/
lemma Slice.pieces_mapColours (x : Slice κ Coupon) (k : ℕ) :
    (x.mapColours f g).pieces k = (x.pieces k).map (Prod.map f _root_.id) := by
  obtain ⟨l, c, r⟩ := x
  cases c <;>
    simp [Slice.mapColours, Generator.mapColours, Slice.pieces, Generator.pieces,
      Generator.src, Generator.tgt, List.mapIdx_eq_zipIdx_map, List.zipIdx_map,
      Function.comp_def, orientPiece, TangleEnd.flip]

/-- A change of colours changes only the colours of what the strands draw. -/
theorem drawnStrands_mapColours :
    (d.mapColours f g).drawnStrands = Prod.map f _root_.id '' d.drawnStrands := by
  have hp : (d.mapColours f g).pieces = d.pieces.map (Prod.map f _root_.id) := by
    show SlicedTangle.pieces (d.mapColours f g : SlicedTangle κ' Coupon' [] []) = _
    rw [pieces_of_closed, pieces_of_closed, List.map_flatten]
    simp [mapColours, List.mapIdx_eq_zipIdx_map, List.zipIdx_map, Function.comp_def,
      Slice.pieces_mapColours]
  ext q
  simp only [drawnStrands, hp, List.mem_map, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, u, hu, rfl⟩
    exact ⟨_, ⟨γ, hγ, u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨γ, hγ, u, hu, rfl⟩, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, u, hu, rfl⟩

/-- A change of colours changes only what the coupons carry. -/
theorem drawnCoupons_mapColours :
    (d.mapColours f g).drawnCoupons =
      Prod.map (fun a : CouponLabel κ Coupon =>
        (⟨_, _, g a.box⟩ : CouponLabel κ' Coupon')) _root_.id '' d.drawnCoupons := by
  ext q
  constructor
  · rintro ⟨k, x, hx, hg, hp⟩
    simp only [mapColours, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨l, c, r⟩ := y
    cases c with
    | @coupon s t box =>
      obtain ⟨⟨s', t', box'⟩, φ⟩ := q
      simp only [Slice.mapColours, Generator.mapColours] at hg
      cases hg
      exact ⟨(⟨s, t, box⟩, φ), ⟨k, _, hy, rfl, fun p => (hp p).trans (by
        simp [Slice.mapColours])⟩, rfl⟩
    | _ => simp [Slice.mapColours, Generator.mapColours] at hg
  · rintro ⟨⟨a, φ⟩, ⟨k, x, hx, hg, hp⟩, rfl⟩
    refine ⟨k, x.mapColours f g, by simp [mapColours, hx], ?_, fun p => (hp p).trans ?_⟩
    · simp [Slice.mapColours, hg, Generator.mapColours]
    · simp [Slice.mapColours]

end Canon.SlicedTangle

end
