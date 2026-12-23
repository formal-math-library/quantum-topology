/-
Lightest surfaces on the rim of a knot are connected.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Contract
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Erase
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GridRim
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Retract
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Logic.Relation

/-!
# Connectedness of lightest surfaces

When the arcs of the rim join all vertices into one knot, all flags at vertices lie in one class.
The interior points outside that class carry closed components, which a lightest surface does not
have, so it is connected, hence a disc.

## Main results

* `LowDimensionalTopology.Matching.Rim.IsRimOf.isKnot`: rims of grid diagrams of knots.
* `LowDimensionalTopology.Matching.Sheet.flagSetoid_of_vertex`: the vertices lie in one class.
* `LowDimensionalTopology.Matching.Sheet.IsMinimal.isConnected`: lightest surfaces are connected.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} {R : Rim n}

/-- The arcs of the rim join all vertices. -/
def Rim.IsKnot (R : Rim n) : Prop :=
  ∀ s t, Relation.ReflTransGen (fun a b => b = R.loMate a ∨ b = R.hiMate a) s t

/-- The next column of a grid diagram is the other end of one of the two arcs at a column. -/
theorem Rim.IsRimOf.next_eq_or {G : Grid.Diagram n} (h : R.IsRimOf G) (s : Fin n) :
    G.next s = R.loMate s ∨ G.next s = R.hiMate s := by
  have ht : G.X (G.next s) = G.O s := by simp [Grid.Diagram.next]
  have hne : G.next s ≠ s := fun e => G.O_ne_X s (by rw [← ht, e])
  rcases h.eq_lo_or_eq_hi s (Or.inl rfl) with e | e <;>
    rcases h.eq_lo_or_eq_hi (G.next s) (Or.inr ht.symm) with e' | e'
  · exact Or.inl ((R.eq_or_eq_of_lo s _ (e'.symm.trans e)).resolve_left hne)
  · exact absurd (e.symm.trans e') (R.lo_ne_hi s _)
  · exact absurd (e'.symm.trans e) (R.lo_ne_hi _ s)
  · exact Or.inr ((R.eq_or_eq_of_hi s _ (e'.symm.trans e)).resolve_left hne)

/-- A rim of a grid diagram of a knot is a knot. -/
theorem Rim.IsRimOf.isKnot {G : Grid.Diagram n} (h : R.IsRimOf G) {i : Fin n}
    (hper : Function.minimalPeriod G.next i = n) : R.IsKnot := by
  let r := fun a b : Fin n => b = R.loMate a ∨ b = R.hiMate a
  have hsymm : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := fun a b hab => by
    induction hab with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      refine .head ?_ ih
      rcases huv with rfl | rfl
      · exact Or.inl (R.loMate_loMate u).symm
      · exact Or.inr (R.hiMate_hiMate u).symm
  have hbij : Function.Bijective fun m : Fin n => G.next^[m.val] i := by
    refine Finite.injective_iff_bijective.1 fun a b hab => Fin.ext ?_
    exact Function.iterate_injOn_Iio_minimalPeriod (f := G.next) (x := i)
      (by simp [hper]) (by simp [hper]) hab
  have hreach : ∀ t, Relation.ReflTransGen r i t := fun t => by
    obtain ⟨⟨m, hm⟩, rfl⟩ := hbij.2 t
    show Relation.ReflTransGen r i (G.next^[m] i)
    clear hm
    induction m with
    | zero => exact .refl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail (h.next_eq_or _)
  exact fun s t => (hsymm _ _ (hreach s)).trans (hreach t)

namespace Sheet

variable {S : Sheet R} [NeZero n]

/-- Flags at one point lie in one class. -/
theorem flagSetoid_of_pointOf_eq {x y : R.Flag S.pts} (h : S.pointOf x = S.pointOf y) :
    flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) x y :=
  (le_sup_right : circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) ≤ _)
    (S.circle_of_pointOf_eq h)

/-- **All flags at vertices lie in one class** when the rim is a knot. -/
theorem flagSetoid_of_vertex (hR : R.IsKnot) {x y : R.Flag S.pts} {s t : Fin n}
    (hx : S.pointOf x = .inr s) (hy : S.pointOf y = .inr t) :
    flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) x y := by
  induction hR s t generalizing y with
  | refl => exact flagSetoid_of_pointOf_eq (hx.trans hy.symm)
  | @tail u v _ huv ih =>
    have key : ∀ (k : ZMod n) (l : ℤ) (b : Bool)
        (h : (Sum.inr (u, l) : Point n) ∈ R.levelPts S.pts k ∧ R.Meets (.inr (u, l)) b),
        (S.changeEnd ⟨(k, .inr (u, l), b), h⟩).1.2.1 = .inr (v, (S.mate k (.inr (u, l))).elim
          (fun z => z.2) fun z => z.2) →
        flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) x y := by
      intro k l b h he
      refine Setoid.trans' _ (ih (y := ⟨(k, .inr (u, l), b), h⟩) rfl) ?_
      refine Setoid.trans' _ (flagSetoid_apply₀ _ _ _ _) (flagSetoid_of_pointOf_eq (hy ▸ ?_))
      generalize S.changeEnd ⟨(k, .inr (u, l), b), h⟩ = z at he ⊢
      obtain ⟨⟨k', p', b'⟩, hz⟩ := z
      dsimp only at he
      subst he
      rfl
    rcases huv with rfl | rfl
    · refine key (R.lo u) (R.lo u) true ⟨S.startPt_mem_iff.2 rfl,
        R.not_isEnd_of_isStart ⟨u, rfl⟩⟩ ?_
      have := S.mate_start u
      simp only [Rim.startPt] at this
      simp [changeEnd_val, this]
    · refine key (R.hi u) (R.hi u) false ⟨S.endPt_mem_iff.2 rfl,
        fun h => R.not_isEnd_of_isStart h ⟨u, rfl⟩⟩ ?_
      have := S.mate_end u
      simp only [Rim.endPt] at this
      simp [changeEnd_val, this]

open Classical in
/-- **A lightest surface on the rim of a knot is connected.** -/
theorem IsMinimal.isConnected (h : S.IsMinimal) (hR : R.IsKnot) : S.IsConnected := by
  obtain ⟨base, hbase, -⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  have hb : S.pointOf base = .inr ⟨0, NeZero.pos n⟩ := by
    obtain ⟨v, hv⟩ := base
    obtain rfl : v = _ := hbase
    rfl
  let near : R.Flag S.pts → Prop :=
    flagSetoid S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) base
  let X := S.pts.filter fun q => ∀ z : R.Flag S.pts, z.1.2.1 = .inl q → ¬ near z
  have hX : S.IsClosedPart X := by
    refine ⟨Finset.filter_subset _ _, fun k q hq => ?_⟩
    obtain ⟨hq, hfar⟩ := Finset.mem_filter.1 hq
    let z : R.Flag S.pts := ⟨(k, .inl q, true), (R.inl_mem_levelPts S.pts k).2 hq, R.meets_inl q _⟩
    have hz : ¬ near (S.changeEnd z) := fun e =>
      hfar z rfl (Setoid.trans' _ e (Setoid.symm' _ (flagSetoid_apply₀ _ _ _ z)))
    rcases hm : S.mate k (.inl q) with r | r
    · have hr : r ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
        (hm ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hq))
      refine ⟨r, Finset.mem_filter.2 ⟨hr, fun w hw e => hz ?_⟩, rfl⟩
      refine Setoid.trans' _ e (flagSetoid_of_pointOf_eq ?_)
      obtain ⟨⟨k₁, p₁, b₁⟩, hw₁⟩ := w
      obtain rfl : p₁ = .inl r := hw
      generalize hu : S.changeEnd z = u
      obtain ⟨⟨k₂, p₂, b₂⟩, hu₂⟩ := u
      have := congrArg (fun u : R.Flag S.pts => u.1.2.1) hu
      simp only [changeEnd_val, z, hm] at this
      subst this
      rfl
    · refine absurd (flagSetoid_of_vertex hR hb (t := r.1) ?_) hz
      generalize hu : S.changeEnd z = u
      obtain ⟨⟨k₂, p₂, b₂⟩, hu₂⟩ := u
      have := congrArg (fun u : R.Flag S.pts => u.1.2.1) hu
      simp only [changeEnd_val, z, hm] at this
      subst this
      rfl
  have hle := h.2 (S.erase X hX) (isSpherical_erase h.1 hX)
  have hX0 : X = ∅ := by
    rw [← Finset.card_eq_zero]
    simp only [weight, Finset.card_sdiff_of_subset hX.1] at hle
    have := Finset.card_le_card hX.1
    omega
  have hnear : ∀ z, near z := by
    intro z
    rcases hz : z.1.2.1 with q | q
    · have hq : q ∈ S.pts := by simpa [hz] using z.2.1
      by_contra hc
      have : q ∈ X := Finset.mem_filter.2 ⟨hq, fun w hw e => hc (Setoid.trans' _ e
        (flagSetoid_of_pointOf_eq (by
          obtain ⟨⟨k, p, b⟩, hp⟩ := z
          obtain ⟨⟨k', p', b'⟩, hp'⟩ := w
          obtain rfl : p = .inl q := hz
          obtain rfl : p' = .inl q := hw
          rfl)))⟩
      simp [hX0] at this
    · refine flagSetoid_of_vertex hR hb (t := q.1) ?_
      obtain ⟨⟨k, p, b⟩, hp⟩ := z
      obtain rfl : p = .inr q := hz
      rfl
  exact fun φ ψ => Setoid.trans' _ (Setoid.symm' _ (hnear φ)) (hnear ψ)

end Sheet

end LowDimensionalTopology.Matching
