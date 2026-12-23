/-
The writhe of a reduced alternating diagram is an invariant of the oriented link.
-/
import Canon.Lemmas.Goeritz.Alternating
import Canon.Lemmas.Goeritz.Iso
import Canon.Lemmas.Goeritz.Curl
import Canon.Lemmas.Goeritz.Bigon
import Canon.Lemmas.Goeritz.Triangle
import Canon.Lemmas.Tait.BracketSpan
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.Bigon
import Canon.Lemmas.LinkPoly.BracketTriangle
import Canon.Lemmas.Diagram.PlanarChain

/-!
# The writhe of reduced alternating diagrams

The argument of Murasugi and Thistlethwaite for the second Tait conjecture, for the codes of link
diagrams, up to Reidemeister's theorem.

Along a chain of Reidemeister moves between planar oriented diagrams three quantities change
together: when the writhe grows by `k`, the signature `Goeritz.cornerSig` of the corner form
drops by `k` and the Kauffman bracket is multiplied by `± A ^ (3 k)` (`Tait.Linked`).  For an
alternating diagram without nugatory crossings the signature is `s_B - s_A`, and the extreme
powers of `A` in the bracket are `-n - 2 s_B` and `n + 2 s_A`, where `n` counts the crossings and
`s_A`, `s_B` the circles of the all-`A` and of the all-`B` state.  Comparing two such diagrams
gives `3 k = k`, so `k = 0`.

* `Tait.linked_of_planarChain`: a chain of moves through planar diagrams links its two ends.
* `Tait.writhe_eq_of_planarChain`: two reduced alternating diagrams joined by such a chain have
  the same writhe.
-/

namespace Tait

open Diagram LinkPoly LaurentPolynomial

/-- Two oriented diagrams are linked when, for some integer `k`, the writhe of the second is that
of the first plus `k`, its corner signature is that of the first minus `k`, and its Kauffman
bracket is that of the first times `± A ^ (3 k)`. -/
def Linked (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∃ k : ℤ, Y.1.writhe Y.2 = X.1.writhe X.2 + k ∧
    Goeritz.cornerSig Y.1 = Goeritz.cornerSig X.1 - k ∧
    (kauffmanBracket Y.1 = T (3 * k) * kauffmanBracket X.1 ∨
      kauffmanBracket Y.1 = -(T (3 * k) * kauffmanBracket X.1))

/-- Every oriented diagram is linked to itself. -/
theorem Linked.refl (X : Σ D : PD, D.Orientation) : Linked X X :=
  ⟨0, (add_zero _).symm, (sub_zero _).symm, Or.inl (by rw [mul_zero, T_zero, one_mul])⟩

/-- The relation `Tait.Linked` is symmetric. -/
theorem Linked.symm {X Y : Σ D : PD, D.Orientation} (h : Linked X Y) : Linked Y X := by
  obtain ⟨k, hw, hs, hb⟩ := h
  have key : T (3 * -k) * (T (3 * k) * kauffmanBracket X.1) = kauffmanBracket X.1 := by
    rw [← mul_assoc, ← T_add, show 3 * -k + 3 * k = 0 by ring, T_zero, one_mul]
  refine ⟨-k, by rw [hw]; ring, by rw [hs]; ring, ?_⟩
  rcases hb with hb | hb
  · exact Or.inl (by rw [hb, key])
  · exact Or.inr (by rw [hb, mul_neg, key, neg_neg])

/-- The relation `Tait.Linked` is transitive. -/
theorem Linked.trans {X Y Z : Σ D : PD, D.Orientation} (h : Linked X Y) (h' : Linked Y Z) :
    Linked X Z := by
  obtain ⟨k, hw, hs, hb⟩ := h
  obtain ⟨k', hw', hs', hb'⟩ := h'
  have key : T (3 * k') * (T (3 * k) * kauffmanBracket X.1) =
      T (3 * (k + k')) * kauffmanBracket X.1 := by
    rw [← mul_assoc, ← T_add, show 3 * k' + 3 * k = 3 * (k + k') by ring]
  refine ⟨k + k', by rw [hw', hw]; ring, by rw [hs', hs]; ring, ?_⟩
  rcases hb with hb | hb <;> rcases hb' with hb' | hb'
  · exact Or.inl (by rw [hb', hb, key])
  · exact Or.inr (by rw [hb', hb, key])
  · exact Or.inr (by rw [hb', hb, mul_neg, key])
  · exact Or.inl (by rw [hb', hb, mul_neg, key, neg_neg])

/-- **Linked reduced alternating diagrams have the same writhe.**  For an alternating diagram
without nugatory crossings the extreme powers of the bracket and the corner signature are given
by the numbers of circles of the all-`A` and of the all-`B` state; for two linked diagrams of this
kind the shift `k` satisfies `3 k = k`. -/
theorem Linked.writhe_eq {X Y : Σ D : PD, D.Orientation} (h : Linked X Y)
    (ha : X.1.IsAlternating) (hr : X.1.IsReduced) (ha' : Y.1.IsAlternating)
    (hr' : Y.1.IsReduced) : X.1.writhe X.2 = Y.1.writhe Y.2 := by
  obtain ⟨k, hw, hs, hb⟩ := h
  have hE := (extremes_kauffmanBracket ha hr).T_mul (3 * k)
  have hE' := extremes_kauffmanBracket ha' hr'
  have hEY : StateSum.Extremes (kauffmanBracket Y.1)
      (-(X.1.numCrossings : ℤ) - 2 * (X.1.numCircles fun _ => true : ℤ) + 3 * k)
      ((X.1.numCrossings : ℤ) + 2 * (X.1.numCircles fun _ => false : ℤ) + 3 * k) := by
    rcases hb with hb | hb
    · rw [hb]; exact hE
    · rw [hb]; exact hE.neg
  obtain ⟨h1, h2⟩ := hE'.unique hEY
  rw [Goeritz.cornerSig_eq_of_isAlternating ha, Goeritz.cornerSig_eq_of_isAlternating ha'] at hs
  have hk : k = 0 := by linarith
  rw [hw, hk, add_zero]

/-- A relabelling that carries the directions links the two diagrams, with shift zero. -/
theorem linked_of_isoCarrying {X Y : Σ D : PD, D.Orientation}
    (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out) : Linked X Y :=
  ⟨0, by rw [h.writhe_eq, add_zero], by rw [Goeritz.cornerSig_eq_of_iso h.iso, sub_zero],
    Or.inl (by rw [mul_zero, T_zero, one_mul, kauffmanBracket_eq_of_iso h.iso])⟩

/-- An oriented Reidemeister move between planar diagrams links them: a curl shifts the writhe by
its sign, the second and the third move by zero. -/
theorem linked_of_isOrientedMove {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
    {X Y : Σ D : PD, D.Orientation} (h : PD.IsOrientedMove τ X Y) (hY : Y.1.IsPlanar) :
    Linked X Y := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · have hc := PD.IsOrientedMove.addsCurl h
    refine ⟨if (ccw != firstOver) = true then 1 else -1, PD.IsOrientedMove.writhe_curl h,
      Goeritz.cornerSig_of_addsCurl hc, ?_⟩
    · cases hp : (ccw != firstOver)
      · rw [hp] at hc
        right
        rw [kauffmanBracket_of_addsCurl_false hc]
        simp
      · rw [hp] at hc
        right
        rw [kauffmanBracket_of_addsCurl_true hc]
        simp
  · have hb := PD.IsOrientedMove.addsBigon h
    exact ⟨0, by rw [PD.IsOrientedMove.writhe_bigon h, add_zero],
      by rw [Goeritz.cornerSig_of_addsBigon hb hY, sub_zero],
      Or.inl (by rw [mul_zero, T_zero, one_mul, kauffmanBracket_of_addsBigon hb])⟩
  · have ht := PD.IsOrientedMove.flipsTriangle h
    exact ⟨0, by rw [PD.writhe_eq_of_isOrientedMove_triangle h, add_zero],
      by rw [Goeritz.cornerSig_of_flipsTriangle ht, sub_zero],
      Or.inl (by rw [mul_zero, T_zero, one_mul,
        kauffmanBracket_eq_of_isOrientedMove_triangle h])⟩

/-- A chain of relabellings and oriented Reidemeister moves through planar diagrams links its two
ends. -/
theorem linked_of_planarChain {X Y : Σ D : PD, D.Orientation} (h : PD.PlanarChain X Y) :
    Linked X Y := by
  refine PD.PlanarChain.rel Linked.refl (fun _ _ _ => Linked.trans) (fun E E' hs => ?_) h
  obtain ⟨hP, hP', hiso | ⟨τ, hm | hm⟩⟩ := hs
  · exact linked_of_isoCarrying hiso
  · exact linked_of_isOrientedMove hm hP'
  · exact (linked_of_isOrientedMove hm hP).symm

/-- **The writhe of reduced alternating diagrams.**  If two oriented diagrams, both alternating
and without nugatory crossings, are joined by a chain of relabellings and oriented Reidemeister
moves through planar diagrams, they have the same writhe. -/
theorem writhe_eq_of_planarChain {X Y : Σ D : PD, D.Orientation} (h : PD.PlanarChain X Y)
    (ha : X.1.IsAlternating) (hr : X.1.IsReduced) (ha' : Y.1.IsAlternating)
    (hr' : Y.1.IsReduced) : X.1.writhe X.2 = Y.1.writhe Y.2 :=
  (linked_of_planarChain h).writhe_eq ha hr ha' hr'

end Tait
