import Canon.Lemmas.Tangle.Ribbon.StackingRelations
import Canon.Lemmas.Tangle.Ribbon.StackingComp
import Canon.Lemmas.Tangle.EndInvariants

/-!
# Crossings of three strands do not commute

For three strands of one sign, the class of the crossing of the first two strands followed by
the crossing of the last two is not the class of the same two crossings in the other order:
the category of framed tangles is not commutative on three strands, as the braid group on
three strands is not.

The two classes are told apart by the end points that their arcs join. An arc of a tangle that
runs from the bottom line to the top line joins a point over `x` to a point over `y`
(`TangleB.JoinsAt`); tangles with the same image join the same points, and a matching of end
points, which every isotopy with free ends gives, keeps the left-to-right order of the joined
points on both lines. In the first product the strand from the bottom left ends at the top
right; in the second it ends in the middle.

## Main results

* `TangleB.JoinsAt.exists_of_carrier_eq`: tangles in one box with the same image join the same
  points.
* `TangleB.EndsMatch.exists_joinsAt`, `TangleB.EndsMatch.lt_of_joinsAt`: a matching of end
  points sends an arc from the bottom line to the top line to such an arc, and keeps the order
  of their feet and of their heads.
* `TangleB.FramedHom.comp_tensor_crossing_ne`: the two composites of the crossings of three
  strands are different classes.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-! ### Arcs from the bottom line to the top line -/

/-- `T.JoinsAt i b x y`: the arc `i` of the tangle `T` joins the point of the bottom line over
`x` to the point of the top line over `y`. Its end on the bottom line is its initial point when
`b` is `false` and its final point when `b` is `true`. -/
def JoinsAt (T : TangleB a c) (i : Fin a) (b : Bool) (x y : ℝ) : Prop :=
  T.endPoint (i, b) = (x, 0, 0) ∧ T.endPoint (i, !b) = (y, 0, T.height)

/-- An end point of a tangle that lies on an arc of a second tangle in the same box is an end
point of that arc. -/
theorem exists_endPoint_eq_of_mem_arc {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (e : Fin a × Bool) {i' : Fin a}
    (h : T.endPoint e ∈ T'.arc i' '' Icc (0 : ℝ) 1) :
    ∃ b' : Bool, T'.endPoint (i', b') = T.endPoint e := by
  obtain ⟨t, ht, ht'⟩ := h
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact ⟨false, by rw [endPoint_false, h0, ht']⟩
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact ⟨true, by rw [endPoint_true, ← h1, ht']⟩
  · exfalso
    have hbox := T'.arc_mem_openBox i' t ⟨h0, h1⟩
    rw [ht', ← hw, ← hh] at hbox
    exact notMem_endLines_of_mem_openBox hbox (T.endPoint_mem_endLines e)

/-- Tangles in one box with the same image join the same points: if an arc of the first joins
the point of the bottom line over `x` to the point of the top line over `y`, so does an arc of
the second. -/
theorem JoinsAt.exists_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) {i : Fin a} {b : Bool} {x y : ℝ}
    (h : T.JoinsAt i b x y) : ∃ (i' : Fin a) (b' : Bool), T'.JoinsAt i' b' x y := by
  obtain ⟨σ, hσ⟩ := exists_perm_arc_image_eq hw hh hc
  have hmem : ∀ b₀ : Bool, T.endPoint (i, b₀) ∈ T'.arc (σ i) '' Icc (0 : ℝ) 1 := by
    intro b₀
    rw [hσ i]
    cases b₀
    · exact ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  obtain ⟨b₁, h₁⟩ := exists_endPoint_eq_of_mem_arc hw hh (i, b) (hmem b)
  obtain ⟨b₂, h₂⟩ := exists_endPoint_eq_of_mem_arc hw hh (i, !b) (hmem (!b))
  rw [h.1] at h₁
  rw [h.2, hh] at h₂
  have hne : b₂ ≠ b₁ := by
    rintro rfl
    have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (h₁.symm.trans h₂)
    exact T'.height_pos.ne hz
  have hb : b₂ = !b₁ := by
    cases b₁ <;> cases b₂ <;> simp_all
  exact ⟨σ i, b₁, h₁, hb ▸ h₂⟩

/-- A matching of end points sends an arc from the bottom line to the top line to an arc from
the bottom line to the top line, with its ends on the same lines. -/
theorem EndsMatch.exists_joinsAt {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) {i : Fin a} {b : Bool} {x y : ℝ} (hj : T.JoinsAt i b x y) :
    ∃ x' y' : ℝ, T'.JoinsAt (σ i) b x' y' := by
  have hbot : ¬ T.IsTopEnd (i, b) := by
    rw [not_isTopEnd_iff, hj.1]
  have htop : T.IsTopEnd (i, !b) := by
    rw [IsTopEnd, hj.2]
  have hbot' : ¬ T'.IsTopEnd (σ i, b) := fun h' => hbot ((h.isTopEnd_iff (i, b)).1 h')
  have htop' : T'.IsTopEnd (σ i, !b) := (h.isTopEnd_iff (i, !b)).2 htop
  obtain ⟨-, -, hy, -⟩ := T'.endPoint_mem_endLines (σ i, b)
  obtain ⟨-, -, hy', -⟩ := T'.endPoint_mem_endLines (σ i, !b)
  exact ⟨(T'.endPoint (σ i, b)).1, (T'.endPoint (σ i, !b)).1,
    Prod.ext rfl (Prod.ext hy ((T'.not_isTopEnd_iff _).1 hbot')),
    Prod.ext rfl (Prod.ext hy' htop')⟩

/-- A matching of end points keeps the order of the feet and the order of the heads of two arcs
from the bottom line to the top line. -/
theorem EndsMatch.lt_of_joinsAt {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    (h : T.EndsMatch T' σ) {i j : Fin a} {b b' : Bool} {x y x₂ y₂ x' y' x₂' y₂' : ℝ}
    (hi : T.JoinsAt i b x y) (hj : T.JoinsAt j b' x₂ y₂) (hi' : T'.JoinsAt (σ i) b x' y')
    (hj' : T'.JoinsAt (σ j) b' x₂' y₂') : (x < x₂ → x' < x₂') ∧ (y < y₂ → y' < y₂') := by
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have h1 := h.2 (i, b) (j, b')
      (by
        have hbi : ¬ T.IsTopEnd (i, b) := by rw [not_isTopEnd_iff, hi.1]
        have hbj : ¬ T.IsTopEnd (j, b') := by rw [not_isTopEnd_iff, hj.1]
        exact ⟨fun hh => absurd hh hbi, fun hh => absurd hh hbj⟩)
      (by rw [hi.1, hj.1]; exact hlt)
    rw [hi'.1, hj'.1] at h1
    exact h1
  · have h1 := h.2 (i, !b) (j, !b')
      (by
        have hti : T.IsTopEnd (i, !b) := by rw [IsTopEnd, hi.2]
        have htj : T.IsTopEnd (j, !b') := by rw [IsTopEnd, hj.2]
        exact ⟨fun _ => htj, fun _ => hti⟩)
      (by rw [hi.2, hj.2]; exact hlt)
    rw [hi'.2, hj'.2] at h1
    exact h1

/-! ### Strands through storeys -/

section Stairs

variable {k n : ℕ} {w : ℝ} {p : Fin k → ℝ} {l : Fin k → List (ℝ × ℝ)}

/-- A strand through several storeys joins its foot to its head, which stands over the foot
moved by the sum of the sideways moves. -/
theorem stairs_joinsAt (h : IsStairs n w p l) (i : Fin k) :
    (stairs h).JoinsAt i false (p i) (p i + ((l i).map Prod.fst).sum) := by
  refine ⟨?_, ?_⟩
  · rw [endPoint_false, stairs_arc, mul_zero, Curve.stairArc_zero]
  · rw [Bool.not_false, endPoint_true, stairs_arc, mul_one,
      Curve.stairArc_of_ge (p i) (l i) (by rw [h.length_eq i]; linarith)]
    rfl

/-- The points that an arc of a tangle of strands through storeys joins are the foot and the
head of the strand. -/
theorem eq_of_stairs_joinsAt (h : IsStairs n w p l) {i : Fin k} {b : Bool} {x y : ℝ}
    (hj : (stairs h).JoinsAt i b x y) : x = p i ∧ y = p i + ((l i).map Prod.fst).sum := by
  have h0 := stairs_joinsAt h i
  cases b
  · exact ⟨congrArg Prod.fst (hj.1.symm.trans h0.1), congrArg Prod.fst (hj.2.symm.trans h0.2)⟩
  · exfalso
    have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hj.1.symm.trans h0.2)
    exact (stairs h).height_pos.ne hz

end Stairs

/-! ### The two products of the crossings of three strands -/

/-- The three strands through two storeys in which, from the bottom, the two strands on the
left cross and then the two strands on the right, form a tangle. -/
theorem isStairs_leftRight :
    IsStairs (1 + 1) 3
      (fun i => (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i + (braidMoves (crossSign true) 1 2 i).1)
      (fun i => braidMoves (crossSign true) 0 2 i ::
        (fun i => [braidMoves (crossSign true) 0 1 i]) i) :=
  (isStairs_braidRight true).tail two_pos

/-- The three strands through two storeys in which, from the bottom, the two strands on the
right cross and then the two strands on the left, form a tangle. -/
theorem isStairs_rightLeft :
    IsStairs (1 + 1) 3
      (fun i => (![1 / 2, 3 / 2, 5 / 2] : Fin 3 → ℝ) i + (braidMoves (crossSign true) 0 1 i).1)
      (fun i => braidMoves (crossSign true) 0 2 i ::
        (fun i => [braidMoves (crossSign true) 1 2 i]) i) :=
  (isStairs_braidLeft true).tail two_pos

/-- The points joined by the strands in which the two strands on the right cross first: the
strand from the bottom left ends in the middle of the top line. -/
theorem joinsAt_rightLeft {i : Fin 3} {b : Bool} {x y : ℝ}
    (h : (stairs isStairs_rightLeft).JoinsAt i b x y) :
    (x = 3 / 2 ∧ y = 5 / 2) ∨ (x = 1 / 2 ∧ y = 3 / 2) ∨ (x = 5 / 2 ∧ y = 1 / 2) := by
  obtain ⟨hx, hy⟩ := eq_of_stairs_joinsAt isStairs_rightLeft h
  subst hx hy
  fin_cases i <;> norm_num (config := { decide := true }) [braidMoves]

/-- Some strand of the tangle in which the two strands on the left cross first joins each of
the three pairs of points. -/
theorem exists_joinsAt_leftRight :
    (∃ i b, (stairs isStairs_leftRight).JoinsAt i b (1 / 2) (5 / 2)) ∧
      (∃ i b, (stairs isStairs_leftRight).JoinsAt i b (5 / 2) (3 / 2)) ∧
        ∃ i b, (stairs isStairs_leftRight).JoinsAt i b (3 / 2) (1 / 2) := by
  have h : ∀ i : Fin 3, _ := stairs_joinsAt isStairs_leftRight
  refine ⟨⟨0, false, ?_⟩, ⟨1, false, ?_⟩, ⟨2, false, ?_⟩⟩
  · convert h 0 using 1 <;> norm_num (config := { decide := true }) [braidMoves]
  · convert h 1 using 1 <;> norm_num (config := { decide := true }) [braidMoves]
  · convert h 2 using 1 <;>
      norm_num (config := { decide := true }) [braidMoves, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]

/-- A crossing of two upward strands with an upward strand to its right, under an upward strand
with such a crossing to its right: the product is the tangle of strands in which the two strands
on the left cross first. -/
theorem isProduct_leftRight {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁} {B : TangleB a₂ c₂}
    (hA : (crossing true true true).IsTensor (strands [false]) A)
    (hB : (strands [false]).IsTensor (crossing true true true) B) :
    B.IsProduct A (stairs isStairs_leftRight) := by
  have h2 := isProduct_stairs isStairs_leftRight one_pos
  have hAw : A.width = 3 := by
    rw [hA.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hBw : B.width = 3 := by
    rw [hB.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hAh : A.height = ((1 : ℕ) : ℝ) := hA.height_left.trans Nat.cast_one.symm
  have hBh : B.height = ((1 : ℕ) : ℝ) := hB.height_left.trans Nat.cast_one.symm
  refine (isProduct_iff_of_eq hBw hBh ?_ hAw hAh ?_ rfl rfl rfl).2 h2
  · rw [orientedCarrier_strand_tensor_crossing true hB, orientedCarrier_stairs_three]
    simp (config := { decide := true }) [braidMoves]
    norm_num
    ac_rfl
  · rw [orientedCarrier_crossing_tensor_strand true hA, orientedCarrier_stairs_three]
    simp (config := { decide := true }) [braidMoves]
    norm_num
    ac_rfl

/-- An upward strand with a crossing of two upward strands to its right, under such a crossing
with an upward strand to its right: the product is the tangle of strands in which the two
strands on the right cross first. -/
theorem isProduct_rightLeft {a₁ c₁ a₂ c₂ : ℕ} {A : TangleB a₁ c₁} {B : TangleB a₂ c₂}
    (hA : (crossing true true true).IsTensor (strands [false]) A)
    (hB : (strands [false]).IsTensor (crossing true true true) B) :
    A.IsProduct B (stairs isStairs_rightLeft) := by
  have h2 := isProduct_stairs isStairs_rightLeft one_pos
  have hAw : A.width = 3 := by
    rw [hA.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hBw : B.width = 3 := by
    rw [hB.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hAh : A.height = ((1 : ℕ) : ℝ) := hA.height_left.trans Nat.cast_one.symm
  have hBh : B.height = ((1 : ℕ) : ℝ) := hB.height_left.trans Nat.cast_one.symm
  refine (isProduct_iff_of_eq hAw hAh ?_ hBw hBh ?_ rfl rfl rfl).2 h2
  · rw [orientedCarrier_crossing_tensor_strand true hA, orientedCarrier_stairs_three]
    simp (config := { decide := true }) [braidMoves]
    norm_num
    ac_rfl
  · rw [orientedCarrier_strand_tensor_crossing true hB, orientedCarrier_stairs_three]
    simp (config := { decide := true }) [braidMoves]
    norm_num
    ac_rfl

/-- For three strands of the sign `s`, the crossing of the first two with the third to its right
has a product with the crossing of the last two, put on top of it, and this product has the box
and the image of the tangle of strands in which the two strands on the left cross first. -/
theorem exists_isProduct_leftRight (s : Bool) :
    ∃ U : TangleB 3 0,
      (tensor (strands [s]) (crossing true (!s) (!s)) rfl).IsProduct
          (tensor (crossing true (!s) (!s)) (strands [s]) rfl) U ∧
        U.width = (stairs isStairs_leftRight).width ∧
          U.height = (stairs isStairs_leftRight).height ∧
            U.carrier = (stairs isStairs_leftRight).carrier := by
  have t₁ := isTensor_tensor (crossing true (!s) (!s)) (strands [s]) rfl
  have t₂ := isTensor_tensor (strands [s]) (crossing true (!s) (!s)) rfl
  have hA := isTensor_tensor (crossing true true true) (strands [false]) rfl
  have hB := isTensor_tensor (strands [false]) (crossing true true true) rfl
  obtain ⟨m, n, U, hU, -⟩ := (isWordPiece_tensor_strands_crossing s true s s).exists_isProduct
    (isWordPiece_tensor_crossing_strands true s s s)
    ((t₂.width_of_strand_two rfl).trans (t₁.width_of_two_strand rfl).symm)
  have hi := hU.image_congr (isProduct_leftRight hA hB)
    (t₂.image_congr hB (strands_singleton_image_eq _ _) (crossing_image_eq _ _ _ _ _))
    (t₁.image_congr hA (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨U, hU, hi⟩

/-- For three strands of the sign `s`, the crossing of the last two with the first to its left
has a product with the crossing of the first two, put on top of it, and this product has the box
and the image of the tangle of strands in which the two strands on the right cross first. -/
theorem exists_isProduct_rightLeft (s : Bool) :
    ∃ V : TangleB 3 0,
      (tensor (crossing true (!s) (!s)) (strands [s]) rfl).IsProduct
          (tensor (strands [s]) (crossing true (!s) (!s)) rfl) V ∧
        V.width = (stairs isStairs_rightLeft).width ∧
          V.height = (stairs isStairs_rightLeft).height ∧
            V.carrier = (stairs isStairs_rightLeft).carrier := by
  have t₁ := isTensor_tensor (crossing true (!s) (!s)) (strands [s]) rfl
  have t₂ := isTensor_tensor (strands [s]) (crossing true (!s) (!s)) rfl
  have hA := isTensor_tensor (crossing true true true) (strands [false]) rfl
  have hB := isTensor_tensor (strands [false]) (crossing true true true) rfl
  obtain ⟨m, n, V, hV, -⟩ := (isWordPiece_tensor_crossing_strands true s s s).exists_isProduct
    (isWordPiece_tensor_strands_crossing s true s s)
    ((t₁.width_of_two_strand rfl).trans (t₂.width_of_strand_two rfl).symm)
  have hi := hV.image_congr (isProduct_rightLeft hA hB)
    (t₁.image_congr hA (crossing_image_eq _ _ _ _ _) (strands_singleton_image_eq _ _))
    (t₂.image_congr hB (strands_singleton_image_eq _ _) (crossing_image_eq _ _ _ _ _))
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq hi.1 hi.2.1 hi.2.2
  exact ⟨V, hV, hi⟩

/-- No matching of end points relates a tangle with the image of the strands in which the two
strands on the left cross first to a tangle with the image of the strands in which the two
strands on the right cross first. -/
theorem not_endsMatch_leftRight_rightLeft {U V : TangleB 3 0}
    (hU : U.width = (stairs isStairs_leftRight).width ∧
      U.height = (stairs isStairs_leftRight).height ∧
        U.carrier = (stairs isStairs_leftRight).carrier)
    (hV : V.width = (stairs isStairs_rightLeft).width ∧
      V.height = (stairs isStairs_rightLeft).height ∧
        V.carrier = (stairs isStairs_rightLeft).carrier)
    (σ : Equiv.Perm (Fin 3)) : ¬ U.EndsMatch V σ := by
  intro hσ
  obtain ⟨⟨i₁, b₁, h₁⟩, ⟨i₂, b₂, h₂⟩, ⟨i₃, b₃, h₃⟩⟩ := exists_joinsAt_leftRight
  obtain ⟨j₁, c₁, k₁⟩ := h₁.exists_of_carrier_eq hU.1.symm hU.2.1.symm hU.2.2.symm
  obtain ⟨j₂, c₂, k₂⟩ := h₂.exists_of_carrier_eq hU.1.symm hU.2.1.symm hU.2.2.symm
  obtain ⟨j₃, c₃, k₃⟩ := h₃.exists_of_carrier_eq hU.1.symm hU.2.1.symm hU.2.2.symm
  obtain ⟨x₁, y₁, m₁⟩ := hσ.exists_joinsAt k₁
  obtain ⟨x₂, y₂, m₂⟩ := hσ.exists_joinsAt k₂
  obtain ⟨x₃, y₃, m₃⟩ := hσ.exists_joinsAt k₃
  have o₁₃ := (hσ.lt_of_joinsAt k₁ k₃ m₁ m₃).1 (by norm_num)
  have o₃₂ := (hσ.lt_of_joinsAt k₃ k₂ m₃ m₂).1 (by norm_num)
  have o₃₂' := (hσ.lt_of_joinsAt k₃ k₂ m₃ m₂).2 (by norm_num)
  obtain ⟨_, _, n₁⟩ := m₁.exists_of_carrier_eq hV.1 hV.2.1 hV.2.2
  obtain ⟨_, _, n₂⟩ := m₂.exists_of_carrier_eq hV.1 hV.2.1 hV.2.2
  obtain ⟨_, _, n₃⟩ := m₃.exists_of_carrier_eq hV.1 hV.2.1 hV.2.2
  rcases joinsAt_rightLeft n₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases joinsAt_rightLeft n₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases joinsAt_rightLeft n₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        linarith

namespace FramedHom

/-- **Crossings of three strands do not commute.** For three strands of the sign `s`, the class
of the crossing of the first two strands followed by the crossing of the last two is not the
class of the crossing of the last two strands followed by the crossing of the first two; in both
crossings the strand from the bottom left passes in front. -/
theorem comp_tensor_crossing_ne (s : Bool) :
    comp (u := [s, s, s]) (v := [s, s, s]) (w := [s, s, s])
        (tensor (crossing true s s) (strands [s])) (tensor (strands [s]) (crossing true s s)) ≠
      comp (u := [s, s, s]) (v := [s, s, s]) (w := [s, s, s])
        (tensor (strands [s]) (crossing true s s)) (tensor (crossing true s s) (strands [s])) := by
  intro e
  obtain ⟨U₀, hU₀, hU⟩ := exists_isProduct_leftRight s
  obtain ⟨V₀, hV₀, hV⟩ := exists_isProduct_rightLeft s
  have hc : ∀ {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (h : FramedHom u w),
      f.IsComp g h → h = comp f g := fun f g h => (isComp_iff f g h).1
  have ht : ∀ {u v w z : List Bool} (f : FramedHom u v) (g : FramedHom w z)
      (h : FramedHom (u ++ w) (v ++ z)), f.IsTensor g h → h = tensor f g :=
    fun f g h => (isTensor_iff f g h).1
  have bA₁ := (isBlackboardOn_crossing true s s).of_isTensor ht (isBlackboardOn_strands [s])
    (TangleB.isTensor_tensor (TangleB.crossing true (!s) (!s)) (TangleB.strands [s]) rfl)
  have bA₂ := (isBlackboardOn_strands [s]).of_isTensor ht (isBlackboardOn_crossing true s s)
    (TangleB.isTensor_tensor (TangleB.strands [s]) (TangleB.crossing true (!s) (!s)) rfl)
  obtain ⟨U, rfl, -, hfU⟩ := bA₁.of_isProduct hc bA₂ hU₀
  obtain ⟨V, rfl, -, hfV⟩ := bA₂.of_isProduct hc bA₁ hV₀
  rw [e] at hfU
  obtain ⟨σ, hσ⟩ := (hfU.freeEndIsotopic hfV).toTangleB.exists_endsMatch
  exact not_endsMatch_leftRight_rightLeft hU hV σ hσ

end FramedHom

end TangleB
