/-
Turning lines of a chord diagram upside down, every line staying in its place.
-/
import Canon.Lemmas.StrandChord.GlueLinear

/-!
# Turning lines upside down

When every strand is the only piece of itself, gluing the strands end to end (`Diagram.glue`)
only turns some of them upside down.  The glued diagram and its sign are written out here, and
the four-term relations are checked for the formula that reverses one strand.

## Main results

* `Diagram.glue_self_eq_ofRaw`: the glued diagram is obtained by moving the end point at the
  height `h` of a turned strand to the height `k - 1 - h`, where `k` is the number of end points
  on that strand.
* `Diagram.glueSign_decide_eq`: when exactly the strand `i` is turned, the sign is `-1` to the
  number of end points on `i`.
* `Diagram.card_points_eq_two_mul_degree`, `Diagram.glueSign_not`: a diagram with `d` chords
  has `2 * d` end points, so turning the complementary set of strands gives the same sign.
* `ChordAlgebra.turnLine_isFourTermQuad`: reversing the strand `i`, with the sign `-1` to the
  number of end points on it, respects the four-term relations.
* `ChordAlgebra.liftLinear_turnLine`: the linear map so obtained is `ChordAlgebra.glue`.
-/

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- When every strand is the only piece of itself, the glued diagram is the diagram of the same
chords with the end points of the turned strands reversed: on a turned strand with `k` end
points, the end point at the height `h` goes to the height `k - 1 - h`. -/
theorem glue_self_eq_ofRaw (r : ι → Bool) (D : Diagram ι) :
    D.glue (fun s => (s, 0)) r =
      ofRaw (D.chords.image
        (Sym2.map fun z => if r z.1 = true then (z.1, D.count z.1 - 1 - z.2) else z)) := by
  conv_lhs => rw [← ofRaw_chords D]
  refine glue_ofRaw D.isValid_chords (fun _ _ h => (Prod.mk.inj h).1) _ (fun x _ => ?_)
    (fun x _ y _ _ h => absurd h (lt_irrefl _)) fun x hx y hy hxy hlt => ?_
  · show (if r x.1 = true then (x.1, D.count x.1 - 1 - x.2) else x).1 = x.1
    split_ifs <;> rfl
  · have hy' : y.2 < D.count y.1 := (D.mem_points_iff y.1 y.2).mp hy
    by_cases hr : r x.1 = true
    · have hr' : r y.1 = true := hxy ▸ hr
      simp only [hr, hr', if_true]
      rw [hxy]
      omega
    · have hr' : ¬ r y.1 = true := hxy ▸ hr
      simp only [hr, hr']
      exact hlt

/-- When exactly the strand `i` is turned, the sign of gluing is `-1` to the number of end
points on the strand `i`. -/
theorem glueSign_decide_eq (i : ι) (D : Diagram ι) :
    D.glueSign (fun s => decide (s = i)) = (-1 : ℤ) ^ D.count i := by
  unfold glueSign count
  congr 2
  exact Finset.filter_congr fun z _ => by simp

/-- A diagram with `d` chords has `2 * d` end points. -/
theorem card_points_eq_two_mul_degree (D : Diagram ι) :
    (Raw.points D.chords).card = 2 * D.degree := by
  unfold Raw.points degree
  rw [Finset.card_biUnion fun c hc c' hc' hne => D.isValid_chords.2 c hc c' hc' hne,
    Finset.sum_congr rfl fun c hc => by
      rw [Sym2.card_toFinset, if_neg (D.isValid_chords.1 c hc)],
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Turning exactly the strands that were not turned gives the same sign: the number of end
points of a diagram is even. -/
theorem glueSign_not (r : ι → Bool) (D : Diagram ι) :
    D.glueSign (fun s => !r s) = D.glueSign r := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Raw.points D.chords)
    (fun z : ι × ℕ => r z.1 = true)
  have hcard := D.card_points_eq_two_mul_degree
  have h2 : D.glueSign (fun s => !r s) =
      (-1 : ℤ) ^ ((Raw.points D.chords).filter fun z => ¬r z.1 = true).card := by
    unfold glueSign
    congr 2
    exact Finset.filter_congr fun z _ => by simp
  rw [h2]
  unfold glueSign
  rw [neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (n := ((Raw.points D.chords).filter fun z => r z.1 = true).card)]
  congr 1
  omega

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The class of the diagram `D` with the strand `i` reversed, times `-1` to the number of end
points on `i`, is the class of the glued diagram with its sign, for the gluing that turns
exactly the strand `i`. -/
theorem turnLine_eq_glue (i : ι) (D : Diagram ι) :
    (-1 : ℤ) ^ D.count i • of R ι (ofRaw (D.chords.image
        (Sym2.map fun z => if z.1 = i then (z.1, D.count i - 1 - z.2) else z))) =
      D.glueSign (fun s => decide (s = i)) •
        of R ι (D.glue (fun s => (s, 0)) (fun s => decide (s = i))) := by
  have hmap : (fun z : ι × ℕ => if z.1 = i then (z.1, D.count i - 1 - z.2) else z) =
      fun z => if decide (z.1 = i) = true then (z.1, D.count z.1 - 1 - z.2) else z := by
    funext z
    by_cases h : z.1 = i <;> simp [h]
  rw [glueSign_decide_eq, glue_self_eq_ofRaw, hmap]

/-- **Reversing one strand respects the four-term relations.**  For the four diagrams of a
four-term relation, the classes of the diagrams with the strand `i` reversed, each taken with
the sign `-1` to the number of its end points on `i`, satisfy the four-term relation again. -/
theorem turnLine_isFourTermQuad (i : ι) {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    (-1 : ℤ) ^ (T 0).count i • of R ι (ofRaw ((T 0).chords.image
          (Sym2.map fun z => if z.1 = i then (z.1, (T 0).count i - 1 - z.2) else z))) +
        (-1 : ℤ) ^ (T 2).count i • of R ι (ofRaw ((T 2).chords.image
          (Sym2.map fun z => if z.1 = i then (z.1, (T 2).count i - 1 - z.2) else z))) =
      (-1 : ℤ) ^ (T 1).count i • of R ι (ofRaw ((T 1).chords.image
          (Sym2.map fun z => if z.1 = i then (z.1, (T 1).count i - 1 - z.2) else z))) +
        (-1 : ℤ) ^ (T 3).count i • of R ι (ofRaw ((T 3).chords.image
          (Sym2.map fun z => if z.1 = i then (z.1, (T 3).count i - 1 - z.2) else z))) := by
  rw [turnLine_eq_glue, turnLine_eq_glue, turnLine_eq_glue, turnLine_eq_glue]
  exact glue_isFourTermQuad R (p := fun s : ι => (s, 0)) (fun _ _ e => (Prod.mk.inj e).1)
    (fun s => decide (s = i)) hT

/-- The linear map that reverses the strand `i`, with the sign `-1` to the number of end points
on `i`, is gluing for the gluing that turns exactly the strand `i`. -/
theorem liftLinear_turnLine (i : ι) :
    liftLinear R
        (fun D : Diagram ι => (-1 : ℤ) ^ D.count i • of R ι (ofRaw (D.chords.image
          (Sym2.map fun z => if z.1 = i then (z.1, D.count i - 1 - z.2) else z))))
        (fun _ hT => turnLine_isFourTermQuad R i hT) =
      glue R (fun s : ι => (s, 0)) (fun s => decide (s = i)) := by
  have hp : Function.Injective (fun s : ι => (s, (0 : ℕ))) := fun _ _ e => (Prod.mk.inj e).1
  rw [glue, dif_pos hp]
  congr 1
  funext D
  exact turnLine_eq_glue R i D

end ChordAlgebra

end StrandChord
