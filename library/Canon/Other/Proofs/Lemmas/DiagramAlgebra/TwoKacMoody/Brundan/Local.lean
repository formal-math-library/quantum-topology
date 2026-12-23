import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LocalArrows
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Mates

/-!
# Local 2-arrows of a 2-Kac–Moody algebra

Combinations of diagrams with strands added on both sides, as 2-arrows of a 2-Kac–Moody algebra,
and their slides past the generators.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

variable (R P lam) in
/-- A combination of diagrams from `x` with the paths `u` and `v` added, as a 2-arrow. -/
abbrev loc (u v x : SignedSequence I) : (qA R).DiagramAlgebra k →ₗ[k] (A R P).Arrows lam :=
  (A R P).localArrow lam u v x

variable {u v r l x y : SignedSequence I} {a b : (qA R).DiagramAlgebra k} {g : Generator I}

lemma loc_apply (u v x : SignedSequence I) (a : (qA R).DiagramAlgebra k) :
    loc R P lam u v x a =
      e R P lam (u ++ x ++ v) * toA R P lam ((qA R).whisker k u v a) :=
  rfl

lemma loc_slice (u v : SignedSequence I) (g : Generator I) :
    loc R P lam u v g.source ((qA R).slice k [] g []) = el R P lam u g v :=
  (sliceArrow_eq_localArrow (S := A R P) u v g).symm

lemma loc_one (u v x : SignedSequence I) : loc R P lam u v x 1 = e R P lam (u ++ x ++ v) :=
  localArrow_one (S := A R P) u v x

lemma e_mul_loc {w : SignedSequence I} (h : w = u ++ x ++ v) (a : (qA R).DiagramAlgebra k) :
    e R P lam w * loc R P lam u v x a = loc R P lam u v x a := by
  subst h
  exact idArrow_mul_localArrow (S := A R P) u v x a

lemma loc_mul_e {w : SignedSequence I} (h : w = u ++ y ++ v) (ha : a ∈ (qA R).diagrams k x y) :
    loc R P lam u v x a * e R P lam w = loc R P lam u v x a := by
  subst h
  exact localArrow_mul_idArrow (S := A R P) u v ha

/-- A local 2-arrow moves below a generator on its left. -/
lemma el_mul_loc (m : SignedSequence I) (hr : r = m ++ x ++ v) (hl : l = u ++ g.target ++ m)
    (ha : a ∈ (qA R).diagrams k x y) :
    el R P lam u g r * loc R P lam l v x a =
      loc R P lam (u ++ g.source ++ m) v x a * el R P lam u g (m ++ y ++ v) := by
  subst hr hl
  rw [← loc_slice, ← loc_slice]
  exact localArrow_slide (S := A R P) u m v
    (slice_mem_diagrams_of_eq _ _ _ (by simp) (by simp)) ha

/-- A local 2-arrow moves below a generator on its right. -/
lemma el_mul_loc_left (m : SignedSequence I) (hl : l = u ++ x ++ m) (hr : r = m ++ g.target ++ v)
    (ha : a ∈ (qA R).diagrams k x y) :
    el R P lam l g v * loc R P lam u r x a =
      loc R P lam u (m ++ g.source ++ v) x a * el R P lam (u ++ y ++ m) g v := by
  subst hr hl
  rw [← loc_slice, ← loc_slice]
  exact (localArrow_slide (S := A R P) u m v ha
    (slice_mem_diagrams_of_eq _ _ _ (by simp) (by simp))).symm

/-- Strands added inside a local 2-arrow. -/
lemma loc_whisker (u v s t x : SignedSequence I) (a : (qA R).DiagramAlgebra k) :
    loc R P lam u v (s ++ x ++ t) ((qA R).whisker k s t a) =
      loc R P lam (u ++ s) (t ++ v) x a :=
  localArrow_whisker (S := A R P) u v s t x a

variable (R k) in
/-- The dot on a downward strand as a diagram. -/
def dotDownDiagram (i : I) : (qA R).DiagramAlgebra k :=
  (qA R).slice k [] (.unit i) [neg i] * (qA R).slice k [neg i] (.dot i) [neg i] *
    (qA R).slice k [neg i] (.counit i) []

variable (R k) in
/-- The crossing of two downward strands as a diagram. -/
def crossDownDiagram (i j : I) : (qA R).DiagramAlgebra k :=
  (qA R).slice k [] (.unit j) [neg i, neg j] *
    (qA R).slice k [neg j] (.unit i) [pos j, neg i, neg j] *
    (qA R).slice k [neg j, neg i] (.cross i j) [neg i, neg j] *
    (qA R).slice k [neg j, neg i, pos j] (.counit i) [neg j] *
    (qA R).slice k [neg j, neg i] (.counit j) []

lemma slice_mem (g : Generator I) :
    (qA R).slice k [] g [] ∈ (qA R).diagrams k g.source g.target :=
  slice_mem_diagrams_of_eq _ _ _ (by simp) (by simp)

lemma sigma_mem (i j : I) :
    sigma k R.toGeneralized (Generator.degree R) i j ∈
      (qA R).diagrams k [pos i, neg j] [neg j, pos i] := by
  rw [sigma]
  refine mul_mem_diagrams (y := [neg j, pos i, pos j, neg j])
    (mul_mem_diagrams (y := [neg j, pos j, pos i, neg j]) ?_ ?_) ?_ <;>
  exact slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])

lemma dotDownDiagram_mem (i : I) :
    dotDownDiagram k R i ∈ (qA R).diagrams k [neg i] [neg i] := by
  rw [dotDownDiagram]
  refine mul_mem_diagrams (y := [neg i, pos i, neg i])
    (mul_mem_diagrams (y := [neg i, pos i, neg i]) ?_ ?_) ?_ <;>
  exact slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])

lemma crossDownDiagram_mem (i j : I) :
    crossDownDiagram k R i j ∈ (qA R).diagrams k [neg i, neg j] [neg j, neg i] := by
  rw [crossDownDiagram]
  refine mul_mem_diagrams (y := [neg j, neg i, pos j, neg j])
    (mul_mem_diagrams (y := [neg j, neg i, pos j, pos i, neg i, neg j])
      (mul_mem_diagrams (y := [neg j, neg i, pos i, pos j, neg i, neg j])
        (mul_mem_diagrams (y := [neg j, pos j, neg i, neg j]) ?_ ?_) ?_) ?_) ?_ <;>
  exact slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])

lemma loc_dotDownDiagram (u v : SignedSequence I) (i : I) :
    loc R P lam u v [neg i] (dotDownDiagram k R i) = xD R P lam u i v := by
  rw [loc_apply, ← e_mul_xD (x := u ++ [neg i] ++ v) (by simp)]
  simp [dotDownDiagram, xD, whisker_slice, mul_assoc]

lemma loc_crossDownDiagram (u v : SignedSequence I) (i j : I) :
    loc R P lam u v [neg i, neg j] (crossDownDiagram k R i j) = tauD R P lam u i j v := by
  rw [loc_apply, ← e_mul_tauD (x := u ++ [neg i, neg j] ++ v) (by simp)]
  simp [crossDownDiagram, tauD, whisker_slice, mul_assoc]

lemma arrows_neg_mul (a b : (A R P).Arrows lam) : -a * b = -(a * b) :=
  neg_mul a b

lemma arrows_neg_smul (c : k) (a : (A R P).Arrows lam) : -c • a = -(c • a) :=
  neg_smul c a

lemma arrows_neg_one_smul (a : (A R P).Arrows lam) : (-1 : k) • a = -a :=
  neg_one_smul k a

lemma arrows_mul_neg (a b : (A R P).Arrows lam) : a * -b = -(a * b) :=
  mul_neg a b

end TwoKacMoody.Brundan

namespace TwoKacMoody

/-- Powers move across an element up to the sum of the differences. -/
lemma pow_mul_eq_mul_pow_add {B : Type*} [Ring B] {T a b d : B} (h : a * T = T * b + d) (m : ℕ) :
    a ^ m * T = T * b ^ m + ∑ s ∈ Finset.range m, a ^ s * d * b ^ (m - 1 - s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, h, mul_add, ← mul_assoc, ih, add_mul, Finset.sum_range_succ,
      Finset.sum_mul, mul_assoc T, ← pow_succ]
    rw [show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [mul_assoc (a ^ s * d), ← pow_succ, show m - 1 - s + 1 = m + 1 - 1 - s by omega]

end TwoKacMoody

end Canon

end
