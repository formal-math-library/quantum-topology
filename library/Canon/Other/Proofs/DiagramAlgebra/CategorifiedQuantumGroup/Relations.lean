import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Diagram
import Canon.Other.Proofs.DiagramAlgebra.KLR.Basic

/-!
# Relations of the categorified quantum group

The dotted bubbles, the local relations on string diagrams, and the presented 2-category they
define: its 1-morphisms are shifted signed sequences, its 2-morphisms classes of combinations of
diagrams of the degree prescribed by the shifts.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}

namespace CategorifiedQuantumGroup

open Generator SignedIndex

variable {R : RootDatum D X}

variable (k R) in
/-- A dot on the strand `s` with the strands `l` to its left and `r` to its right. -/
def dotAt (l : SignedSequence I) (s : SignedIndex I) (r : SignedSequence I) :
    (quiver R).DiagramAlgebra k :=
  (quiver R).slice k l (dot s) r

variable (k R) in
/-- The sideways crossing from `E_i F_j` to `F_j E_i`.
-/
def crossEF (i j : I) : (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [] (cup (neg j)) [pos i, neg j] * (quiver R).slice k [neg j] (crossUp j i)
      [neg j] *
    (quiver R).slice k [neg j, pos i] (cap (pos j)) []

variable (k R) in
/-- The sideways crossing from `F_i E_j` to `E_j F_i`.
-/
def crossFE (i j : I) : (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [neg i, pos j] (cup (pos i)) [] * (quiver R).slice k [neg i] (crossUp j i)
      [neg i] *
    (quiver R).slice k [] (cap (neg i)) [pos j, neg i]

variable (k R) in
/-- The clockwise circle of colour `i` with `m` dots on its upward side. -/
def clockwiseCircle (i : I) (m : ℕ) : (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [] (cup (pos i)) [] * (quiver R).slice k [] (dot (pos i)) [neg i] ^ m *
    (quiver R).slice k [] (cap (pos i)) []

variable (k R) in
/-- The counterclockwise circle of colour `i` with `m` dots on its upward side. -/
def counterclockwiseCircle (i : I) (m : ℕ) : (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [] (cup (neg i)) [] * (quiver R).slice k [neg i] (dot (pos i)) [] ^ m *
    (quiver R).slice k [] (cap (neg i)) []

variable (k R) in
/-- The fake clockwise bubble of degree index `j` in a region of weight `x`: one for `j = 0`, and
then as the infinite Grassmannian relation prescribes. -/
def fakeClockwiseBubble (i : I) (x : X) : ℕ → (quiver R).DiagramAlgebra k
  | 0 => 1
  | j + 1 => -∑ l : Fin (j + 1), fakeClockwiseBubble i x l *
      counterclockwiseCircle k R i (((j + 1 - l : ℕ) : ℤ) - R.coroot i x - 1).toNat

variable (k R) in
/-- The fake counterclockwise bubble of degree index `j` in a region of weight `x`: one for
`j = 0`, and then as the infinite Grassmannian relation prescribes. -/
def fakeCounterclockwiseBubble (i : I) (x : X) : ℕ → (quiver R).DiagramAlgebra k
  | 0 => 1
  | j + 1 => -∑ l : Fin (j + 1), fakeCounterclockwiseBubble i x l *
      clockwiseCircle k R i (((j + 1 - l : ℕ) : ℤ) + R.coroot i x - 1).toNat

variable (k R) in
/-- The diagram of the clockwise bubble of colour `i` and degree `j (i · i)` in a region of weight
`x`: with `n = ⟨h_i, x⟩` it is the circle with `n - 1 + j` dots when that number is non-negative
and the fake bubble otherwise. -/
def clockwiseBubble (i : I) (x : X) (j : ℕ) : (quiver R).DiagramAlgebra k :=
  if 0 ≤ R.coroot i x - 1 + j then clockwiseCircle k R i (R.coroot i x - 1 + j).toNat
  else fakeClockwiseBubble k R i x j

variable (k R) in
/-- The diagram of the counterclockwise bubble of colour `i` and degree `j (i · i)` in a region of
weight `x`: with `n = ⟨h_i, x⟩` it is the circle with `-n - 1 + j` dots when that number is
non-negative and the fake bubble otherwise. -/
def counterclockwiseBubble (i : I) (x : X) (j : ℕ) : (quiver R).DiagramAlgebra k :=
  if 0 ≤ -R.coroot i x - 1 + j then
    counterclockwiseCircle k R i (-R.coroot i x - 1 + j).toNat
  else fakeCounterclockwiseBubble k R i x j

open scoped Classical in
/-- The scalar `t i j` of KLR parameters: the coefficient of `u ^ (-a i j)` in `Q i j` for
`i ≠ j`, and `1` for `i = j`. -/
def _root_.Canon.KLRParameters.t (P : KLRParameters D k) (i j : I) : kˣ :=
  if h : i ≠ j then (P.isUnit_coeff h).unit else 1

lemma _root_.Canon.KLRParameters.t_self (P : KLRParameters D k) (i : I) : P.t i i = 1 :=
  dif_neg (by simp)

lemma _root_.Canon.KLRParameters.coe_t (P : KLRParameters D k) {i j : I} (h : i ≠ j) :
    (P.t i j : k) = (P.Q i j).coeff (Finsupp.single 0 (-D.a i j).toNat) := by
  rw [KLRParameters.t, dif_pos h, IsUnit.unit_spec]

/-- The local relations of the categorified quantum group. `LocalRelation R P x s t a b` says that
`a = b` is one of the relations between diagrams from `s` to `t` whose rightmost region carries
the weight `x`. They are biadjointness, cyclicity of dots, cyclicity of crossings up to the scalars
`t i j` of the parameters, the KLR relations on upward strands, the mixed relations for sideways
crossings of distinct labels with the same scalars, the bubble relations (negative degree gives
zero, degree zero the identity), the two curl relations and the two decompositions of a pair of
opposite strands of one label.




-/
inductive LocalRelation (R : RootDatum D X) (P : KLRParameters D k) :
    X → SignedSequence I → SignedSequence I → (quiver R).DiagramAlgebra k →
        (quiver R).DiagramAlgebra k → Prop
  | zigzagLeft (x : X) (s : SignedIndex I) :
      LocalRelation R P x [s] [s]
        ((quiver R).slice k [] (cup s) [s] * (quiver R).slice k [s] (cap s.swap) []) 1
  | zigzagRight (x : X) (s : SignedIndex I) :
      LocalRelation R P x [s] [s]
        ((quiver R).slice k [s] (cup s.swap) [] * (quiver R).slice k [] (cap s) [s]) 1
  | dotCyclicLeft (x : X) (i : I) :
      LocalRelation R P x [neg i] [neg i]
        ((quiver R).slice k [] (cup (neg i)) [neg i] * dotAt k R [neg i] (pos i) [neg i] *
          (quiver R).slice k [neg i] (cap (pos i)) []) (dotAt k R [] (neg i) [])
  | dotCyclicRight (x : X) (i : I) :
      LocalRelation R P x [neg i] [neg i]
        ((quiver R).slice k [neg i] (cup (pos i)) [] * dotAt k R [neg i] (pos i) [neg i] *
          (quiver R).slice k [] (cap (neg i)) [neg i]) (dotAt k R [] (neg i) [])
  | crossCyclicRight (x : X) (i j : I) :
      LocalRelation R P x [neg i, neg j] [neg j, neg i]
        ((quiver R).slice k [neg i, neg j] (cup (pos i)) [] *
          (quiver R).slice k [neg i, neg j, pos i] (cup (pos j)) [neg i] *
          (quiver R).slice k [neg i, neg j] (crossUp i j) [neg j, neg i] *
          (quiver R).slice k [neg i] (cap (neg j)) [pos i, neg j, neg i] *
          (quiver R).slice k [] (cap (neg i)) [neg j, neg i])
        ((P.t j i : k) • (quiver R).slice k [] (crossDown i j) [])
  | crossCyclicLeft (x : X) (i j : I) :
      LocalRelation R P x [neg i, neg j] [neg j, neg i]
        ((quiver R).slice k [] (cup (neg j)) [neg i, neg j] *
          (quiver R).slice k [neg j] (cup (neg i)) [pos j, neg i, neg j] *
          (quiver R).slice k [neg j, neg i] (crossUp i j) [neg i, neg j] *
          (quiver R).slice k [neg j, neg i, pos j] (cap (pos i)) [neg j] *
          (quiver R).slice k [neg j, neg i] (cap (pos j)) [])
        ((P.t i j : k) • (quiver R).slice k [] (crossDown i j) [])
  | nilHeckeLeft (x : X) (i : I) :
      LocalRelation R P x [pos i, pos i] [pos i, pos i]
        (dotAt k R [] (pos i) [pos i] * (quiver R).slice k [] (crossUp i i) [] -
          (quiver R).slice k [] (crossUp i i) [] * dotAt k R [pos i] (pos i) []) 1
  | nilHeckeRight (x : X) (i : I) :
      LocalRelation R P x [pos i, pos i] [pos i, pos i]
        ((quiver R).slice k [] (crossUp i i) [] * dotAt k R [] (pos i) [pos i] -
          dotAt k R [pos i] (pos i) [] * (quiver R).slice k [] (crossUp i i) []) 1
  | dotSlideLeft (x : X) {i j : I} (h : i ≠ j) :
      LocalRelation R P x [pos i, pos j] [pos j, pos i]
        (dotAt k R [] (pos i) [pos j] * (quiver R).slice k [] (crossUp i j) [])
        ((quiver R).slice k [] (crossUp i j) [] * dotAt k R [pos j] (pos i) [])
  | dotSlideRight (x : X) {i j : I} (h : i ≠ j) :
      LocalRelation R P x [pos i, pos j] [pos j, pos i]
        (dotAt k R [pos i] (pos j) [] * (quiver R).slice k [] (crossUp i j) [])
        ((quiver R).slice k [] (crossUp i j) [] * dotAt k R [] (pos j) [pos i])
  | crossSquare (x : X) (i j : I) :
      LocalRelation R P x [pos i, pos j] [pos i, pos j]
        ((quiver R).slice k [] (crossUp i j) [] * (quiver R).slice k [] (crossUp j i) [])
        (KLR.evalPair (P.Q i j) (dotAt k R [] (pos i) [pos j]) (dotAt k R [pos i] (pos j) []))
  | braid (x : X) (i j l : I) (h : i = l → i = j) :
      LocalRelation R P x [pos i, pos j, pos l] [pos l, pos j, pos i]
        ((quiver R).slice k [] (crossUp i j) [pos l] * (quiver R).slice k [pos j] (crossUp i l) [] *
          (quiver R).slice k [] (crossUp j l) [pos i])
        ((quiver R).slice k [pos i] (crossUp j l) [] * (quiver R).slice k [] (crossUp i l) [pos j] *
          (quiver R).slice k [pos l] (crossUp i j) [])
  | braidDifference (x : X) {i j : I} (h : i ≠ j) :
      LocalRelation R P x [pos i, pos j, pos i] [pos i, pos j, pos i]
        ((quiver R).slice k [] (crossUp i j) [pos i] * (quiver R).slice k [pos j] (crossUp i i) [] *
            (quiver R).slice k [] (crossUp j i) [pos i] -
          (quiver R).slice k [pos i] (crossUp j i) [] *
            (quiver R).slice k [] (crossUp i i) [pos j] *
            (quiver R).slice k [pos i] (crossUp i j) [])
        (KLR.dividedDiff (P.Q i j) (dotAt k R [] (pos i) [pos j, pos i])
          (dotAt k R [pos i] (pos j) [pos i]) (dotAt k R [pos i, pos j] (pos i) []))
  | mixedEF (x : X) {i j : I} (h : i ≠ j) :
      LocalRelation R P x [pos i, neg j] [pos i, neg j] (crossEF k R i j * crossFE k R j i)
        ((P.t j i : k) • 1)
  | mixedFE (x : X) {i j : I} (h : i ≠ j) :
      LocalRelation R P x [neg i, pos j] [neg i, pos j] (crossFE k R i j * crossEF k R j i)
        ((P.t i j : k) • 1)
  | clockwiseNegative (x : X) (i : I) (m : ℕ) (h : (m : ℤ) < R.coroot i x - 1) :
      LocalRelation R P x [] [] (clockwiseCircle k R i m) 0
  | counterclockwiseNegative (x : X) (i : I) (m : ℕ) (h : (m : ℤ) < -R.coroot i x - 1) :
      LocalRelation R P x [] [] (counterclockwiseCircle k R i m) 0
  | clockwiseDegreeZero (x : X) (i : I) (h : 1 ≤ R.coroot i x) :
      LocalRelation R P x [] []
        (clockwiseCircle k R i (R.coroot i x - 1).toNat) 1
  | counterclockwiseDegreeZero (x : X) (i : I) (h : R.coroot i x ≤ -1) :
      LocalRelation R P x [] []
        (counterclockwiseCircle k R i (-R.coroot i x - 1).toNat)
        1
  | curlRight (x : X) (i : I) :
      LocalRelation R P x [pos i] [pos i]
        ((quiver R).slice k [pos i] (cup (pos i)) [] * (quiver R).slice k [] (crossUp i i) [neg i] *
          (quiver R).slice k [pos i] (cap (pos i)) [])
        (-∑ f ∈ Finset.range (1 - R.coroot i x).toNat, dotAt k R [] (pos i) [] ^ f *
          (quiver R).whisker k [pos i] [] (clockwiseBubble k R i x ((-R.coroot i x).toNat - f)))
  | curlLeft (x : X) (i : I) :
      LocalRelation R P x [pos i] [pos i]
        ((quiver R).slice k [] (cup (neg i)) [pos i] * (quiver R).slice k [neg i] (crossUp i i) [] *
          (quiver R).slice k [] (cap (neg i)) [pos i])
        (∑ f ∈ Finset.range (R.coroot i (x + R.root i) + 1).toNat, dotAt k R [] (pos i) [] ^ f *
          (quiver R).whisker k [] [pos i] (counterclockwiseBubble k R i (x + R.root i)
            ((R.coroot i (x + R.root i)).toNat - f)))
  | decomposeEF (x : X) (i : I) :
      LocalRelation R P x [pos i, neg i] [pos i, neg i] 1
        (-(crossEF k R i i * crossFE k R i i) +
          ∑ a ∈ Finset.range (R.coroot i x).toNat,
            ∑ b ∈ Finset.range ((R.coroot i x).toNat - a),
              dotAt k R [] (pos i) [neg i] ^ a * (quiver R).slice k [] (cap (pos i)) [] *
                counterclockwiseBubble k R i x ((R.coroot i x).toNat - 1 - a - b) *
                (quiver R).slice k [] (cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ b)
  | decomposeFE (x : X) (i : I) :
      LocalRelation R P x [neg i, pos i] [neg i, pos i] 1
        (-(crossFE k R i i * crossEF k R i i) +
          ∑ a ∈ Finset.range (-R.coroot i x).toNat,
            ∑ b ∈ Finset.range ((-R.coroot i x).toNat - a),
              dotAt k R [neg i] (pos i) [] ^ a * (quiver R).slice k [] (cap (neg i)) [] *
                clockwiseBubble k R i x ((-R.coroot i x).toNat - 1 - a - b) *
                (quiver R).slice k [] (cup (neg i)) [] * dotAt k R [neg i] (pos i) [] ^ b)

section Boundaries

open GradedTwoQuiver hiding degree source target

variable {P : KLRParameters D k}

lemma clockwiseCircle_mem_diagrams (i : I) (m : ℕ) :
    clockwiseCircle k R i m ∈ (quiver R).diagrams k [] [] := by
  rw [clockwiseCircle]
  refine mul_mem_diagrams (mul_mem_diagrams (y := [pos i, neg i]) ?_ (pow_mem_diagrams ?_ m)) ?_
  all_goals exact slice_mem_diagrams_of_eq _ _ _ rfl rfl

lemma counterclockwiseCircle_mem_diagrams (i : I) (m : ℕ) :
    counterclockwiseCircle k R i m ∈ (quiver R).diagrams k [] [] := by
  rw [counterclockwiseCircle]
  refine mul_mem_diagrams (mul_mem_diagrams (y := [neg i, pos i]) ?_ (pow_mem_diagrams ?_ m)) ?_
  all_goals exact slice_mem_diagrams_of_eq _ _ _ rfl rfl

lemma algebraMap_mem_diagrams (x : SignedSequence I) (c : k) :
    algebraMap k ((quiver R).DiagramAlgebra k) c ∈ (quiver R).diagrams k x x := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c (one_mem_diagrams x)

lemma clockwiseBubble_mem_diagrams (i : I) (x : X) (j : ℕ) :
    clockwiseBubble k R i x j ∈ (quiver R).diagrams k [] [] := by
  unfold clockwiseBubble
  split_ifs
  · exact clockwiseCircle_mem_diagrams i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeClockwiseBubble]
      · exact one_mem_diagrams _
      · exact neg_mem <| Submodule.sum_mem _ fun l _ =>
          mul_mem_diagrams (ih l l.2 (by omega)) (counterclockwiseCircle_mem_diagrams i _)

lemma counterclockwiseBubble_mem_diagrams (i : I) (x : X) (j : ℕ) :
    counterclockwiseBubble k R i x j ∈ (quiver R).diagrams k [] [] := by
  unfold counterclockwiseBubble
  split_ifs
  · exact counterclockwiseCircle_mem_diagrams i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeCounterclockwiseBubble]
      · exact one_mem_diagrams _
      · exact neg_mem <| Submodule.sum_mem _ fun l _ =>
          mul_mem_diagrams (ih l l.2 (by omega)) (clockwiseCircle_mem_diagrams i _)

lemma whisker_right_mem_diagrams (u : SignedSequence I) {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k [] []) :
    (quiver R).whisker k u [] a ∈ (quiver R).diagrams k u u := by
  simpa using whisker_mem_diagrams u [] ha

lemma whisker_left_mem_diagrams (v : SignedSequence I) {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k [] []) :
    (quiver R).whisker k [] v a ∈ (quiver R).diagrams k v v := by
  simpa using whisker_mem_diagrams [] v ha

/-- Both sides of a local relation are combinations of diagrams between its boundaries. -/
lemma LocalRelation.mem_diagrams {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : LocalRelation R P x s t a b) :
    a ∈ (quiver R).diagrams k s t ∧ b ∈ (quiver R).diagrams k s t := by
  cases h <;> constructor <;>
    simp -failIfUnchanged only [crossEF, crossFE, dotAt, KLR.evalPair, KLR.dividedDiff] <;>
    repeat' first
      | with_reducible exact one_mem_diagrams _
      | with_reducible exact zero_mem _
      | with_reducible exact clockwiseCircle_mem_diagrams _ _
      | with_reducible exact counterclockwiseCircle_mem_diagrams _ _
      | with_reducible exact algebraMap_mem_diagrams _ _
      | with_reducible refine sub_mem ?_ ?_
      | with_reducible refine add_mem ?_ ?_
      | with_reducible refine neg_mem ?_
      | with_reducible refine Submodule.sum_mem _ fun _ _ => ?_
      | with_reducible refine Submodule.smul_mem _ _ ?_
      | with_reducible refine pow_mem_diagrams ?_ _
      | with_reducible apply slice_mem_diagrams_of_eq
      | with_reducible apply mul_mem_diagrams
      | with_reducible exact whisker_right_mem_diagrams _ (clockwiseBubble_mem_diagrams _ _ _)
      | with_reducible exact whisker_left_mem_diagrams _ (counterclockwiseBubble_mem_diagrams _ _ _)
      | with_reducible exact clockwiseBubble_mem_diagrams _ _ _
      | with_reducible exact counterclockwiseBubble_mem_diagrams _ _ _
      | rfl
      | dsimp only [source, target, List.cons_append, List.nil_append, SignedIndex.swap]
      | (cases ‹SignedIndex I› <;> rfl)

end Boundaries

/-- The 2-category `U_Q` of Cautis and Lauda attached to the root datum `R` and the parameters `P`,
with their scalars `r i` normalised to `1` (other units give an isomorphic 2-category, the crossings
of two strands of one label being rescaled), before idempotent completion, in presented form: the
generators of the quiver and the local relations, a relation being the difference of the two sides. A presentation stands for the graded
linear 2-category that it presents, whose 1-morphisms are the shifted sequences
`TwoPresentation.ShiftedPath` and whose 2-morphisms are the classes `TwoPresentation.TwoHom` of
homogeneous diagrams modulo the relations and interchange, composed by `TwoPresentation.vertical`
and `TwoPresentation.horizontal`. For the parameters `KLRParameters.khovanovLauda` it is the
2-category of Khovanov and Lauda.



-/
abbrev presentation (R : RootDatum D X) (P : KLRParameters D k) :
    TwoPresentation k (SignedIndex I) X ℤ where
  quiver := quiver R
  relation x s t e := ∃ a b, LocalRelation R P x s t a b ∧ e = a - b
  relation_mem := by
    rintro x s t _ ⟨a, b, h, rfl⟩
    exact sub_mem h.mem_diagrams.1 h.mem_diagrams.2

lemma LocalRelation.relation {P : KLRParameters D k} {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : LocalRelation R P x s t a b) :
    (presentation R P).relation x s t (a - b) :=
  ⟨a, b, h, rfl⟩

end CategorifiedQuantumGroup

end Canon
