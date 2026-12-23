import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations

/-!
# The cyclic categorified quantum group

The 2-category `U(g)` with bubble scalars. A family of units `c λ i` that grows by the scalars
`t i j` of the parameters along the roots normalises the degree zero bubbles and makes the dots and
crossings cyclic on the nose: the rotations of an upward crossing to the left and to the right
agree, and the sideways crossings of distinct colours are inverse to each other.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}

namespace CategorifiedQuantumGroup

open Generator SignedIndex

/-- Bubble scalars for the root datum `R` and the parameters `P`: units `c λ i` with
`c (λ + α_j) i = t i j * c λ i`, where `t i i = 1` and `t i j` is the coefficient of `u ^ (-a i j)`
in `Q i j`.

-/
structure BubbleParameters (R : RootDatum D X) (P : KLRParameters D k) where
  /-- The value of the degree zero clockwise bubble of colour `i` in the region `λ`. -/
  c : X → I → kˣ
  /-- The scalars grow by `t i j` along the root of `j`. -/
  c_add_root : ∀ (lam : X) (i j : I), c (lam + R.root j) i = P.t i j * c lam i

variable {R : RootDatum D X} {P : KLRParameters D k}

/-- The scalars do not change along the root of their own colour. -/
lemma BubbleParameters.c_add_root_self (C : BubbleParameters R P) (lam : X) (i : I) :
    C.c (lam + R.root i) i = C.c lam i := by
  rw [C.c_add_root, P.t_self, one_mul]

/-- The scalars shrink by `t i j` against the root of `j`. -/
lemma BubbleParameters.c_sub_root (C : BubbleParameters R P) (lam : X) (i j : I) :
    C.c (lam - R.root j) i = (P.t i j)⁻¹ * C.c lam i := by
  have h := C.c_add_root (lam - R.root j) i j
  rw [sub_add_cancel] at h
  rw [h, inv_mul_cancel_left]

variable (C : BubbleParameters R P)

/-- The fake clockwise bubble of degree index `j` in a region of weight `x`: the scalar for
`j = 0`, and then as the infinite Grassmannian relation prescribes. -/
def fakeScaledClockwiseBubble (i : I) (x : X) : ℕ → (quiver R).DiagramAlgebra k
  | 0 => (C.c x i : k) • 1
  | j + 1 => -(C.c x i : k) • ∑ l : Fin (j + 1), fakeScaledClockwiseBubble i x l *
      counterclockwiseCircle k R i (((j + 1 - l : ℕ) : ℤ) - R.coroot i x - 1).toNat

/-- The fake counterclockwise bubble of degree index `j` in a region of weight `x`: the inverse
scalar for `j = 0`, and then as the infinite Grassmannian relation prescribes. -/
def fakeScaledCounterclockwiseBubble (i : I) (x : X) : ℕ → (quiver R).DiagramAlgebra k
  | 0 => ((C.c x i)⁻¹ : kˣ).1 • 1
  | j + 1 => -((C.c x i)⁻¹ : kˣ).1 • ∑ l : Fin (j + 1), fakeScaledCounterclockwiseBubble i x l *
      clockwiseCircle k R i (((j + 1 - l : ℕ) : ℤ) + R.coroot i x - 1).toNat

/-- The clockwise bubble of colour `i` and degree `j (i · i)` in a region of weight `x`, normalised
by the bubble scalars: with `n = ⟨h_i, x⟩` it is the circle with `n - 1 + j` dots when that number
is non-negative and the fake bubble otherwise. -/
def scaledClockwiseBubble (i : I) (x : X) (j : ℕ) : (quiver R).DiagramAlgebra k :=
  if 0 ≤ R.coroot i x - 1 + j then clockwiseCircle k R i (R.coroot i x - 1 + j).toNat
  else fakeScaledClockwiseBubble C i x j

/-- The counterclockwise bubble of colour `i` and degree `j (i · i)` in a region of weight `x`,
normalised by the bubble scalars: with `n = ⟨h_i, x⟩` it is the circle with `-n - 1 + j` dots when
that number is non-negative and the fake bubble otherwise. -/
def scaledCounterclockwiseBubble (i : I) (x : X) (j : ℕ) : (quiver R).DiagramAlgebra k :=
  if 0 ≤ -R.coroot i x - 1 + j then
    counterclockwiseCircle k R i (-R.coroot i x - 1 + j).toNat
  else fakeScaledCounterclockwiseBubble C i x j

/-- The local relations of the cyclic categorified quantum group with bubble scalars `C`. They
are biadjointness, cyclicity of dots and crossings, the KLR relations on upward strands, the
inversion relations for the sideways crossings, the bubble relations (negative degree gives zero,
degree zero the scalar or its inverse) and the two curl relations. The scalars `t i j` enter
through `P.Q` in the KLR relations and through `BubbleParameters.c_add_root` in the bubbles: this is
the cyclic normalisation, in which rotating a crossing by half a turn costs no scalar and the mixed
relations have coefficient one, as against the `Q`-cyclic normalisation of `LocalRelation`, where
the bubbles of degree zero are one.



-/
inductive CyclicRelation : X → SignedSequence I → SignedSequence I →
    (quiver R).DiagramAlgebra k → (quiver R).DiagramAlgebra k → Prop
  | zigzagLeft (x : X) (s : SignedIndex I) :
      CyclicRelation x [s] [s]
        ((quiver R).slice k [] (cup s) [s] * (quiver R).slice k [s] (cap s.swap) []) 1
  | zigzagRight (x : X) (s : SignedIndex I) :
      CyclicRelation x [s] [s]
        ((quiver R).slice k [s] (cup s.swap) [] * (quiver R).slice k [] (cap s) [s]) 1
  | dotCyclicLeft (x : X) (i : I) :
      CyclicRelation x [neg i] [neg i]
        ((quiver R).slice k [] (cup (neg i)) [neg i] * dotAt k R [neg i] (pos i) [neg i] *
          (quiver R).slice k [neg i] (cap (pos i)) []) (dotAt k R [] (neg i) [])
  | dotCyclicRight (x : X) (i : I) :
      CyclicRelation x [neg i] [neg i]
        ((quiver R).slice k [neg i] (cup (pos i)) [] * dotAt k R [neg i] (pos i) [neg i] *
          (quiver R).slice k [] (cap (neg i)) [neg i]) (dotAt k R [] (neg i) [])
  | crossCyclicRight (x : X) (i j : I) :
      CyclicRelation x [neg i, neg j] [neg j, neg i]
        ((quiver R).slice k [neg i, neg j] (cup (pos i)) [] *
          (quiver R).slice k [neg i, neg j, pos i] (cup (pos j)) [neg i] *
          (quiver R).slice k [neg i, neg j] (crossUp i j) [neg j, neg i] *
          (quiver R).slice k [neg i] (cap (neg j)) [pos i, neg j, neg i] *
          (quiver R).slice k [] (cap (neg i)) [neg j, neg i])
        ((quiver R).slice k [] (crossDown i j) [])
  | crossCyclicLeft (x : X) (i j : I) :
      CyclicRelation x [neg i, neg j] [neg j, neg i]
        ((quiver R).slice k [] (cup (neg j)) [neg i, neg j] *
          (quiver R).slice k [neg j] (cup (neg i)) [pos j, neg i, neg j] *
          (quiver R).slice k [neg j, neg i] (crossUp i j) [neg i, neg j] *
          (quiver R).slice k [neg j, neg i, pos j] (cap (pos i)) [neg j] *
          (quiver R).slice k [neg j, neg i] (cap (pos j)) [])
        ((quiver R).slice k [] (crossDown i j) [])
  | nilHeckeLeft (x : X) (i : I) :
      CyclicRelation x [pos i, pos i] [pos i, pos i]
        (dotAt k R [] (pos i) [pos i] * (quiver R).slice k [] (crossUp i i) [] -
          (quiver R).slice k [] (crossUp i i) [] * dotAt k R [pos i] (pos i) []) 1
  | nilHeckeRight (x : X) (i : I) :
      CyclicRelation x [pos i, pos i] [pos i, pos i]
        ((quiver R).slice k [] (crossUp i i) [] * dotAt k R [] (pos i) [pos i] -
          dotAt k R [pos i] (pos i) [] * (quiver R).slice k [] (crossUp i i) []) 1
  | dotSlideLeft (x : X) {i j : I} (h : i ≠ j) :
      CyclicRelation x [pos i, pos j] [pos j, pos i]
        (dotAt k R [] (pos i) [pos j] * (quiver R).slice k [] (crossUp i j) [])
        ((quiver R).slice k [] (crossUp i j) [] * dotAt k R [pos j] (pos i) [])
  | dotSlideRight (x : X) {i j : I} (h : i ≠ j) :
      CyclicRelation x [pos i, pos j] [pos j, pos i]
        (dotAt k R [pos i] (pos j) [] * (quiver R).slice k [] (crossUp i j) [])
        ((quiver R).slice k [] (crossUp i j) [] * dotAt k R [] (pos j) [pos i])
  | crossSquare (x : X) (i j : I) :
      CyclicRelation x [pos i, pos j] [pos i, pos j]
        ((quiver R).slice k [] (crossUp i j) [] * (quiver R).slice k [] (crossUp j i) [])
        (KLR.evalPair (P.Q i j) (dotAt k R [] (pos i) [pos j]) (dotAt k R [pos i] (pos j) []))
  | braid (x : X) (i j l : I) (h : i = l → i = j) :
      CyclicRelation x [pos i, pos j, pos l] [pos l, pos j, pos i]
        ((quiver R).slice k [] (crossUp i j) [pos l] * (quiver R).slice k [pos j] (crossUp i l) [] *
          (quiver R).slice k [] (crossUp j l) [pos i])
        ((quiver R).slice k [pos i] (crossUp j l) [] * (quiver R).slice k [] (crossUp i l) [pos j] *
          (quiver R).slice k [pos l] (crossUp i j) [])
  | braidDifference (x : X) {i j : I} (h : i ≠ j) :
      CyclicRelation x [pos i, pos j, pos i] [pos i, pos j, pos i]
        ((quiver R).slice k [] (crossUp i j) [pos i] * (quiver R).slice k [pos j] (crossUp i i) [] *
            (quiver R).slice k [] (crossUp j i) [pos i] -
          (quiver R).slice k [pos i] (crossUp j i) [] *
            (quiver R).slice k [] (crossUp i i) [pos j] *
            (quiver R).slice k [pos i] (crossUp i j) [])
        (KLR.dividedDiff (P.Q i j) (dotAt k R [] (pos i) [pos j, pos i])
          (dotAt k R [pos i] (pos j) [pos i]) (dotAt k R [pos i, pos j] (pos i) []))
  | mixedEF (x : X) {i j : I} (h : i ≠ j) :
      CyclicRelation x [pos i, neg j] [pos i, neg j] (crossEF k R i j * crossFE k R j i) 1
  | mixedFE (x : X) {i j : I} (h : i ≠ j) :
      CyclicRelation x [neg i, pos j] [neg i, pos j] (crossFE k R i j * crossEF k R j i) 1
  | clockwiseNegative (x : X) (i : I) (m : ℕ) (h : (m : ℤ) < R.coroot i x - 1) :
      CyclicRelation x [] [] (clockwiseCircle k R i m) 0
  | counterclockwiseNegative (x : X) (i : I) (m : ℕ) (h : (m : ℤ) < -R.coroot i x - 1) :
      CyclicRelation x [] [] (counterclockwiseCircle k R i m) 0
  | clockwiseDegreeZero (x : X) (i : I) (h : 1 ≤ R.coroot i x) :
      CyclicRelation x [] [] (clockwiseCircle k R i (R.coroot i x - 1).toNat)
        ((C.c x i : k) • 1)
  | counterclockwiseDegreeZero (x : X) (i : I) (h : R.coroot i x ≤ -1) :
      CyclicRelation x [] [] (counterclockwiseCircle k R i (-R.coroot i x - 1).toNat)
        (((C.c x i)⁻¹ : kˣ).1 • 1)
  | curlRight (x : X) (i : I) :
      CyclicRelation x [pos i] [pos i]
        ((quiver R).slice k [pos i] (cup (pos i)) [] * (quiver R).slice k [] (crossUp i i) [neg i] *
          (quiver R).slice k [pos i] (cap (pos i)) [])
        (-∑ f ∈ Finset.range (1 - R.coroot i x).toNat, dotAt k R [] (pos i) [] ^ f *
          (quiver R).whisker k [pos i] []
            (scaledClockwiseBubble C i x ((-R.coroot i x).toNat - f)))
  | curlLeft (x : X) (i : I) :
      CyclicRelation x [pos i] [pos i]
        ((quiver R).slice k [] (cup (neg i)) [pos i] * (quiver R).slice k [neg i] (crossUp i i) [] *
          (quiver R).slice k [] (cap (neg i)) [pos i])
        (∑ f ∈ Finset.range (R.coroot i (x + R.root i) + 1).toNat, dotAt k R [] (pos i) [] ^ f *
          (quiver R).whisker k [] [pos i] (scaledCounterclockwiseBubble C i (x + R.root i)
            ((R.coroot i (x + R.root i)).toNat - f)))
  | decomposeEF (x : X) (i : I) :
      CyclicRelation x [pos i, neg i] [pos i, neg i] 1
        (-(crossEF k R i i * crossFE k R i i) +
          ∑ a ∈ Finset.range (R.coroot i x).toNat,
            ∑ b ∈ Finset.range ((R.coroot i x).toNat - a),
              dotAt k R [] (pos i) [neg i] ^ a * (quiver R).slice k [] (cap (pos i)) [] *
                scaledCounterclockwiseBubble C i x ((R.coroot i x).toNat - 1 - a - b) *
                (quiver R).slice k [] (cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ b)
  | decomposeFE (x : X) (i : I) :
      CyclicRelation x [neg i, pos i] [neg i, pos i] 1
        (-(crossFE k R i i * crossEF k R i i) +
          ∑ a ∈ Finset.range (-R.coroot i x).toNat,
            ∑ b ∈ Finset.range ((-R.coroot i x).toNat - a),
              dotAt k R [neg i] (pos i) [] ^ a * (quiver R).slice k [] (cap (neg i)) [] *
                scaledClockwiseBubble C i x ((-R.coroot i x).toNat - 1 - a - b) *
                (quiver R).slice k [] (cup (neg i)) [] * dotAt k R [neg i] (pos i) [] ^ b)

section Boundaries

open GradedTwoQuiver hiding degree source target

lemma scaledClockwiseBubble_mem_diagrams (i : I) (x : X) (j : ℕ) :
    scaledClockwiseBubble C i x j ∈ (quiver R).diagrams k [] [] := by
  unfold scaledClockwiseBubble
  split_ifs
  · exact clockwiseCircle_mem_diagrams i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledClockwiseBubble] <;> refine Submodule.smul_mem _ _ ?_
      · exact one_mem_diagrams _
      · exact Submodule.sum_mem _ fun l _ =>
          mul_mem_diagrams (ih l l.2 (by omega)) (counterclockwiseCircle_mem_diagrams i _)

lemma scaledCounterclockwiseBubble_mem_diagrams (i : I) (x : X) (j : ℕ) :
    scaledCounterclockwiseBubble C i x j ∈ (quiver R).diagrams k [] [] := by
  unfold scaledCounterclockwiseBubble
  split_ifs
  · exact counterclockwiseCircle_mem_diagrams i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledCounterclockwiseBubble] <;> refine Submodule.smul_mem _ _ ?_
      · exact one_mem_diagrams _
      · exact Submodule.sum_mem _ fun l _ =>
          mul_mem_diagrams (ih l l.2 (by omega)) (clockwiseCircle_mem_diagrams i _)

/-- Both sides of a relation are combinations of diagrams between its boundaries. -/
lemma CyclicRelation.mem_diagrams {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : CyclicRelation C x s t a b) :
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
      | with_reducible refine whisker_right_mem_diagrams _ ?_
      | with_reducible refine whisker_left_mem_diagrams _ ?_
      | with_reducible exact scaledClockwiseBubble_mem_diagrams _ _ _ _
      | with_reducible exact scaledCounterclockwiseBubble_mem_diagrams _ _ _ _
      | rfl
      | dsimp only [source, target, List.cons_append, List.nil_append, SignedIndex.swap]
      | (cases ‹SignedIndex I› <;> rfl)

end Boundaries

/-- The categorified quantum group `U(g)` with bubble scalars `C`, before idempotent completion,
as the graded linear 2-category presented by string diagrams and the cyclic relations.



-/
abbrev cyclicPresentation : TwoPresentation k (SignedIndex I) X ℤ where
  quiver := quiver R
  relation x s t e := ∃ a b, CyclicRelation C x s t a b ∧ e = a - b
  relation_mem := by
    rintro x s t _ ⟨a, b, h, rfl⟩
    exact sub_mem h.mem_diagrams.1 h.mem_diagrams.2

/-- A cyclic relation is a relation of the presentation. -/
lemma CyclicRelation.relation {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : CyclicRelation C x s t a b) :
    (cyclicPresentation C).relation x s t (a - b) :=
  ⟨a, b, h, rfl⟩

end CategorifiedQuantumGroup

end Canon

end
