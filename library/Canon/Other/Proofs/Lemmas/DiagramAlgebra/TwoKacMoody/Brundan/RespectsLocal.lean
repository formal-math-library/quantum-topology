import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.FromCyclic

/-!
# The local relations of the cyclic categorified quantum group in a 2-Kac–Moody algebra

The relations of `U(g)` on upward strands, the zigzags of the first adjunction, the two rotations
that define the mates, and the relations on bubbles and curls, as equations in `A`. The inversion
relations of the sideways crossings follow once their images are the inverse comparisons up to
sign.

## Main statements

* `Canon.TwoKacMoody.Brundan.mem_relations_fromCyclic`: from an equation to a relation.
* `Canon.TwoKacMoody.Brundan.fromCyclic_upward`: the quiver Hecke relations.
* `Canon.TwoKacMoody.Brundan.fromCyclic_curlRight`, `fromCyclic_curlLeft`: the curls.
* `Canon.TwoKacMoody.Brundan.fromCyclic_decomposeEF`, `fromCyclic_decomposeFE`: the decompositions.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open CategorifiedQuantumGroup SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} (C : BubbleParameters R P)

/-- A combination of diagrams of `U(g)` starting at `s`, as a 2-arrow of `A`. -/
def fromAr (x : X) (s : SignedSequence I) :
    (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k →ₗ[k] (A R P).Arrows x :=
  ar x s ∘ₗ (fromCyclicDiagrams C x).toLinearMap

lemma fromAr_apply (x : X) (s : SignedSequence I)
    (a : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x s a = e R P x s * toA R P x (fromCyclicDiagrams C x a) := by
  show loc R P x [] [] s _ = _
  rw [loc_apply, whisker_nil_nil]
  simp

/-- An equation in `A` makes the image of a relation of `U(g)` a relation. -/
lemma mem_relations_fromCyclic {x : X} {s t : SignedSequence I}
    {a b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    (h : CyclicRelation C x s t a b) (he : fromAr C x s a = fromAr C x s b) :
    (fromCyclic C).onDiagrams x (a - b) ∈ (A R P).relations x s t := by
  rw [fromAr_apply, fromAr_apply] at he
  rw [map_sub]
  exact (congr_iff_toArrows (S := A R P) ((fromCyclic C).onDiagrams_mem h.mem_diagrams.1)
    ((fromCyclic C).onDiagrams_mem h.mem_diagrams.2)).2 he

lemma fromCyclic_dotAt (x : X) (l : SignedSequence I) (i : I) (r : SignedSequence I) :
    fromCyclicDiagrams C x (CategorifiedQuantumGroup.dotAt k R l (pos i) r) =
      (qA R).slice k l (.dot i) r := by
  rw [CategorifiedQuantumGroup.dotAt, fromCyclic_slice]
  simp [fromImage, qA, whisker_slice]

/-! ### Relations that are relations of `A` -/

lemma fromCyclic_zigzagLeft_neg (x : X) (i : I) :
    fromAr C x [neg i] ((CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg i)) [neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i] (.cap (pos i)) []) =
      fromAr C x [neg i] 1 := by
  have h := zigzag_neg (R := R) (P := P) (lam := x) [] i []
  rw [fromAr_apply, fromAr_apply, map_mul, fromCyclic_slice, fromCyclic_slice]
  simp only [fromImage, qA, whisker_slice, map_mul, toA_slice, map_one, mul_one,
    List.append_nil, List.nil_append] at h ⊢
  rw [e_mul_el_mul (by simp [TwoKacMoody.Generator.source]), h]

lemma fromCyclic_zigzagRight_pos (x : X) (i : I) :
    fromAr C x [pos i] ((CategorifiedQuantumGroup.quiver R).slice k [pos i] (.cup (neg i)) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (pos i)) [pos i]) =
      fromAr C x [pos i] 1 := by
  have h := zigzag_pos (R := R) (P := P) (lam := x) [] i []
  rw [fromAr_apply, fromAr_apply, map_mul, fromCyclic_slice, fromCyclic_slice]
  simp only [fromImage, qA, whisker_slice, map_mul, toA_slice, map_one, mul_one,
    List.append_nil, List.nil_append] at h ⊢
  rw [e_mul_el_mul (by simp [TwoKacMoody.Generator.source]), h]

lemma fromCyclic_dotCyclicLeft (x : X) (i : I) :
    fromCyclicDiagrams C x ((CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg i)) [neg i] *
        CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i] (.cap (pos i)) []) =
      fromCyclicDiagrams C x (CategorifiedQuantumGroup.dotAt k R [] (neg i) []) := by
  rw [map_mul, map_mul, fromCyclic_dotAt, CategorifiedQuantumGroup.dotAt, fromCyclic_slice,
    fromCyclic_slice, fromCyclic_slice]
  simp [fromImage, dotDownDiagram, qA, whisker_slice]

lemma fromCyclic_crossCyclicLeft (x : X) (i j : I) :
    fromCyclicDiagrams C x ((CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg j))
          [neg i, neg j] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg j] (.cup (neg i)) [pos j, neg i, neg j] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg j, neg i] (.crossUp i j) [neg i, neg j] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg j, neg i, pos j] (.cap (pos i)) [neg j] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg j, neg i] (.cap (pos j)) []) =
      fromCyclicDiagrams C x
        ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossDown i j) []) := by
  simp only [map_mul, fromCyclic_slice, fromImage]
  simp [crossDownDiagram, qA, whisker_slice]

/-- The quiver Hecke relations on upward strands. -/
lemma fromCyclic_upward {x : X} {s t : SignedSequence I}
    {r : (qA R).DiagramAlgebra k} {a b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    (h : Relation R.toGeneralized (TwoKacMoody.Generator.degree R) P.Q x s t r)
    (hr : fromCyclicDiagrams C x (a - b) = r) : fromAr C x s a = fromAr C x s b := by
  rw [← sub_eq_zero, ← map_sub]
  show ar x s (fromCyclicDiagrams C x (a - b)) = 0
  rw [hr]
  exact ar_relation h

lemma fromCyclic_nilHeckeLeft (x : X) (i : I) :
    fromAr C x [pos i, pos i] (CategorifiedQuantumGroup.dotAt k R [] (pos i) [pos i] *
          (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i i) [] -
        (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i i) [] *
          CategorifiedQuantumGroup.dotAt k R [pos i] (pos i) []) =
      fromAr C x [pos i, pos i] 1 :=
  fromCyclic_upward C (Relation.nilHeckeLeft x i)
    (by simp [fromCyclic_dotAt, fromCyclic_slice, fromImage, qA, dotAt])

lemma fromCyclic_nilHeckeRight (x : X) (i : I) :
    fromAr C x [pos i, pos i] ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i i) [] *
          CategorifiedQuantumGroup.dotAt k R [] (pos i) [pos i] -
        CategorifiedQuantumGroup.dotAt k R [pos i] (pos i) [] *
          (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i i) []) =
      fromAr C x [pos i, pos i] 1 :=
  fromCyclic_upward C (Relation.nilHeckeRight x i)
    (by simp [fromCyclic_dotAt, fromCyclic_slice, fromImage, qA, dotAt])

lemma fromCyclic_dotSlideLeft (x : X) {i j : I} (hij : i ≠ j) :
    fromAr C x [pos i, pos j] (CategorifiedQuantumGroup.dotAt k R [] (pos i) [pos j] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) []) =
      fromAr C x [pos i, pos j] ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) [] *
        CategorifiedQuantumGroup.dotAt k R [pos j] (pos i) []) :=
  fromCyclic_upward C (Relation.dotSlideLeft x hij)
    (by simp [fromCyclic_dotAt, fromCyclic_slice, fromImage, qA, dotAt])

lemma fromCyclic_dotSlideRight (x : X) {i j : I} (hij : i ≠ j) :
    fromAr C x [pos i, pos j] (CategorifiedQuantumGroup.dotAt k R [pos i] (pos j) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) []) =
      fromAr C x [pos i, pos j] ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) [] *
        CategorifiedQuantumGroup.dotAt k R [] (pos j) [pos i]) :=
  fromCyclic_upward C (Relation.dotSlideRight x hij)
    (by simp [fromCyclic_dotAt, fromCyclic_slice, fromImage, qA, dotAt])

lemma fromCyclic_crossSquare (x : X) (i j : I) :
    fromAr C x [pos i, pos j] ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp j i) []) =
      fromAr C x [pos i, pos j] (KLR.evalPair (P.Q i j)
        (CategorifiedQuantumGroup.dotAt k R [] (pos i) [pos j])
        (CategorifiedQuantumGroup.dotAt k R [pos i] (pos j) [])) :=
  fromCyclic_upward C (Relation.crossSquare x i j)
    (by simp [fromCyclic_dotAt, fromCyclic_slice, fromImage, qA, dotAt])

lemma fromCyclic_braid (x : X) (i j l : I) (h : i = l → i = j) :
    fromAr C x [pos i, pos j, pos l]
        ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) [pos l] *
          (CategorifiedQuantumGroup.quiver R).slice k [pos j] (.crossUp i l) [] *
          (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp j l) [pos i]) =
      fromAr C x [pos i, pos j, pos l]
        ((CategorifiedQuantumGroup.quiver R).slice k [pos i] (.crossUp j l) [] *
          (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i l) [pos j] *
          (CategorifiedQuantumGroup.quiver R).slice k [pos l] (.crossUp i j) []) :=
  fromCyclic_upward C (Relation.braid x i j l h)
    (by simp [fromCyclic_slice, fromImage, qA, whisker_slice])

lemma fromCyclic_braidDifference (x : X) {i j : I} (h : i ≠ j) :
    fromAr C x [pos i, pos j, pos i]
        ((CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) [pos i] *
            (CategorifiedQuantumGroup.quiver R).slice k [pos j] (.crossUp i i) [] *
            (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp j i) [pos i] -
          (CategorifiedQuantumGroup.quiver R).slice k [pos i] (.crossUp j i) [] *
            (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i i) [pos j] *
            (CategorifiedQuantumGroup.quiver R).slice k [pos i] (.crossUp i j) []) =
      fromAr C x [pos i, pos j, pos i] (KLR.dividedDiff (P.Q i j)
        (CategorifiedQuantumGroup.dotAt k R [] (pos i) [pos j, pos i])
        (CategorifiedQuantumGroup.dotAt k R [pos i] (pos j) [pos i])
        (CategorifiedQuantumGroup.dotAt k R [pos i, pos j] (pos i) [])) :=
  fromCyclic_upward C (Relation.braidDifference x h)
    (by simp [fromCyclic_dotAt, fromCyclic_slice, fromImage, qA, dotAt, whisker_slice])

/-! ### Bubbles -/

lemma fromCyclic_clockwiseCircle (x : X) (i : I) (m : ℕ) :
    fromCyclicDiagrams C x (clockwiseCircle k R i m) = cwDiagram C i x m := by
  simp [clockwiseCircle, cwDiagram, fromCyclic_slice, fromImage, qA, whisker_slice]

lemma fromCyclic_counterclockwiseCircle (x : X) (i : I) (m : ℕ) :
    fromCyclicDiagrams C x (counterclockwiseCircle k R i m) = ccwDiagram C i x m := by
  simp [counterclockwiseCircle, ccwDiagram, fromCyclic_slice, fromImage, qA, whisker_slice]

lemma fromCyclic_fakeClockwise (x : X) (i : I) (j : ℕ) :
    fromCyclicDiagrams C x (fakeScaledClockwiseBubble C i x j) = fcwDiagram C i x j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j <;> rw [fakeScaledClockwiseBubble, fcwDiagram, map_smul]
    · rw [map_one]
    · rw [map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by
        rw [map_mul, ih l l.2, fromCyclic_counterclockwiseCircle])

lemma fromCyclic_fakeCounterclockwise (x : X) (i : I) (j : ℕ) :
    fromCyclicDiagrams C x (fakeScaledCounterclockwiseBubble C i x j) = fccwDiagram C i x j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j <;> rw [fakeScaledCounterclockwiseBubble, fccwDiagram, map_smul]
    · rw [map_one]
    · rw [map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by
        rw [map_mul, ih l l.2, fromCyclic_clockwiseCircle])

lemma fromAr_clockwiseCircle (x : X) (i : I) (m : ℕ) :
    fromAr C x [] (clockwiseCircle k R i m) = cwA C x [] i [] m := by
  rw [fromAr, LinearMap.comp_apply, AlgHom.toLinearMap_apply, fromCyclic_clockwiseCircle, cwA,
    RootDatum.seqWeight_nil, add_zero]

lemma fromAr_counterclockwiseCircle (x : X) (i : I) (m : ℕ) :
    fromAr C x [] (counterclockwiseCircle k R i m) = ccwA C x [] i [] m := by
  rw [fromAr, LinearMap.comp_apply, AlgHom.toLinearMap_apply, fromCyclic_counterclockwiseCircle,
    ccwA, RootDatum.seqWeight_nil, add_zero]

lemma fromAr_smul_one (x : X) (c : k) :
    fromAr C x [] (c • (1 : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k)) =
      c • e R P x [] := by
  rw [map_smul, fromAr_apply, map_one, map_one, mul_one]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma height_nil_pos {x : X} {i : I} (h : 1 ≤ R.coroot i x) : 0 < height R x i [] := by
  simp only [height_nil]
  omega

lemma fromCyclic_clockwiseNegative (x : X) (i : I) (m : ℕ) (h : (m : ℤ) < R.coroot i x - 1) :
    fromAr C x [] (clockwiseCircle k R i m) = fromAr C x [] 0 := by
  rw [fromAr_clockwiseCircle, cwA_of_lt C (height_nil_pos (by omega))
    (by rw [height_nil]; omega), if_neg (by rw [height_nil]; omega), map_zero]

lemma fromCyclic_counterclockwiseNegative (x : X) (i : I) (m : ℕ)
    (h : (m : ℤ) < -R.coroot i x - 1) :
    fromAr C x [] (counterclockwiseCircle k R i m) = fromAr C x [] 0 := by
  rw [fromAr_counterclockwiseCircle, ccwA_of_lt C (by rw [height_nil]; omega)
    (by rw [height_nil]; omega), if_neg (by rw [height_nil]; omega), map_zero]

lemma fromCyclic_clockwiseDegreeZero (x : X) (i : I) (h : 1 ≤ R.coroot i x) :
    fromAr C x [] (clockwiseCircle k R i (R.coroot i x - 1).toNat) =
      fromAr C x [] ((C.c x i : k) • 1) := by
  rw [fromAr_clockwiseCircle, fromAr_smul_one, cwA_of_lt C (height_nil_pos h)
    (by rw [height_nil]; omega), if_pos (by rw [height_nil]; omega)]
  simp [cc]

lemma fromCyclic_counterclockwiseDegreeZero (x : X) (i : I) (h : R.coroot i x ≤ -1) :
    fromAr C x [] (counterclockwiseCircle k R i (-R.coroot i x - 1).toNat) =
      fromAr C x [] (((C.c x i)⁻¹ : kˣ).1 • 1) := by
  rw [fromAr_counterclockwiseCircle, fromAr_smul_one, ccwA_of_lt C (by rw [height_nil]; omega)
    (by rw [height_nil]; omega), if_pos (by rw [height_nil]; omega)]
  simp [cc]

/-! ### Composites -/

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma fakeClockwise_mem (i : I) (x : X) (j : ℕ) :
    fakeScaledClockwiseBubble C i x j ∈
      (CategorifiedQuantumGroup.quiver R).diagrams k [] [] := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j <;> rw [fakeScaledClockwiseBubble] <;> refine Submodule.smul_mem _ _ ?_
    · exact one_mem_diagrams _
    · exact Submodule.sum_mem _ fun l _ =>
        mul_mem_diagrams (ih l l.2) (counterclockwiseCircle_mem_diagrams i _)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma fakeCounterclockwise_mem (i : I) (x : X) (j : ℕ) :
    fakeScaledCounterclockwiseBubble C i x j ∈
      (CategorifiedQuantumGroup.quiver R).diagrams k [] [] := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j <;> rw [fakeScaledCounterclockwiseBubble] <;> refine Submodule.smul_mem _ _ ?_
    · exact one_mem_diagrams _
    · exact Submodule.sum_mem _ fun l _ =>
        mul_mem_diagrams (ih l l.2) (clockwiseCircle_mem_diagrams i _)

lemma fromAr_mul {x : X} {s t : SignedSequence I}
    {a : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    (ha : a ∈ (CategorifiedQuantumGroup.quiver R).diagrams k s t)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x s (a * b) = fromAr C x s a * fromAr C x t b := by
  show ar x s (fromCyclicDiagrams C x (a * b)) = _
  rw [map_mul]
  exact ar_mul ((fromCyclic C).onDiagrams_mem ha) _

lemma fromAr_whisker (x : X) (u s v : SignedSequence I)
    (a : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x (u ++ s ++ v) ((CategorifiedQuantumGroup.quiver R).whisker k u v a) =
      loc R P x u v s (fromCyclicDiagrams C (x + R.seqWeight v) a) := by
  show ar x (u ++ s ++ v) (fromCyclicDiagrams C x _) = _
  rw [show fromCyclicDiagrams C x _ = _ from (fromCyclic C).onDiagrams_whisker x u v a]
  have h := loc_whisker (R := R) (P := P) (lam := x) [] [] u v s
    (fromCyclicDiagrams C (x + R.seqWeight v) a)
  simp only [List.nil_append, List.append_nil] at h
  exact h

/-- The first factor of a composite is a generator between two paths. -/
lemma fromAr_slice_mul {x : X} {w : SignedSequence I} (l : SignedSequence I)
    (g : CategorifiedQuantumGroup.Generator I) (r : SignedSequence I)
    (hw : w = l ++ g.source ++ r)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w ((CategorifiedQuantumGroup.quiver R).slice k l g r * b) =
      loc R P x l r g.source (fromImage C (x + R.seqWeight r) g) *
        fromAr C x (l ++ g.target ++ r) b := by
  subst hw
  rw [fromAr_mul C (t := l ++ g.target ++ r) (slice_mem_diagrams_of_eq _ _ _ rfl rfl)]
  refine congrArg (· * _) ?_
  show ar x _ (fromCyclicDiagrams C x _) = _
  rw [fromCyclic_slice]
  have h := loc_whisker (R := R) (P := P) (lam := x) [] [] l r g.source
    (fromImage C (x + R.seqWeight r) g)
  simp only [List.nil_append, List.append_nil] at h
  exact h

lemma fromAr_one (x : X) (s : SignedSequence I) : fromAr C x s 1 = e R P x s := by
  rw [fromAr_apply, map_one, map_one, mul_one]

lemma fromImage_dot (x : X) (i : I) (l r : SignedSequence I) :
    loc R P x l r [pos i] (fromImage C (x + R.seqWeight r) (.dot (pos i))) = xA R P x l i r := by
  simp only [fromImage]
  exact loc_slice l r (TwoKacMoody.Generator.dot i)

lemma fromAr_crossUp_mul {x : X} {w : SignedSequence I} (l : SignedSequence I) (i j : I)
    (r : SignedSequence I) (hw : w = l ++ pos i :: pos j :: r)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w ((CategorifiedQuantumGroup.quiver R).slice k l (.crossUp i j) r * b) =
      tauA R P x l i j r * fromAr C x (l ++ pos j :: pos i :: r) b := by
  rw [fromAr_slice_mul C l _ r (by simp [hw, CategorifiedQuantumGroup.Generator.source])]
  simp only [fromImage, CategorifiedQuantumGroup.Generator.target, List.append_assoc,
    List.cons_append, List.nil_append]
  exact congrArg (· * _) (loc_slice l r (TwoKacMoody.Generator.cross i j))

lemma fromAr_unit_mul {x : X} {w : SignedSequence I} (l : SignedSequence I) (i : I)
    (r : SignedSequence I) (hw : w = l ++ r)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w ((CategorifiedQuantumGroup.quiver R).slice k l (.cup (neg i)) r * b) =
      etaA R P x l i r * fromAr C x (l ++ neg i :: pos i :: r) b := by
  rw [fromAr_slice_mul C l _ r (by simp [hw, CategorifiedQuantumGroup.Generator.source])]
  simp only [fromImage, CategorifiedQuantumGroup.Generator.target, SignedIndex.swap,
    List.append_assoc, List.cons_append, List.nil_append]
  exact congrArg (· * _) (loc_slice l r (TwoKacMoody.Generator.unit i))

lemma fromAr_counit_mul {x : X} {w : SignedSequence I} (l : SignedSequence I) (i : I)
    (r : SignedSequence I) (hw : w = l ++ pos i :: neg i :: r)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w ((CategorifiedQuantumGroup.quiver R).slice k l (.cap (pos i)) r * b) =
      epsA R P x l i r * fromAr C x (l ++ r) b := by
  rw [fromAr_slice_mul C l _ r
    (by simp [hw, CategorifiedQuantumGroup.Generator.source, SignedIndex.swap])]
  simp only [fromImage, CategorifiedQuantumGroup.Generator.target, List.append_nil]
  exact congrArg (· * _) (loc_slice l r (TwoKacMoody.Generator.counit i))

lemma fromAr_cupL_mul {x : X} {w : SignedSequence I} (l : SignedSequence I) (i : I)
    (r : SignedSequence I) (hw : w = l ++ r)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w ((CategorifiedQuantumGroup.quiver R).slice k l (.cup (pos i)) r * b) =
      cupLA C x l i r * fromAr C x (l ++ pos i :: neg i :: r) b := by
  rw [fromAr_slice_mul C l _ r (by simp [hw, CategorifiedQuantumGroup.Generator.source])]
  simp only [fromImage, CategorifiedQuantumGroup.Generator.target, SignedIndex.swap,
    List.append_assoc, List.cons_append, List.nil_append]
  rfl

lemma fromAr_capL_mul {x : X} {w : SignedSequence I} (l : SignedSequence I) (i : I)
    (r : SignedSequence I) (hw : w = l ++ neg i :: pos i :: r)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w ((CategorifiedQuantumGroup.quiver R).slice k l (.cap (neg i)) r * b) =
      capLA C x l i r * fromAr C x (l ++ r) b := by
  rw [fromAr_slice_mul C l _ r
    (by simp [hw, CategorifiedQuantumGroup.Generator.source, SignedIndex.swap])]
  simp only [fromImage, CategorifiedQuantumGroup.Generator.target, List.append_nil]
  rfl

/-- The first factor of a composite is a power of a dot. -/
lemma fromAr_dot_pow_mul {x : X} {w : SignedSequence I} (l : SignedSequence I) (i : I)
    (r : SignedSequence I) (hw : w = l ++ pos i :: r) (m : ℕ)
    (b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k) :
    fromAr C x w (CategorifiedQuantumGroup.dotAt k R l (pos i) r ^ m * b) =
      xA R P x l i r ^ m * fromAr C x w b := by
  subst hw
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, CategorifiedQuantumGroup.dotAt,
      fromAr_slice_mul C l (.dot (pos i)) r
        (by simp [CategorifiedQuantumGroup.Generator.source])]
    simp only [CategorifiedQuantumGroup.Generator.source, CategorifiedQuantumGroup.Generator.target,
      fromImage_dot, List.append_assoc, List.cons_append, List.nil_append]
    rw [CategorifiedQuantumGroup.dotAt] at ih
    rw [ih, pow_succ', mul_assoc]

/-! ### Curls -/

/-- The right curl is the sum of the fake clockwise bubbles with dots. -/
lemma cupL_mul_tau_mul_eps_eq_sum (x : X) (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    cupLA C x (u ++ [pos i]) i v *
        (tauA R P x u i i (neg i :: v) * epsA R P x (u ++ [pos i]) i v) =
      -∑ f ∈ Finset.range (1 - height R x i v).toNat,
        xA R P x u i v ^ f * fcwA C x (u ++ [pos i]) i v ((-height R x i v).toNat - f) := by
  rw [← sigma_mul_eps, ← mul_assoc, cupL_mul_sigma, arrows_neg_mul, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  have hd : SemiconjBy (epsA R P x u i (pos i :: v)) (xA R P x u i v)
      (xA R P x (u ++ [pos i] ++ [neg i]) i v) := by
    have h := el_swap_symm' (R := R) (P := P) (lam := x) (g := .counit i) (h := .dot i) (u := u)
      (v := v) (l := u ++ [pos i] ++ [neg i]) (r := pos i :: v) []
      (by simp [TwoKacMoody.Generator.source]) (by simp [TwoKacMoody.Generator.target])
    simp only [TwoKacMoody.Generator.source, TwoKacMoody.Generator.target, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil] at h
    simpa [SemiconjBy, List.append_assoc] using h.symm
  have hc : Commute (fcwA C x (u ++ [pos i]) i v ((-height R x i v).toNat - f))
      (xA R P x u i v) := by
    have h := el_mul_loc (R := R) (P := P) (lam := x) (g := .dot i) (u := u) (v := v) (r := v)
      (l := u ++ [pos i]) (x := []) (y := []) [] rfl (by simp [TwoKacMoody.Generator.target])
      (fcwDiagram_mem C i (x + R.seqWeight v) ((-height R x i v).toNat - f))
    simpa [fcwA, Commute, SemiconjBy, TwoKacMoody.Generator.source] using h.symm
  rw [mul_assoc, mul_assoc, ← (hd.pow_right f).eq, ← mul_assoc (etaA R P x _ i v), zigzag_pos,
    ← mul_assoc, show u ++ pos i :: v = u ++ [pos i] ++ v by simp, fcwA_mul_e,
    (hc.pow_right f).eq]

/-- The left curl is the sum of the fake counterclockwise bubbles with dots. -/
lemma eta_mul_tau_mul_capL_eq_sum (x : X) (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    etaA R P x u i (pos i :: v) *
        (tauA R P x (u ++ [neg i]) i i v * capLA C x u i (pos i :: v)) =
      ∑ f ∈ Finset.range (height R x i (pos i :: v) + 1).toNat,
        xA R P x u i v ^ f *
          fccwA C x u i (pos i :: v) ((height R x i (pos i :: v)).toNat - f) := by
  rw [← mul_assoc, ← eta_mul_sigma, mul_assoc, sigma_mul_capL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hd : SemiconjBy (etaA R P x (u ++ [pos i]) i v)
      (xA R P x u i (neg i :: pos i :: v)) (xA R P x u i v) := by
    have h := el_swap' (R := R) (P := P) (lam := x) (g := .dot i) (h := .unit i) (u := u)
      (v := v) (r := v) (l := u ++ [pos i]) [] rfl (by simp [TwoKacMoody.Generator.target])
    simpa [SemiconjBy, TwoKacMoody.Generator.source, TwoKacMoody.Generator.target] using h.symm
  rw [mul_assoc (xA R P x u i _ ^ f), ← mul_assoc, (hd.pow_right f).eq, mul_assoc,
    ← mul_assoc (etaA R P x _ i v), zigzag_pos]
  exact congrArg _ (e_mul_loc (by simp) _)

lemma fromCyclic_curlRight (x : X) (i : I) :
    fromAr C x [pos i] ((CategorifiedQuantumGroup.quiver R).slice k [pos i] (.cup (pos i)) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i i) [neg i] *
        (CategorifiedQuantumGroup.quiver R).slice k [pos i] (.cap (pos i)) []) =
      fromAr C x [pos i] (-∑ f ∈ Finset.range (1 - R.coroot i x).toNat,
        CategorifiedQuantumGroup.dotAt k R [] (pos i) [] ^ f *
          (CategorifiedQuantumGroup.quiver R).whisker k [pos i] []
            (scaledClockwiseBubble C i x ((-R.coroot i x).toNat - f))) := by
  have h := cupL_mul_tau_mul_eps_eq_sum C x [] i []
  simp only [height_nil, List.nil_append] at h
  rw [mul_assoc, fromAr_cupL_mul C (w := [pos i]) [pos i] i [] rfl]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_crossUp_mul C (w := [pos i, pos i, neg i]) [] i i [neg i] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [pos i] (.cap (pos i)) []),
]
  simp only [List.nil_append]
  rw [fromAr_counit_mul C (w := [pos i, pos i, neg i]) [pos i] i [] rfl, fromAr_one,
    el_mul_e (by simp [TwoKacMoody.Generator.target]), map_neg, map_sum]
  refine Eq.trans h (congrArg _ (Finset.sum_congr rfl fun f hf => ?_))
  rw [Finset.mem_range] at hf
  rw [fromAr_dot_pow_mul C (w := [pos i]) [] i [] rfl, scaledClockwiseBubble, if_neg (by omega)]
  refine congrArg (_ * ·) ?_
  have hb := fromAr_whisker C x [pos i] [] []
    (fakeScaledClockwiseBubble C i x ((-R.coroot i x).toNat - f))
  simp only [List.append_nil, RootDatum.seqWeight_nil, add_zero, fromCyclic_fakeClockwise] at hb
  rw [hb, fcwA, RootDatum.seqWeight_nil, add_zero]

lemma fromCyclic_curlLeft (x : X) (i : I) :
    fromAr C x [pos i] ((CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg i)) [pos i] *
        (CategorifiedQuantumGroup.quiver R).slice k [neg i] (.crossUp i i) [] *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [pos i]) =
      fromAr C x [pos i] (∑ f ∈ Finset.range (R.coroot i (x + R.root i) + 1).toNat,
        CategorifiedQuantumGroup.dotAt k R [] (pos i) [] ^ f *
          (CategorifiedQuantumGroup.quiver R).whisker k [] [pos i]
            (scaledCounterclockwiseBubble C i (x + R.root i)
              ((R.coroot i (x + R.root i)).toNat - f))) := by
  have hw : x + R.root i = x + R.seqWeight [pos i] := by
    simp [RootDatum.seqWeight]
  have h := eta_mul_tau_mul_capL_eq_sum C x [] i []
  simp only [height, List.nil_append] at h
  rw [hw, mul_assoc, fromAr_unit_mul C (w := [pos i]) [] i [pos i] rfl]
  simp only [List.nil_append]
  rw [fromAr_crossUp_mul C (w := [neg i, pos i, pos i]) [neg i] i i [] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [pos i]),
]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_capL_mul C (w := [neg i, pos i, pos i]) [] i [pos i] rfl, fromAr_one,
    capL_mul_e C (by simp), map_sum]
  refine Eq.trans h (Finset.sum_congr rfl fun f hf => ?_)
  rw [Finset.mem_range] at hf
  rw [fromAr_dot_pow_mul C (w := [pos i]) [] i [] rfl, scaledCounterclockwiseBubble,
    if_neg (by omega)]
  refine congrArg (_ * ·) ?_
  have hb := fromAr_whisker C x [] [] [pos i] (fakeScaledCounterclockwiseBubble C i
    (x + R.seqWeight [pos i]) ((R.coroot i (x + R.seqWeight [pos i])).toNat - f))
  simp only [List.nil_append, fromCyclic_fakeCounterclockwise] at hb
  rw [hb, fccwA]

/-! ### Inversion of the sideways crossings -/

lemma fromAr_crossEF (x : X) (i j : I) :
    fromAr C x [pos i, neg j] (crossEF k R i j) = sigmaA R P x [] i j [] := by
  rw [crossEF, mul_assoc, fromAr_unit_mul C (w := [pos i, neg j]) [] j [pos i, neg j] rfl]
  simp only [List.nil_append]
  rw [fromAr_crossUp_mul C (w := [neg j, pos j, pos i, neg j]) [neg j] j i [neg j] rfl,
    ← mul_one ((CategorifiedQuantumGroup.quiver R).slice k [neg j, pos i] (.cap (pos j)) []),
]
  simp only [List.cons_append, List.nil_append]
  rw [fromAr_counit_mul C (w := [neg j, pos i, pos j, neg j]) [neg j, pos i] j [] rfl, fromAr_one,
    el_mul_e (by simp [TwoKacMoody.Generator.target]), sigmaA, mul_assoc]
  rfl

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma crossEF_mem_diagrams (i j : I) :
    crossEF k R i j ∈
      (CategorifiedQuantumGroup.quiver R).diagrams k [pos i, neg j] [neg j, pos i] :=
  homogeneousDiagrams_le _ _ _ _ (CategorifiedQuantumGroup.crossEF_mem 0 i j)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma crossFE_mem_diagrams (i j : I) :
    crossFE k R i j ∈
      (CategorifiedQuantumGroup.quiver R).diagrams k [neg i, pos j] [pos j, neg i] :=
  homogeneousDiagrams_le _ _ _ _ (CategorifiedQuantumGroup.crossFE_mem 0 i j)

lemma fromCyclic_mixedEF (x : X) {i j : I} (hij : i ≠ j)
    (hFE : fromAr C x [neg j, pos i] (crossFE k R j i) = sigmaInvA R P x [] i j []) :
    fromAr C x [pos i, neg j] (crossEF k R i j * crossFE k R j i) =
      fromAr C x [pos i, neg j] 1 := by
  rw [fromAr_mul C (crossEF_mem_diagrams i j), fromAr_crossEF, hFE, fromAr_one,
    sigma_mul_inv [] hij []]
  rfl

lemma fromCyclic_mixedFE (x : X) {i j : I} (hij : i ≠ j)
    (hFE : fromAr C x [neg i, pos j] (crossFE k R i j) = sigmaInvA R P x [] j i []) :
    fromAr C x [neg i, pos j] (crossFE k R i j * crossEF k R j i) =
      fromAr C x [neg i, pos j] 1 := by
  rw [fromAr_mul C (crossFE_mem_diagrams i j), fromAr_crossEF, hFE, fromAr_one,
    inv_mul_sigma [] hij.symm []]
  rfl

lemma fromCyclic_decomposeEF (x : X) (i : I)
    (hFE : fromAr C x [neg i, pos i] (crossFE k R i i) = -sigmaInvA R P x [] i i []) :
    fromAr C x [pos i, neg i] 1 = fromAr C x [pos i, neg i]
      (-(crossEF k R i i * crossFE k R i i) +
        ∑ a ∈ Finset.range (R.coroot i x).toNat,
          ∑ b ∈ Finset.range ((R.coroot i x).toNat - a),
            CategorifiedQuantumGroup.dotAt k R [] (pos i) [neg i] ^ a *
              (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (pos i)) [] *
              scaledCounterclockwiseBubble C i x ((R.coroot i x).toNat - 1 - a - b) *
              (CategorifiedQuantumGroup.quiver R).slice k [] (.cup (pos i)) [] *
              CategorifiedQuantumGroup.dotAt k R [] (pos i) [neg i] ^ b) := by
  have h := rho_mul_inv (R := R) (P := P) (lam := x) [] i []
  rw [height_nil] at h
  rw [map_add, map_neg, fromAr_mul C (crossEF_mem_diagrams i i), fromAr_crossEF, hFE,
    arrows_mul_neg, neg_neg, fromAr_one, map_sum]
  refine h.symm.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_))
  rw [map_sum, cupInv_eq_sum C, height_nil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  simp only [mul_assoc]
  rw [fromAr_dot_pow_mul C (w := [pos i, neg i]) [] i [neg i] rfl,
    fromAr_counit_mul C (w := [pos i, neg i]) [] i [] rfl,
    scaledCounterclockwiseBubble, if_neg (by omega)]
  simp only [List.nil_append]
  rw [fromAr_mul C (fakeCounterclockwise_mem C i x _),
    fromAr_cupL_mul C (w := []) [] i [] rfl,
    ← mul_one (CategorifiedQuantumGroup.dotAt k R [] (pos i) [neg i] ^ b)]
  simp only [List.nil_append]
  rw [fromAr_dot_pow_mul C (w := [pos i, neg i]) [] i [neg i] rfl, fromAr_one,
    ← ((commute_e_xA (R := R) (P := P) (lam := x) (x := [pos i, neg i]) (u := [])
      (v := [neg i]) (i := i) rfl).pow_right b).eq, ← mul_assoc (cupLA C x [] i []),
    cupL_mul_e C (by simp)]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg (· * _) ?_))
  rw [fromAr, LinearMap.comp_apply, AlgHom.toLinearMap_apply, fromCyclic_fakeCounterclockwise,
    fccwA, RootDatum.seqWeight_nil, add_zero]

lemma fromCyclic_decomposeFE (x : X) (i : I)
    (hFE : fromAr C x [neg i, pos i] (crossFE k R i i) = -sigmaInvA R P x [] i i []) :
    fromAr C x [neg i, pos i] 1 = fromAr C x [neg i, pos i]
      (-(crossFE k R i i * crossEF k R i i) +
        ∑ a ∈ Finset.range (-R.coroot i x).toNat,
          ∑ b ∈ Finset.range ((-R.coroot i x).toNat - a),
            CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [] ^ a *
              (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [] *
              scaledClockwiseBubble C i x ((-R.coroot i x).toNat - 1 - a - b) *
              (CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg i)) [] *
              CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [] ^ b) := by
  have h := inv_mul_rho (R := R) (P := P) (lam := x) [] i []
  rw [height_nil] at h
  rw [map_add, map_neg, fromAr_mul C (crossFE_mem_diagrams i i), fromAr_crossEF, hFE,
    arrows_neg_mul, neg_neg, fromAr_one, sum_triangle_comm, map_sum]
  refine h.symm.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun b _ => ?_))
  rw [map_sum, capInv_eq_sum C, height_nil, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  simp only [mul_assoc]
  rw [fromAr_dot_pow_mul C (w := [neg i, pos i]) [neg i] i [] rfl,
    fromAr_capL_mul C (w := [neg i, pos i]) [] i [] rfl,
    scaledClockwiseBubble, if_neg (by omega)]
  simp only [List.nil_append]
  rw [fromAr_mul C (fakeClockwise_mem C i x _),
    fromAr_unit_mul C (w := []) [] i [] rfl,
    ← mul_one (CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [] ^ b)]
  simp only [List.nil_append]
  rw [fromAr_dot_pow_mul C (w := [neg i, pos i]) [neg i] i [] rfl, fromAr_one,
    ← ((commute_e_xA (R := R) (P := P) (lam := x) (x := [neg i, pos i]) (u := [neg i])
      (v := []) (i := i) rfl).pow_right b).eq,
    el_mul_e_mul (by simp [TwoKacMoody.Generator.target]),
    show (-R.coroot i x).toNat - 1 - a - b = (-R.coroot i x).toNat - 1 - b - a by omega]
  refine congrArg (_ * ·) (congrArg (_ * ·) (congrArg (· * _) ?_))
  rw [fromAr, LinearMap.comp_apply, AlgHom.toLinearMap_apply, fromCyclic_fakeClockwise,
    fcwA, RootDatum.seqWeight_nil, add_zero]

end TwoKacMoody.Brundan

end Canon

end
