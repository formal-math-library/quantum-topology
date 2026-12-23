import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Homogeneity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.GeneratorMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.CyclicCurls

/-!
# From the 2-Kac–Moody algebra to the cyclic categorified quantum group

The dot, the upward crossing, the unit and the counit go to the generators of the same name. The
decompositions of a pair of opposite strands in `U(g)` say what the entries of the inverse
comparison go to, and the dotted curls and the fake bubbles show that these are inverse.

## Main definitions

* `Canon.TwoKacMoody.Brundan.toCyclic`: the map on generators.

## Main statements

* `Canon.TwoKacMoody.Brundan.respects_toCyclic`: it respects the relations.
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k} (C : BubbleParameters R P)

/-- The scaled clockwise bubble of index `j` has degree `j (i · i)`. -/
lemma scaledClockwiseBubble_mem (i : I) (x : X) (j : ℕ) :
    scaledClockwiseBubble C i x j ∈
      (quiver R).homogeneousDiagrams k x [] [] (j * D.dot i i) := by
  unfold scaledClockwiseBubble
  split_ifs with h
  · convert clockwiseCircle_mem (k := k) (R := R) x i _ using 2
    rw [Int.toNat_of_nonneg h, D.dot_self]
    ring
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledClockwiseBubble] <;> refine Submodule.smul_mem _ _ ?_
      · simpa using one_mem_homogeneousDiagrams (k := k) (Q := quiver R) x []
      · rename_i j
        refine Submodule.sum_mem _ fun l _ => ?_
        have hl : (l : ℕ) < j + 1 := l.2
        refine mul_mem_homogeneousDiagrams (ih l hl (by omega))
          (counterclockwiseCircle_mem x i _) ?_
        rw [Int.toNat_of_nonneg (by omega), Nat.cast_sub hl.le, D.dot_self]
        push_cast
        ring

/-- The scaled counterclockwise bubble of index `j` has degree `j (i · i)`. -/
lemma scaledCounterclockwiseBubble_mem (i : I) (x : X) (j : ℕ) :
    scaledCounterclockwiseBubble C i x j ∈
      (quiver R).homogeneousDiagrams k x [] [] (j * D.dot i i) := by
  unfold scaledCounterclockwiseBubble
  split_ifs with h
  · convert counterclockwiseCircle_mem (k := k) (R := R) x i _ using 2
    rw [Int.toNat_of_nonneg h, D.dot_self]
    ring
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledCounterclockwiseBubble] <;> refine Submodule.smul_mem _ _ ?_
      · simpa using one_mem_homogeneousDiagrams (k := k) (Q := quiver R) x []
      · rename_i j
        refine Submodule.sum_mem _ fun l _ => ?_
        have hl : (l : ℕ) < j + 1 := l.2
        refine mul_mem_homogeneousDiagrams (ih l hl (by omega))
          (clockwiseCircle_mem x i _) ?_
        rw [Int.toNat_of_nonneg (by omega), Nat.cast_sub hl.le, D.dot_self]
        push_cast
        ring

end CategorifiedQuantumGroup

namespace TwoKacMoody.Brundan

open CategorifiedQuantumGroup SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} (C : BubbleParameters R P)

open scoped Classical in
/-- The image of a generator with the weight `x` to its right. -/
def cyclicImage (x : X) :
    TwoKacMoody.Generator I → (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k
  | .dot i => (CategorifiedQuantumGroup.quiver R).slice k [] (.dot (pos i)) []
  | .cross i j => (CategorifiedQuantumGroup.quiver R).slice k [] (.crossUp i j) []
  | .unit i => (CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg i)) []
  | .counit i => (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (pos i)) []
  | .crossInv i j => if i = j then -crossFE k R j i else crossFE k R j i
  | .cupInv i m => ∑ b ∈ Finset.range ((R.coroot i x).toNat - m),
      scaledCounterclockwiseBubble C i x ((R.coroot i x).toNat - 1 - m - b) *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cup (pos i)) [] *
        CategorifiedQuantumGroup.dotAt k R [] (pos i) [neg i] ^ b
  | .capInv i m => ∑ a ∈ Finset.range ((-R.coroot i x).toNat - m),
      CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [] ^ a *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (neg i)) [] *
        scaledClockwiseBubble C i x ((-R.coroot i x).toNat - 1 - m - a)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma cyclicImage_mem (x : X) (g : TwoKacMoody.Generator I) :
    cyclicImage C x g ∈ (CategorifiedQuantumGroup.quiver R).homogeneousDiagrams k x g.source
      g.target (TwoKacMoody.Generator.degree R x g) := by
  cases g with
  | dot i => exact slice_mem_homogeneous [] _ [] rfl rfl rfl
  | cross i j => exact slice_mem_homogeneous [] _ [] rfl rfl rfl
  | unit i =>
    exact slice_mem_homogeneous [] (.cup (neg i)) [] rfl rfl (by
      simp [CategorifiedQuantumGroup.Generator.degree, TwoKacMoody.Generator.degree,
        SignedIndex.sign, SignedIndex.index])
  | counit i =>
    exact slice_mem_homogeneous [] (.cap (pos i)) [] rfl rfl (by
      simp [CategorifiedQuantumGroup.Generator.degree, TwoKacMoody.Generator.degree,
        SignedIndex.sign, SignedIndex.index])
  | crossInv i j =>
    have h : crossFE k R j i ∈ (CategorifiedQuantumGroup.quiver R).homogeneousDiagrams k x
        [neg j, pos i] [pos i, neg j] 0 := by
      convert crossFE_mem (k := k) (R := R) x j i using 2
      rw [D.dot_comm i j]
      simp [CartanDatum.dot]
    rcases eq_or_ne i j with rfl | hij
    · simpa [cyclicImage, TwoKacMoody.Generator.degree, TwoKacMoody.Generator.source,
        TwoKacMoody.Generator.target] using neg_mem h
    · simpa [cyclicImage, hij, TwoKacMoody.Generator.degree, TwoKacMoody.Generator.source,
        TwoKacMoody.Generator.target] using h
  | cupInv i m =>
    refine Submodule.sum_mem _ fun b hb => ?_
    have hb' : b < (R.coroot i x).toNat - m := Finset.mem_range.1 hb
    refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (scaledCounterclockwiseBubble_mem C i x _)
      (slice_mem_homogeneous [] (.cup (pos i)) [] rfl rfl rfl) rfl)
      (CategorifiedQuantumGroup.pow_mem_homogeneousDiagrams
        (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) b) ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Int.toNat_of_nonneg (by omega)]
    simp [CategorifiedQuantumGroup.Generator.degree, TwoKacMoody.Generator.degree,
      SignedIndex.sign, SignedIndex.index]
    ring
  | capInv i m =>
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha' : a < (-R.coroot i x).toNat - m := Finset.mem_range.1 ha
    refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (CategorifiedQuantumGroup.pow_mem_homogeneousDiagrams
        (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) a)
      (slice_mem_homogeneous [] (.cap (neg i)) [] rfl rfl rfl) rfl)
      (scaledClockwiseBubble_mem C i x _) ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Int.toNat_of_nonneg (by omega)]
    simp [CategorifiedQuantumGroup.Generator.degree, TwoKacMoody.Generator.degree,
      SignedIndex.sign, SignedIndex.index]
    ring

/-- The map from Rouquier's graded algebra `A` to `U(g)` on generators. -/
def toCyclic : GeneratorMap
    (TwoKacMoody.presentation R.toGeneralized (TwoKacMoody.Generator.degree R) P.Q)
    (cyclicPresentation C) where
  pathWeight_eq x := R.toGeneralized_seqWeight x
  map := cyclicImage C
  map_mem := cyclicImage_mem C

lemma toGeneralized_coroot (i : I) : R.toGeneralized.coroot i = R.coroot i := rfl

/-- The map on combinations of diagrams. -/
def toCyclicDiagrams (x : X) :
    (TwoKacMoody.quiver R.toGeneralized (TwoKacMoody.Generator.degree R)).DiagramAlgebra k →ₐ[k]
      (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k :=
  (toCyclic C).onDiagrams x

lemma toCyclic_slice (x : X) (l : SignedSequence I) (g : TwoKacMoody.Generator I)
    (r : SignedSequence I) :
    toCyclicDiagrams C x
        ((TwoKacMoody.quiver R.toGeneralized (TwoKacMoody.Generator.degree R)).slice k l g r) =
      (CategorifiedQuantumGroup.quiver R).whisker k l r
        (cyclicImage C (x + R.seqWeight r) g) := by
  rw [← R.toGeneralized_seqWeight r]
  exact (toCyclic C).onDiagrams_slice x l g r

lemma toCyclic_dot (x : X) (l : SignedSequence I) (i : I) (r : SignedSequence I) :
    toCyclicDiagrams C x
        (TwoKacMoody.dotAt k R.toGeneralized (TwoKacMoody.Generator.degree R) l i r) =
      CategorifiedQuantumGroup.dotAt k R l (pos i) r := by
  rw [TwoKacMoody.dotAt, toCyclic_slice]
  simp [cyclicImage, whisker_slice, CategorifiedQuantumGroup.dotAt]

lemma toCyclic_sigma (x : X) (i j : I) :
    toCyclicDiagrams C x
        (TwoKacMoody.sigma k R.toGeneralized (TwoKacMoody.Generator.degree R) i j) =
      crossEF k R i j := by
  rw [TwoKacMoody.sigma, map_mul, map_mul, toCyclic_slice, toCyclic_slice, toCyclic_slice]
  simp [cyclicImage, whisker_slice, crossEF]

lemma toCyclic_dottedCounit (x : X) (i : I) (m : ℕ) :
    toCyclicDiagrams C x
        (TwoKacMoody.dottedCounit k R.toGeneralized (TwoKacMoody.Generator.degree R) i m) =
      CategorifiedQuantumGroup.dotAt k R [] (pos i) [neg i] ^ m *
        (CategorifiedQuantumGroup.quiver R).slice k [] (.cap (pos i)) [] := by
  rw [TwoKacMoody.dottedCounit, map_mul, map_pow, toCyclic_dot, toCyclic_slice]
  simp [cyclicImage]

lemma toCyclic_dottedUnit (x : X) (i : I) (m : ℕ) :
    toCyclicDiagrams C x
        (TwoKacMoody.dottedUnit k R.toGeneralized (TwoKacMoody.Generator.degree R) i m) =
      (CategorifiedQuantumGroup.quiver R).slice k [] (.cup (neg i)) [] *
        CategorifiedQuantumGroup.dotAt k R [neg i] (pos i) [] ^ m := by
  rw [TwoKacMoody.dottedUnit, map_mul, map_pow, toCyclic_dot, toCyclic_slice]
  simp [cyclicImage]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- An equation of `U(g)` gives a relation. -/
lemma mem_relations_of_eq_zero {x : X} {s t : SignedSequence I}
    {a : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    (ha : a ∈ (CategorifiedQuantumGroup.quiver R).diagrams k s t)
    (h : idU C x s * toU C x a = 0) : a ∈ (cyclicPresentation C).relations x s t := by
  refine arrow_eq_zero_iff.1 (((idArrow_mul_toArrows (S := cyclicPresentation C) ha)).symm.trans h)

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- A relation of `U(g)` as a member of the space of relations. -/
lemma sub_mem_relations {x : X} {s t : SignedSequence I}
    {a b : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    (h : CyclicRelation C x s t a b) : a - b ∈ (cyclicPresentation C).relations x s t :=
  Congr.of_relation h.relation

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma idU_mul_toU_crossFE (x : X) (i : I) :
    idU C x [neg i, pos i] * toU C x (crossFE k R i i) =
      sl C x [neg i, pos i] (.cup (pos i)) [] * sl C x [neg i] (.crossUp i i) [neg i] *
        sl C x [] (.cap (neg i)) [pos i, neg i] := by
  simp only [crossFE, map_mul, toU_slice]
  have e : idU C x [neg i, pos i] * sl C x [neg i, pos i] (.cup (pos i)) [] =
      sl C x [neg i, pos i] (.cup (pos i)) [] := idU_mul_sl C _ _ _ rfl
  rw [← mul_assoc, ← mul_assoc, e]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
lemma idU_mul_toU_crossEF (x : X) (i : I) :
    idU C x [pos i, neg i] * toU C x (crossEF k R i i) =
      sl C x [] (.cup (neg i)) [pos i, neg i] * sl C x [neg i] (.crossUp i i) [neg i] *
        sl C x [neg i, pos i] (.cap (pos i)) [] := by
  simp only [crossEF, map_mul, toU_slice]
  have e : idU C x [pos i, neg i] * sl C x [] (.cup (neg i)) [pos i, neg i] =
      sl C x [] (.cup (neg i)) [pos i, neg i] := idU_mul_sl C _ _ _ rfl
  rw [← mul_assoc, ← mul_assoc, e]

lemma mul_neg_of_mul_eq_zero {A : Type*} [Ring A] {a b : A} (h : a * b = 0) : a * -b = 0 := by
  rw [mul_neg, h, neg_zero]

/-- The triangle `a + b < N` may be summed in either order. -/
lemma sum_triangle_comm {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a), f a b =
      ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range (N - b), f a b :=
  Finset.sum_comm' fun a b => by simp only [Finset.mem_range]; omega

/-- Every relation of `A` holds in `U(g)`. -/
theorem respects_toCyclic : (toCyclic C).Respects := by
  intro x s t r h
  have hd : toCyclicDiagrams C x r ∈ (CategorifiedQuantumGroup.quiver R).diagrams k s t :=
    (toCyclic C).onDiagrams_mem (lam := x) h.mem_diagrams
  show toCyclicDiagrams C x r ∈ (cyclicPresentation C).relations x s t
  cases h with
  | zigzagPos i =>
    have e := sub_mem_relations C (CyclicRelation.zigzagRight x (pos i))
    simpa [toCyclic_slice, cyclicImage, whisker_slice] using e
  | zigzagNeg i =>
    have e := sub_mem_relations C (CyclicRelation.zigzagLeft x (neg i))
    simpa [toCyclic_slice, cyclicImage, whisker_slice] using e
  | nilHeckeLeft i =>
    have e := sub_mem_relations C (CyclicRelation.nilHeckeLeft x i)
    simpa [toCyclic_dot, toCyclic_slice, cyclicImage, whisker_slice] using e
  | nilHeckeRight i =>
    have e := sub_mem_relations C (CyclicRelation.nilHeckeRight x i)
    simpa [toCyclic_dot, toCyclic_slice, cyclicImage, whisker_slice] using e
  | dotSlideLeft hij =>
    have e := sub_mem_relations C (CyclicRelation.dotSlideLeft x hij)
    simpa [toCyclic_dot, toCyclic_slice, cyclicImage, whisker_slice] using e
  | dotSlideRight hij =>
    have e := sub_mem_relations C (CyclicRelation.dotSlideRight x hij)
    simpa [toCyclic_dot, toCyclic_slice, cyclicImage, whisker_slice] using e
  | crossSquare i j =>
    have e := sub_mem_relations C (CyclicRelation.crossSquare x i j)
    simpa [toCyclic_dot, toCyclic_slice, cyclicImage, whisker_slice] using e
  | braid i j l hil =>
    have e := sub_mem_relations C (CyclicRelation.braid x i j l hil)
    simpa [toCyclic_slice, cyclicImage, whisker_slice] using e
  | braidDifference hij =>
    have e := sub_mem_relations C (CyclicRelation.braidDifference x hij)
    simpa [toCyclic_dot, toCyclic_slice, cyclicImage, whisker_slice] using e
  | sigmaInv hij =>
    have e := sub_mem_relations C (CyclicRelation.mixedEF x hij)
    simpa [toCyclic_sigma, toCyclic_slice, cyclicImage, hij] using e
  | invSigma hij =>
    have e := sub_mem_relations C (CyclicRelation.mixedFE x (Ne.symm hij))
    simpa [toCyclic_sigma, toCyclic_slice, cyclicImage, hij] using e
  | rhoInv i =>
    have e := neg_mem (sub_mem_relations C (CyclicRelation.decomposeEF x i))
    rw [neg_sub] at e
    simpa [toCyclic_sigma, toCyclic_dottedCounit, toCyclic_slice, cyclicImage, Finset.mul_sum,
      toGeneralized_coroot, mul_assoc] using e
  | invRho i =>
    have e := neg_mem (sub_mem_relations C (CyclicRelation.decomposeFE x i))
    rw [neg_sub, sum_triangle_comm] at e
    have hsw : ∀ a b : ℕ, (-R.coroot i x).toNat - 1 - b - a =
        (-R.coroot i x).toNat - 1 - a - b := fun a b => by omega
    simpa [toCyclic_sigma, toCyclic_dottedUnit, toCyclic_slice, cyclicImage, Finset.sum_mul,
      toGeneralized_coroot, mul_assoc, hsw] using e
  | crossInvDottedCounit i m hm =>
    refine mem_relations_of_eq_zero C hd ?_
    rw [map_mul, toCyclic_slice, toCyclic_dottedCounit]
    simp only [cyclicImage, if_pos, whisker_nil_nil, map_mul, map_neg, map_pow, neg_mul,
      CategorifiedQuantumGroup.dotAt, toU_slice]
    refine mul_neg_of_mul_eq_zero ?_
    rw [← mul_assoc, ← mul_assoc, idU_mul_toU_crossFE, sideFE_dots_capP C hm]
  | cupInvSigma i m hm =>
    refine mem_relations_of_eq_zero C hd ?_
    rw [map_mul, toCyclic_slice, toCyclic_sigma]
    simp only [cyclicImage, RootDatum.seqWeight_nil, add_zero, whisker_nil_nil, map_mul, map_sum,
      map_pow, Finset.sum_mul, Finset.mul_sum, CategorifiedQuantumGroup.dotAt, toU_slice]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    have e : sl C x [] (.dot (pos i)) [neg i] * idU C x [pos i, neg i] =
        sl C x [] (.dot (pos i)) [neg i] := sl_mul_idU C _ _ _ rfl
    have h0 := cupP_dots_sideEF C (lam := x) (i := i) (m := b) (by omega)
    rw [← idU_mul_toU_crossEF] at h0
    have hb0 : sl C x [] (.cup (pos i)) [] * sl C x [] (.dot (pos i)) [neg i] ^ b *
        toU C x (crossEF k R i i) = 0 := by
      rw [← h0, ← mul_assoc]
      congr 1
      cases b with
      | zero =>
        rw [pow_zero, mul_one]
        exact (sl_mul_idU C (x := [pos i, neg i]) _ _ _ rfl).symm
      | succ b => simp only [pow_succ, mul_assoc, e]
    simp only [mul_assoc] at hb0 ⊢
    rw [hb0, mul_zero, mul_zero]
  | cupInvDottedCounit i m l hm hl =>
    refine mem_relations_of_eq_zero C hd ?_
    rw [map_sub, map_mul, toCyclic_slice, toCyclic_dottedCounit,
      apply_ite (toCyclicDiagrams C x), map_one, map_zero]
    simp only [cyclicImage, RootDatum.seqWeight_nil, add_zero, whisker_nil_nil, map_mul, map_sum,
      map_pow, map_sub, mul_sub, apply_ite (toU C x), map_one, map_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_mul, Finset.mul_sum, CategorifiedQuantumGroup.dotAt, toU_slice]
    rw [sub_eq_zero]
    have hg := clockwise_grassmann C (lam := x) (i := i) (m := m) (l := l) hm hl
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add]
    simp only [mul_assoc]
  | dottedUnitCrossInv i m hm =>
    refine mem_relations_of_eq_zero C hd ?_
    rw [map_mul, toCyclic_dottedUnit, toCyclic_slice]
    simp only [cyclicImage, if_pos, whisker_nil_nil, map_mul, map_neg, map_pow,
      mul_neg, CategorifiedQuantumGroup.dotAt, toU_slice, crossFE]
    refine mul_neg_of_mul_eq_zero ?_
    have h0 := cupN_dots_sideFE C (lam := x) (i := i) (m := m) hm
    simp only [← mul_assoc] at h0 ⊢
    rw [idU_mul_sl C [] (.cup (neg i)) [] (x := []) rfl, h0]
  | sigmaCapInv i m hm =>
    refine mem_relations_of_eq_zero C hd ?_
    rw [map_mul, toCyclic_sigma, toCyclic_slice]
    simp only [cyclicImage, RootDatum.seqWeight_nil, add_zero, whisker_nil_nil, map_mul, map_sum,
      map_pow, Finset.mul_sum, CategorifiedQuantumGroup.dotAt, toU_slice]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← mul_assoc (idU C x _), idU_mul_toU_crossEF, ← mul_assoc, ← mul_assoc,
      sideEF_dots_capN C (lam := x) (i := i) (m := a) (by omega), zero_mul]
  | dottedUnitCapInv i m l hm hl =>
    refine mem_relations_of_eq_zero C hd ?_
    rw [map_sub, map_mul, toCyclic_slice, toCyclic_dottedUnit,
      apply_ite (toCyclicDiagrams C x), map_one, map_zero]
    simp only [cyclicImage, RootDatum.seqWeight_nil, add_zero, whisker_nil_nil, map_mul, map_sum,
      map_pow, map_sub, mul_sub, apply_ite (toU C x), map_one, map_zero, mul_ite, mul_one,
      mul_zero, Finset.mul_sum, CategorifiedQuantumGroup.dotAt, toU_slice]
    rw [sub_eq_zero]
    have hg := counterclockwise_grassmann C (lam := x) (i := i) (m := m) (l := l) hm hl
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc _ _ (idU C x [] * toU C x _), ← mul_assoc (sl C x [] (.cap (neg i)) []),
      sl_mul_idU C [] _ [] (x := []) rfl, pow_add]
    simp only [← mul_assoc]
    rw [idU_mul_sl C [] _ [] (x := []) rfl]
  | cupInvOutside i m hm =>
    have hz : (R.coroot i x).toNat - m = 0 := by
      have : R.coroot i x ≤ m := hm
      omega
    simp [toCyclic_slice, cyclicImage, hz]
  | capInvOutside i m hm =>
    have hz : (-R.coroot i x).toNat - m = 0 := by
      have : -R.coroot i x ≤ m := hm
      omega
    simp [toCyclic_slice, cyclicImage, hz]

end TwoKacMoody.Brundan

end Canon

end
