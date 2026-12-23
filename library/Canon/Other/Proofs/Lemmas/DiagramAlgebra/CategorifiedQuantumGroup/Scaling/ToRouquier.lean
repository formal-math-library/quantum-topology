import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Scaling
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Iso

/-!
# The map to Rouquier's algebra for arbitrary parameters

Dividing the second adjunction by bubble scalars and the downward crossings by `t i j` carries the
categorified quantum group to the cyclic one, and hence to Rouquier's graded algebra.

## Main definitions

* `Canon.CategorifiedQuantumGroup.unscale`: the map to the cyclic presentation.
* `Canon.CategorifiedQuantumGroup.toRouquierScaled`: the map to Rouquier's algebra.

## Main statements

* `Canon.CategorifiedQuantumGroup.respects_toRouquierScaled`: it respects the relations.
* `Canon.CategorifiedQuantumGroup.exists_bubbleParameters`: bubble scalars exist if the simple
  roots are linearly independent.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable (C : BubbleParameters R P)

/-- Every generator divided by its factor. -/
def unscale : GeneratorMap (presentation R P) (cyclicPresentation C) where
  pathWeight_eq _ := rfl
  map x g := ((rescaleFactor C x g)⁻¹ : kˣ).1 • (quiver R).slice k [] g []
  map_mem x g := by
    exact Submodule.smul_mem _ _ (slice_mem_homogeneousDiagrams (Q := quiver R) [] g []
      (by simp) (by simp) (by simp))

/-- The map that divides every slice by the factor of its generator. -/
def unscaleDiagrams (x : X) : (quiver R).DiagramAlgebra k →ₐ[k] (quiver R).DiagramAlgebra k :=
  (unscale C).onDiagrams x

lemma unscale_slice (x : X) (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    unscaleDiagrams C x ((quiver R).slice k l g r) =
      ((rescaleFactor C (x + R.seqWeight r) g)⁻¹ : kˣ).1 • (quiver R).slice k l g r := by
  show (unscale C).onDiagrams x ((presentation R P).quiver.slice k l g r) = _
  rw [GeneratorMap.onDiagrams_slice]
  simp [unscale, whisker_slice]

lemma unscale_whisker (x : X) (u v : SignedSequence I) (a : (quiver R).DiagramAlgebra k) :
    unscaleDiagrams C x ((quiver R).whisker k u v a) =
      (quiver R).whisker k u v (unscaleDiagrams C (x + R.seqWeight v) a) :=
  (unscale C).onDiagrams_whisker x u v a

lemma unscale_clockwiseCircle (x : X) (i : I) (m : ℕ) :
    unscaleDiagrams C x (clockwiseCircle k R i m) =
      ((C.c x i)⁻¹ : kˣ).1 • clockwiseCircle k R i m := by
  simp [clockwiseCircle, unscale_slice, rescaleFactor]

lemma unscale_counterclockwiseCircle (x : X) (i : I) (m : ℕ) :
    unscaleDiagrams C x (counterclockwiseCircle k R i m) =
      (C.c x i : k) • counterclockwiseCircle k R i m := by
  simp [counterclockwiseCircle, unscale_slice, rescaleFactor]

lemma unscale_clockwiseBubble (x : X) (i : I) (j : ℕ) :
    unscaleDiagrams C x (clockwiseBubble k R i x j) =
      ((C.c x i)⁻¹ : kˣ).1 • scaledClockwiseBubble C i x j := by
  unfold scaledClockwiseBubble clockwiseBubble
  split_ifs
  · exact unscale_clockwiseCircle C x i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledClockwiseBubble, fakeClockwiseBubble]
      · simp [smul_smul]
      · rw [smul_smul, mul_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_smul,
          one_smul, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ih l l.2 (by omega), unscale_counterclockwiseCircle, smul_mul_smul_comm,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

lemma unscale_counterclockwiseBubble (x : X) (i : I) (j : ℕ) :
    unscaleDiagrams C x (counterclockwiseBubble k R i x j) =
      (C.c x i : k) • scaledCounterclockwiseBubble C i x j := by
  unfold scaledCounterclockwiseBubble counterclockwiseBubble
  split_ifs
  · exact unscale_counterclockwiseCircle C x i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledCounterclockwiseBubble, fakeCounterclockwiseBubble]
      · simp [smul_smul]
      · rw [smul_smul, mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one, neg_smul,
          one_smul, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ih l l.2 (by omega), unscale_clockwiseCircle, smul_mul_smul_comm,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

open scoped Classical in
/-- A relation of the categorified quantum group goes to a multiple of a cyclic relation. -/
lemma LocalRelation.congr_unscale {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : LocalRelation R P x s t a b) :
    (cyclicPresentation C).Congr x s t (unscaleDiagrams C x a) (unscaleDiagrams C x b) := by
  have key : ∀ {s t : SignedSequence I} {a b : (quiver R).DiagramAlgebra k},
      CyclicRelation C x s t a b → (cyclicPresentation C).Congr x s t a b :=
    fun h => Congr.of_relation_sub h.relation
  have smul : ∀ (c : k) {s t : SignedSequence I} {a b : (quiver R).DiagramAlgebra k},
      (cyclicPresentation C).Congr x s t a b →
        (cyclicPresentation C).Congr x s t (c • a) (c • b) := by
    intro c s t a b h
    show _ - _ ∈ _
    rw [← smul_sub]
    exact Submodule.smul_mem _ c h
  cases h with
  | zigzagLeft s =>
    cases s with
    | pos i =>
      simpa [unscale_slice, rescaleFactor, RootDatum.seqWeight, C.c_add_root_self, smul_smul] using key (.zigzagLeft x (pos i))
    | neg i => simpa [unscale_slice, rescaleFactor] using key (.zigzagLeft x (neg i))
  | zigzagRight s =>
    cases s with
    | pos i => simpa [unscale_slice, rescaleFactor] using key (.zigzagRight x (pos i))
    | neg i =>
      simpa [unscale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, C.c_sub_root, P.t_self, smul_smul] using
          key (.zigzagRight x (neg i))
  | dotCyclicLeft i =>
    simpa [dotAt, unscale_slice, rescaleFactor] using key (.dotCyclicLeft x i)
  | dotCyclicRight i =>
    simpa [dotAt, unscale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, C.c_sub_root, P.t_self, smul_smul] using
        key (.dotCyclicRight x i)
  | crossCyclicRight i j =>
    have h' := smul ((P.t j i * (P.t i j)⁻¹ : kˣ) : k) (key (.crossCyclicRight x i j))
    simp [unscale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, C.c_sub_root, P.t_self, smul_smul] at h' ⊢
    rw [show x + (-R.root j - R.root i) = x - R.root j - R.root i by abel, C.c_sub_root,
      C.c_sub_root, P.t_self]
    convert h' using 2
    simp only [← Units.val_mul]
    congr 1
    simp [mul_comm, mul_left_comm, mul_assoc]
  | crossCyclicLeft i j =>
    simpa [unscale_slice, rescaleFactor, smul_smul] using key (.crossCyclicLeft x i j)
  | nilHeckeLeft i =>
    simpa [dotAt, unscale_slice, rescaleFactor] using key (.nilHeckeLeft x i)
  | nilHeckeRight i =>
    simpa [dotAt, unscale_slice, rescaleFactor] using key (.nilHeckeRight x i)
  | dotSlideLeft h =>
    simpa [dotAt, unscale_slice, rescaleFactor] using key (.dotSlideLeft x h)
  | dotSlideRight h =>
    simpa [dotAt, unscale_slice, rescaleFactor] using key (.dotSlideRight x h)
  | crossSquare i j =>
    simpa [dotAt, unscale_slice, rescaleFactor, KLR.map_evalPair] using key (.crossSquare x i j)
  | braid i j l h =>
    simpa [unscale_slice, rescaleFactor] using key (.braid x i j l h)
  | braidDifference h =>
    simpa [dotAt, unscale_slice, rescaleFactor, KLR.map_dividedDiff] using
      key (.braidDifference x h)
  | @mixedEF i j h =>
    have h' := smul (P.t j i : k) (key (.mixedEF x h))
    simp [crossEF, crossFE, unscale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, smul_smul] at h' ⊢
    rw [show x + (R.root i - R.root j) = x + R.root i - R.root j by abel, C.c_sub_root,
      C.c_add_root, P.t_self, inv_one, one_mul]
    convert h' using 2
    simp [mul_assoc]
  | @mixedFE i j h =>
    have h' := smul (P.t i j : k) (key (.mixedFE x h))
    simp [crossEF, crossFE, unscale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, smul_smul] at h' ⊢
    rw [show x + (R.root j - R.root i) = x + R.root j - R.root i by abel, C.c_sub_root,
      C.c_add_root, P.t_self, inv_one, one_mul]
    convert h' using 2
    simp [mul_assoc]
  | clockwiseNegative i m h =>
    simpa [unscale_clockwiseCircle] using
      smul ((C.c x i)⁻¹ : kˣ).1 (key (.clockwiseNegative x i m h))
  | counterclockwiseNegative i m h =>
    simpa [unscale_counterclockwiseCircle] using
      smul (C.c x i : k) (key (.counterclockwiseNegative x i m h))
  | clockwiseDegreeZero i h =>
    simpa [unscale_clockwiseCircle, smul_smul] using
      smul ((C.c x i)⁻¹ : kˣ).1 (key (.clockwiseDegreeZero x i h))
  | counterclockwiseDegreeZero i h =>
    simpa [unscale_counterclockwiseCircle, smul_smul] using
      smul (C.c x i : k) (key (.counterclockwiseDegreeZero x i h))
  | curlRight i =>
    simpa [dotAt, unscale_slice, rescaleFactor, unscale_whisker, map_sum, unscale_clockwiseBubble,
      Finset.smul_sum, mul_smul_comm] using
      smul ((C.c x i)⁻¹ : kˣ).1 (key (.curlRight x i))
  | curlLeft i =>
    simpa [dotAt, unscale_slice, rescaleFactor, unscale_whisker, map_sum,
      unscale_counterclockwiseBubble, Finset.smul_sum, mul_smul_comm, C.c_add_root_self,
      RootDatum.seqWeight] using
      smul (C.c (x + R.root i) i : k) (key (.curlLeft x i))
  | decomposeEF i =>
    simpa [crossEF, crossFE, dotAt, unscale_slice, rescaleFactor, map_sum, RootDatum.seqWeight, ← add_assoc, add_neg_cancel_right,
      unscale_counterclockwiseBubble, smul_smul, mul_smul_comm]
      using key (.decomposeEF x i)
  | decomposeFE i =>
    simpa [crossEF, crossFE, dotAt, unscale_slice, rescaleFactor, map_sum, RootDatum.seqWeight, ← add_assoc, add_neg_cancel_right,
      unscale_clockwiseBubble, smul_smul, mul_smul_comm]
      using key (.decomposeFE x i)

/-- The relations of the categorified quantum group hold in the cyclic one. -/
theorem respects_unscale : (unscale C).Respects := by
  rintro x s t _ ⟨a, b, h, rfl⟩
  rw [map_sub]
  exact h.congr_unscale C

section Rouquier

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The map of the categorified quantum group to Rouquier's graded algebra on generators. -/
def toRouquierScaled : GeneratorMap (presentation R P) (TwoKacMoody.Brundan.A R P) :=
  (unscale C).comp (TwoKacMoody.Brundan.fromCyclic C)

/-- The relations of the categorified quantum group hold in Rouquier's algebra. -/
theorem respects_toRouquierScaled : (toRouquierScaled C).Respects :=
  (respects_unscale C).comp (TwoKacMoody.Brundan.respects_fromCyclic C)

end Rouquier

/-- Bubble scalars exist if the simple roots are linearly independent: they are chosen freely on
one weight in each coset of the root lattice. -/
theorem exists_bubbleParameters (hR : LinearIndependent ℤ R.root) :
    Nonempty (BubbleParameters R P) := by
  classical
  let L := LinearMap.range R.rootHom
  let rep : X → X := fun x => (Submodule.Quotient.mk x : X ⧸ L).out
  have hrep : ∀ x, ∃ m, R.rootHom m = x - rep x := fun x => by
    have h : (Submodule.Quotient.mk (rep x) : X ⧸ L) = Submodule.Quotient.mk x := Quotient.out_eq _
    exact (Submodule.Quotient.eq L).1 h.symm
  choose co hco using hrep
  have hco_add : ∀ x j, co (x + R.root j) = co x + Finsupp.single j 1 := fun x j => by
    have h : rep (x + R.root j) = rep x := congrArg Quotient.out
      ((Submodule.Quotient.eq L).2 ⟨Finsupp.single j 1, by simp⟩)
    refine hR ?_
    show R.rootHom _ = R.rootHom _
    rw [map_add, hco, hco, h, RootDatum.rootHom_single, one_smul]
    abel
  refine ⟨⟨fun x i => (co x).prod fun j n => P.t i j ^ n, fun x i j => ?_⟩⟩
  rw [hco_add, Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _),
    Finsupp.prod_single_index (zpow_zero _), zpow_one, mul_comm]

end CategorifiedQuantumGroup

end Canon

end
