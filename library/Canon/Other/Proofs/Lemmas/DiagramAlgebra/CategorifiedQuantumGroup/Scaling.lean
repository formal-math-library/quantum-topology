import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Cyclic
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# Rescaling the cyclic categorified quantum group

Multiplying the cups and caps of the second adjunction by the bubble scalars and the downward
crossings by `t i j` carries the relations of the cyclic presentation to those of the presentation
with unit degree zero bubbles.

## Main statements

* `Canon.CategorifiedQuantumGroup.rescale_relations`: relations go to relations.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable (C : BubbleParameters R P)

/-- The factor of a generator with the weight `x` to its right. -/
def rescaleFactor (x : X) : Generator I → kˣ
  | cup (pos i) => C.c x i
  | cap (neg i) => (C.c x i)⁻¹
  | crossDown i j => P.t i j
  | _ => 1

/-- The map that multiplies every slice by the factor of its generator. -/
def rescale (lam : X) : (quiver R).DiagramAlgebra k →ₐ[k] (quiver R).DiagramAlgebra k :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun s : (quiver R).Slice =>
    (rescaleFactor C (lam + R.seqWeight s.right) s.gen : k) •
      (quiver R).slice k s.left s.gen s.right)

lemma rescale_slice (lam : X) (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    rescale C lam ((quiver R).slice k l g r) =
      (rescaleFactor C (lam + R.seqWeight r) g : k) • (quiver R).slice k l g r := by
  simp [rescale, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

/-- Adding strands commutes with rescaling, the weight moving past the strands on the right. -/
lemma rescale_whisker (lam : X) (u v : SignedSequence I) (a : (quiver R).DiagramAlgebra k) :
    rescale C lam ((quiver R).whisker k u v a) =
      (quiver R).whisker k u v (rescale C (lam + R.seqWeight v) a) := by
  refine congrFun (congrArg DFunLike.coe (?_ : (rescale C lam).comp ((quiver R).whisker k u v) =
    ((quiver R).whisker k u v).comp (rescale C (lam + R.seqWeight v)))) a
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show rescale C lam ((quiver R).whisker k u v ((quiver R).slice k s.left s.gen s.right)) =
    (quiver R).whisker k u v (rescale C _ ((quiver R).slice k s.left s.gen s.right))
  rw [rescale_slice, map_smul, whisker_slice, rescale_slice]
  simp [add_assoc, add_comm (R.seqWeight s.right)]

lemma rescale_mem_diagrams (lam : X) {x y : SignedSequence I}
    {a : (quiver R).DiagramAlgebra k} (ha : a ∈ (quiver R).diagrams k x y) :
    rescale C lam a ∈ (quiver R).diagrams k x y := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    revert hp
    suffices ∀ (q : List (quiver R).Slice) (x : SignedSequence I), IsDiagram x q y →
        rescale C lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          (quiver R).diagrams k x y by
      intro hp; simpa using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      cases hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, map_one]
      exact one_mem_diagrams _
    | cons s q ih =>
      intro x hx
      rw [single_cons, map_mul, rescale_slice]
      exact mul_mem_diagrams (Submodule.smul_mem _ _
        (slice_mem_diagrams_of_eq _ _ _ hx.1.symm rfl)) (ih _ hx.2)
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma rescale_clockwiseCircle (x : X) (i : I) (m : ℕ) :
    rescale C x (clockwiseCircle k R i m) = (C.c x i : k) • clockwiseCircle k R i m := by
  simp [clockwiseCircle, rescale_slice, rescaleFactor]

lemma rescale_counterclockwiseCircle (x : X) (i : I) (m : ℕ) :
    rescale C x (counterclockwiseCircle k R i m) =
      ((C.c x i)⁻¹ : kˣ).1 • counterclockwiseCircle k R i m := by
  simp [counterclockwiseCircle, rescale_slice, rescaleFactor]

lemma rescale_scaledClockwiseBubble (x : X) (i : I) (j : ℕ) :
    rescale C x (scaledClockwiseBubble C i x j) =
      (C.c x i : k) • clockwiseBubble k R i x j := by
  unfold scaledClockwiseBubble clockwiseBubble
  split_ifs
  · exact rescale_clockwiseCircle C x i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledClockwiseBubble, fakeClockwiseBubble]
      · simp
      · rw [map_smul, map_sum, neg_smul, ← smul_neg]
        congr 2
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ih l l.2 (by omega), rescale_counterclockwiseCircle, smul_mul_smul_comm,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

lemma rescale_scaledCounterclockwiseBubble (x : X) (i : I) (j : ℕ) :
    rescale C x (scaledCounterclockwiseBubble C i x j) =
      ((C.c x i)⁻¹ : kˣ).1 • counterclockwiseBubble k R i x j := by
  unfold scaledCounterclockwiseBubble counterclockwiseBubble
  split_ifs
  · exact rescale_counterclockwiseCircle C x i _
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j <;> rw [fakeScaledCounterclockwiseBubble, fakeCounterclockwiseBubble]
      · simp
      · rw [map_smul, map_sum, neg_smul, ← smul_neg]
        congr 2
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, ih l l.2 (by omega), rescale_clockwiseCircle, smul_mul_smul_comm,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

open scoped Classical in
/-- A cyclic relation rescales to a multiple of a relation. -/
lemma CyclicRelation.congr_rescale {x : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : CyclicRelation C x s t a b) :
    (presentation R P).Congr x s t (rescale C x a) (rescale C x b) := by
  have key : ∀ {s t : SignedSequence I} {a b : (quiver R).DiagramAlgebra k},
      LocalRelation R P x s t a b → (presentation R P).Congr x s t a b :=
    fun h => Congr.of_relation_sub h.relation
  have smul : ∀ (c : k) {s t : SignedSequence I} {a b : (quiver R).DiagramAlgebra k},
      (presentation R P).Congr x s t a b → (presentation R P).Congr x s t (c • a) (c • b) := by
    intro c s t a b h
    show _ - _ ∈ _
    rw [← smul_sub]
    exact Submodule.smul_mem _ c h
  cases h with
  | zigzagLeft s =>
    cases s with
    | pos i => simpa [rescale_slice, rescaleFactor, RootDatum.seqWeight,
        C.c_add_root_self, smul_smul] using key (.zigzagLeft x (pos i))
    | neg i => simpa [rescale_slice, rescaleFactor] using key (.zigzagLeft x (neg i))
  | zigzagRight s =>
    cases s with
    | pos i => simpa [rescale_slice, rescaleFactor] using key (.zigzagRight x (pos i))
    | neg i => simpa [rescale_slice, rescaleFactor, RootDatum.seqWeight,
        ← sub_eq_add_neg, C.c_sub_root, P.t_self, smul_smul] using key (.zigzagRight x (neg i))
  | dotCyclicLeft i =>
    simpa [dotAt, rescale_slice, rescaleFactor] using key (.dotCyclicLeft x i)
  | dotCyclicRight i =>
    simpa [dotAt, rescale_slice, rescaleFactor, RootDatum.seqWeight,
      ← sub_eq_add_neg, C.c_sub_root, P.t_self, smul_smul] using key (.dotCyclicRight x i)
  | crossCyclicRight i j =>
    have h' := smul ((P.t i j * (P.t j i)⁻¹ : kˣ) : k) (key (.crossCyclicRight x i j))
    simp [rescale_slice, rescaleFactor, RootDatum.seqWeight,
      ← sub_eq_add_neg, C.c_sub_root, P.t_self, smul_smul] at h' ⊢
    rw [show x + (-R.root j - R.root i) = x - R.root j - R.root i by abel, C.c_sub_root,
      C.c_sub_root, P.t_self]
    convert h' using 2
    simp only [← Units.val_mul]
    congr 1
    rw [inv_one, one_mul, mul_inv_rev, inv_inv]
    group
    simp [mul_comm, mul_left_comm]
  | crossCyclicLeft i j =>
    simpa [rescale_slice, rescaleFactor] using key (.crossCyclicLeft x i j)
  | nilHeckeLeft i =>
    simpa [dotAt, rescale_slice, rescaleFactor] using key (.nilHeckeLeft x i)
  | nilHeckeRight i =>
    simpa [dotAt, rescale_slice, rescaleFactor] using key (.nilHeckeRight x i)
  | dotSlideLeft h =>
    simpa [dotAt, rescale_slice, rescaleFactor] using key (.dotSlideLeft x h)
  | dotSlideRight h =>
    simpa [dotAt, rescale_slice, rescaleFactor] using key (.dotSlideRight x h)
  | crossSquare i j =>
    simpa [dotAt, rescale_slice, rescaleFactor, KLR.map_evalPair] using key (.crossSquare x i j)
  | braid i j l h =>
    simpa [rescale_slice, rescaleFactor] using key (.braid x i j l h)
  | braidDifference h =>
    simpa [dotAt, rescale_slice, rescaleFactor, KLR.map_dividedDiff] using
      key (.braidDifference x h)
  | @mixedEF i j h =>
    have h' := smul ((P.t j i)⁻¹ : kˣ).1 (key (.mixedEF x h))
    simp [crossEF, crossFE, rescale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, smul_smul] at h' ⊢
    rw [show x + (R.root i - R.root j) = x + R.root i - R.root j by abel, C.c_sub_root,
      C.c_add_root, P.t_self, inv_one, one_mul]
    convert h' using 2
    simp only [← Units.val_mul]
    congr 1
    rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
  | @mixedFE i j h =>
    have h' := smul ((P.t i j)⁻¹ : kˣ).1 (key (.mixedFE x h))
    simp [crossEF, crossFE, rescale_slice, rescaleFactor, RootDatum.seqWeight, ← sub_eq_add_neg, smul_smul] at h' ⊢
    rw [show x + (R.root j - R.root i) = x + R.root j - R.root i by abel, C.c_sub_root,
      C.c_add_root, P.t_self, inv_one, one_mul]
    convert h' using 2
    simp only [← Units.val_mul]
    congr 1
    rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
  | clockwiseNegative i m h =>
    simpa [rescale_clockwiseCircle] using smul (C.c x i : k) (key (.clockwiseNegative x i m h))
  | counterclockwiseNegative i m h =>
    simpa [rescale_counterclockwiseCircle] using
      smul ((C.c x i)⁻¹ : kˣ).1 (key (.counterclockwiseNegative x i m h))
  | clockwiseDegreeZero i h =>
    simpa [rescale_clockwiseCircle] using smul (C.c x i : k) (key (.clockwiseDegreeZero x i h))
  | counterclockwiseDegreeZero i h =>
    simpa [rescale_counterclockwiseCircle] using
      smul ((C.c x i)⁻¹ : kˣ).1 (key (.counterclockwiseDegreeZero x i h))
  | curlRight i =>
    simpa [dotAt, rescale_slice, rescaleFactor, rescale_whisker, map_sum,
        rescale_scaledClockwiseBubble,
      Finset.smul_sum, mul_smul_comm] using smul (C.c x i : k) (key (.curlRight x i))
  | curlLeft i =>
    simpa [dotAt, rescale_slice, rescaleFactor, rescale_whisker, map_sum,
      rescale_scaledCounterclockwiseBubble, Finset.smul_sum, mul_smul_comm, C.c_add_root_self,
      RootDatum.seqWeight] using
      smul ((C.c (x + R.root i) i)⁻¹ : kˣ).1 (key (.curlLeft x i))
  | decomposeEF i =>
    simpa [crossEF, crossFE, dotAt, rescale_slice, rescaleFactor, map_sum, RootDatum.seqWeight, ← add_assoc, add_neg_cancel_right, rescale_scaledCounterclockwiseBubble, smul_smul, mul_smul_comm]
      using key (.decomposeEF x i)
  | decomposeFE i =>
    simpa [crossEF, crossFE, dotAt, rescale_slice, rescaleFactor, map_sum, RootDatum.seqWeight, ← add_assoc, add_neg_cancel_right, rescale_scaledClockwiseBubble, smul_smul, mul_smul_comm]
      using key (.decomposeFE x i)

/-- A generating relation of the cyclic presentation rescales to a relation. -/
lemma rescale_localRelation {w : X} {s t : SignedSequence I}
    {r : (cyclicPresentation C).quiver.DiagramAlgebra k}
    (hr : (cyclicPresentation C).LocalRelation w s t r) :
    rescale C w r ∈ (presentation R P).relations w s t := by
  cases hr with
  | interchange g h m =>
    have hi := interchange_slices (S := presentation R P) w (⟨[], g, m⟩ : (quiver R).Slice)
      ⟨[], h, []⟩
    have hh : R.seqWeight h.target = R.seqWeight h.source := (quiver R).weight_target h
    simp only [Slice.source, Slice.target, whisker_slice, List.nil_append, List.append_nil,
      List.append_assoc] at hi
    simp only [map_sub, map_mul, rescale_slice, RootDatum.seqWeight_append, hh,
      List.append_assoc, smul_mul_smul_comm]
    rw [mul_comm (rescaleFactor C _ h : k), ← smul_sub]
    exact Submodule.smul_mem _ _ hi
  | given h =>
    obtain ⟨a, b, h, rfl⟩ := h
    rw [map_sub]
    exact h.congr_rescale

/-- Relations of the cyclic presentation rescale to relations. -/
theorem rescale_relations {lam : X} {x y : SignedSequence I}
    {e : (quiver R).DiagramAlgebra k} (he : e ∈ (cyclicPresentation C).relations lam x y) :
    rescale C lam e ∈ (presentation R P).relations lam x y := by
  induction he using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    rw [map_mul, map_mul, rescale_whisker]
    refine mul_mem_relations_right (y := u ++ t ++ v) (mul_mem_relations_left (y := u ++ s ++ v)
      (rescale_mem_diagrams C lam hp) (whisker_mem_relations (S := presentation R P) u v rfl ?_))
      (rescale_mem_diagrams C lam hq)
    exact rescale_localRelation C hr
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end CategorifiedQuantumGroup

end Canon

end
