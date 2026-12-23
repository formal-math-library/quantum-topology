import Canon.Other.Proofs.FiniteType.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapGlue
import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Strand
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.UnframedInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.Wheeling.WheelsFormula

/-!
# The doubling equation

Doubling the circle turns `Θ` into a chord on either half and two between them. If the deframed
series, cut and doubled, times `exp (u/2)` glues to the unframed series, then doubling carries
the deframed series times `exp (Θ/4)` to the deframed series times `exp Θ`.

## Main statements

* `Canon.FiniteType.CircleChordSum.doubling_withTheta`
-/

noncomputable section

namespace Canon.FiniteType

open DirectSum Finset
open FramedChordSpace (closeUpEquiv pullStrands glue ofDiagram)

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The one chord between two of two strands, as an element of the algebra. -/
def strandChord (R : Type*) [CommRing R] (i j : Fin 2) : ChordSum R 2 :=
  DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 2)) 1
    (ofDiagram R (.mk (ChordWord.singleChord i j)))

namespace CircleChordSum

/-- Cut, and double the strand: a map of algebras into diagrams on two strands. -/
def doubledCut (R : Type*) [CommRing R] : CircleChordSum R →ₐ[R] ChordSum R 2 :=
  DirectSum.toAlgebra R (FramedChordSpace R Skeleton.circle)
    (fun n => DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 2)) n ∘ₗ
      pullStrands (fun _ : Fin 2 => (0 : Fin 1)) ∘ₗ closeUpEquiv.symm.toLinearMap)
    (by
      show DirectSum.lof R ℕ _ 0 (pullStrands _
        (closeUpEquiv.symm FramedChordSpace.circleOne)) = _
      rw [FramedChordSpace.circleOne, LinearEquiv.symm_apply_apply,
        FramedChordSpace.pullStrands_one]
      rfl)
    fun {i j} a b => by
      show DirectSum.lof R ℕ _ (i + j) (pullStrands _
        (closeUpEquiv.symm (FramedChordSpace.connectSum a b))) = _
      rw [FramedChordSpace.connectSum_apply, LinearEquiv.symm_apply_apply,
        FramedChordSpace.pullStrands_stack]
      exact (DirectSum.of_mul_of _ _).symm

/-- Cutting and doubling on one homogeneous part. -/
theorem doubledCut_lof (a : FramedChordSpace R Skeleton.circle n) :
    doubledCut R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) n a) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 2)) n
        (pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (closeUpEquiv.symm a)) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The doubling is the gluing of the doubled cut. -/
theorem component_doubling (x : CircleChordSum R) :
    DirectSum.component R ℕ (FramedChordSpace R Skeleton.circle) n (doubling R x) =
      glue isGluing_concat
        (DirectSum.component R ℕ (FramedChordSpace R (Skeleton.strands 2)) n (doubledCut R x)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of i a =>
    rw [← DirectSum.lof_eq_of R, doubling_lof, doubledCut_lof, DirectSum.component.of,
      DirectSum.component.of]
    split_ifs with h
    · subst h; rfl
    · simp

/-- `Θ` cut and doubled: a chord on either strand and two between them. -/
theorem doubledCut_theta :
    doubledCut R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (ofDiagram R ChordDiagram.theta)) =
      strandChord R 0 0 + strandChord R 1 1 + (2 : R) • strandChord R 0 1 := by
  rw [doubledCut_lof, ChordDiagram.theta, FramedChordSpace.closeUpEquiv_symm_ofDiagram,
    ChordDiagram.cutClass_mk, FramedChordSpace.pullStrands_ofDiagram, ChordDiagram.pullSum_mk]
  simp only [strandChord, ← map_smul, ← map_add, ← ChordWord.classOf_word_fin]
  refine congrArg _ ?_
  have hl : ChordWord.lifts (fun _ : Fin 2 => (0 : Fin 1))
      (fun _ : (Skeleton.strands 1).Component => [(0 : Fin 1), 0]) =
      {(ChordWord.singleChord (0 : Fin 2) 0).word, (ChordWord.singleChord (0 : Fin 2) 1).word,
        (ChordWord.singleChord (0 : Fin 2) 1).word,
        (ChordWord.singleChord (1 : Fin 2) 1).word} := by
    decide +kernel
  show (Multiset.map _ (ChordWord.lifts _ fun _ : (Skeleton.strands 1).Component =>
    [(0 : Fin 1), 0])).sum = _
  rw [hl, two_smul]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  abel

/-- The unframed class of the gluing, order by order. -/
def unframedGlue (R : Type*) [CommRing R] (n : ℕ) :
    ChordSum R 2 →ₗ[R] ChordSpace R Skeleton.circle n :=
  ChordSpace.ofFramed R ∘ₗ glue isGluing_concat ∘ₗ DirectSum.component R ℕ _ n

/-- A chord with both ends next to each other on a strand is isolated after gluing. -/
theorem unframedGlue_mul_strandChord_mul (s : Fin 2) (y z : ChordSum R 2) :
    unframedGlue R n (y * strandChord R s s * z) = 0 := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]
  | of i a =>
    induction z using DirectSum.induction_on with
    | zero => simp
    | add c d hc hd => simp only [mul_add, map_add, hc, hd, add_zero]
    | of k c =>
      rw [strandChord, DirectSum.lof_eq_of, DirectSum.of_mul_of, DirectSum.of_mul_of,
        ← DirectSum.lof_eq_of R, unframedGlue, LinearMap.comp_apply, LinearMap.comp_apply,
        DirectSum.component.of]
      split_ifs with h
      swap
      · simp
      subst h
      show ChordSpace.ofFramed R (glue isGluing_concat (FramedChordSpace.stack
        (FramedChordSpace.stack a (ofDiagram R (.mk (ChordWord.singleChord s s)))) c)) = 0
      induction a using FramedChordSpace.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha', add_zero]
      | smul r a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_zero]
      | diagram D =>
        induction c using FramedChordSpace.induction_on with
        | zero => simp
        | add c c' hc hc' => simp only [map_add, hc, hc', add_zero]
        | smul r c hc => simp only [map_smul, hc, smul_zero]
        | diagram E =>
          obtain ⟨u, rfl⟩ := ChordDiagram.mk_surjective D
          obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
          simp only [FramedChordSpace.stack_ofDiagram, ChordDiagram.stack_mk, ChordWord.diagram,
            FramedChordSpace.glue_ofDiagram_mk, Gluing.glueClass, map_zsmul]
          refine smul_eq_zero_of_right _ ?_
          suffices hiso : ∀ W : ChordWord (Skeleton.strands 2) (Fin (i + 1 + k)),
              (∃ x l r, W.word (.inr 0) ++ W.word (.inr 1) = l ++ x :: x :: r) →
              ChordSpace.ofFramed R (ChordWord.classOf R (i + 1 + k)
                (Gluing.glueWord (fun _ : Fin 1 => [((0 : Fin 2), true), (1, true)]) W.word)) = 0 by
            refine hiso _ ?_
            fin_cases s <;>
              simp only [ChordWord.relabel, ChordWord.stack, ChordWord.singleChord, Sum.elim_inr,
                List.map_append, List.map_map, if_true, List.map_cons, List.map_nil,
                List.cons_append, List.nil_append, List.append_assoc, Fin.isValue, Fin.zero_eta,
                Fin.mk_one, Fin.reduceEq, if_false]
            · exact ⟨_, _, _, rfl⟩
            · exact ⟨_, _ ++ (_ ++ _), _, ((List.append_assoc ..).trans
                (congrArg (_ ++ ·) (List.append_assoc ..))).symm⟩
          rintro W ⟨x, l, r, hlr⟩
          have hg : Gluing.glueWord (fun _ : Fin 1 => [((0 : Fin 2), true), (1, true)]) W.word =
              fun _ => W.word (.inr 0) ++ W.word (.inr 1) := funext fun c => by
            rcases c with c | c
            · simp [Gluing.glueWord, Gluing.piece]
            · exact c.elim0
          rw [hg, hlr]
          have h0 := congrArg (DirectSum.component R ℕ (fun m => ChordSpace R Skeleton.circle m)
            (i + 1 + k)) (StrandLoop.toCircle_classOf_cons_cons (R := R) (i + 1 + k) x
              (r := r ++ l) (List.isRotated_append (l := l) (l' := x :: x :: r)))
          simpa [StrandLoop.toCircle] using h0

/-- An element that is killed everywhere may be dropped from the powers of a sum. -/
theorem unframedGlue_mul_add_pow {e : ChordSum R 2}
    (he : ∀ m (y z : ChordSum R 2), unframedGlue R m (y * e * z) = 0) (v : ChordSum R 2)
    (k : ℕ) (y : ChordSum R 2) :
    unframedGlue R n (y * (v + e) ^ k) = unframedGlue R n (y * v ^ k) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ← mul_assoc, mul_add, add_mul, map_add, he, add_zero, ih, mul_assoc]

variable [Algebra ℚ R]

/-- The part of order `n` of the deframed sequence times `exp (a Θ)`. -/
def withTheta (a : R) (j : ∀ i, ChordSpace R Skeleton.circle i) (n : ℕ) : CircleChordSum R :=
  ∑ q ∈ antidiagonal n,
    DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) q.1 (ChordSpace.deframe (j q.1)) *
      dividedPow R q.2 (a • DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (ofDiagram R ChordDiagram.theta))

/-- The parts of the deframed sequence times the exponential are homogeneous. -/
theorem withTheta_mem_circleGrading (a : R) (j : ∀ i, ChordSpace R Skeleton.circle i) (n : ℕ) :
    withTheta a j n ∈ circleGrading R n := by
  refine sum_mem fun q hq => ?_
  rw [← mem_antidiagonal.1 hq]
  refine SetLike.mul_mem_graded ⟨_, rfl⟩ (Submodule.smul_mem _ _ ?_)
  have h : DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
      (ofDiagram R ChordDiagram.theta) ∈ circleGrading R 1 := ⟨_, rfl⟩
  simpa using SetLike.pow_mem_graded q.2 (Submodule.smul_mem _ a h)

/-- Deleting a chord from a divided power. -/
theorem chordDeletion_dividedPow (a : R) (k : ℕ) :
    chordDeletion (dividedPow R (k + 1) (a • DirectSum.lof R ℕ
        (FramedChordSpace R Skeleton.circle) 1 (ofDiagram R ChordDiagram.theta))) =
      a • dividedPow R k (a • DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
        (ofDiagram R ChordDiagram.theta)) := by
  set v := a • DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
    (ofDiagram R ChordDiagram.theta) with hv
  have hp : chordDeletion (v ^ (k + 1)) = ((k + 1 : ℕ) : R) • a • v ^ k := by
    induction k with
    | zero => simp [hv, chordDeletion_theta]
    | succ k ih =>
      rw [pow_succ' v (k + 1), chordDeletion_mul, ih, hv, map_smul, chordDeletion_theta, ← hv,
        mul_smul_comm, mul_smul_comm, ← pow_succ', Nat.cast_succ (k + 1), add_smul, one_smul,
        smul_mul_assoc, one_mul, add_comm]
  rw [dividedPow, map_smul, hp, smul_smul, smul_comm, dividedPow, ← map_natCast (algebraMap ℚ R),
    ← map_mul, Nat.factorial_succ]
  congr 3
  push_cast
  field_simp

/-- Deleting a chord kills the part of order zero. -/
theorem chordDeletion_withTheta_zero (a : R) (j : ∀ i, ChordSpace R Skeleton.circle i) :
    chordDeletion (withTheta a j 0) = 0 := by
  simp [withTheta, dividedPow_zero, chordDeletion_deframe]

/-- Deleting a chord lowers the order by one and multiplies by the coefficient of `Θ`. -/
theorem chordDeletion_withTheta_succ (a : R) (j : ∀ i, ChordSpace R Skeleton.circle i) (n : ℕ) :
    chordDeletion (withTheta a j (n + 1)) = a • withTheta a j n := by
  rw [withTheta, Finset.Nat.sum_antidiagonal_succ', map_add, map_sum, withTheta, Finset.smul_sum,
    dividedPow_zero, mul_one, chordDeletion_deframe, zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [chordDeletion_mul, chordDeletion_deframe, zero_mul, zero_add, chordDeletion_dividedPow,
    mul_smul_comm]

/-- Without the isolated chords, the deframed sequence comes back. -/
theorem ofFramed_component_withTheta (a : R) (j : ∀ i, ChordSpace R Skeleton.circle i) (n : ℕ) :
    ChordSpace.ofFramed R (DirectSum.component R ℕ (FramedChordSpace R Skeleton.circle) n
      (withTheta a j n)) = j n := by
  rw [withTheta, map_sum, map_sum, Finset.sum_eq_single (n, 0) (fun q hq hne => ?_)
    fun h => absurd (mem_antidiagonal.2 (add_zero n)) h]
  · rw [dividedPow_zero, mul_one, DirectSum.component.lof_self, ChordSpace.ofFramed_deframe]
  · obtain ⟨i, _ | k⟩ := q
    · exact absurd (by simpa using hq) hne
    rw [dividedPow, smul_pow, smul_smul, mul_smul_comm, map_smul, map_smul]
    simp only [pow_succ' _ k]
    rw [mul_left_comm (DirectSum.lof R ℕ _ _ _), ChordSpace.ofFramed_component_theta_mul,
      smul_zero]

/-- The doubling equation: if the deframed sequence, cut and doubled, times `exp (u/2)` glues to
the sequence, then doubling exchanges `exp (Θ/4)` for `exp Θ`. -/
theorem doubling_withTheta (j : ∀ i, ChordSpace R Skeleton.circle i)
    (hglue : ∀ n, ChordSpace.ofFramed R (glue isGluing_concat (ChordSeries.component R 2 n
      (ChordSeries.pullStrands (fun _ : Fin 2 => (0 : Fin 1))
          (ChordSeries.mk fun i => closeUpEquiv.symm (ChordSpace.deframe (j i))) *
        ChordSeries.expHalfChord 0 1))) = j n) (n : ℕ) :
    doubling R (withTheta (algebraMap ℚ R (1 / 4)) j n) = withTheta 1 j n := by
  set c := algebraMap ℚ R (1 / 4)
  -- the parts of `exp (u / 2)`
  have hexp : ∀ k, GradedCompletion.component k
      (ChordSeries.expHalfChord (R := R) (0 : Fin 2) 1) =
        dividedPow R k (algebraMap ℚ R (1 / 2) • strandChord R 0 1) := fun k => by
    have hpow : ∀ l m, GradedCompletion.component m
        ((algebraMap ℚ R (1 / 2) • ChordSeries.singleChord (0 : Fin 2) 1) ^ l) =
          if m = l then (algebraMap ℚ R (1 / 2) • strandChord R 0 1) ^ l else 0 := by
      intro l
      induction l with
      | zero => intro m; simp [GradedCompletion.component_one]
      | succ l ih =>
        intro m
        rw [pow_succ, GradedCompletion.component_mul]
        simp only [ih, map_smul, ← ChordSeries.lof_component]
        rcases m with _ | m
        · simp [ChordSeries.component_singleChord_of_ne _ _ zero_ne_one]
        rw [Finset.sum_eq_single (m, 1) (fun q hq hne => ?_) (by simp)]
        · split_ifs <;> simp_all [ChordSeries.component_singleChord, strandChord, pow_succ]
        · have h1 : q.2 ≠ 1 := fun h => hne (Prod.ext (by
            have := mem_antidiagonal.1 hq; omega) h)
          simp [ChordSeries.component_singleChord_of_ne _ _ h1]
    rw [ChordSeries.expHalfChord, GradedCompletion.exp, GradedCompletion.component_evalSeries,
      Finset.sum_eq_single k (fun l _ hl => by rw [hpow, if_neg hl.symm, smul_zero]) (by simp),
      hpow, if_pos rfl, PowerSeries.coeff_exp, dividedPow]
  have he : ∀ m (y z : ChordSum R 2),
      unframedGlue R m (y * (c • (strandChord R 0 0 + strandChord R 1 1)) * z) = 0 := by
    intro m y z
    simp [mul_add, add_mul, unframedGlue_mul_strandChord_mul]
  have hc : c • doubledCut R (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 1
      (ofDiagram R ChordDiagram.theta)) = algebraMap ℚ R (1 / 2) • strandChord R 0 1 +
        c • (strandChord R 0 0 + strandChord R 1 1) := by
    rw [doubledCut_theta, smul_add c _ ((2 : R) • _), smul_smul, add_comm,
      ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  -- the difference has no unframed part
  have hzero : ∀ m, ChordSpace.ofFramed R (DirectSum.component R ℕ _ m
      (doubling R (withTheta c j m) - withTheta 1 j m)) = 0 := fun m => by
    rw [map_sub, map_sub, ofFramed_component_withTheta, component_doubling]
    refine sub_eq_zero.2 ((Eq.trans ?_ (hglue m)))
    show unframedGlue R m (doubledCut R (withTheta c j m)) =
      unframedGlue R m (GradedCompletion.component m _)
    rw [GradedCompletion.component_mul, withTheta, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_dividedPow, map_smul, hc, hexp, ← ChordSeries.lof_component,
      ChordSeries.pullStrands, ChordSeries.component_mapHom, ChordSeries.component_mk,
      ← doubledCut_lof, dividedPow, dividedPow, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
      unframedGlue_mul_add_pow he]
  have step : ∀ m, chordDeletion (doubling R (withTheta c j m) - withTheta 1 j m) = 0 →
      doubling R (withTheta c j m) - withTheta 1 j m = 0 := fun m hd => by
    obtain ⟨a, ha⟩ := withTheta_mem_circleGrading c j m
    obtain ⟨b, hb⟩ := withTheta_mem_circleGrading (1 : R) j m
    have h0 := hzero m
    rw [← ha, ← hb, doubling_lof, ← map_sub] at hd h0 ⊢
    rw [DirectSum.component.lof_self] at h0
    rw [← deframe_ofFramed_of_chordDeletion_eq_zero _ hd, h0, map_zero, map_zero]
  have key : ∀ m, doubling R (withTheta c j m) - withTheta 1 j m = 0 := fun m => by
    induction m with
    | zero => exact step 0 (by simp [chordDeletion_doubling, chordDeletion_withTheta_zero])
    | succ m ih =>
      refine step (m + 1) ?_
      rw [map_sub, chordDeletion_doubling, chordDeletion_withTheta_succ,
        chordDeletion_withTheta_succ, map_smul, ← Nat.cast_smul_eq_nsmul R, smul_smul,
        ← map_natCast (algebraMap ℚ R), ← map_mul,
        show ((4 : ℕ) : ℚ) * (1 / 4) = 1 by norm_num, map_one, one_smul, one_smul, ih]
  exact sub_eq_zero.1 (key n)

end CircleChordSum

end Canon.FiniteType
