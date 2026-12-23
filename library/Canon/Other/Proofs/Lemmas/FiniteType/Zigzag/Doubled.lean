import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Turns
import Canon.Other.Proofs.Lemmas.FiniteType.Doubling.Equation
import Canon.Other.Proofs.Lemmas.FiniteType.Zigzag.Framing

/-!
# The doubled inverse of a zigzag

The inverse of the value of a zigzag, cut, doubled and twisted by half a chord, glues to itself.
On the circle of four strands a copy of the inverse cancels the zigzag. Doubled, with chords at
the turns, the one side reduces to two zigzags and the doubled inverse, the other to one zigzag.

## Main results

* `Canon.FiniteType.DoubledZigzag.ofFramed_glue_doubled_inverse`
-/

noncomputable section

namespace Canon.FiniteType.DoubledZigzag

open Gluing StrandBlocks HorizontalChordAlgebra
open FramedChordSpace (closeUpEquiv glue circleOne)

variable {R : Type*} [CommRing R]

/-- One strand, upwards. -/
def singlePath : Fin 1 → List (Fin 1 × Bool) := fun _ => [(0, true)]

/-- One upward strand glues to a circle. -/
theorem isGluing_singlePath : IsGluing singlePath := fun s => by revert s; decide

/-- Gluing one strand closes it. -/
theorem glue_singlePath {n : ℕ} (x : FramedChordSpace R (Skeleton.strands 1) n) :
    glue isGluing_singlePath x = closeUpEquiv x := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.glue_ofDiagram_mk, FramedChordSpace.closeUpEquiv_ofDiagram,
      ChordDiagram.closeUp_mk, glueClass_circle, ← ChordWord.classOf_word_fin]
    rw [show glueSign singlePath w.word = 1 by simp [glueSign_circle, singlePath], one_smul]
    refine congrArg _ (funext fun c => ?_)
    rcases c with c | c
    · simp [singlePath, piece, ChordWord.closeUp, Subsingleton.elim c 0]
    · exact c.elim0
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- No chords glue to no chords. -/
theorem glueCircle_one {m : ℕ} {p : Fin 1 → List (Fin m × Bool)} (hp : IsGluing p) :
    ChordSeries.glueCircle hp (1 : ChordSeries R m) = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [ChordSeries.gradedComponent_glueCircle, GradedCompletion.component_one,
    GradedCompletion.component_one]
  split_ifs
  swap
  · exact map_zero _
  refine (ChordSum.glueCircle_lof hp FramedChordSpace.one).trans ?_
  refine congrArg (DirectSum.lof R ℕ (FramedChordSpace R Skeleton.circle) 0) ?_
  show glue hp (FramedChordSpace.ofDiagram R (ChordDiagram.mk (ChordWord.empty _))) =
    closeUpEquiv (FramedChordSpace.ofDiagram R (ChordDiagram.mk (ChordWord.empty _)))
  rw [FramedChordSpace.glue_ofDiagram_mk, FramedChordSpace.closeUpEquiv_ofDiagram,
    ChordDiagram.closeUp_mk, glueClass_circle, ← ChordWord.classOf_word_fin,
    show glueSign p (ChordWord.empty (Skeleton.strands m)).word = 1 by
      simp [glueSign_circle, ChordWord.empty], one_smul]
  exact congrArg _ (funext fun c =>
    (List.eq_nil_iff_forall_not_mem.2 fun a => a.elim0).trans
      (List.eq_nil_iff_forall_not_mem.2 fun a => a.elim0).symm)

/-- Series at the caps and at the cups see of a doubled series only its glued circle. -/
theorem glueCircle_pullStrands_series_congr {u v : gradedCompletion (degree R 8)}
    (hu : u ∈ seriesInside (R := R) {2, 3, 4, 5}) (hv : v ∈ seriesInside (R := R) {0, 1, 2, 3})
    (x y : ChordSeries R 4)
    (h : ChordSeries.glueCircle isGluing_slidePath x =
      ChordSeries.glueCircle isGluing_slidePath y) :
    ChordSeries.glueCircle isGluing_doublePath
        (toChordSeries u * ChordSeries.pullStrands pairStrand x * toChordSeries v) =
      ChordSeries.glueCircle isGluing_doublePath
        (toChordSeries u * ChordSeries.pullStrands pairStrand y * toChordSeries v) := by
  refine GradedCompletion.ext fun n => ?_
  simp only [ChordSeries.gradedComponent_glueCircle, GradedCompletion.component_mul,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  simp only [toChordSeries, GradedCompletion.component_map]
  simp only [← ChordSeries.lof_component, ChordSeries.component_pullStrands]
  set a := ChordSeries.component R 4 r.2 x
  set b := ChordSeries.component R 4 r.2 y
  have hab : glue isGluing_slidePath a = glue isGluing_slidePath b := by
    simpa [a, b] using congrArg (CircleChordSeries.component R r.2) h
  let T := toChordAlgebra (R := R) (m := 8)
  let P := fun z : FramedChordSpace R (Skeleton.strands 4) r.2 =>
    DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands 8)) r.2
      (FramedChordSpace.pullStrands pairStrand z)
  let G := ChordSum.glueCircle (R := R) isGluing_doublePath
  show G (T _ * P a * T _) = G (T _ * P b * T _)
  refine chordsInside_induction
    (G ∘ₗ LinearMap.mulRight R (T (GradedCompletion.component q.2 v)) ∘ₗ
      LinearMap.mulRight R (P a) ∘ₗ T.toLinearMap)
    (G ∘ₗ LinearMap.mulRight R (T (GradedCompletion.component q.2 v)) ∘ₗ
      LinearMap.mulRight R (P b) ∘ₗ T.toLinearMap) (fun U hU => ?_) (hu r.1)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]
  refine chordsInside_induction
    (G ∘ₗ LinearMap.mulLeft R (T (chordWordProd R U) * P a) ∘ₗ T.toLinearMap)
    (G ∘ₗ LinearMap.mulLeft R (T (chordWordProd R U) * P b) ∘ₗ T.toLinearMap)
    (fun V hV => ?_) (hv q.2)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  exact glueCircle_pullStrands_congr hU hV a b hab

variable {Φ : FreeSeries R (Fin 2)}

/-- The regrouping of the first three of four strands, pulled back. -/
theorem pullStrands_extendStrands_assoc (f : Fin 8 → Fin 4) :
    ChordSeries.pullStrands f (ChordSeries.extendStrands Fin.castSuccEmb
        (toChordSeries (assoc ({0} : Finset (Fin 3)) {1} {2} Φ))) =
      toChordSeries (assoc (preimage (fun a => some (f a)) {0})
        (preimage (fun a => some (f a)) {1}) (preimage (fun a => some (f a)) {2}) Φ) := by
  rw [extendStrands_assoc Φ _ (by decide), pullStrands_toChordSeries f _ (fun _ => rfl),
    strandMapSeries_assoc]
  rfl

/-- Series on the free strands commute with the regroupings of the others. -/
theorem commute_freeStrands_assoc (w : ChordSeries R 2) {f : Fin 8 → Fin 4}
    (hf : ∀ a, f (freeStrands a) = 3) {A B C : Finset (Fin 8)}
    (hA : preimage (fun a => some (f a)) {0} = A) (hB : preimage (fun a => some (f a)) {1} = B)
    (hC : preimage (fun a => some (f a)) {2} = C) :
    Commute (ChordSeries.extendStrands freeStrands w) (toChordSeries (assoc A B C Φ)) := by
  rw [← hA, ← hB, ← hC, ← pullStrands_extendStrands_assoc]
  exact ChordSeries.commute_extendStrands_pullStrands f freeStrands 3 hf w _

variable [Algebra ℚ R]

/-- The half-twist of two strands is the exponential of half their chord. -/
theorem toChordSeries_halfBraid_singleton {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    toChordSeries (halfBraid (R := R) {i} {j} 1) = ChordSeries.expHalfChord i j := by
  rw [halfBraid, expHalf_congr (y := chordSeries i j) (by simp [pairChord]),
    toChordSeries_expHalf_chord i j h]

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- An inverse of the framed zigzag, cut, doubled and twisted, undoes one of two zigzags. -/
theorem zigzagValue_mul_glue_doubled (C : ChordSeries R 1)
    (hC : ChordSeries.glueCircle isGluing_singlePath C * ChordSeries.glueCircle
      zigzagLoop.isGluing_path (toChordSeries (assoc {0} {1} {2} Φ)) = 1) :
    zigzagValue Φ * zigzagValue Φ * ChordSeries.glueUnframed isGluing_concat
        (ChordSeries.pullStrands (fun _ : Fin 2 => (0 : Fin 1)) C *
          ChordSeries.expHalfChord 0 1) = zigzagValue Φ := by
  let last : Fin 1 ↪ Fin 4 := ⟨fun _ => 3, fun a b _ => Subsingleton.elim a b⟩
  set Z := toChordSeries (assoc ({0} : Finset (Fin 3)) {1} {2} Φ)
  set x := ChordSeries.extendStrands last C * ChordSeries.extendStrands Fin.castSuccEmb Z
  set w := ChordSeries.pullStrands (fun _ : Fin 2 => (0 : Fin 1)) C
  set N := ChordSeries.extendStrands freeStrands w
  set e := ChordSeries.expHalfChord (R := R) (0 : Fin 2) 1
  set E : gradedCompletion (degree R 8) := halfBraid {0} {1} 1
  have hE : toChordSeries E = ChordSeries.extendStrands topPair e := by
    rw [toChordSeries_halfBraid_singleton (by decide), ChordSeries.extendStrands_expHalfChord]
    rfl
  have hslide : ChordSeries.glueCircle isGluing_slidePath x =
      ChordSeries.glueCircle isGluing_slidePath 1 := by
    rw [glueCircle_one, ← hC]
    exact ChordSeries.glueCircle_extendStrands_mul isGluing_slidePath isGluing_singlePath
      zigzagLoop.isGluing_path last Fin.castSuccEmb (by decide) ⟨3, by decide⟩ C Z
  have hu : capPart Φ ∈ seriesInside (R := R) {2, 3, 4, 5} :=
    mul_mem (assoc_mem_seriesInside (by decide) (by decide) (by decide))
      (assoc_mem_seriesInside (by decide) (by decide) (by decide))
  have hv : E * cupPart Φ ∈ seriesInside (R := R) {0, 1, 2, 3} :=
    mul_mem (halfBraid_mem_seriesInside (by decide) (by decide) _)
      (mul_mem (assoc_mem_seriesInside (by decide) (by decide) (by decide))
        (assoc_mem_seriesInside (by decide) (by decide) (by decide)))
  have key := congrArg CircleChordSeries.unframe
    (glueCircle_pullStrands_series_congr hu hv x 1 hslide)
  -- the doubled side
  have hx : ChordSeries.pullStrands pairStrand x = N * toChordSeries (middle Φ) := by
    rw [map_mul, ChordSeries.pullStrands_extendStrands pairStrand last freeStrands
      (fun _ => 0) (by decide), pullStrands_extendStrands_assoc]
    rw [show preimage (fun a => some (pairStrand a)) {0} = ({0, 1} : Finset (Fin 8)) by decide,
      show preimage (fun a => some (pairStrand a)) {1} = ({2, 3} : Finset (Fin 8)) by decide,
      show preimage (fun a => some (pairStrand a)) {2} = ({4, 5} : Finset (Fin 8)) by decide]
    rfl
  have hN₁ : Commute N (toChordSeries (middle Φ)) :=
    commute_freeStrands_assoc w (f := pairStrand) (by decide) (by decide) (by decide) (by decide)
  have hN₂ : Commute N (toChordSeries (E * cupPart Φ)) := by
    rw [map_mul, cupPart, map_mul, hE]
    exact (ChordSeries.commute_extendStrands_of_disjoint freeStrands topPair
        (by decide) _ _).mul_right
      ((commute_freeStrands_assoc w (f := ![2, 1, 0, 0, 3, 3, 3, 3]) (by decide) (by decide)
        (by decide) (by decide)).mul_right
      (commute_freeStrands_assoc w (f := ![3, 0, 1, 2, 3, 3, 3, 3]) (by decide) (by decide)
        (by decide) (by decide)))
  have cE : Commute E (capPart Φ * middle Φ) :=
    (commute_of_disjoint (halfBraid_mem_seriesInside (S := {0, 1}) (by decide) (by decide) _)
      hu (by decide)).mul_right
      (commute_assoc_of_mem (halfBraid_mem_seriesInside (S := {0, 1}) (by decide) (by decide) _)
        (.inl le_rfl) (by decide) (by decide) (by decide))
  have hl : toChordSeries (capPart Φ) * ChordSeries.pullStrands pairStrand x *
      toChordSeries (E * cupPart Φ) =
        toChordSeries (E * (capPart Φ * middle Φ * cupPart Φ)) * N := by
    rw [hx, hN₁.eq, ← mul_assoc, mul_assoc _ N, hN₂.eq, ← mul_assoc, ← map_mul, ← map_mul,
      ← mul_assoc, ← mul_assoc, ← cE.eq, mul_assoc E]
  have hleft : ChordSeries.glueUnframed isGluing_doublePath (toChordSeries (capPart Φ) *
      ChordSeries.pullStrands pairStrand x * toChordSeries (E * cupPart Φ)) =
        zigzagValue Φ * zigzagValue Φ * ChordSeries.glueUnframed isGluing_concat (w * e) := by
    rw [hl]
    refine (glueUnframed_doubled_regrouping hΦ
      (halfBraid_mem_seriesInside (by decide) (by decide) _) w).trans ?_
    rw [map_mul toChordSeries, hE, mul_assoc, glueUnframed_topPair_mul, mul_assoc, ← map_mul,
      glueUnframed_two_zigzags]
  -- the other side
  have hext : ∀ (ι : Fin 4 ↪ Fin 8) (g : Fin 8 → Option (Fin 4)),
      (∀ a i, g a = some i ↔ ι i = a) → ∀ A B C : Finset (Fin 4),
      ChordSeries.extendStrands ι (toChordSeries (assoc A B C Φ)) =
        toChordSeries (assoc (preimage g A) (preimage g B) (preimage g C) Φ) :=
        fun ι g hg A B C => by
    rw [extendStrands_toChordSeries ι g hg, strandMapSeries_assoc]
  have hcap : toChordSeries (capPart Φ) = ChordSeries.extendStrands capStrands
      (toChordSeries (assoc {3} {2} {1} Φ * assoc {0} {1} {2, 3} Φ)) := by
    rw [map_mul, map_mul,
      hext capStrands ![none, none, some 0, some 1, some 2, some 3, none, none] (by decide),
      hext capStrands ![none, none, some 0, some 1, some 2, some 3, none, none] (by decide),
      capPart, map_mul]
    rfl
  have hcup : toChordSeries (cupPart Φ) = ChordSeries.extendStrands cupStrands
      (toChordSeries (assoc {2, 3} {1} {0} Φ * assoc {1} {2} {3} Φ)) := by
    rw [map_mul, map_mul,
      hext cupStrands ![some 0, some 1, some 2, some 3, none, none, none, none] (by decide),
      hext cupStrands ![some 0, some 1, some 2, some 3, none, none, none, none] (by decide),
      cupPart, map_mul]
    rfl
  have hturn : ∀ A B C : Finset (Fin 4), ChordSeries.extendStrands turnCupStrands
      (toChordSeries (assoc A B C Φ)) = toChordSeries (assoc
        (preimage ![some 2, some 3, some 1, some 0] A)
        (preimage ![some 2, some 3, some 1, some 0] B)
        (preimage ![some 2, some 3, some 1, some 0] C) Φ) := fun A B C => by
    rw [extendStrands_toChordSeries turnCupStrands ![some 2, some 3, some 1, some 0] (by decide),
      strandMapSeries_assoc]
  have hright : ChordSeries.glueUnframed isGluing_doublePath (toChordSeries (capPart Φ) *
      ChordSeries.pullStrands pairStrand 1 * toChordSeries (E * cupPart Φ)) = zigzagValue Φ := by
    rw [map_one, mul_one, map_mul toChordSeries E, ← mul_assoc, hE, hcap, hcup,
      glueUnframed_turns, map_mul toChordSeries (assoc {2, 3} {1} {0} Φ),
      map_mul (ChordSeries.extendStrands turnCupStrands), hturn, hturn,
      ChordSeries.extendStrands_expHalfChord, ← toChordSeries_halfBraid_singleton (by decide),
      ← map_mul, ← map_mul, ← map_mul]
    exact glueUnframed_nested_crossing hΦ
  exact hleft.symm.trans (key.trans hright)

/-- The inverse of the value of the zigzag, cut, doubled and twisted, glues to itself. -/
theorem ofFramed_glue_doubled_inverse {J : UnframedCircleSeries R}
    (hJ : J * zigzagValue Φ = 1) (n : ℕ) :
    ChordSpace.ofFramed R (glue isGluing_concat (ChordSeries.component R 2 n
      (ChordSeries.pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (ChordSeries.mk fun i =>
          closeUpEquiv.symm (ChordSpace.deframe (UnframedCircleSeries.component R i J))) *
        ChordSeries.expHalfChord 0 1))) = UnframedCircleSeries.component R n J := by
  set C : ChordSeries R 1 := ChordSeries.mk fun i =>
    closeUpEquiv.symm (ChordSpace.deframe (UnframedCircleSeries.component R i J))
  have hC : ChordSeries.glueCircle isGluing_singlePath C = CircleChordSeries.mk fun i =>
      ChordSpace.deframe (UnframedCircleSeries.component R i J) :=
    CircleChordSeries.ext fun i => by simp [C, glue_singlePath]
  have h := zigzagValue_mul_glue_doubled hΦ C
    (by rw [hC]; exact deframe_mul_glueCircle_zigzag hΦ hJ)
  set F := ChordSeries.glueUnframed isGluing_concat
    (ChordSeries.pullStrands (fun _ : Fin 2 => (0 : Fin 1)) C * ChordSeries.expHalfChord 0 1)
    with hF
  have hzF : zigzagValue Φ * F = 1 := by
    have h' := congrArg (J * ·) h
    simp only [← mul_assoc, hJ, one_mul] at h'
    exact h'
  have hFJ : F = J := by rw [← one_mul F, ← hJ, mul_assoc, hzF, mul_one]
  rw [← hFJ, hF, ChordSeries.glueUnframed, LinearMap.comp_apply,
    CircleChordSeries.component_unframe, ChordSeries.component_glueCircle]

end Canon.FiniteType.DoubledZigzag
