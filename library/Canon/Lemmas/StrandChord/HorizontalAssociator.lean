/-
Horizontal associators of chord diagrams are the values of Drinfeld associators.
-/
import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Associator.ThreeStrands
import Canon.Lemmas.Links3.StrandChord.HorizontalEmbedding
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Mathlib.RingTheory.Flat.Basic

/-!
# Horizontal associators

An associator of chord diagrams on three strands is horizontal when each of its chords joins two
different strands, all at different heights.  A horizontal chord diagram is a product of a power of
the central element `t₁₂ + t₁₃ + t₂₃` and a word in `t₁₂` and `t₂₃`, and deleting the middle strand
reads off the first factor.  So a group-like horizontal associator is `φ(t₁₂, t₂₃)` for a series `φ`
in two variables, and `φ` is a Drinfeld associator.

## Main results

* `StrandChord.isDrinfeldAssociator_of_isAssociator`: a group-like series `φ` is a Drinfeld
  associator if `φ(t₁₂, t₂₃)` is an associator.
* `StrandChord.exists_isDrinfeldAssociator`: a group-like horizontal associator is `φ(t₁₂, t₂₃)`
  for a Drinfeld associator `φ`.
-/

open ChordDiagram TensorProduct

noncomputable section

namespace StrandChord

variable (R : Type*) [CommRing R]

/-- The sum of the three chords between three strands. -/
def sumChords : HorizontalAlgebra R 3 :=
  HorizontalAlgebra.chord R 0 1 (by decide) + HorizontalAlgebra.chord R 0 2 (by decide) +
    HorizontalAlgebra.chord R 1 2 (by decide)

/-- The words in the chords between neighbouring strands. -/
def ofTwoChords : FreeAlgebra R (Fin 2) →ₐ[R] HorizontalAlgebra R 3 :=
  FreeAlgebra.lift R
    ![HorizontalAlgebra.chord R 0 1 (by decide), HorizontalAlgebra.chord R 1 2 (by decide)]

/-- The words in the chords between three strands. -/
def ofThreeChords : FreeAlgebra R (Fin 3) →ₐ[R] HorizontalAlgebra R 3 :=
  FreeAlgebra.lift R ![HorizontalAlgebra.chord R 0 1 (by decide),
    HorizontalAlgebra.chord R 0 2 (by decide), HorizontalAlgebra.chord R 1 2 (by decide)]

/-- The sum of the three chords between three strands is central. -/
theorem commute_sumChords (x : HorizontalAlgebra R 3) : Commute (sumChords R) x := by
  let t₁₂ := HorizontalAlgebra.chord R (0 : Fin 3) 1 (by decide)
  let t₁₃ := HorizontalAlgebra.chord R (0 : Fin 3) 2 (by decide)
  let t₂₃ := HorizontalAlgebra.chord R (1 : Fin 3) 2 (by decide)
  change Commute (t₁₂ + t₁₃ + t₂₃) x
  have c12 : Commute t₁₂ (t₁₃ + t₂₃) := HorizontalAlgebra.chord_mul_add 0 1 2 _ _ _
  have c13 : Commute t₁₃ (t₁₂ + t₂₃) := by
    have h1 := HorizontalAlgebra.chord_mul_add (k := R) (0 : Fin 3) 2 1 (by decide) (by decide)
      (by decide)
    rwa [HorizontalAlgebra.chord_comm R 2 1] at h1
  have c23 : Commute t₂₃ (t₁₂ + t₁₃) := by
    have h1 := HorizontalAlgebra.chord_mul_add (k := R) (1 : Fin 3) 2 0 (by decide) (by decide)
      (by decide)
    rwa [HorizontalAlgebra.chord_comm R 1 0, HorizontalAlgebra.chord_comm R 2 0] at h1
  have h12 : Commute (t₁₂ + t₁₃ + t₂₃) t₁₂ := by
    rw [add_assoc]; exact ((Commute.refl _).add_right c12).symm
  have h13 : Commute (t₁₂ + t₁₃ + t₂₃) t₁₃ := by
    rw [add_comm t₁₂, add_assoc]; exact ((Commute.refl _).add_right c13).symm
  have h23 : Commute (t₁₂ + t₁₃ + t₂₃) t₂₃ := by
    rw [add_comm]; exact ((Commute.refl _).add_right c23).symm
  refine HorizontalAlgebra.induction_on x (fun r => (Algebra.commutes r _).symm) (fun c => ?_)
    (fun _ _ h h' => h.add_right h') fun _ _ h h' => h.mul_right h'
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  change Commute _ (HorizontalAlgebra.chord R i j hij)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact h12 | exact h13 | exact h23
    | exact (HorizontalAlgebra.chord_comm R 0 1 _).symm ▸ h12
    | exact (congrArg (Commute _) (HorizontalAlgebra.chord_comm R 1 0 hij)).mpr h12
    | exact (congrArg (Commute _) (HorizontalAlgebra.chord_comm R 2 0 hij)).mpr h13
    | exact (congrArg (Commute _) (HorizontalAlgebra.chord_comm R 2 1 hij)).mpr h23

/-- The deletion of the middle one of three strands. -/
def deleteMiddle : HorizontalAlgebra R 3 →ₐ[R] HorizontalAlgebra R 2 :=
  HorizontalAlgebra.liftFamily
    (fun i j => if i = 1 ∨ j = 1 then 0 else HorizontalAlgebra.chord R (0 : Fin 2) 1 (by decide))
    (fun i j => by simp only [or_comm])
    (fun i j l _ _ _ => by split_ifs <;> simp [mul_add, add_mul])
    (fun i j l m _ _ _ _ _ _ => by split_ifs <;> first | rfl | simp)

/-- The chord between two strands goes to the sum of the three chords between three strands. -/
def ofTwoStrands : HorizontalAlgebra R 2 →ₐ[R] HorizontalAlgebra R 3 :=
  HorizontalAlgebra.liftFamily (fun _ _ => sumChords R) (fun _ _ => rfl)
    (fun _ _ _ _ _ _ => (commute_sumChords R _).eq)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)

theorem commute_ofTwoStrands (x : HorizontalAlgebra R 2) (y : HorizontalAlgebra R 3) :
    Commute (ofTwoStrands R x) y := by
  induction x using HorizontalAlgebra.induction_on with
  | algebraMap r => exact (AlgHom.commutes (ofTwoStrands R) r).symm ▸ Algebra.commutes r _
  | ι c =>
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    have h : ofTwoStrands R (HorizontalAlgebra.chord R i j hij) = sumChords R :=
      HorizontalAlgebra.liftFamily_chord ..
    exact h ▸ commute_sumChords R y
  | add _ _ h h' => exact (map_add (ofTwoStrands R) _ _) ▸ h.add_left h'
  | mul _ _ h h' => exact (map_mul (ofTwoStrands R) _ _) ▸ h.mul_left h'

/-- The chord diagrams on three strands are the products of powers of the sum of the chords and of
words in the chords between neighbouring strands. -/
theorem eq_sum_of_horizontalComul {ι : Type*} {s : Finset ι} {y : HorizontalAlgebra R 3}
    {a b : ι → HorizontalAlgebra R 3}
    (h : Published3.horizontalComul R 3 y = ∑ i ∈ s, a i ⊗ₜ[R] b i) :
    y = ∑ i ∈ s, ofTwoStrands R (deleteMiddle R (a i)) *
      ofTwoChords R (Associator.ofThreeStrands R (b i)) := by
  let m : HorizontalAlgebra R 3 ⊗[R] HorizontalAlgebra R 3 →ₐ[R] HorizontalAlgebra R 3 :=
    Algebra.TensorProduct.lift ((ofTwoStrands R).comp (deleteMiddle R))
      ((ofTwoChords R).comp (Associator.ofThreeStrands R))
      fun _ _ => commute_ofTwoStrands R _ _
  have hm (a b : HorizontalAlgebra R 3) : m (a ⊗ₜ b) = ofTwoStrands R (deleteMiddle R a) *
      ofTwoChords R (Associator.ofThreeStrands R b) :=
    Algebra.TensorProduct.lift_tmul ..
  have key : m.comp (Published3.horizontalComul R 3) = AlgHom.id R _ := by
    refine HorizontalAlgebra.algHom_ext fun c => ?_
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    have h1 : Published3.horizontalComul R 3 (HorizontalAlgebra.chord R i j hij) =
        HorizontalAlgebra.chord R i j hij ⊗ₜ 1 + 1 ⊗ₜ HorizontalAlgebra.chord R i j hij :=
      HorizontalAlgebra.liftAdd_ι _ _ _ _
    change m (Published3.horizontalComul R 3 (HorizontalAlgebra.chord R i j hij)) =
      HorizontalAlgebra.chord R i j hij
    rw [h1, map_add, hm, hm, map_one, map_one, map_one, map_one, one_mul, mul_one,
      Associator.ofThreeStrands_chord, deleteMiddle, HorizontalAlgebra.liftFamily_chord]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals simp [ofTwoStrands, ofTwoChords, sumChords]
    all_goals exact HorizontalAlgebra.chord_comm ..
  have := congrArg m h
  rw [← AlgHom.comp_apply, key, map_sum] at this
  simpa only [AlgHom.id_apply, hm] using this

/-! ### Drinfeld associators -/

section Field

open CompletedChordAlgebra Published3.HorizontalEmbedding

variable {K : Type*} [Field K] [CharZero K]
  {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}

/-- A series in two variables whose value is an associator of chord diagrams is a Drinfeld
associator. -/
theorem isDrinfeldAssociator_of_isAssociator (hG : Associator.IsGroupLike φ)
    (h : IsAssociator K (evalChords K 1 φ)) : Associator.IsDrinfeldAssociator (1 : K) φ := by
  have inj (n : ℕ) : Function.Injective (PowerSeries.map (toChords K n).toRingHom) :=
    PowerSeries.map_injective _ (toChords_injective n)
  have hu {n : ℕ} (i j : Fin n) (hij : i ≠ j) := toChords_chord (R := K) hij
  have hswap : ((permute K (Equiv.swap 0 2) (evalChords K 1 φ) :
      CompletedChordAlgebra K (Fin 3)) : PowerSeries (ChordAlgebra K (Fin 3))) =
      Associator.eval φ (ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2))
        (ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1)) := by
    refine coe_pull_evalChords _ ?_ ?_ <;>
      rw [ChordAlgebra.pull_symm_of_chord K _ (by decide), ChordAlgebra.of_chord_symm] <;> rfl
  have e12 : Associator.ofThreeStrands K (HorizontalAlgebra.chord K 0 1 (by decide)) =
    FreeAlgebra.ι K 0 := Associator.ofThreeStrands_chord ..
  have e13 : Associator.ofThreeStrands K (HorizontalAlgebra.chord K 0 2 (by decide)) =
    -FreeAlgebra.ι K 0 - FreeAlgebra.ι K 1 := Associator.ofThreeStrands_chord ..
  have e23 : Associator.ofThreeStrands K (HorizontalAlgebra.chord K 1 2 (by decide)) =
    FreeAlgebra.ι K 1 := Associator.ofThreeStrands_chord ..
  have hinv : Associator.eval φ (FreeAlgebra.ι K (1 : Fin 2)) (FreeAlgebra.ι K (0 : Fin 2)) *
      Associator.eval φ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 := by
    have h1 := congrArg Subtype.val h.permute_mul
    rw [Subalgebra.coe_mul, hswap, coe_evalChords, one_smul, one_smul, ← hu 1 2 (by decide),
      ← hu 0 1 (by decide), ← Associator.map_eval, ← Associator.map_eval, ← map_mul] at h1
    have h2 := inj 3 (h1.trans (map_one _).symm)
    have h3 := congrArg (PowerSeries.map (Associator.ofThreeStrands K).toRingHom) h2
    simpa only [map_mul, map_one, Associator.map_eval, e12, e23] using h3
  have swap (a b : FreeAlgebra K (Fin 2)) :
      Associator.eval φ b a * Associator.eval φ a b = 1 := by
    have h1 := congrArg (PowerSeries.map (FreeAlgebra.lift K ![a, b]).toRingHom) hinv
    simpa only [map_mul, map_one, Associator.map_eval, FreeAlgebra.lift_ι_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h1
  refine ⟨?_, ?_, hG, hinv⟩
  · have h1 := congrArg Subtype.val h.hexagon
    unfold double permute at h1
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      coe_pull_evalChords _ (x := ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2))
        (y := ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2)),
      coe_pull_evalChords _ (x := ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1))
        (y := ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2)),
      coe_pull, coe_rMatrix, PowerSeries.map_halfExp, coe_rMatrix, coe_rMatrix, coe_evalChords,
      one_smul, one_smul,
      show ChordAlgebra.pull K (fun a => some (Fin.predAbove (1 : Fin 2) a))
          (ChordAlgebra.of K (Fin 2) (Diagram.chord 0 1)) =
          ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1) +
            ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2) by
        rw [ChordAlgebra.pull_of_chord K _ (by decide)]
        simp +decide [Finset.sum_filter, Fin.sum_univ_three]] at h1
    · rw [← hu 0 1 (by decide), ← hu 0 2 (by decide), ← hu 1 2 (by decide), ← map_add] at h1
      simp only [← Associator.map_eval, ← PowerSeries.map_halfExp, ← map_mul] at h1
      have h2 := congrArg (PowerSeries.map ((FreeAlgebra.lift K ![FreeAlgebra.ι K (1 : Fin 2),
        FreeAlgebra.ι K 0]).comp (Associator.ofThreeStrands K)).toRingHom) (inj 3 h1)
      simp only [map_mul, Associator.map_eval, PowerSeries.map_halfExp, AlgHom.comp_apply, map_add,
        map_sub, map_neg, e12, e13, e23, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h2
      obtain ⟨A, hA⟩ : ∃ A, A = FreeAlgebra.ι K (0 : Fin 2) := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, B = FreeAlgebra.ι K (1 : Fin 2) := ⟨_, rfl⟩
      rw [← hA, ← hB, show -B - A = -A - B by abel, show B + (-A - B) = -A by abel] at h2
      rw [← hA, ← hB] at hinv ⊢
      simp only [Associator.expSeries_half]
      calc _ = PowerSeries.halfExp K A * Associator.eval φ (-A - B) A *
            (PowerSeries.halfExp K (-A - B) * Associator.eval φ B (-A - B) *
              PowerSeries.halfExp K B) * Associator.eval φ A B := by simp only [mul_assoc]
        _ = PowerSeries.halfExp K A *
              (Associator.eval φ (-A - B) A * Associator.eval φ A (-A - B)) *
            PowerSeries.halfExp K (-A) * (Associator.eval φ B A * Associator.eval φ A B) := by
          rw [← h2]
          simp only [mul_assoc]
        _ = 1 := by rw [swap, hinv, mul_one, mul_one, PowerSeries.halfExp_mul_neg]
    all_goals rw [ChordAlgebra.pull_symm_of_chord K _ (by decide)]
    · exact (ChordAlgebra.of_chord_symm K _ _).trans rfl
    · rfl
    · rfl
    · exact (ChordAlgebra.of_chord_symm K _ _).trans rfl
  · have h1 := congrArg Subtype.val h.pentagon
    unfold addStrand double at h1
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      coe_pull_evalChords _ (x := toChords K 4 (HorizontalAlgebra.chord K 1 2 (by decide)))
        (y := toChords K 4 (HorizontalAlgebra.chord K 2 3 (by decide))),
      coe_pull_evalChords _ (x := toChords K 4 (HorizontalAlgebra.chord K 0 1 (by decide) +
          HorizontalAlgebra.chord K 0 2 (by decide)))
        (y := toChords K 4 (HorizontalAlgebra.chord K 1 3 (by decide) +
          HorizontalAlgebra.chord K 2 3 (by decide))),
      coe_pull_evalChords _ (x := toChords K 4 (HorizontalAlgebra.chord K 0 1 (by decide)))
        (y := toChords K 4 (HorizontalAlgebra.chord K 1 2 (by decide))),
      coe_pull_evalChords _ (x := toChords K 4 (HorizontalAlgebra.chord K 0 1 (by decide)))
        (y := toChords K 4 (HorizontalAlgebra.chord K 1 2 (by decide) +
          HorizontalAlgebra.chord K 1 3 (by decide))),
      coe_pull_evalChords _ (x := toChords K 4 (HorizontalAlgebra.chord K 0 2 (by decide) +
          HorizontalAlgebra.chord K 1 2 (by decide)))
        (y := toChords K 4 (HorizontalAlgebra.chord K 2 3 (by decide)))] at h1
    · simp only [← Associator.map_eval, ← map_mul] at h1
      exact (inj 4 h1).symm
    all_goals
      simp only [map_add, hu]
      rw [ChordAlgebra.pull_of_chord K _ (by decide)]
      simp +decide [Finset.sum_filter, Fin.sum_univ_four]

omit [CharZero K] in
/-- A combination of horizontal chord diagrams on three strands is a polynomial in the chords. -/
theorem exists_lift_eq_of_mem_horizontalPart {d : ℕ} {x : ChordAlgebra K (Fin 3)}
    (hx : x ∈ ChordAlgebra.horizontalPart K (Fin 3) d) :
    ∃ w ∈ FreeAlgebra.gradedPart K (Fin 3) d,
      toChords K 3 (ofThreeChords K w) = x := by
  obtain ⟨L, hL⟩ : ∃ L, L = (toChords K 3).comp (ofThreeChords K) := ⟨_, rfl⟩
  suffices ChordAlgebra.horizontalPart K (Fin 3) d ≤
      (FreeAlgebra.gradedPart K (Fin 3) d).map L.toLinearMap by
    obtain ⟨w, hw, h⟩ := this hx
    exact ⟨w, hw, by subst hL; exact h⟩
  rw [ChordAlgebra.horizontalPart, FreeAlgebra.gradedPart, Submodule.map_pow]
  refine pow_le_pow_left' ?_ d
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, j, hij, rfl⟩
  have h0 : L (FreeAlgebra.ι K 0) = ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1) := by
    simp [hL, ofThreeChords, toChords_chord]
  have h1 : L (FreeAlgebra.ι K 1) = ChordAlgebra.of K (Fin 3) (Diagram.chord 0 2) := by
    simp [hL, ofThreeChords, toChords_chord]
  have h2 : L (FreeAlgebra.ι K 2) = ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2) := by
    simp [hL, ofThreeChords, toChords_chord]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact ⟨_, ⟨0, rfl⟩, h0⟩ | exact ⟨_, ⟨1, rfl⟩, h1⟩ | exact ⟨_, ⟨2, rfl⟩, h2⟩
    | exact ⟨_, ⟨0, rfl⟩, h0.trans (ChordAlgebra.of_chord_symm K _ _)⟩
    | exact ⟨_, ⟨1, rfl⟩, h1.trans (ChordAlgebra.of_chord_symm K _ _)⟩
    | exact ⟨_, ⟨2, rfl⟩, h2.trans (ChordAlgebra.of_chord_symm K _ _)⟩

omit [CharZero K] in
/-- The inclusion of the horizontal chord diagrams respects the coproducts. -/
theorem comul_toChords {n : ℕ} (y : HorizontalAlgebra K n) :
    ChordAlgebra.comul K (Fin n) (toChords K n y) =
      TensorProduct.map (toChords K n).toLinearMap (toChords K n).toLinearMap
        (Published3.horizontalComul K n y) := by
  refine AlgHom.congr_fun (φ₁ := (comulHom K).comp (toChords K n))
    (φ₂ := (Algebra.TensorProduct.map (toChords K n) (toChords K n)).comp
      (Published3.horizontalComul K n)) (HorizontalAlgebra.algHom_ext fun c => ?_) y
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  have h1 : Published3.horizontalComul K n (HorizontalAlgebra.chord K i j hij) =
      HorizontalAlgebra.chord K i j hij ⊗ₜ 1 + 1 ⊗ₜ HorizontalAlgebra.chord K i j hij :=
    HorizontalAlgebra.liftAdd_ι _ _ _ _
  change ChordAlgebra.comul K (Fin n) (toChords K n (HorizontalAlgebra.chord K i j hij)) =
    Algebra.TensorProduct.map (toChords K n) (toChords K n)
      (Published3.horizontalComul K n (HorizontalAlgebra.chord K i j hij))
  rw [h1, toChords_chord, ChordAlgebra.comul_of_chord, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, toChords_chord]

omit [CharZero K] in
/-- The deletion of the middle strand commutes with the inclusion of the horizontal diagrams. -/
theorem toChords_deleteMiddle (y : HorizontalAlgebra K 3) :
    toChords K 2 (deleteMiddle K y) =
      ChordAlgebra.pull K (fun a : Fin 2 => some ((1 : Fin 3).succAbove a)) (toChords K 3 y) := by
  refine AlgHom.congr_fun (φ₁ := (toChords K 2).comp (deleteMiddle K))
    (φ₂ := (ChordAlgebra.pull K fun a : Fin 2 => some ((1 : Fin 3).succAbove a)).comp
      (toChords K 3)) (HorizontalAlgebra.algHom_ext fun c => ?_) y
  obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
  change toChords K 2 (deleteMiddle K (HorizontalAlgebra.chord K i j hij)) =
    ChordAlgebra.pull K _ (toChords K 3 (HorizontalAlgebra.chord K i j hij))
  rw [toChords_chord, ChordAlgebra.pull_of_chord K _ hij, deleteMiddle,
    HorizontalAlgebra.liftFamily_chord]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals simp +decide [Finset.sum_filter, toChords_chord]
  all_goals exact ChordAlgebra.of_chord_symm K _ _

/-- **Horizontal associators.**  A group-like associator of chord diagrams all of whose chords are
horizontal is the value `φ(t₁₂, t₂₃)` of a Drinfeld associator `φ`. -/
theorem exists_isDrinfeldAssociator {x : CompletedChordAlgebra K (Fin 3)}
    (hx : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart K (Fin 3)) d x ∈
      ChordAlgebra.horizontalPart K (Fin 3) d) (hG : IsGroupLike x) (h : IsAssociator K x) :
    ∃ φ, Associator.IsDrinfeldAssociator (1 : K) φ ∧ evalChords K 1 φ = x := by
  choose w hw hwx using fun d => exists_lift_eq_of_mem_horizontalPart (hx d)
  obtain ⟨y, hy⟩ : ∃ y, y = fun d => ofThreeChords K (w d) := ⟨_, rfl⟩
  have hyx (d : ℕ) : toChords K 3 (y d) =
      GradedCompletion.component (ChordAlgebra.degreePart K (Fin 3)) d x := by rw [hy, hwx]
  -- the terms are those of a group-like series of horizontal diagrams
  have hcomul (d : ℕ) : Published3.horizontalComul K 3 (y d) =
      ∑ p ∈ Finset.antidiagonal d, y p.1 ⊗ₜ[K] y p.2 := by
    have hinj : Function.Injective (TensorProduct.map (toChords K 3).toLinearMap
        (toChords K 3).toLinearMap) :=
      TensorProduct.map_injective_of_flat_flat _ _ (toChords_injective 3) (toChords_injective 3)
    refine hinj ?_
    rw [← comul_toChords, hyx, hG.comul_component, map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hyx, hyx]
  -- deleting the middle strand gives `1`
  have hdel (d : ℕ) : deleteMiddle K (y d) = if d = 0 then 1 else 0 := by
    refine toChords_injective 2 ?_
    have h1 := congrArg (GradedCompletion.component (ChordAlgebra.degreePart K (Fin 2)) d)
      h.delete_one
    rw [delete, CompletedChordAlgebra.pull, GradedCompletion.component_map,
      GradedCompletion.component_one, ← hyx] at h1
    rw [toChords_deleteMiddle, h1, apply_ite (toChords K 2), map_one, map_zero]
  have hy' (d : ℕ) : ofTwoChords K (Associator.ofThreeStrands K (y d)) = y d := by
    conv_rhs => rw [eq_sum_of_horizontalComul K (hcomul d)]
    rw [Finset.sum_eq_single_of_mem (0, d) (by simp), hdel, if_pos rfl, map_one, one_mul]
    intro p hp hp0
    rw [hdel, if_neg fun h0 => hp0 (Prod.ext h0 (by simpa [h0] using hp)), map_zero, zero_mul]
  have hmem (d : ℕ) : Associator.ofThreeStrands K (y d) ∈ FreeAlgebra.gradedPart K (Fin 2) d := by
    rw [hy, ← AlgHom.comp_apply, ← FreeAlgebra.lift_comp_ι ((Associator.ofThreeStrands K).comp _)]
    refine FreeAlgebra.lift_mem_of_mem_gradedPart (fun a => ?_) d _ (hw d)
    have h1 (i : Fin 2) : FreeAlgebra.ι K i ∈ FreeAlgebra.gradedPart K (Fin 2) 1 := by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨i, rfl⟩
    fin_cases a <;> simp [ofThreeChords, Associator.ofThreeStrands_chord, h1, sub_mem]
  let φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)) :=
    ⟨PowerSeries.mk fun d => Associator.ofThreeStrands K (y d), fun d => by
      rw [PowerSeries.coeff_mk]
      exact hmem d⟩
  have hφ (d : ℕ) : GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) d φ =
      Associator.ofThreeStrands K (y d) :=
    PowerSeries.coeff_mk d fun d => Associator.ofThreeStrands K (y d)
  have hφx : evalChords K 1 φ = x := by
    refine GradedCompletion.ext fun d => ?_
    rw [evalChords, GradedCompletion.component_map, hφ, ← hyx]
    conv_rhs => rw [← hy' d]
    exact AlgHom.congr_fun (φ₂ := (toChords K 3).comp (FreeAlgebra.lift K _))
      (FreeAlgebra.hom_ext (funext fun a => by
        fin_cases a <;> simp [toChords_chord])) _
  refine ⟨φ, isDrinfeldAssociator_of_isAssociator ?_ (hφx ▸ h), hφx⟩
  refine (Associator.isGroupLike_iff_threeStrands φ).2 ?_
  rw [ofTwoChords] at hy'
  simp only [Associator.coeff_eval, hφ, hy']
  exact ⟨toChords_injective 3 (by rw [hyx, hG.component_zero, map_one]), hcomul⟩

end Field

end StrandChord
