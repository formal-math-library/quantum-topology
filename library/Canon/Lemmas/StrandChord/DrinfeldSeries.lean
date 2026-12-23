/-
The element `φ(t₁₂, t₂₃)` of a Drinfeld associator is an associator of chord diagrams on strands.
-/
import Canon.Associator.Drinfeld
import Canon.Lemmas.Associator.GroupLike
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Canon.Lemmas.StrandChord.Horizontal
import Canon.StrandChord.Associator
import Canon.StrandChord.KZAssociator

/-!
# Drinfeld associators as associators of chord diagrams

A series `φ(A, B)` gives the element `φ(c t₁₂, c t₂₃)` of the completed algebra of chord
diagrams on three strands.  For a group-like series this element has coproduct equal to its
square; for a Drinfeld associator with parameter `1` and `c = 1` it satisfies the axioms of an
associator.  The chords satisfy the infinitesimal braid relations, so every axiom is the value of
the corresponding relation of the series.

## Main results

* `Associator.IsDrinfeldAssociator.component_one`: a Drinfeld associator has no term of degree
  one.
* `StrandChord.CompletedChordAlgebra.isComulSquare_evalChords`: the value of a group-like series
  has coproduct equal to its square.
* `StrandChord.isAssociator_evalChords`: the value of a Drinfeld associator with parameter `1` is
  an associator.
-/

open scoped TensorProduct

namespace Associator

variable {k : Type*} [CommRing k] [Algebra ℚ k] {μ : k}
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- A Drinfeld associator has no term of degree one: its values at `(A, 0)` and at `(0, B)` are
`1`. -/
theorem IsDrinfeldAssociator.component_one (h : IsDrinfeldAssociator μ φ) :
    GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 1 φ = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, p = GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) 1 φ :=
    ⟨_, rfl⟩
  have hl : FreeAlgebra.lift k ![FreeAlgebra.ι k (0 : Fin 2), 0] p = 0 := by
    have e := congrArg (PowerSeries.coeff 1) (h.eval_left (FreeAlgebra.ι k (0 : Fin 2)))
    rwa [coeff_eval, PowerSeries.coeff_one, if_neg one_ne_zero, ← hp] at e
  have hr : FreeAlgebra.lift k ![0, FreeAlgebra.ι k (1 : Fin 2)] p = 0 := by
    have e := congrArg (PowerSeries.coeff 1) (h.eval_right (FreeAlgebra.ι k (1 : Fin 2)))
    rwa [coeff_eval, PowerSeries.coeff_one, if_neg one_ne_zero, ← hp] at e
  have hmem : p ∈ FreeAlgebra.gradedPart k (Fin 2) 1 := by
    rw [hp]
    exact GradedCompletion.component_mem 1 φ
  rw [FreeAlgebra.gradedPart, pow_one] at hmem
  have hsum : ∀ x ∈ Submodule.span k (Set.range (FreeAlgebra.ι k (X := Fin 2))),
      x = FreeAlgebra.lift k ![FreeAlgebra.ι k (0 : Fin 2), 0] x +
        FreeAlgebra.lift k ![0, FreeAlgebra.ι k (1 : Fin 2)] x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      fin_cases i <;> simp
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, add_add_add_comm, ← hx, ← hy]
    | smul r x _ hx => rw [map_smul, map_smul, ← smul_add, ← hx]
  rw [← hp, hsum p hmem, hl, hr, add_zero]

end Associator

namespace StrandChord

open Diagram

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The value `φ(c t₁₂, c t₂₃)` as a power series. -/
theorem coe_evalChords (c : R) (φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) :
    ((evalChords R c φ : CompletedChordAlgebra R (Fin 3)) : PowerSeries (ChordAlgebra R (Fin 3))) =
      Associator.eval φ (c • ChordAlgebra.of R (Fin 3) (chord 0 1))
        (c • ChordAlgebra.of R (Fin 3) (chord 1 2)) :=
  Associator.coe_map_lift_eq_eval (ChordAlgebra.degreePart R (Fin 3))
    (Submodule.smul_mem _ c (ChordAlgebra.of_chord_mem_degreePart R _ _))
    (Submodule.smul_mem _ c (ChordAlgebra.of_chord_mem_degreePart R _ _)) φ

/-- A cabling map acts on the coefficients of the power series. -/
theorem coe_pull [Fintype κ] (f : κ → Option ι) (X : CompletedChordAlgebra R ι) :
    ((pull R f X : CompletedChordAlgebra R κ) : PowerSeries (ChordAlgebra R κ)) =
      PowerSeries.map (ChordAlgebra.pull R f).toRingHom (X : PowerSeries (ChordAlgebra R ι)) :=
  rfl

/-- The value of a series begins with the constant term of the series. -/
theorem component_zero_evalChords (c : R) {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (h0 : GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) 0 φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 (evalChords R c φ) = 1 := by
  rw [evalChords, GradedCompletion.component_map, h0, map_one]

/-- The value of a series without term of degree one has none. -/
theorem component_one_evalChords (c : R) {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))}
    (h1 : GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) 1 φ = 0) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 1 (evalChords R c φ) = 0 := by
  rw [evalChords, GradedCompletion.component_map, h1, map_zero]

/-- The value of a group-like series at multiples of chords has coproduct equal to its square. -/
theorem isComulSquare_evalChords (c : R)
    {φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))} (hφ : Associator.IsGroupLike φ) :
    IsComulSquare R (evalChords R c φ) := by
  obtain ⟨L, hL⟩ : ∃ L, L = FreeAlgebra.lift R ![c • ChordAlgebra.of R (Fin 3) (chord 0 1),
      c • ChordAlgebra.of R (Fin 3) (chord 1 2)] := ⟨_, rfl⟩
  have key : (comulHom R).comp L =
      (Algebra.TensorProduct.map L L).comp (Associator.freeComul R (Fin 2)) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp only [Function.comp_apply, AlgHom.comp_apply, Associator.freeComul,
      FreeAlgebra.lift_ι_apply, map_add, Algebra.TensorProduct.map_tmul, map_one]
    rw [hL]
    fin_cases x <;>
      simp [comulHom, ChordAlgebra.comul_of_chord, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add]
  intro d
  have hc : ∀ e, GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) e
      (evalChords R c φ) =
        L (GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) e φ) := by
    intro e
    rw [evalChords, GradedCompletion.component_map, hL]
  have h := DFunLike.congr_fun key (GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) d φ)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, hφ.comul_component d, map_sum] at h
  simp only [hc]
  exact h

variable [Algebra ℚ R]

/-- The element `exp(u_ij / 2)` as a power series. -/
theorem coe_rMatrix (i j : ι) :
    (((rMatrix R i j).val : CompletedChordAlgebra R ι) : PowerSeries (ChordAlgebra R ι)) =
      PowerSeries.halfExp R (ChordAlgebra.of R ι (chord i j)) := by
  obtain ⟨a, ha⟩ : ∃ a : ChordAlgebra.degreePart R ι 1,
      (a : ChordAlgebra R ι) = algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R ι (chord i j) :=
    ⟨⟨_, Submodule.smul_mem _ _ (ChordAlgebra.of_chord_mem_degreePart R i j)⟩, rfl⟩
  have e : halfChord R i j = GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) 1 a := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_halfChord, GradedCompletion.component_ofHomogeneous, ha]
  refine PowerSeries.ext fun d => ?_
  show GradedCompletion.component (ChordAlgebra.degreePart R ι) d
    (GradedCompletion.exp (halfChord R i j)) = _
  rw [e, GradedCompletion.component_exp_ofHomogeneous_one, ha, PowerSeries.coeff_halfExp,
    smul_pow, smul_smul, ← map_pow, ← map_mul]
  congr 2
  rw [inv_pow, mul_inv]
  ring

end CompletedChordAlgebra

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The class of a chord does not depend on the order of its two ends. -/
theorem of_chord_symm {ι : Type*} [DecidableEq ι] (i j : ι) :
    of R ι (chord i j) = of R ι (chord j i) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · rw [Diagram.chord_comm h]

/-- The sum of the three chords between three strands commutes with each of them. -/
theorem commute_sum_chords {ι : Type*} [DecidableEq ι] {i j l : ι} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    Commute (of R ι (chord i j) + of R ι (chord j l) + of R ι (chord i l))
      (of R ι (chord i j)) := by
  rw [add_assoc, add_comm (of R ι (chord j l))]
  exact (Commute.refl _).add_left (Commute.symm (of_chord_mul_add hij hil hjl))

end ChordAlgebra

open CompletedChordAlgebra

variable {k : Type*} [CommRing k] [Algebra ℚ k]
  {φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

omit [Algebra ℚ k] in
/-- The values of the series at the images of the two chords `t₁₂`, `t₂₃` under a cabling
map. -/
theorem coe_pull_evalChords {κ : Type*} [DecidableEq κ] [Fintype κ] (f : κ → Option (Fin 3))
    {x y : ChordAlgebra k κ}
    (hx : ChordAlgebra.pull k f (ChordAlgebra.of k (Fin 3) (chord 0 1)) = x)
    (hy : ChordAlgebra.pull k f (ChordAlgebra.of k (Fin 3) (chord 1 2)) = y) :
    ((pull k f (evalChords k 1 φ) : CompletedChordAlgebra k κ) : PowerSeries (ChordAlgebra k κ)) =
      Associator.eval φ x y := by
  rw [coe_pull, coe_evalChords, Associator.map_eval, one_smul, one_smul, hx, hy]

omit [Algebra ℚ k] in
/-- The image of a chord under a cabling map, with the strands over each of its two ends
given. -/
theorem pull_chord_of_filter {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (f : κ → Option ι) {i j : ι} (h : i ≠ j) {s t : Finset κ}
    (hs : Finset.univ.filter (fun a => f a = some i) = s)
    (ht : Finset.univ.filter (fun b => f b = some j) = t) :
    ChordAlgebra.pull k f (ChordAlgebra.of k ι (chord i j)) =
      ∑ a ∈ s, ∑ b ∈ t, ChordAlgebra.of k κ (chord a b) := by
  rw [ChordAlgebra.pull_of_chord k f h, hs, ht]

/-- **A Drinfeld associator with parameter `1` gives an associator of chord diagrams**: the
element `φ(t₁₂, t₂₃)` is strongly invertible, skew symmetric, and satisfies the pentagon and the
hexagon relation. -/
theorem isAssociator_evalChords (h : Associator.IsDrinfeldAssociator (1 : k) φ) :
    IsAssociator k (evalChords k 1 φ) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → Fin 4 → ChordAlgebra k (Fin 4),
      u = fun i j => ChordAlgebra.of k (Fin 4) (chord i j) := ⟨_, rfl⟩
  have hsymm : ∀ i j, u i j = u j i := fun i j => by
    rw [hu]
    exact ChordAlgebra.of_chord_symm k i j
  have h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j :=
    fun i j l hij hil hjl => by
      rw [hu]
      exact ChordAlgebra.of_chord_mul_add hij hil hjl
  have hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j := fun i j l m hij hlm hil him hjl hjm => by
    rw [hu]
    exact ChordAlgebra.of_chord_mul_comm hij hlm hil him hjl hjm
  have hswap : ((permute k (Equiv.swap 0 2) (evalChords k 1 φ) :
      CompletedChordAlgebra k (Fin 3)) : PowerSeries (ChordAlgebra k (Fin 3))) =
      Associator.eval φ (ChordAlgebra.of k (Fin 3) (chord 1 2))
        (ChordAlgebra.of k (Fin 3) (chord 0 1)) := by
    refine coe_pull_evalChords _ ?_ ?_ <;>
      rw [ChordAlgebra.pull_symm_of_chord k _ (by decide), ChordAlgebra.of_chord_symm] <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Subtype.ext ((coe_pull_evalChords _ (x := 0)
      (y := ChordAlgebra.of k (Fin 2) (chord 0 1)) ?_ ?_).trans (h.eval_right _))
    · rw [pull_chord_of_filter _ (by decide) (s := ∅) (t := {0}) (by decide) (by decide),
        Finset.sum_empty]
    · rw [pull_chord_of_filter _ (by decide) (s := {0}) (t := {1}) (by decide) (by decide),
        Finset.sum_singleton, Finset.sum_singleton]
  · refine Subtype.ext ((coe_pull_evalChords _ (x := 0) (y := 0) ?_ ?_).trans (h.eval_right _))
    · rw [pull_chord_of_filter _ (by decide) (s := {0}) (t := ∅) (by decide) (by decide),
        Finset.sum_singleton, Finset.sum_empty]
    · rw [pull_chord_of_filter _ (by decide) (s := ∅) (t := {1}) (by decide) (by decide),
        Finset.sum_empty]
  · refine Subtype.ext ((coe_pull_evalChords _ (x := ChordAlgebra.of k (Fin 2) (chord 0 1))
      (y := 0) ?_ ?_).trans (h.eval_left _))
    · rw [pull_chord_of_filter _ (by decide) (s := {0}) (t := {1}) (by decide) (by decide),
        Finset.sum_singleton, Finset.sum_singleton]
    · rw [pull_chord_of_filter _ (by decide) (s := {1}) (t := ∅) (by decide) (by decide),
        Finset.sum_singleton, Finset.sum_empty]
  · refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hswap, coe_evalChords, one_smul, one_smul]
    exact h.eval_swap_mul _ _
  · refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hswap, coe_evalChords, one_smul, one_smul]
    exact h.eval_swap_mul _ _
  · refine Subtype.ext ?_
    unfold addStrand double
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      coe_pull_evalChords _ (x := u 1 2) (y := u 2 3),
      coe_pull_evalChords _ (x := u 0 1 + u 0 2) (y := u 1 3 + u 2 3),
      coe_pull_evalChords _ (x := u 0 1) (y := u 1 2),
      coe_pull_evalChords _ (x := u 0 1) (y := u 1 2 + u 1 3),
      coe_pull_evalChords _ (x := u 0 2 + u 1 2) (y := u 2 3)]
    · exact h.eval_pentagon u hsymm h4T hcomm
    all_goals
      rw [hu, ChordAlgebra.pull_of_chord k _ (by decide)]
      simp +decide [Finset.sum_filter, Fin.sum_univ_four]
  · refine Subtype.ext ?_
    unfold double permute
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
      coe_pull_evalChords _ (x := ChordAlgebra.of k (Fin 3) (chord 1 2))
        (y := ChordAlgebra.of k (Fin 3) (chord 0 2)),
      coe_pull_evalChords _ (x := ChordAlgebra.of k (Fin 3) (chord 0 1))
        (y := ChordAlgebra.of k (Fin 3) (chord 0 2)),
      coe_pull, coe_rMatrix, PowerSeries.map_halfExp, coe_rMatrix, coe_rMatrix, coe_evalChords,
      one_smul, one_smul,
      show ChordAlgebra.pull k (fun a => some (Fin.predAbove (1 : Fin 2) a))
          (ChordAlgebra.of k (Fin 2) (chord 0 1)) =
          ChordAlgebra.of k (Fin 3) (chord 0 1) + ChordAlgebra.of k (Fin 3) (chord 0 2) by
        rw [ChordAlgebra.pull_of_chord k _ (by decide)]
        simp +decide [Finset.sum_filter, Fin.sum_univ_three]]
    · have s12 := ChordAlgebra.of_chord_symm k (1 : Fin 3) 0
      have s20 := ChordAlgebra.of_chord_symm k (2 : Fin 3) 0
      have s21 := ChordAlgebra.of_chord_symm k (2 : Fin 3) 1
      refine h.eval_hexagon _ _ _ (ChordAlgebra.commute_sum_chords k (by decide) (by decide)
        (by decide)) ?_ ?_
      · have e := ChordAlgebra.commute_sum_chords k (i := (1 : Fin 3)) (j := 2) (l := 0)
          (by decide) (by decide) (by decide)
        rw [s12, s20] at e
        convert e using 1
        abel
      · have e := ChordAlgebra.commute_sum_chords k (i := (0 : Fin 3)) (j := 2) (l := 1)
          (by decide) (by decide) (by decide)
        rw [s21] at e
        convert e using 1
        abel
    all_goals rw [ChordAlgebra.pull_symm_of_chord k _ (by decide)]
    · exact (ChordAlgebra.of_chord_symm k _ _).trans rfl
    · rfl
    · rfl
    · exact (ChordAlgebra.of_chord_symm k _ _).trans rfl

end StrandChord
