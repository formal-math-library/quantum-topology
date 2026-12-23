/-
The elements of the crossings of Le, Murakami and Ohtsuki in low degrees.
-/
import Canon.Lemmas.StrandChord.ElementaryTangle

/-!
# The crossings in low degrees

The elements `x⁺_{k,n}` and `x⁻_{k,n}` of the completed algebra of chord diagrams on `n` strands,
with the strands `k` and `k + 1` exchanged, begin with `1 + Ω_{k,k+1} / 2` and
`1 - Ω_{k,k+1} / 2`, as these elements themselves do.  The exchange shows in degree two: the term
of degree two of `x⁺` for the second pair of strands is `Ω₂₃² / 8 - [Ω₁₂, Ω₂₃] / 12`, and with the
two strands exchanged it is `Ω₂₃² / 8 + [Ω₁₂, Ω₂₃] / 12`.

## Main results

* `ComplementaryLemmas.Crossing.component_zero_permute`, `ComplementaryLemmas.Crossing.component_one_permute`.
* `ComplementaryLemmas.Crossing.component_two_xPlus_first`,
  `ComplementaryLemmas.Crossing.component_two_xPlus_one`,
  `ComplementaryLemmas.Crossing.component_two_permute_one`.
* `ComplementaryLemmas.Crossing.third_move_ne_of_above`: with the elements `x⁺` themselves for the
  crossings the third Reidemeister move would fail, in degree two.
-/

namespace ComplementaryLemmas

namespace Crossing

open StrandChord StrandChord.Diagram StrandChord.CompletedChordAlgebra KZAssociator

/-- A permutation of the strands sends the chord between two strands to the chord between the
places to which they move. -/
theorem pull_perm_chord {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    ChordAlgebra.pull ℂ (fun a => some (σ.symm a)) (ChordAlgebra.of ℂ (Fin n) (chord i j)) =
      ChordAlgebra.of ℂ (Fin n) (chord (σ i) (σ j)) := by
  have h : ∀ l : Fin n, Finset.univ.filter (fun a => some (σ.symm a) = some l) = {σ l} := by
    intro l
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Option.some_inj, Equiv.symm_apply_eq]
    simp
  rw [ChordAlgebra.pull_of_chord ℂ _ hij, h, h, Finset.sum_singleton, Finset.sum_singleton]

variable {m : ℕ}

/-- The elements `x⁺` and `x⁻` with two strands exchanged begin with `1`. -/
theorem component_zero_permute (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
        (permute ℂ (Equiv.swap k.castSucc k.succ) (xPlus k)) = 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 0
        (permute ℂ (Equiv.swap k.castSucc k.succ) (xMinus k)) = 1 := by
  constructor
  · rw [permute, component_pull, (component_zero_xPlus k).1, map_one]
  · rw [permute, component_pull, (component_zero_xPlus k).2, map_one]

/-- The exchange of the strands `k` and `k + 1` does not change the terms `Ω_{k,k+1} / 2` and
`-Ω_{k,k+1} / 2` of degree one of `x⁺` and `x⁻`. -/
theorem component_one_permute (k : Fin m) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1
        (permute ℂ (Equiv.swap k.castSucc k.succ) (xPlus k)) =
        (2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin (m + 1)) (chord k.castSucc k.succ) ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 1))) 1
        (permute ℂ (Equiv.swap k.castSucc k.succ) (xMinus k)) =
        -((2⁻¹ : ℂ) • ChordAlgebra.of ℂ (Fin (m + 1)) (chord k.castSucc k.succ)) := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  have h : ChordAlgebra.pull ℂ (fun a => some ((Equiv.swap k.castSucc k.succ).symm a))
      (ChordAlgebra.of ℂ (Fin (m + 1)) (chord k.castSucc k.succ)) =
      ChordAlgebra.of ℂ (Fin (m + 1)) (chord k.castSucc k.succ) := by
    rw [pull_perm_chord _ hne, Equiv.swap_apply_left, Equiv.swap_apply_right, chord_comm hne.symm]
  constructor
  · rw [permute, component_pull, (component_one_xPlus k).1, map_smul, h]
  · rw [permute, component_pull, (component_one_xPlus k).2, map_neg, map_smul, h]

/-- For the first pair of strands `x⁺` is `R = exp(Ω₁₂ / 2)`: no strand is on the left. -/
theorem xPlus_first :
    xPlus (0 : Fin (m + 1)) = (rMatrix ℂ (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ).val := by
  have hw : evalPair (leftChords (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ)
      (scaledChord (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ) KZ.phi = 1 := by
    rw [evalPair_phi_eq_kzPhi]
    apply kzPhi_of_commute
    rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, leftChords_zero_left]
    simp
  rw [xPlus, hw, uElement_zero, one_mul, mul_one]

/-- The term of degree two of `x⁺` for the first pair of strands is `Ω₁₂² / 8`. -/
theorem component_two_xPlus_first :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 2))) 2
        (xPlus (0 : Fin (m + 1))) =
      (8⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 2)) (chord 0 1) *
        ChordAlgebra.of ℂ (Fin (m + 2)) (chord 0 1)) := by
  have h8 : algebraMap ℚ ℂ 8⁻¹ = (8⁻¹ : ℂ) := by simp
  rw [xPlus_first, component_two_rMatrix, h8]
  rfl

/-- The only strand on the left of the second strand is the first one. -/
theorem leftChords_one (j : Fin (m + 3)) : leftChords (1 : Fin (m + 3)) j = scaledChord 0 j := by
  have h : Finset.univ.filter (· < (1 : Fin (m + 3))) = {0} := by
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.lt_one_iff]
    exact and_iff_right (Finset.mem_univ a)
  rw [leftChords, h, Finset.sum_singleton]

/-- The first three strands are different. -/
theorem first_strands_ne :
    (0 : Fin (m + 3)) ≠ 1 ∧ (0 : Fin (m + 3)) ≠ 2 ∧ (1 : Fin (m + 3)) ≠ 2 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  decide

/-- The chords of the first three strands satisfy `[Ω₁₃, Ω₂₃] = -[Ω₁₂, Ω₂₃]`. -/
theorem chord_commutator_add :
    ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 2) * ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) -
        ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) * ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 2) =
      -(ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1) * ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) -
        ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1)) := by
  obtain ⟨h01, h02, h12⟩ := first_strands_ne (m := m)
  have h := ChordAlgebra.of_chord_mul_add (R := ℂ) h12 h01.symm h02.symm
  rw [chord_comm h01.symm, chord_comm h02.symm, mul_add, add_mul] at h
  linear_combination (norm := module) -h

/-- The term of degree two of `x⁺` for the second pair of strands is
`Ω₂₃² / 8 - [Ω₁₂, Ω₂₃] / 12`. -/
theorem component_two_xPlus_one :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 3))) 2
        (xPlus (1 : Fin (m + 2))) =
      (8⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2)) -
        (12⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1) *
            ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) -
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
            ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1)) := by
  have h8 : algebraMap ℚ ℂ 8⁻¹ = (8⁻¹ : ℂ) := by simp
  have hu : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 3))) 2
      (uElement (1 : Fin (m + 2))) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1) -
        ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2)) := by
    rw [uElement_eq_kzPhi, Fin.castSucc_one, Fin.succ_one_eq_two, leftChords_one]
    exact (component_two_kzPhi_smul _ _ _ _ _).trans
      (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)
  have hw : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 3))) 2
      (kzPhi (scaledChord (0 : Fin (m + 3)) 2) (scaledChord (1 : Fin (m + 3)) 2)) =
      (24⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 2) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) -
        ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 2)) :=
    (component_two_kzPhi_smul _ _ _ _ _).trans
      (congrArg (· • _) neg_pi_sq_div_six_mul_inv_sq)
  rw [xPlus, evalPair_phi_eq_kzPhi, component_two_mul_mul (component_zero_uElement _)
    (component_one_uElement _) (component_zero_rMatrix ℂ _ _) (component_zero_kzPhi _ _)
    (component_one_kzPhi _ _), hu, component_two_rMatrix, h8, Fin.castSucc_one,
    Fin.succ_one_eq_two, leftChords_one, hw, chord_commutator_add]
  module

/-- The term of degree two of `x⁺` for the second pair of strands, with these two strands
exchanged, is `Ω₂₃² / 8 + [Ω₁₂, Ω₂₃] / 12`. -/
theorem component_two_permute_one :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (m + 3))) 2
        (permute ℂ (Equiv.swap (1 : Fin (m + 2)).castSucc (1 : Fin (m + 2)).succ)
          (xPlus (1 : Fin (m + 2)))) =
      (8⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2)) +
        (12⁻¹ : ℂ) • (ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1) *
            ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) -
          ChordAlgebra.of ℂ (Fin (m + 3)) (chord 1 2) *
            ChordAlgebra.of ℂ (Fin (m + 3)) (chord 0 1)) := by
  obtain ⟨h01, h02, h12⟩ := first_strands_ne (m := m)
  have e12 := pull_perm_chord (Equiv.swap (1 : Fin (m + 3)) 2) h12
  have e01 := pull_perm_chord (Equiv.swap (1 : Fin (m + 3)) 2) h01
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, chord_comm h12.symm] at e12
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01 h02] at e01
  rw [permute, component_pull, component_two_xPlus_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    map_sub, map_smul, map_smul, map_sub, map_mul, map_mul, map_mul, e12, e01,
    chord_commutator_add]
  module

/-- The series `z` of chords of three strands begins with `1 + p + q`, with `p` of degree one and
`q` of degree two. -/
def Begins (z : CompletedChordAlgebra ℂ (Fin 3)) (p q : ChordAlgebra ℂ (Fin 3)) : Prop :=
  GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 z = 1 ∧
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 z = p ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2 z = q

/-- The first terms of a product of two series, the strands of the first one being permuted. -/
theorem Begins.stack {z w : CompletedChordAlgebra ℂ (Fin 3)} {p q p' q' : ChordAlgebra ℂ (Fin 3)}
    (hz : Begins z p q) (hw : Begins w p' q') (σ : Equiv.Perm (Fin 3)) :
    Begins (permute ℂ σ z * w)
      (ChordAlgebra.pull ℂ (fun a => some (σ.symm a)) p + p')
      (ChordAlgebra.pull ℂ (fun a => some (σ.symm a)) q +
        ChordAlgebra.pull ℂ (fun a => some (σ.symm a)) p * p' + q') := by
  have h0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 0 (permute ℂ σ z) =
      1 := by
    rw [permute, component_pull, hz.1, map_one]
  refine ⟨by rw [GradedCompletion.component_zero_mul, h0, hw.1, mul_one], ?_, ?_⟩
  · rw [component_one_mul_of_one h0 hw.1, hw.2.1, permute, component_pull, hz.2.1]
  · rw [component_two_mul_of_one h0 hw.1, hw.2.1, hw.2.2, permute, component_pull, component_pull,
      hz.2.1, hz.2.2]

/-- **The crossing on top of `x⁺` breaks the third Reidemeister move.**  If the elements of the
crossings of three strands, with the components numbered by their lower ends, were `x⁺_{1,3}` and
`x⁺_{2,3}` themselves, the two sides of the third move would have different terms of degree two.
With `A`, `B`, `C` for the chords `12`, `13`, `23` their difference is `(A C - C A) / 2`, by the
four-term relations, and `A` and `C` do not commute. -/
theorem third_move_ne_of_above :
    permute ℂ (Equiv.swap (0 : Fin 3) 1)
        (permute ℂ (Equiv.swap (1 : Fin 3) 2) (xPlus (0 : Fin 2)) * xPlus (1 : Fin 2)) *
          xPlus (0 : Fin 2) ≠
      permute ℂ (Equiv.swap (1 : Fin 3) 2)
        (permute ℂ (Equiv.swap (0 : Fin 3) 1) (xPlus (1 : Fin 2)) * xPlus (0 : Fin 2)) *
          xPlus (1 : Fin 2) := by
  intro h
  set A := ChordAlgebra.of ℂ (Fin 3) (chord 0 1) with hA
  set B := ChordAlgebra.of ℂ (Fin 3) (chord 0 2) with hB
  set C := ChordAlgebra.of ℂ (Fin 3) (chord 1 2) with hC
  have x0 : Begins (xPlus (0 : Fin 2)) ((2⁻¹ : ℂ) • A) ((8⁻¹ : ℂ) • (A * A)) :=
    ⟨(component_zero_xPlus _).1, (component_one_xPlus _).1, component_two_xPlus_first⟩
  have x1 : Begins (xPlus (1 : Fin 2)) ((2⁻¹ : ℂ) • C)
      ((8⁻¹ : ℂ) • (C * C) - (12⁻¹ : ℂ) • (A * C - C * A)) :=
    ⟨(component_zero_xPlus _).1, (component_one_xPlus _).1, component_two_xPlus_one⟩
  have left := (x0.stack x1 (Equiv.swap 1 2)).stack x0 (Equiv.swap 0 1)
  have right := (x1.stack x0 (Equiv.swap 0 1)).stack x1 (Equiv.swap 1 2)
  have h3 := left.2.2.symm.trans ((congrArg
    (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 2) h).trans right.2.2)
  have p : ∀ (σ : Equiv.Perm (Fin 3)) (i j i' j' : Fin 3), i ≠ j → σ i = i' → σ j = j' →
      ChordAlgebra.pull ℂ (fun a => some (σ.symm a)) (ChordAlgebra.of ℂ (Fin 3) (chord i j)) =
        ChordAlgebra.of ℂ (Fin 3) (chord i' j') := by
    rintro σ i j _ _ hij rfl rfl
    exact pull_perm_chord σ hij
  have s0A := p (Equiv.swap 0 1) 0 1 1 0 (by decide) (by decide) (by decide)
  have s0B := p (Equiv.swap 0 1) 0 2 1 2 (by decide) (by decide) (by decide)
  have s0C := p (Equiv.swap 0 1) 1 2 0 2 (by decide) (by decide) (by decide)
  have s1A := p (Equiv.swap 1 2) 0 1 0 2 (by decide) (by decide) (by decide)
  have s1B := p (Equiv.swap 1 2) 0 2 0 1 (by decide) (by decide) (by decide)
  rw [chord_comm (by decide : (1 : Fin 3) ≠ 0)] at s0A
  rw [← hA] at s0A s1A s1B
  rw [← hB] at s0B s0C s1A s1B
  rw [← hC] at s0B s0C
  simp only [map_add, map_sub, map_smul, map_mul, s0A, s0B, s0C, s1A, s1B, add_mul,
    smul_mul_smul_comm] at h3
  have r1 : B * C - C * B = -(A * C - C * A) := chord_commutator_add (m := 0)
  have r2 : A * B + A * C = B * A + C * A := by
    have := ChordAlgebra.of_chord_mul_add (R := ℂ) (i := (0 : Fin 3)) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
    rwa [mul_add, add_mul] at this
  apply ChordAlgebra.of_chord_commutator_ne_zero ℂ (by norm_num)
  rw [← hA, ← hC]
  linear_combination (norm := module) (2 : ℂ) • h3 + (2⁻¹ : ℂ) • r1 + (5 / 6 : ℂ) • r2

end Crossing

end ComplementaryLemmas
