/-
Skew symmetry of an associator from the two hexagon relations.
-/
import Canon.Lemmas.StrandChord.EvenAssociator
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Lemmas.StrandChord.BraidRep

/-!
# Skew symmetry from the two hexagon relations

An element with term of degree `0` equal to `1` that satisfies both hexagon relations is inverted
by the exchange of its outer strands.  So strong invertibility, the pentagon and the two hexagons
make an associator in the sense of `StrandChord.IsAssociator`.

## Main statements

* `StrandChord.mul_permute_eq_one_of_hexagons`: the two hexagons give skew symmetry.
* `StrandChord.isAssociator_of_delete_of_hexagons`: with strong invertibility and the pentagon
  they give the axioms of an associator.
-/

open GradedCompletion

namespace StrandChord

open CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The image under the exchange of the two strands of `R = exp(u / 2)` is `R`. -/
theorem pull_swap_rMatrix_two :
    pull R ![some 1, some 0] (rMatrix R (0 : Fin 2) 1).val = (rMatrix R (0 : Fin 2) 1).val := by
  have h := congrArg Units.val ((pullU_rMatrix_of_filter R ![some 1, some 0] (i := (0 : Fin 2))
    (j := 1) (a := (1 : Fin 2)) (b := 0) (by decide) (by decide) (by decide)).trans
      (rMatrix_comm R (by decide)))
  exact h

/-- The hexagon relation `Φ^{231} R_{1(23)} Φ = R₁₃ Φ^{213} R₁₂` for the inverse of the image
`Φ^{321}` of `Φ`, from the other hexagon relation
`R_{(12)3} = Φ^{312} R₁₃ (Φ^{132})⁻¹ R₂₃ Φ` for `Φ`. -/
theorem hexagon_inv_swap_of_hexagon_left {Φ Φi : CompletedChordAlgebra R (Fin 3)}
    (hl : Φi * Φ = 1) (hr : Φ * Φi = 1)
    (h1 : double R 0 (rMatrix R (0 : Fin 2) 1).val =
      pull R ![some 1, some 2, some 0] Φ * (rMatrix R (0 : Fin 3) 2).val *
        pull R ![some 0, some 2, some 1] Φi * (rMatrix R (1 : Fin 3) 2).val * Φ) :
    permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φi) *
        double R 1 (rMatrix R (0 : Fin 2) 1).val * permute R (Equiv.swap 0 2) Φi =
      (rMatrix R (0 : Fin 3) 2).val *
        permute R (Equiv.swap 0 1) (permute R (Equiv.swap 0 2) Φi) *
        (rMatrix R (0 : Fin 3) 1).val := by
  have h := congrArg (pull R ![some 2, some 1, some 0]) h1
  have e0 : pull R ![some 2, some 1, some 0] (double R 0 (rMatrix R (0 : Fin 2) 1).val) =
      double R 1 (rMatrix R (0 : Fin 2) 1).val := by
    conv_rhs => rw [← pull_swap_rMatrix_two R]
    unfold double
    rw [pull_pull, pull_pull]
    exact congrArg (fun f => pull R f (rMatrix R (0 : Fin 2) 1).val) (by decide)
  have e1 : pull R ![some 2, some 1, some 0] (pull R ![some 1, some 2, some 0] Φ) =
      pull R ![some 0, some 2, some 1] Φ := by
    rw [pull_pull]
    exact congrArg (fun f => pull R f Φ) (by decide)
  have e2 : pull R ![some 2, some 1, some 0] (rMatrix R (0 : Fin 3) 2).val =
      (rMatrix R (0 : Fin 3) 2).val :=
    congrArg Units.val ((pullU_rMatrix_of_filter R ![some 2, some 1, some 0] (i := (0 : Fin 3))
      (j := 2) (a := (2 : Fin 3)) (b := 0) (by decide) (by decide) (by decide)).trans
        (rMatrix_comm R (by decide)))
  have e3 : pull R ![some 2, some 1, some 0] (pull R ![some 0, some 2, some 1] Φi) =
      permute R (Equiv.swap 0 1) (permute R (Equiv.swap 0 2) Φi) := by
    unfold permute
    rw [pull_pull, pull_pull]
    exact congrArg (fun f => pull R f Φi) (by decide)
  have e4 : pull R ![some 2, some 1, some 0] (rMatrix R (1 : Fin 3) 2).val =
      (rMatrix R (0 : Fin 3) 1).val :=
    congrArg Units.val ((pullU_rMatrix_of_filter R ![some 2, some 1, some 0] (i := (1 : Fin 3))
      (j := 2) (a := (1 : Fin 3)) (b := 0) (by decide) (by decide) (by decide)).trans
        (rMatrix_comm R (by decide)))
  have e5 : pull R ![some 2, some 1, some 0] Φ * permute R (Equiv.swap 0 2) Φi = 1 := by
    have e : pull R ![some 2, some 1, some 0] Φ = permute R (Equiv.swap 0 2) Φ :=
      congrArg (fun f => pull R f Φ) (by decide)
    rw [e, ← map_mul, hr, map_one]
  have e6 : permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φi) *
      pull R ![some 0, some 2, some 1] Φ = 1 := by
    have e : permute R (finRotate 3) (permute R (Equiv.swap 0 2) Φi) =
        pull R ![some 0, some 2, some 1] Φi := by
      unfold permute
      rw [pull_pull]
      exact congrArg (fun f => pull R f Φi) (by decide)
    rw [e, ← map_mul, hl, map_one]
  rw [map_mul, map_mul, map_mul, map_mul, e0, e1, e2, e3, e4] at h
  rw [h]
  simp only [← mul_assoc]
  rw [e6, one_mul, mul_assoc _ (pull R ![some 2, some 1, some 0] Φ), e5, mul_one]

/-- Two hexagon relations make the exchange of the outer strands invert an element with term of
degree `0` equal to `1`: the first term in which `Φ` and `(Φ^{321})⁻¹` differ is fixed by this
exchange and satisfies the linearised hexagon relation, so twice it vanishes. -/
theorem mul_permute_eq_one_of_hexagons {Φ Φi : CompletedChordAlgebra R (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (hl : Φi * Φ = 1) (hr : Φ * Φi = 1)
    (h1 : double R 0 (rMatrix R (0 : Fin 2) 1).val =
      pull R ![some 1, some 2, some 0] Φ * (rMatrix R (0 : Fin 3) 2).val *
        pull R ![some 0, some 2, some 1] Φi * (rMatrix R (1 : Fin 3) 2).val * Φ)
    (h2 : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1).val) :
    Φ * permute R (Equiv.swap 0 2) Φ = 1 ∧ permute R (Equiv.swap 0 2) Φ * Φ = 1 := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = permute R (Equiv.swap 0 2) Φi := ⟨_, rfl⟩
  have hexΨ := hexagon_inv_swap_of_hexagon_left R hl hr h1
  rw [← hΨ] at hexΨ
  have hΨS : Ψ * permute R (Equiv.swap 0 2) Φ = 1 := by rw [hΨ, ← map_mul, hl, map_one]
  have hSΨ : permute R (Equiv.swap 0 2) Φ * Ψ = 1 := by rw [hΨ, ← map_mul, hr, map_one]
  suffices hΦΨ : Φ = Ψ by rw [← hΦΨ] at hΨS hSΨ; exact ⟨hΨS, hSΨ⟩
  have h0i : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φi = 1 := by
    have h := congrArg (component (ChordAlgebra.degreePart R (Fin 3)) 0) hl
    rwa [component_zero_mul, h0, mul_one, component_zero_one] at h
  have h0Ψ : component (ChordAlgebra.degreePart R (Fin 3)) 0 Ψ = 1 := by
    rw [hΨ]
    exact component_zero_pull_eq_one R _ h0i
  refine GradedCompletion.eq_of_forall_sub_mem_degreeGE_succ fun m => ?_
  suffices key : ∀ n, Φ - Ψ ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n from key (m + 1)
  intro n
  induction n with
  | zero => rw [degreeGE_zero]; exact Submodule.mem_top
  | succ n ih =>
    refine GradedCompletion.mem_degreeGE_succ ih ?_
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = component (ChordAlgebra.degreePart R (Fin 3)) n (Φ - Ψ) := ⟨_, rfl⟩
    rw [← hδ]
    have hself : ∀ x : CompletedChordAlgebra R (Fin 3),
        x - x ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := fun x => by
      rw [sub_self]
      exact Submodule.zero_mem _
    have hp : ∀ f : Fin 3 → Option (Fin 3),
        pull R f Φ - pull R f Ψ ∈ degreeGE (ChordAlgebra.degreePart R (Fin 3)) n :=
      fun f => pull_sub_pull_mem_degreeGE R f ih
    have hc : ∀ f : Fin 3 → Option (Fin 3),
        component (ChordAlgebra.degreePart R (Fin 3)) n (pull R f Φ - pull R f Ψ) =
          ChordAlgebra.pull R f δ := fun f => by rw [component_pull_sub_pull, hδ]
    -- the linearised hexagon relation
    have hR0 : component (ChordAlgebra.degreePart R (Fin 3)) 0
        (double R 1 (rMatrix R (0 : Fin 2) 1).val) = 1 :=
      component_zero_pull_eq_one R _ (component_zero_rMatrix R 0 1)
    have hA : ChordAlgebra.pull R ![some 2, some 0, some 1] δ + δ =
        ChordAlgebra.pull R ![some 1, some 0, some 2] δ := by
      have e2 : ∀ X : CompletedChordAlgebra R (Fin 3),
          permute R (finRotate 3) X = pull R ![some 2, some 0, some 1] X := fun X =>
        congrArg (fun f => pull R f X) (by decide)
      have e3 : ∀ X : CompletedChordAlgebra R (Fin 3),
          permute R (Equiv.swap 0 1) X = pull R ![some 1, some 0, some 2] X := fun X =>
        congrArg (fun f => pull R f X) (by decide)
      rw [e2, e3] at h2 hexΨ
      have e := congrArg₂ (fun X Y => component (ChordAlgebra.degreePart R (Fin 3)) n (X - Y))
        h2 hexΨ
      rw [GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem (hp _) (hself _) ih
          (component_zero_pull_eq_one R _ h0Ψ) hR0 hR0 h0,
        GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem (hself _) (hp _) (hself _)
          (component_zero_rMatrix R 0 2) (component_zero_pull_eq_one R _ h0Ψ)
          (component_zero_pull_eq_one R _ h0) (component_zero_rMatrix R 0 1),
        hc, hc, ← hδ] at e
      simpa only [sub_self, map_zero, add_zero, zero_add] using e
    -- the difference is fixed by the exchange of the outer strands
    have hS : ChordAlgebra.pull R ![some 2, some 1, some 0] δ = δ := by
      have eS : ∀ X : CompletedChordAlgebra R (Fin 3),
          permute R (Equiv.swap 0 2) X = pull R ![some 2, some 1, some 0] X := fun X =>
        congrArg (fun f => pull R f X) (by decide)
      have eΨ : pull R ![some 2, some 1, some 0] Ψ = Φi := by
        rw [hΨ, eS, pull_pull]
        exact (congrArg (fun f => pull R f Φi) (by decide)).trans (pull_some R Φi)
      have hsub : Φi - pull R ![some 2, some 1, some 0] Φ ∈
          degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := by
        rw [← eΨ, ← map_sub]
        refine pull_mem_degreeGE R _ ?_
        rw [← neg_sub]
        exact Submodule.neg_mem _ ih
      have e := congrArg₂ (fun X Y => component (ChordAlgebra.degreePart R (Fin 3)) n (X - Y))
        hr (eS Φ ▸ hΨS)
      rw [GradedCompletion.component_mul_sub_mul_of_sub_mem ih hsub h0Ψ h0i, sub_self, map_zero,
        ← hδ, ← eΨ, ← map_sub, component_pull, ← neg_sub Φ Ψ, map_neg, map_neg, ← hδ,
        ← sub_eq_add_neg, sub_eq_zero] at e
      exact e.symm
    have hB : ChordAlgebra.pull R ![some 1, some 0, some 2] δ + δ =
        ChordAlgebra.pull R ![some 2, some 0, some 1] δ := by
      have ha : ChordAlgebra.pull R ![some 2, some 1, some 0]
          (ChordAlgebra.pull R ![some 2, some 0, some 1] δ) =
          ChordAlgebra.pull R ![some 1, some 0, some 2] δ := by
        rw [ChordAlgebra.pull_pull]
        exact congrArg (fun f => ChordAlgebra.pull R f δ) (by decide)
      have hb : ChordAlgebra.pull R ![some 2, some 1, some 0]
          (ChordAlgebra.pull R ![some 1, some 0, some 2] δ) =
          ChordAlgebra.pull R ![some 2, some 0, some 1] δ := by
        rw [ChordAlgebra.pull_pull]
        exact congrArg (fun f => ChordAlgebra.pull R f δ) (by decide)
      have h := congrArg (ChordAlgebra.pull R ![some 2, some 1, some 0]) hA
      rwa [map_add, ha, hb, hS] at h
    rw [← hA, add_assoc, add_eq_left] at hB
    have h2inv : algebraMap ℚ R (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, div_mul_cancel₀ (1 : ℚ) two_ne_zero,
        map_one]
    rw [← one_smul R δ, ← h2inv, mul_smul, two_smul, hB, smul_zero]

/-- Strong invertibility, the pentagon and both hexagon relations make an element with term of
degree `0` equal to `1` an associator. -/
theorem isAssociator_of_delete_of_hexagons {Φ : CompletedChordAlgebra R (Fin 3)}
    (h0 : component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (d0 : delete R 0 Φ = 1) (d1 : delete R 1 Φ = 1) (d2 : delete R 2 Φ = 1)
    (hpent : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (h1 : double R 0 (rMatrix R (0 : Fin 2) 1).val =
      permute R (finRotate 3).symm Φ * (rMatrix R (0 : Fin 3) 2).val *
        Ring.inverse (permute R (Equiv.swap 1 2) Φ) * (rMatrix R (1 : Fin 3) 2).val * Φ)
    (h2 : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1).val) :
    IsAssociator R Φ := by
  obtain ⟨u, hu⟩ := GradedCompletion.isUnit_of_component_zero_eq_one Φ h0
  have hl : (↑u⁻¹ : CompletedChordAlgebra R (Fin 3)) * Φ = 1 := by rw [← hu]; exact u.inv_mul
  have hr : Φ * (↑u⁻¹ : CompletedChordAlgebra R (Fin 3)) = 1 := by rw [← hu]; exact u.mul_inv
  have e1 : permute R (finRotate 3).symm Φ = pull R ![some 1, some 2, some 0] Φ :=
    congrArg (fun f => pull R f Φ) (by decide)
  have e2 : ∀ X : CompletedChordAlgebra R (Fin 3),
      permute R (Equiv.swap 1 2) X = pull R ![some 0, some 2, some 1] X := fun X =>
    congrArg (fun f => pull R f X) (by decide)
  have e3 : Ring.inverse (permute R (Equiv.swap 1 2) Φ) =
      permute R (Equiv.swap 1 2) (↑u⁻¹ : CompletedChordAlgebra R (Fin 3)) := by
    have hU : IsUnit (permute R (Equiv.swap 1 2) Φ) :=
      ⟨⟨_, permute R (Equiv.swap 1 2) (↑u⁻¹ : CompletedChordAlgebra R (Fin 3)),
        by rw [← map_mul, hr, map_one], by rw [← map_mul, hl, map_one]⟩, rfl⟩
    refine hU.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hU, ← map_mul, hr, map_one]
  rw [e1, e3, e2] at h1
  obtain ⟨hr', hl'⟩ := mul_permute_eq_one_of_hexagons R h0 hl hr h1 h2
  exact ⟨d0, d1, d2, hr', hl', hpent, h2⟩

end StrandChord
