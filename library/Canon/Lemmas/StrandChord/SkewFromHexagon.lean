/-
Skew symmetry of an associator from the other axioms.
-/
import Canon.Lemmas.StrandChord.BaseChange

/-!
# Skew symmetry of an associator follows from the other axioms

An element of the completed algebra of chord diagrams on three strands that satisfies strong
invertibility, the pentagon relation and the hexagon relation is inverted by the exchange of its
outer strands, so that it is an associator.  Below every degree such an element agrees with a
twist of a known associator; the first term in which they differ satisfies the linearised hexagon
relation, and this relation alone makes it change sign when the outer strands are exchanged.

## Main statements

* `StrandChord.ChordAlgebra.add_pull_swap_eq_zero_of_hexagon`: the linearised hexagon relation
  implies the linearised skew symmetry.
* `StrandChord.isAssociator_of_pentagon_of_hexagon`: strong invertibility, the pentagon relation
  and the hexagon relation make an associator.
-/

namespace StrandChord

open CompletedChordAlgebra

/-- The linearised hexagon relation `ψ^{231} + ψ = ψ^{213}` implies the linearised skew symmetry
`ψ + ψ^{321} = 0`. -/
theorem ChordAlgebra.add_pull_swap_eq_zero_of_hexagon (R : Type*) [CommRing R]
    {ψ : ChordAlgebra R (Fin 3)}
    (h : pull R (fun a => some ((finRotate 3).symm a)) ψ + ψ =
      pull R (fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) ψ) :
    ψ + pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) ψ = 0 := by
  have hid : ψ = pull R some ψ := by rw [pull_some]; rfl
  have h1 := congrArg (pull R fun a => some ((Equiv.swap (0 : Fin 3) 1).symm a)) h
  rw [map_add, pull_pull, pull_pull, show (fun c : Fin 3 =>
    (some ((Equiv.swap (0 : Fin 3) 1).symm c)).bind fun a =>
      some ((Equiv.swap (0 : Fin 3) 1).symm a)) = some by decide, ← hid, ← h, add_comm,
    add_assoc, add_comm ψ, ← add_assoc, add_eq_right] at h1
  have h2 := congrArg (pull R fun a => some (finRotate 3 a)) h1
  rwa [map_add, map_zero, pull_pull, pull_pull, show (fun c : Fin 3 =>
    (some (finRotate 3 c)).bind fun a => some ((finRotate 3).symm a)) = some by decide,
    ← hid, show (fun c : Fin 3 => (some (finRotate 3 c)).bind fun c =>
      (some ((Equiv.swap (0 : Fin 3) 1).symm c)).bind fun a => some ((finRotate 3).symm a)) =
      fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a) by decide] at h2

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Strong invertibility, the pentagon relation and the hexagon relation make an associator: skew
symmetry follows. -/
theorem isAssociator_of_pentagon_of_hexagon {Φ : CompletedChordAlgebra R (Fin 3)}
    (h0 : delete R 0 Φ = 1) (h1 : delete R 1 Φ = 1) (h2 : delete R 2 Φ = 1)
    (hpent : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ)
    (hhex : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
      (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1).val) :
    IsAssociator R Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isAssociator R
  have hΦ0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 :=
    component_zero_eq_one_of_pull_eq_one R _ h0
  refine isAssociator_of_forall_isAssociatorBelow R fun n => ?_
  induction n with
  | zero =>
    constructor <;>
    · rw [GradedCompletion.degreeGE_zero]
      exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨F, hsym, hd0, hd1, hF⟩ := exists_symmetric_twist_below R hΦ₀ n ih
    have hΨ : IsAssociator R (twist R F Φ₀) :=
      isAssociator_twist R hΦ₀ F hsym ⟨1, by rw [hd0, map_one]⟩ ⟨1, by rw [hd1, map_one]⟩
    generalize twist R F Φ₀ = Ψ at hF hΨ
    have hΨ0 := hΨ.component_zero R
    have hp : ∀ f : Fin 3 → Option (Fin 3), pull R f Φ - pull R f Ψ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n :=
      fun f => pull_sub_pull_mem_degreeGE R f hF
    have hself : ∀ x : CompletedChordAlgebra R (Fin 3),
        x - x ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := fun x => by
      rw [sub_self]
      exact Submodule.zero_mem _
    have hz : ∀ {x : CompletedChordAlgebra R (Fin 3)} (f : Fin 3 → Option (Fin 3)),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 x = 1 →
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 (pull R f x) = 1 :=
      fun f h => component_zero_pull_eq_one R f h
    have hR0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
        (double R 1 (rMatrix R (0 : Fin 2) 1).val) = 1 :=
      component_zero_pull_eq_one R _ (component_zero_rMatrix R 0 1)
    -- the first term in which `Φ` and `Ψ` differ satisfies the linearised hexagon relation
    have hlin := ChordAlgebra.add_pull_swap_eq_zero_of_hexagon R
      (ψ := GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) n (Φ - Ψ)) (by
        have e := congrArg₂ (· - ·) hhex hΨ.hexagon
        have e' := congrArg (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) n) e
        unfold permute at e'
        rw [GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem (hp _) (hself _) hF
          (hz _ hΨ0) hR0 hR0 hΦ0, GradedCompletion.component_mul_mul_sub_mul_mul_of_sub_mem
          (hself _) (hp _) (hself _) (component_zero_rMatrix R 0 2) (hz _ hΨ0) (hz _ hΦ0)
          (component_zero_rMatrix R 0 1), component_pull_sub_pull, component_pull_sub_pull] at e'
        simpa only [sub_self, map_zero, add_zero, zero_add] using e')
    have hs : permute R (Equiv.swap 0 2) Φ - permute R (Equiv.swap 0 2) Ψ ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n := hp _
    have hsc := component_pull_sub_pull R
      (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a)) n Ψ Φ
    change GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) n
      (permute R (Equiv.swap 0 2) Φ - permute R (Equiv.swap 0 2) Ψ) = _ at hsc
    have key : ∀ {x y : CompletedChordAlgebra R (Fin 3)}, x - y ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) n → y = 1 →
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) n (x - y) = 0 →
        x - 1 ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin 3)) (n + 1) := by
      rintro x y h rfl h'
      exact GradedCompletion.mem_degreeGE_succ h h'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, sub_self]
      exact Submodule.zero_mem _
    · rw [h1, sub_self]
      exact Submodule.zero_mem _
    · rw [h2, sub_self]
      exact Submodule.zero_mem _
    · refine key (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem hF hs) hΨ.mul_permute ?_
      rw [GradedCompletion.component_mul_sub_mul_of_sub_mem hF hs hΨ0 (hz _ hΦ0),
        hsc, hlin]
    · refine key (GradedCompletion.mul_sub_mul_mem_degreeGE_of_sub_mem hs hF) hΨ.permute_mul ?_
      rw [GradedCompletion.component_mul_sub_mul_of_sub_mem hs hF (hz _ hΨ0) hΦ0,
        hsc, add_comm, hlin]
    · rw [hpent, sub_self]
      exact Submodule.zero_mem _
    · rw [hhex, sub_self]
      exact Submodule.zero_mem _

end StrandChord
