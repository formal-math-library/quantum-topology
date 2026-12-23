/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.ChordDiagram.DegreeComponent
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.ClosuresBeads

/-!
# The normalisation of a diagram as beads on its strands

Every series of chord diagrams on a circle is the closure of a series on one strand.  So the powers
of the value at the hump that normalise the integral of a diagram, and the exponentials of the
chord that change its framings, are the closures of beads, one for each circle.

## Main results

* `SkeinStructure.LoopExpansion.exists_circleClosure_eq`: closures of one strand give every series
  on a circle.
* `SkeinStructure.LoopExpansion.closures_component_mul_beads`: one bead for each circle.
-/

open StrandChord GradedCompletion
open ChordDiagram (Space expTheta)

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] {k : ℕ}

/-- Every element of degree `d` of the space of a circle is the closure of an element of degree `d`
of the algebra of one strand. -/
theorem exists_mem_degreePart_closure_eq {d : ℕ} {y : Space R 1} (hy : y ∈ Space.degree R 1 d) :
    ∃ x ∈ ChordAlgebra.degreePart R (Fin 1) d, ChordAlgebra.closure R [0] x = y := by
  obtain ⟨x, rfl⟩ := (ChordAlgebra.closure_single_bijective R).2 y
  rw [← Space.component_of_mem_degree hy]
  have hmem : x ∈ Submodule.span R (Set.range (ChordAlgebra.of R (Fin 1))) := by
    rw [ChordAlgebra.span_range_of]
    exact Submodule.mem_top
  clear hy
  induction hmem using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', ha', hae⟩ := ha
    obtain ⟨b', hb', hbe⟩ := hb
    exact ⟨a' + b', add_mem ha' hb', by simp only [map_add, hae, hbe]⟩
  | smul r a _ ha =>
    obtain ⟨a', ha', hae⟩ := ha
    exact ⟨r • a', Submodule.smul_mem _ r ha', by simp only [map_smul, hae]⟩
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    have hD := ChordAlgebra.closure_mem_degree R [0]
      (Submodule.subset_span ⟨D, rfl, rfl⟩ : _ ∈ ChordAlgebra.degreePart R (Fin 1) D.degree)
    by_cases h : D.degree = d
    · exact ⟨_, Submodule.subset_span ⟨D, h, rfl⟩,
        (Space.component_of_mem_degree (h ▸ hD)).symm⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, Space.component_of_mem_degree_ne h hD]⟩

/-- **Every series on a circle is the closure of a series on one strand.** -/
theorem exists_circleClosure_eq (x : Space.Completed R 1) :
    ∃ b : CompletedChordAlgebra R (Fin 1), circleClosure R b = x := by
  choose f hf hfx using fun d => exists_mem_degreePart_closure_eq (x d).2
  refine ⟨GradedCompletion.mk _ fun d => ⟨f d, hf d⟩, funext fun d => Subtype.ext ?_⟩
  rw [circleClosure_apply, component_mk, hfx]

/-- A series on one strand whose closure begins with the diagram without chords begins with one. -/
theorem component_zero_of_circleClosure {b : CompletedChordAlgebra R (Fin 1)}
    (h : (circleClosure R b 0 : Space R 1) = 1) :
    component (ChordAlgebra.degreePart R (Fin 1)) 0 b = 1 :=
  (ChordAlgebra.closure_single_bijective R).1
    (by rw [← circleClosure_apply, h, ChordAlgebra.closure_single_one])

section Beads

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The product of the beads `b c` placed on the strands `s c`, one for each circle `c`. -/
def beads (s : Fin k → ι) (b : Fin k → CompletedChordAlgebra R (Fin 1)) :
    CompletedChordAlgebra R ι :=
  ((List.finRange k).map fun c => CompletedChordAlgebra.pull R (beadOn (s c)) (b c)).prod

/-- A product of beads that begin with one begins with one. -/
theorem component_zero_beads (s : Fin k → ι) {b : Fin k → CompletedChordAlgebra R (Fin 1)}
    (hb : ∀ c, component (ChordAlgebra.degreePart R (Fin 1)) 0 (b c) = 1) :
    component (ChordAlgebra.degreePart R ι) 0 (beads s b) = 1 :=
  component_zero_list_prod fun Y hY => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hY
    exact CompletedChordAlgebra.component_zero_pull_eq_one R _ (hb c)

variable {comp : ι → Fin k} {o : Fin k → List ι}

/-- **One bead on each circle.** The closures of `X` times the beads `b c` on strands `s c` of the
circles `c` are the connected sums of the closures of `X` with the closures of the beads. -/
theorem closures_component_mul_beads (ho : ∀ t i, t ∈ o i ↔ comp t = i) (hnd : ∀ i, (o i).Nodup)
    {s : Fin k → ι} (hs : ∀ c, comp (s c) = c) (b : Fin k → CompletedChordAlgebra R (Fin 1))
    (X : CompletedChordAlgebra R ι) (G : Space.Completed R k)
    (hG : ∀ d, (G d : Space R k) =
      ChordAlgebra.closures R comp o (component (ChordAlgebra.degreePart R ι) d X)) (d : ℕ) :
    ChordAlgebra.closures R comp o (component (ChordAlgebra.degreePart R ι) d (X * beads s b)) =
      ((List.finRange k).foldr
        (fun c y => Space.Completed.connectedSum c (circleClosure R (b c)) y) G d : Space R k) := by
  have key : ∀ l : List (Fin k), ∀ d,
      ChordAlgebra.closures R comp o (component (ChordAlgebra.degreePart R ι) d
        (X * (l.map fun c => CompletedChordAlgebra.pull R (beadOn (s c)) (b c)).prod)) =
      (l.reverse.foldr (fun c y => Space.Completed.connectedSum c (circleClosure R (b c)) y) G d :
        Space R k) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro d; simp [hG]
    | append_singleton l c ih =>
      intro d
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← mul_assoc,
        closures_component_mul_pull_beadOn R ho hnd (s c) _ (b c) _ (fun d => (ih d).symm) d,
        hs c, List.reverse_concat, List.foldr_cons]
  rw [beads, key, Space.Completed.foldr_connectedSum_perm (fun c => circleClosure R (b c))
    (List.reverse_perm _)]

end Beads

variable [Algebra ℚ R] (D : Kontsevich.ParenthesizedDiagram k)
  {Φ : CompletedChordAlgebra R (Fin 3)}

/-- Every component of a diagram has a strand. -/
theorem exists_strand_of_component : ∃ s : Fin k → D.Strand, ∀ c, D.componentOf (s c) = c :=
  ⟨fun c => (D.strandsAlong c).head
      (by simp [Kontsevich.ParenthesizedDiagram.strandsAlong, D.walk_ne_nil c]),
    fun c => (D.mem_strandsAlong_iff _ c).1 (List.head_mem _)⟩

section Framing

variable (R)

/-- The series `exp (α Θ)` among the series of chord diagrams on a circle. -/
def framingSeries (α : R) : Space.Completed R 1 :=
  Space.Completed.equivGradedCompletion.symm (expTheta R α)

variable {R}

/-- The terms of `exp (α Θ)`. -/
theorem framingSeries_apply (α : R) (d : ℕ) :
    (framingSeries R α d : Space R 1) =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) • (α • Space.of R ChordDiagram.theta) ^ d := by
  have hθ : α • Space.of R ChordDiagram.theta ∈ Space.degree R 1 1 :=
    Submodule.smul_mem _ α (Space.of_mem_degree R ChordDiagram.theta)
  rw [← Space.Completed.component_equivGradedCompletion, framingSeries, AlgEquiv.apply_symm_apply]
  exact component_exp_ofHomogeneous_one (R := R) (𝒜 := Space.degree R 1) ⟨_, hθ⟩ d

/-- The series `exp (α Θ)` begins with the diagram without chords. -/
theorem framingSeries_apply_zero (α : R) : (framingSeries R α 0 : Space R 1) = 1 := by
  rw [framingSeries_apply, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, pow_zero]

end Framing

end SkeinStructure.LoopExpansion

end
