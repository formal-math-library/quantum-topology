/-
The completed algebra of horizontal chord diagrams inside the completed algebra of chord
diagrams on strands.
-/
import Canon.Lemmas.StrandChord.Chords
import Canon.Lemmas.StrandChord.PullComp
import Canon.Lemmas.StrandChord.Cabling

/-!
# Horizontal chord diagrams on strands

A chord diagram on a family of vertical strands is horizontal when it is a stack of chords each
of which joins two different strands.  The classes of the horizontal diagrams with `d` chords
span the part of degree `d` of the algebra of horizontal chord diagrams, and the formal sums
with one term in each of these parts form its completion.  The permutations of the strands act
on the completion.

## Main definitions

* `StrandChord.ChordAlgebra.horizontalPart R ι d`: the span of the classes of the horizontal
  chord diagrams with `d` chords on the strands `ι`.
* `StrandChord.CompletedHorizontalAlgebra R ι`: the completed algebra of horizontal chord
  diagrams on the strands `ι`.
* `StrandChord.CompletedHorizontalAlgebra.toCompleted`: its inclusion into the completed
  algebra of all chord diagrams.
* `StrandChord.CompletedHorizontalAlgebra.instMulSemiringAction`: the action of the
  permutations of the strands.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The part of degree `d` of the algebra of horizontal chord diagrams on the strands `ι`: the
span, in the algebra of chord diagrams, of the products of `d` classes of diagrams with one
chord that joins two different strands.  Such a product is the class of a stack of `d` chords
between different strands, a horizontal chord diagram with `d` chords. -/
noncomputable def horizontalPart (d : ℕ) : Submodule R (ChordAlgebra R ι) :=
  Submodule.span R {x | ∃ i j : ι, i ≠ j ∧ of R ι (chord i j) = x} ^ d

/-- The parts of the algebra of horizontal chord diagrams are multiplicative. -/
instance horizontalPart.gradedMonoid : SetLike.GradedMonoid (horizontalPart R ι) :=
  Submodule.nat_power_gradedMonoid _

variable {ι}

/-- The class of a chord between two different strands is horizontal of degree one. -/
theorem of_chord_mem_horizontalPart {i j : ι} (h : i ≠ j) :
    of R ι (chord i j) ∈ horizontalPart R ι 1 := by
  unfold horizontalPart
  rw [pow_one]
  exact Submodule.subset_span ⟨i, j, h, rfl⟩

variable (ι)

/-- A combination of horizontal diagrams with `d` chords is a combination of diagrams with `d`
chords. -/
theorem horizontalPart_le_degreePart (d : ℕ) : horizontalPart R ι d ≤ degreePart R ι d := by
  have h1 : Submodule.span R {x | ∃ i j : ι, i ≠ j ∧ of R ι (chord i j) = x} ≤
      degreePart R ι 1 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, j, -, rfl⟩
    exact of_chord_mem_degreePart R i j
  unfold horizontalPart
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact SetLike.GradedOne.one_mem
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro m hm n hn
    exact SetLike.mul_mem_graded (ih hm) (h1 hn)

variable {ι} {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- A cabling map carries combinations of horizontal diagrams with `d` chords to combinations of
horizontal diagrams with `d` chords. -/
theorem pull_mem_horizontalPart (f : κ → Option ι) (d : ℕ) (a : ChordAlgebra R ι)
    (ha : a ∈ horizontalPart R ι d) : pull R f a ∈ horizontalPart R κ d := by
  have h1 : Submodule.span R {x | ∃ i j : ι, i ≠ j ∧ of R ι (chord i j) = x} ≤
      Submodule.comap (pull R f).toLinearMap (horizontalPart R κ 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    show pull R f (of R ι (chord i j)) ∈ horizontalPart R κ 1
    rw [pull_of_chord R f hij]
    refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => ?_
    refine of_chord_mem_horizontalPart R ?_
    rintro rfl
    exact hij (Option.some_injective _
      ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2))
  have key : ∀ d, horizontalPart R ι d ≤
      Submodule.comap (pull R f).toLinearMap (horizontalPart R κ d) := by
    intro d
    induction d with
    | zero =>
      unfold horizontalPart
      rw [pow_zero, Submodule.one_le]
      show pull R f 1 ∈ horizontalPart R κ 0
      rw [map_one]
      exact SetLike.GradedOne.one_mem
    | succ d ih =>
      have e : horizontalPart R ι (d + 1) = horizontalPart R ι d *
          Submodule.span R {x | ∃ i j : ι, i ≠ j ∧ of R ι (chord i j) = x} := pow_succ _ d
      rw [e, Submodule.mul_le]
      intro m hm n hn
      show pull R f (m * n) ∈ horizontalPart R κ (d + 1)
      rw [map_mul]
      exact SetLike.mul_mem_graded (ih hm) (h1 hn)
  exact key d ha

/-- A permutation of the strands carries the chord between two different strands to the chord
between their images. -/
theorem pull_symm_of_chord (τ : Equiv.Perm κ) {j k : κ} (h : j ≠ k) :
    pull R (fun a => some (τ.symm a)) (of R κ (Diagram.chord j k)) =
      of R κ (Diagram.chord (τ j) (τ k)) := by
  have hf : ∀ c : κ, Finset.univ.filter (fun a => some (τ.symm a) = some c) = {τ c} := by
    intro c
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Option.some.injEq]
    exact τ.symm_apply_eq
  rw [pull_of_chord R _ h, hf, hf, Finset.sum_singleton, Finset.sum_singleton]

end ChordAlgebra

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The completed algebra of horizontal chord diagrams on the strands `ι` over `R`: the graded
completion of the algebra of horizontal chord diagrams with respect to the number of chords.
Its elements are the formal infinite sums `x₀ + x₁ + x₂ + ⋯` with `x_d` a combination of
horizontal chord diagrams with `d` chords; they are added and multiplied as series. -/
abbrev CompletedHorizontalAlgebra : Type _ :=
  GradedCompletion (ChordAlgebra.horizontalPart R ι)

namespace CompletedHorizontalAlgebra

open GradedCompletion

/-- The inclusion of the completed algebra of horizontal chord diagrams into the completed
algebra of all chord diagrams on the same strands: a formal sum of combinations of horizontal
diagrams is read as a formal sum of combinations of diagrams. -/
noncomputable def toCompleted : CompletedHorizontalAlgebra R ι →ₐ[R] CompletedChordAlgebra R ι :=
  GradedCompletion.map (AlgHom.id R (ChordAlgebra R ι))
    fun d _ ha => ChordAlgebra.horizontalPart_le_degreePart R ι d ha

/-- The terms of the image under the inclusion are the terms of the element. -/
theorem component_toCompleted (d : ℕ) (x : CompletedHorizontalAlgebra R ι) :
    component (ChordAlgebra.degreePart R ι) d (toCompleted R ι x) =
      component (ChordAlgebra.horizontalPart R ι) d x :=
  component_map _ _ d x

/-- The inclusion into the completed algebra of all chord diagrams is injective. -/
theorem toCompleted_injective : Function.Injective (toCompleted R ι) := by
  intro x y h
  refine GradedCompletion.ext fun d => ?_
  rw [← component_toCompleted, ← component_toCompleted, h]

variable {ι} [Fintype ι]

/-- The action of a permutation `σ` of the strands on the completed algebra of horizontal chord
diagrams: in every term the strand `a` of a diagram is moved to the place `σ a`. -/
noncomputable def permute (σ : Equiv.Perm ι) :
    CompletedHorizontalAlgebra R ι →ₐ[R] CompletedHorizontalAlgebra R ι :=
  GradedCompletion.map (ChordAlgebra.pull R fun a => some (σ.symm a))
    (ChordAlgebra.pull_mem_horizontalPart R _)

/-- The inclusion into the completed algebra of all chord diagrams commutes with the
permutations of the strands. -/
theorem toCompleted_permute (σ : Equiv.Perm ι) (x : CompletedHorizontalAlgebra R ι) :
    toCompleted R ι (permute R σ x) = CompletedChordAlgebra.permute R σ (toCompleted R ι x) := by
  refine GradedCompletion.ext fun d => ?_
  unfold CompletedChordAlgebra.permute CompletedChordAlgebra.pull
  rw [component_toCompleted, component_map, permute, component_map, component_toCompleted]

/-- The permutations of the strands act on the completed algebra of horizontal chord diagrams
by algebra automorphisms: `σ • x` is `x` with the strand `a` of every diagram moved to the
place `σ a`. -/
noncomputable instance instMulSemiringAction :
    MulSemiringAction (Equiv.Perm ι) (CompletedHorizontalAlgebra R ι) where
  smul σ x := permute R σ x
  one_smul x := by
    refine GradedCompletion.ext fun d => ?_
    show component _ d (permute R 1 x) = _
    rw [permute, component_map]
    exact DFunLike.congr_fun (ChordAlgebra.pull_some R) _
  mul_smul σ τ x := by
    refine GradedCompletion.ext fun d => ?_
    show component _ d (permute R (σ * τ) x) = component _ d (permute R σ (permute R τ x))
    rw [permute, permute, permute, component_map, component_map, component_map,
      ChordAlgebra.pull_pull]
    rfl
  smul_zero σ := map_zero (permute R σ)
  smul_add σ := map_add (permute R σ)
  smul_one σ := map_one (permute R σ)
  smul_mul σ := map_mul (permute R σ)

/-- The action of a permutation of the strands is the map `permute`. -/
theorem smul_def (σ : Equiv.Perm ι) (x : CompletedHorizontalAlgebra R ι) :
    σ • x = permute R σ x := rfl

/-- The inclusion into the completed algebra of all chord diagrams commutes with the action of
the permutations of the strands. -/
theorem toCompleted_smul (σ : Equiv.Perm ι) (x : CompletedHorizontalAlgebra R ι) :
    toCompleted R ι (σ • x) = CompletedChordAlgebra.permute R σ (toCompleted R ι x) :=
  toCompleted_permute R σ x

/-- The terms of the image of an element under a permutation of the strands. -/
theorem component_smul (σ : Equiv.Perm ι) (x : CompletedHorizontalAlgebra R ι) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.horizontalPart R ι) d (σ • x) =
      ChordAlgebra.pull R (fun a => some (σ.symm a))
        (GradedCompletion.component (ChordAlgebra.horizontalPart R ι) d x) :=
  GradedCompletion.component_map _ _ d x

end CompletedHorizontalAlgebra

end StrandChord
