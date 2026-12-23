import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Topology.Compactness.DeltaGeneratedSpace

/-!
# The Δ-generated replacement of a space is weakly equivalent to it

For a topological space `Y`, Mathlib's `DeltaGeneratedSpace.of Y` is the set `Y` with the
topology coinduced by all continuous maps from the Euclidean spaces `ℝⁿ`, the Δ-generated
replacement of `Y`.  The identity is a continuous map from it to `Y`, and every continuous map
from a Δ-generated space to `Y` is continuous as a map to the replacement.

* `DeltaGeneratedSpace.of_retract`: a retract of a Euclidean space is Δ-generated; so are the
  unit interval, the cubes and the products of the unit interval with a cube.
* `DeltaGeneratedSpace.counitMap`, `DeltaGeneratedSpace.liftMap`: the identity map from the
  replacement, and the lift to the replacement of a map from a Δ-generated space.
* `DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap`: the identity map from the Δ-generated
  replacement of `Y` to `Y` is a weak homotopy equivalence.
-/

universe u v

open Topology unitInterval Topology.Homotopy

namespace DeltaGeneratedSpace

variable {D : Type u} [TopologicalSpace D] {Y : Type v} [TopologicalSpace Y]

/-- A retract of a Euclidean space is Δ-generated. -/
theorem of_retract (n : ℕ) (r : (Fin n → ℝ) → D) (s : D → Fin n → ℝ) (hr : Continuous r)
    (hs : Continuous s) (h : Function.LeftInverse r s) : DeltaGeneratedSpace D :=
  haveI : IsGeneratedBy (fun n : ℕ => Fin n → ℝ) (Fin n → ℝ) :=
    inferInstanceAs (IsGeneratedBy (fun n : ℕ => Fin n → ℝ) ((fun n : ℕ => Fin n → ℝ) n))
  (IsQuotientMap.of_inverse hs hr h).isGeneratedBy

/-- The cubes are Δ-generated. -/
theorem cube (n : ℕ) : DeltaGeneratedSpace (Fin n → I) :=
  of_retract n (fun v i => Set.projIcc 0 1 zero_le_one (v i)) (fun w i => (w i : ℝ))
    (continuous_pi fun i => continuous_projIcc.comp (continuous_apply i))
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
    fun w => funext fun i => Set.projIcc_val zero_le_one (w i)

/-- The unit interval is Δ-generated. -/
theorem unitInterval : DeltaGeneratedSpace I :=
  of_retract 1 (fun v => Set.projIcc 0 1 zero_le_one (v 0)) (fun t _ => (t : ℝ))
    (continuous_projIcc.comp (continuous_apply 0))
    (continuous_pi fun _ => continuous_subtype_val)
    fun t => Set.projIcc_val zero_le_one t

/-- The product of the unit interval with a cube is Δ-generated. -/
theorem unitInterval_prod_cube (n : ℕ) : DeltaGeneratedSpace (I × (Fin n → I)) :=
  of_retract (n + 1)
    (fun v => (Set.projIcc 0 1 zero_le_one (v 0), fun i => Set.projIcc 0 1 zero_le_one (v i.succ)))
    (fun p => Fin.cons (α := fun _ => ℝ) (p.1 : ℝ) fun i => (p.2 i : ℝ))
    ((continuous_projIcc.comp (continuous_apply 0)).prodMk
      (continuous_pi fun i => continuous_projIcc.comp (continuous_apply i.succ)))
    (Continuous.finCons (A := fun _ => ℝ) (continuous_subtype_val.comp continuous_fst)
      (continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_snd)))
    fun p => Prod.ext (Set.projIcc_val zero_le_one p.1)
      (funext fun i => Set.projIcc_val zero_le_one (p.2 i))

variable (Y) in
/-- The identity map from the Δ-generated replacement of a space to the space. -/
def counitMap : C(DeltaGeneratedSpace.of (Y := Y), Y) :=
  ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩

/-- A continuous map from a Δ-generated space to `Y`, as a continuous map to the Δ-generated
replacement of `Y`. -/
def liftMap [DeltaGeneratedSpace D] (f : C(D, Y)) : C(D, DeltaGeneratedSpace.of (Y := Y)) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ f,
    (IsGeneratedBy.equiv_symm_comp_continuous_iff _ _).2 f.continuous⟩

/-- The identity map from the Δ-generated replacement of a space to the space is injective. -/
theorem counitMap_injective : Function.Injective (counitMap Y) :=
  WithGeneratedByTopology.equiv.injective

/-- The identity map from the Δ-generated replacement of a space to the space is a weak
homotopy equivalence: paths, maps from cubes and homotopies between them are maps from
Δ-generated spaces, so they lift to the replacement. -/
theorem isWeakHomotopyEquiv_counitMap : (counitMap Y).IsWeakHomotopyEquiv := by
  refine ⟨⟨?_, ?_⟩, fun n x => ⟨?_, ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk a =>
    induction b using ZerothHomotopy.rec with
    | mk b =>
    intro h
    obtain ⟨p⟩ : Joined (counitMap Y a) (counitMap Y b) := Quotient.exact h
    have := DeltaGeneratedSpace.unitInterval
    exact ZerothHomotopy.sound
      { toContinuousMap := liftMap p.toContinuousMap
        source' := counitMap_injective p.source
        target' := counitMap_injective p.target }
  · intro c
    induction c using ZerothHomotopy.rec with
    | mk y => exact ⟨ZerothHomotopy.mk (WithGeneratedByTopology.equiv.symm y), rfl⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
    intro h
    obtain ⟨H⟩ := Quotient.exact h
    have := DeltaGeneratedSpace.unitInterval_prod_cube n
    exact Quotient.sound ⟨
      { toContinuousMap := liftMap H.toContinuousMap
        map_zero_left := fun y => counitMap_injective (H.map_zero_left y)
        map_one_left := fun y => counitMap_injective (H.map_one_left y)
        prop' := fun t y hy => counitMap_injective (H.prop' t y hy) }⟩
  · intro c
    induction c using Quotient.inductionOn with
    | _ p =>
    have := DeltaGeneratedSpace.cube n
    exact ⟨Quotient.mk _ ⟨liftMap p.1, fun y hy => counitMap_injective (p.2 y hy)⟩, rfl⟩

end DeltaGeneratedSpace
