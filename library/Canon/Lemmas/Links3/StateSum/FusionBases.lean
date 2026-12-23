/-
Dual bases of spaces of morphisms for the trace pairing.
-/
import Canon.Lemmas.StateSum.TracePairing
import Canon.StateSum.Spherical
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Dual bases for the trace pairing

* `Published3.exists_trace_dualBasis`: in a non-degenerate spherical category every finite basis of
  a space of morphisms has a dual basis for the trace pairing.
-/

open CategoryTheory

universe w v u

namespace Published3

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- In a non-degenerate spherical category the trace pairing is perfect. -/
theorem isPerfPair_tracePairing (hC : IsNonDegenerate C) (X Y : C) :
    (StateSum.tracePairing (StateSum.sphericalTrace k) X Y).IsPerfPair := by
  have : Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom X Y
  refine .of_injective ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun f hf => (hC X Y).1 f fun g =>
      (StateSum.sphericalTrace_eq_zero_iff k (f ≫ g)).1 (LinearMap.congr_fun hf g)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun g hg => (hC X Y).2 g fun f =>
      (StateSum.sphericalTrace_eq_zero_iff k (f ≫ g)).1 (LinearMap.congr_fun hg f)

/-- In a non-degenerate spherical category every finite basis of a space of morphisms has a dual
basis for the trace pairing. -/
theorem exists_trace_dualBasis (hC : IsNonDegenerate C) {X Y : C} {κ : Type*} [Finite κ]
    [DecidableEq κ] (b : Module.Basis κ k (X ⟶ Y)) : ∃ b' : Module.Basis κ k (Y ⟶ X),
      ∀ x y, StateSum.sphericalTrace k X (b y ≫ b' x) = if x = y then 1 else 0 := by
  have := isPerfPair_tracePairing (k := k) hC X Y
  let p := StateSum.tracePairing (StateSum.sphericalTrace k) X Y
  refine ⟨b.dualBasis.map p.flip.toPerfPair.symm, fun x y => ?_⟩
  refine (p.apply_toPerfPair_flip (b.dualBasis x) (b y)).trans ?_
  rw [Module.Basis.dualBasis_apply_self]
  simp [eq_comm]

end Published3
