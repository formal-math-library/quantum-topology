import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.GlobalTransport.Expansion
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.GlobalTransport.OperatorAction

/-!
# Derivations on affine opens as vector fields

A derivation of the functions on an affine open extends to a vector field of that open, and a
frame of the derivations expresses the connection of every sheaf of D-modules there.

## Main results

* `DerivedGeometry.SmoothCrystals.isVectorField_sheafOperator`: the vector field of a derivation.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SatakePackage.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A derivation has finite order. -/
theorem derivation_mem_operators {R : Type*} [CommRing R] [Algebra k R] (δ : Derivation k R R) :
    δ.toLinearMap ∈ operators k R R :=
  (mem_operators _ _ _).2 ⟨1, Derivation.isDifferentialOperatorLE_one δ⟩

variable {U : X.left.Opens} (hU : IsAffineOpen U)

/-- Multiplication by a function has finite order. -/
theorem lsmul_mem_operators {R : Type*} [CommRing R] [Algebra k R] (r : R) :
    (Algebra.lsmul k k R r : Module.End k R) ∈ operators k R R :=
  (mem_operators _ _ _).2 ⟨0, IsDifferentialOperatorLE.lsmul r⟩

include hU in
/-- The Leibniz rule of a section of the sheaf of operators on an affine open inside an affine
open follows from the rule on restrictions in one variable. -/
theorem leibniz_of_forall_restrict {W : X.left.Opens} (hW : IsAffineOpen W) (hWU : W ≤ U)
    (v : differentialOperatorsOn X W) (b : Γ(X.left, W))
    (H : ∀ a : Γ(X.left, U), v.1 ⟨W, le_rfl⟩ (restrictSections X hWU a * b) =
      restrictSections X hWU a * v.1 ⟨W, le_rfl⟩ b +
        b * v.1 ⟨W, le_rfl⟩ (restrictSections X hWU a)) (a : Γ(X.left, W)) :
    v.1 ⟨W, le_rfl⟩ (a * b) = a * v.1 ⟨W, le_rfl⟩ b + b * v.1 ⟨W, le_rfl⟩ a := by
  let P : operators k Γ(X.left, W) Γ(X.left, W) := ⟨_, eval_mem_operators hW v⟩
  let one : operators k Γ(X.left, W) Γ(X.left, W) :=
      ⟨1, (mem_operators _ _ _).2 ⟨0, fun _ _ => rfl⟩⟩
  have key : (composeOperators P ⟨_, lsmul_mem_operators b⟩).1 = (P.1 b • one + b • P).1 := by
    refine eq_of_comp_restrictSections hU hW hWU (composeOperators P _).2 (P.1 b • one + b • P).2
      fun r => ?_
    change v.1 ⟨W, le_rfl⟩ (b * restrictSections X hWU r) =
      v.1 ⟨W, le_rfl⟩ b * restrictSections X hWU r +
        b * v.1 ⟨W, le_rfl⟩ (restrictSections X hWU r)
    rw [mul_comm b (restrictSections X hWU r), H r, mul_comm (restrictSections X hWU r)]
  have h₁ := DFunLike.congr_fun key a
  change v.1 ⟨W, le_rfl⟩ (b * a) = v.1 ⟨W, le_rfl⟩ b * a + b * v.1 ⟨W, le_rfl⟩ a at h₁
  rw [mul_comm a b, h₁, mul_comm _ a]

/-- A derivation of the functions on an affine open gives a vector field. -/
theorem isVectorField_sheafOperator (δ : Derivation k Γ(X.left, U) Γ(X.left, U)) :
    IsVectorField (sheafOperator hU ⟨δ.toLinearMap, derivation_mem_operators δ⟩) := by
  intro V a b
  let v := sheafOperator hU ⟨δ.toLinearMap, derivation_mem_operators δ⟩
  refine eq_of_restrictSections_eq X
    (fun W : {W : X.left.Opens // IsAffineOpen W ∧ W ≤ V.1} => W.1) (fun W => W.2.2)
    (fun x hx => ?_) _ _ fun W => ?_
  · obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset (x := x) hx
    exact Opens.mem_iSup.2 ⟨⟨W, hW, hle⟩, hxW⟩
  obtain ⟨W, hW, hWV⟩ := W
  have hWU : W ≤ U := hWV.trans V.2
  change restrictSections X hWV (v.1 V (a * b)) =
    restrictSections X hWV (a * v.1 V b + b * v.1 V a)
  simp only [map_add, map_mul, v.2.1 V ⟨W, hWU⟩ hWV]
  let w := restrictOperators X hWU v
  have hres : ∀ r, w.1 ⟨W, le_rfl⟩ (restrictSections X hWU r) = restrictSections X hWU (δ r) :=
    fun r => (v.2.1 ⟨U, le_rfl⟩ ⟨W, hWU⟩ hWU r).symm.trans
      (congrArg (restrictSections X hWU)
        (congr($(sheafOperator_eval hU ⟨δ.toLinearMap, derivation_mem_operators δ⟩) r)))
  have h₁ : ∀ (r : Γ(X.left, U)) (c : Γ(X.left, W)),
      w.1 ⟨W, le_rfl⟩ (restrictSections X hWU r * c) =
        restrictSections X hWU r * w.1 ⟨W, le_rfl⟩ c +
          c * w.1 ⟨W, le_rfl⟩ (restrictSections X hWU r) := by
    intro r c
    have h₀ := leibniz_of_forall_restrict hU hW hWU w (restrictSections X hWU r) (fun r' => by
      rw [← map_mul (restrictSections X hWU), hres, hres, hres, δ.leibniz, map_add, smul_eq_mul,
        smul_eq_mul, map_mul, map_mul]) c
    rw [mul_comm _ c, h₀, add_comm]
  exact leibniz_of_forall_restrict hU hW hWU w _ (fun r => h₁ r _) _

end SatakePackage.DerivedGeometry.SmoothCrystals
