import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Derivations
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.OperatorAction
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# Derivations on affine opens as vector fields

A derivation of the functions on an affine open extends to a vector field of that open, and a
frame of the derivations expresses the connection of every sheaf of D-modules there.

## Main results

* `DerivedGeometry.SmoothCrystals.isVectorField_sheafOperator`: the vector field of a derivation.
* `DerivedGeometry.SmoothCrystals.representsDerivative_frame`: the connection in a frame.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A derivation has finite order. -/
theorem derivation_mem_operators {R : Type*} [CommRing R] [Algebra k R] (δ : Derivation k R R) :
    δ.toLinearMap ∈ operators k R R :=
  (mem_operators _ _ _).2 ⟨1, Derivation.isDifferentialOperatorLE_one δ⟩

/-- Sections of the sheaf of operators are equal when they agree on the affine opens. -/
theorem eq_of_forall_affine {U : X.left.Opens} {v w : differentialOperatorsOn X U}
    (H : ∀ (W : X.left.Opens) (_ : IsAffineOpen W) (hWU : W ≤ U),
      v.1 ⟨W, hWU⟩ = w.1 ⟨W, hWU⟩) : v = w := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  refine eq_of_restrictSections_eq X
    (fun W : {W : X.left.Opens // IsAffineOpen W ∧ W ≤ V.1} => W.1) (fun W => W.2.2)
    (fun x hx => ?_) _ _ fun W => ?_
  · obtain ⟨W, hW, hxW, hle⟩ := exists_isAffineOpen_mem_and_subset (x := x) hx
    exact Opens.mem_iSup.2 ⟨⟨W, hW, hle⟩, hxW⟩
  · rw [v.2.1 V ⟨W.1, W.2.2.trans V.2⟩ W.2.2, w.2.1 V ⟨W.1, W.2.2.trans V.2⟩ W.2.2,
      H W.1 W.2.1 (W.2.2.trans V.2)]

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

/-- In a frame of the derivations of the functions on an affine open, the covariant derivative
of a section is represented by the differentials of the functions of the frame. -/
theorem representsDerivative_frame {N : ℕ} {a : Fin N → Γ(X.left, U)}
    {D : Fin N → Derivation k Γ(X.left, U) Γ(X.left, U)}
    (hD : ∀ b, KaehlerDifferential.D k Γ(X.left, U) b =
      ∑ j, D j b • KaehlerDifferential.D k Γ(X.left, U) (a j))
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (m : DSections M U) :
    RepresentsDerivative M U m a
      fun j => sectionOrbit hU M m ⟨(D j).toLinearMap, derivation_mem_operators (D j)⟩ := by
  intro U' h v hv
  let c := fun j => v.1 ⟨U', le_rfl⟩ (restrictSections X h (a j))
  let d := fun j => restrictOperators X h
    (sheafOperator hU ⟨(D j).toLinearMap, derivation_mem_operators (D j)⟩)
  have key : v = ∑ j, mulOn X U' (c j) * d j := by
    refine eq_of_forall_affine fun W hW hWU' => ?_
    have hWU : W ≤ U := hWU'.trans h
    let := (restrictSections X hWU).toRingHom.toAlgebra
    have : IsScalarTower k Γ(X.left, U) Γ(X.left, W) :=
      IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
    let δ : Derivation k Γ(X.left, U) Γ(X.left, W) := Derivation.mk'
      ((v.1 ⟨W, hWU'⟩).comp (restrictSections X hWU).toLinearMap) fun p q => by
        change v.1 ⟨W, hWU'⟩ (restrictSections X hWU (p * q)) =
          restrictSections X hWU p * v.1 ⟨W, hWU'⟩ (restrictSections X hWU q) +
            restrictSections X hWU q * v.1 ⟨W, hWU'⟩ (restrictSections X hWU p)
        rw [map_mul]
        exact hv ⟨W, hWU'⟩ _ _
    refine eq_of_comp_restrictSections hU hW hWU
      (eval_mem_operators hW (restrictOperators X hWU' v))
      (eval_mem_operators hW (restrictOperators X hWU' (∑ j, mulOn X U' (c j) * d j))) fun r => ?_
    refine (derivation_eq_sum_frame hD δ r).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change restrictSections X hWU (D j r) * v.1 ⟨W, hWU'⟩ (restrictSections X hWU (a j)) =
      restrictSections X hWU' (c j) *
        (sheafOperator hU ⟨(D j).toLinearMap, derivation_mem_operators (D j)⟩).1 ⟨W, hWU⟩
          (restrictSections X hWU r)
    rw [v.2.1 ⟨U', le_rfl⟩ ⟨W, hWU'⟩ hWU', restrictSections_restrictSections,
      ← (sheafOperator hU _).2.1 ⟨U, le_rfl⟩ ⟨W, hWU⟩ hWU, sheafOperator_eval, mul_comm]
    rfl
  refine (congrArg (operatorSMul M · (restrictDSection M h m)) key).trans ?_
  refine (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op U'))
    (M := DSections M U')).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U')) (β := DSections M U')
    _ _ _).trans ?_
  exact congrArg (functionSMul M (c j)) (M.val.map_smul (homOfLE h).op _ m).symm

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals
