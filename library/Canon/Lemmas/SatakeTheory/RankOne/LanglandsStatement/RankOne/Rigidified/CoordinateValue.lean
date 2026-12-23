import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.ChartForm

/-!
# Vector fields in a chart

A vector field `θ` acts through a connection along `X` on sections over a chart with coordinate
`t` as `θ(t)` times `∂/∂t`.

## Main definitions

* `ClassicalLanglands.coordinateValue`: the function `θ(t)` on an open of `X × S`.

## Main results

* `ClassicalLanglands.act_eq_coordinateValue_smul`: the action in a chart.
* `ClassicalLanglands.coordinateValue_lie`: its value on a bracket.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open Scheme.Modules

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} {U V : X.left.Opens}
  (c : CoordinateSystem k Γ(X.left, V) (Fin 1)) {W : (X ⊗ S).left.Opens}

/-- The value of a vector field on the coordinate of a chart, pulled back to `X × S`. -/
def coordinateValue (h : W ≤ (fst X S).left ⁻¹ᵁ U) (hV : W ≤ (fst X S).left ⁻¹ᵁ V) :
    vectorFields X U →+ Γ((X ⊗ S).left, W) :=
  AddMonoidHom.mk'
    (fun θ => pullSection (fst X S) (U := U ⊓ V) (fun _ hz => ⟨h hz, hV hz⟩)
      (vectorFieldApply (restrictVectorField inf_le_left θ) (coordinateOn c inf_le_right 0)))
    fun θ θ' => by
      rw [restrictVectorField_add, vectorFieldApply_add, LinearMap.add_apply, map_add]

/-- The defining formula of the values. -/
theorem coordinateValue_apply (h : W ≤ (fst X S).left ⁻¹ᵁ U) (hV : W ≤ (fst X S).left ⁻¹ᵁ V)
    (θ : vectorFields X U) :
    coordinateValue c h hV θ = pullSection (fst X S) (U := U ⊓ V) (fun _ hz => ⟨h hz, hV hz⟩)
      (vectorFieldApply (restrictVectorField inf_le_left θ) (coordinateOn c inf_le_right 0)) :=
  rfl

/-- The value may be computed on any smaller open of `X`. -/
theorem coordinateValue_eq {U' : X.left.Opens} (hU' : U' ≤ U) (hV' : U' ≤ V)
    (h : W ≤ (fst X S).left ⁻¹ᵁ U') (θ : vectorFields X U) :
    coordinateValue c (h.trans ((fst X S).left.preimage_mono hU'))
        (h.trans ((fst X S).left.preimage_mono hV')) θ =
      pullSection (fst X S) h
        (vectorFieldApply (restrictVectorField hU' θ) (coordinateOn c hV' 0)) := by
  rw [coordinateValue_apply]
  rw [← InvariantFrame.pullSection_restrictSections (fst X S) (le_inf hU' hV') h,
    restrictSections_vectorFieldApply, restrictVectorField_trans,
    restrictSections_restrictSections]

/-- The values restrict. -/
theorem map_coordinateValue (h : W ≤ (fst X S).left ⁻¹ᵁ U) (hV : W ≤ (fst X S).left ⁻¹ᵁ V)
    {W' : (X ⊗ S).left.Opens} (i : W' ≤ W) (θ : vectorFields X U) :
    (X ⊗ S).left.presheaf.map (homOfLE i).op (coordinateValue c h hV θ) =
      coordinateValue c (i.trans h) (i.trans hV) θ := by
  rw [coordinateValue_apply, coordinateValue_apply, InvariantFrame.map_pullSection]

/-- The values of a restricted vector field. -/
theorem coordinateValue_restrict {U' : X.left.Opens} (hU : U' ≤ U)
    (h : W ≤ (fst X S).left ⁻¹ᵁ U') (hV : W ≤ (fst X S).left ⁻¹ᵁ V) (θ : vectorFields X U) :
    coordinateValue c h hV (restrictVectorField hU θ) =
      coordinateValue c (h.trans ((fst X S).left.preimage_mono hU)) hV θ := by
  rw [coordinateValue_eq c (inf_le_left.trans hU) (inf_le_right : U' ⊓ V ≤ V)
      (fun _ hz => ⟨h hz, hV hz⟩),
    coordinateValue_eq c inf_le_left (inf_le_right : U' ⊓ V ≤ V) (fun _ hz => ⟨h hz, hV hz⟩),
    restrictVectorField_trans]

/-- The values are linear over the functions of `X`. -/
theorem coordinateValue_smul (h : W ≤ (fst X S).left ⁻¹ᵁ U) (hV : W ≤ (fst X S).left ⁻¹ᵁ V)
    (a : Γ(X.left, U)) (θ : vectorFields X U) :
    coordinateValue c h hV (a • θ) = pullSection (fst X S) h a * coordinateValue c h hV θ := by
  rw [coordinateValue_apply]
  rw [coordinateValue_apply, restrictVectorField_smul, vectorFieldApply_smul, map_mul,
    InvariantFrame.pullSection_restrictSections]

variable [CharZero k] (hV : IsAffineOpen V)

/-- The value of `∂/∂t` is `1`. -/
theorem coordinateValue_coordinateField (h : W ≤ (fst X S).left ⁻¹ᵁ V) :
    coordinateValue c h h (coordinateField hV c le_rfl 0) = 1 := by
  rw [coordinateValue_eq c (le_refl V) le_rfl h, restrictVectorField_coordinateField,
    vectorFieldApply_coordinateField_coordinateOn, if_pos rfl, map_one]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- **A connection acts in a chart through `∂/∂t`.** -/
theorem act_eq_coordinateValue_smul {M : (X ⊗ S).left.Modules}
    (C : ConnectionAlong (fst X S) (snd X S) M) (h : W ≤ (fst X S).left ⁻¹ᵁ U)
    (hW : W ≤ (fst X S).left ⁻¹ᵁ V) (θ : vectorFields X U) (s : Γ(M, W)) :
    C.act h θ s = coordinateValue c h hW θ • C.act hW (coordinateField hV c le_rfl 0) s := by
  have h' : W ≤ (fst X S).left ⁻¹ᵁ (U ⊓ V) := fun _ hz => ⟨h hz, hW hz⟩
  have e : restrictVectorField (inf_le_left : U ⊓ V ≤ U) θ =
      vectorFieldApply (restrictVectorField (inf_le_left : U ⊓ V ≤ U) θ)
          (coordinateOn c inf_le_right 0) •
        restrictVectorField inf_le_right (coordinateField hV c le_rfl 0) := by
    rw [restrictVectorField_coordinateField]
    exact (eq_sum_coordinateField hV c inf_le_right _).trans (Fin.sum_univ_one _)
  refine (C.act_restrict inf_le_left h' θ s).symm.trans ?_
  rw [e, C.act_smul]
  exact congrArg (_ • ·) (C.act_restrict inf_le_right h' _ s)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- **The values on the coordinates of two charts.** -/
theorem coordinateValue_change {V' : X.left.Opens}
    (c' : CoordinateSystem k Γ(X.left, V') (Fin 1)) (h : W ≤ (fst X S).left ⁻¹ᵁ U)
    (hW : W ≤ (fst X S).left ⁻¹ᵁ V) (hW' : W ≤ (fst X S).left ⁻¹ᵁ V') (θ : vectorFields X U) :
    coordinateValue c' h hW' θ =
      coordinateValue c h hW θ * coordinateValue c' hW hW' (coordinateField hV c le_rfl 0) := by
  have h' : W ≤ (fst X S).left ⁻¹ᵁ (U ⊓ (V ⊓ V')) := fun _ hz => ⟨h hz, hW hz, hW' hz⟩
  have hU : U ⊓ (V ⊓ V') ≤ U := inf_le_left
  have h₁ : U ⊓ (V ⊓ V') ≤ V := inf_le_right.trans inf_le_left
  have h₂ : U ⊓ (V ⊓ V') ≤ V' := inf_le_right.trans inf_le_right
  rw [coordinateValue_eq c' hU h₂ h', coordinateValue_eq c hU h₁ h',
    coordinateValue_eq c' h₁ h₂ h', restrictVectorField_coordinateField, ← map_mul,
    ← vectorFieldApply_smul]
  exact congrArg (fun v => pullSection (fst X S) h' (vectorFieldApply v (coordinateOn c' h₂ 0)))
    ((eq_sum_coordinateField hV c h₁ (restrictVectorField hU θ)).trans (Fin.sum_univ_one _))

variable {C₀ : ConnectionAlong (fst X S) (snd X S) (Scheme.Modules.structureModule (X ⊗ S).left)}
  (hone : ∀ (U : X.left.Opens) (V : (X ⊗ S).left.Opens) (h : V ≤ (fst X S).left ⁻¹ᵁ U)
    (P : vectorFields X U), functionAct C₀ h P 1 = 0)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hone in
omit [CharZero k] in
/-- The connection on functions differentiates pulled back functions. -/
theorem functionAct_pullSection_fst {U' : X.left.Opens} (h : W ≤ (fst X S).left ⁻¹ᵁ U)
    (hU' : U' ≤ U) (h' : W ≤ (fst X S).left ⁻¹ᵁ U') (θ : vectorFields X U) (a : Γ(X.left, U')) :
    functionAct C₀ h θ (pullSection (fst X S) h' a) =
      pullSection (fst X S) h' (vectorFieldApply (restrictVectorField hU' θ) a) := by
  refine (C₀.act_restrict hU' h' θ _).symm.trans ?_
  have e := C₀.act_leibniz h' a (restrictVectorField hU' θ) (1 : Γ((X ⊗ S).left, W))
  change functionAct C₀ h' (restrictVectorField hU' θ) (pullSection (fst X S) h' a * 1) =
    pullSection (fst X S) h' (vectorFieldApply (restrictVectorField hU' θ) a) * 1 +
      pullSection (fst X S) h' a * functionAct C₀ h' (restrictVectorField hU' θ) 1 at e
  rw [hone, mul_zero, add_zero, mul_one, mul_one] at e
  exact e

-- morphisms into a product are slow to unify

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hone in
omit [CharZero k] in
/-- **The value of a bracket.** -/
theorem coordinateValue_lie (h : W ≤ (fst X S).left ⁻¹ᵁ U) (hW : W ≤ (fst X S).left ⁻¹ᵁ V)
    (θ η : vectorFields X U) :
    coordinateValue c h hW ⁅θ, η⁆ = functionAct C₀ h θ (coordinateValue c h hW η) -
      functionAct C₀ h η (coordinateValue c h hW θ) := by
  have h' : W ≤ (fst X S).left ⁻¹ᵁ (U ⊓ V) := fun _ hz => ⟨h hz, hW hz⟩
  rw [coordinateValue_eq c inf_le_left inf_le_right h', coordinateValue_eq c inf_le_left
    inf_le_right h', coordinateValue_eq c inf_le_left inf_le_right h',
    functionAct_pullSection_fst hone h inf_le_left h',
    functionAct_pullSection_fst hone h inf_le_left h', restrictVectorField_lie, ← map_sub]
  rfl

end SatakeTheory.RankOne.ClassicalLanglands

end
