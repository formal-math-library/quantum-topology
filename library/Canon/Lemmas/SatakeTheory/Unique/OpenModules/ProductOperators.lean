/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.FactorPairing

/-!
# Differential operators of the factors of a product

On the product of affine opens with coordinates the coordinate derivations are those of the factors,
so the covariant derivatives of a section need only be known along the vector fields of the factors.
The operators of the two factors commute.

## Main results

* `SatakeTheory.representsDerivative_of_factors`
* `SatakeTheory.commute_extendOperator`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake Opposite

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}

section Frame

variable {U : X.left.Opens} (hU : IsAffineOpen U) {r : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin r))

/-- A vector field is a coordinate derivation when it is so on the coordinates. -/
theorem eq_op_of_apply_coord {θ : differentialOperatorsOn X U} (hθ : IsVectorField θ) (l : Fin r)
    (h : ∀ j, θ.1 ⟨U, le_rfl⟩ (c.coord j) = if j = l then 1 else 0) :
    θ = (differentialFrameOn X hU c).op l := by
  rw [vectorField_eq_sum hU c le_rfl hθ, Finset.sum_eq_single l]
  · rw [restrictSections_self, h, if_pos rfl, map_one, one_mul]
    rfl
  · intro j _ hj
    rw [restrictSections_self, h, if_neg hj, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ l) h

/-- An expression of a covariant derivative can be checked near every point, on coordinate
derivations. -/
theorem representsDerivative_of_coordinates {W : X.left.Opens} {s : DSections M W} {n : ℕ}
    {f : Fin n → Γ(X.left, W)} {s' : Fin n → DSections M W}
    (h : ∀ x ∈ W, ∃ (U : X.left.Opens) (hU : IsAffineOpen U) (r : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r)) (hUW : U ≤ W), x ∈ U ∧
        ∀ l, operatorSMul M ((differentialFrameOn X hU c).op l) (restrictDSection M hUW s) =
          ∑ i, functionSMul M (((differentialFrameOn X hU c).op l).1 ⟨U, le_rfl⟩
            (restrictSections X hUW (f i))) (restrictDSection M hUW (s' i))) :
    RepresentsDerivative M W s f s' := by
  intro T hT v hv
  refine dSections_ext_nhds fun x hx => ?_
  obtain ⟨U, hU, r, c, hUW, hxU, hl⟩ := h x (hT hx)
  refine ⟨T ⊓ U, inf_le_left, ⟨hx, hxU⟩, ?_⟩
  let R := (differentialOperatorSheaf X).obj.obj (op (T ⊓ U))
  let : Module Γ(X.left, T ⊓ U) (DSections M (T ⊓ U)) :=
    Module.compHom (R := R) _ (mulOn X (T ⊓ U))
  have hU' : T ⊓ U ≤ U := inf_le_right
  have hT' : T ⊓ U ≤ T := inf_le_left
  have hv' := vectorField_eq_sum hU c hU' (hv.restrict hT')
  let g (l : Fin r) : Γ(X.left, T ⊓ U) := (restrictOperators X hT' v).1 ⟨T ⊓ U, le_rfl⟩
    (restrictSections X hU' (c.coord l))
  let w (l : Fin r) : differentialOperatorsOn X (T ⊓ U) :=
    restrictOperators X hU' ((differentialFrameOn X hU c).op l)
  let f' (i : Fin n) : Γ(X.left, T ⊓ U) := restrictSections X (hT'.trans hT) (f i)
  let t (i : Fin n) : DSections M (T ⊓ U) := restrictDSection M (hT'.trans hT) (s' i)
  have h₁ (l : Fin r) : operatorSMul M (w l) (restrictDSection M (hT'.trans hT) s) =
      ∑ i, (w l).1 ⟨T ⊓ U, le_rfl⟩ (f' i) • t i := by
    have := congrArg (restrictDSection M hU') (hl l)
    rw [restrictDSection_operatorSMul, restrictDSection_restrictDSection, map_sum] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [restrictDSection_mulOn, restrictDSection_restrictDSection,
      ((differentialFrameOn X hU c).op l).2.1 ⟨U, le_rfl⟩ ⟨T ⊓ U, hU'⟩ hU',
      restrictSections_restrictSections]
    rfl
  have h₂ : operatorSMul M (restrictOperators X hT' v) (restrictDSection M (hT'.trans hT) s) =
      ∑ l, g l • operatorSMul M (w l) (restrictDSection M (hT'.trans hT) s) := by
    refine (congrArg (fun Q => operatorSMul M Q (restrictDSection M (hT'.trans hT) s)) hv').trans ?_
    exact (Finset.sum_smul (R := R) (M := DSections M (T ⊓ U))).trans
      (Finset.sum_congr rfl fun l _ => mul_smul (α := R) (β := DSections M (T ⊓ U)) _ _ _)
  have h₃ (i : Fin n) : (restrictOperators X hT' v).1 ⟨T ⊓ U, le_rfl⟩ (f' i) =
      ∑ l, g l * (w l).1 ⟨T ⊓ U, le_rfl⟩ (f' i) := by
    refine (congrArg (fun Q : differentialOperatorsOn X (T ⊓ U) => Q.1 ⟨T ⊓ U, le_rfl⟩ (f' i))
      hv').trans ?_
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun l _ => congrArg (· * _) (restrictSections_self X _ _)
  rw [restrictDSection_operatorSMul, restrictDSection_restrictDSection, h₂, map_sum]
  simp only [h₁, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, ← h₃, restrictDSection_mulOn, restrictDSection_restrictDSection,
    v.2.1 ⟨T, le_rfl⟩ ⟨T ⊓ U, hT'⟩ hT', restrictSections_restrictSections]
  rfl

end Frame

section Chart

variable [Smooth X.hom] [Smooth Y.hom]

omit [Smooth X.hom] in
/-- The extension of a vector field kills the functions of the other factor. -/
theorem extendOperator_apply_of_isVectorField {V : Y.left.Opens} {T : Z.left.Opens}
    (hT : T ≤ q.left ⁻¹ᵁ V) {v : differentialOperatorsOn Y V} (hv : IsVectorField v)
    {A : X.left.Opens} (hA : T ≤ p.left ⁻¹ᵁ A) (a : Γ(X.left, A)) :
    (extendOperator H hT v).1 ⟨T, le_rfl⟩ (pullbackSections p hA a) = 0 := by
  have h := (isFactorOperator_extendOperator H hT v).apply_mul le_rfl hA a 1
  have h₁ := (isVectorField_factorOperatorsOn H hv).restrict hT ⟨T, le_rfl⟩ 1 1
  change (extendOperator H hT v).1 ⟨T, le_rfl⟩ (1 * 1) = 1 * (extendOperator H hT v).1 _ 1 +
    1 * (extendOperator H hT v).1 _ 1 at h₁
  generalize extendOperator H hT v = R at h h₁ ⊢
  rw [mul_one, one_mul, left_eq_add] at h₁
  rwa [mul_one, h₁, mul_zero] at h

variable {A : X.left.Opens} {B : Y.left.Opens} (hA : IsAffineOpen A) (hB : IsAffineOpen B)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
include H hA hB in
/-- Operators on a product of affine opens agree if they do on the products of functions of the
factors. -/
theorem operators_eq_of_eq_on_products
    {P Q : differentialOperatorsOn Z (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B)}
    (h : ∀ a b, P.1 ⟨_, le_rfl⟩ (pullbackSections p inf_le_left a *
        pullbackSections q inf_le_right b) =
      Q.1 ⟨_, le_rfl⟩ (pullbackSections p inf_le_left a * pullbackSections q inf_le_right b)) :
    P = Q := by
  let := pullAlgebra p (inf_le_left : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _)
  let := pullAlgebra q (inf_le_right : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _)
  have := pullAlgebra_isScalarTower p (inf_le_left : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _)
  have := pullAlgebra_isScalarTower q (inf_le_right : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _)
  have key (c : Γ(Z.left, p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B)) : ∀ a : Γ(X.left, A),
      P.1 ⟨_, le_rfl⟩ (pullbackSections p inf_le_left a * c) =
        Q.1 ⟨_, le_rfl⟩ (pullbackSections p inf_le_left a * c) := by
    induction c using (isPushout_prod_sections H hA hB).out.inductionOn with
    | zero => intro a; rw [mul_zero, map_zero, map_zero]
    | tmul b => exact fun a => h a b
    | smul a' c hc =>
      intro a
      have e : pullbackSections p inf_le_left a * a' • c =
          pullbackSections p inf_le_left (a * a') * c := by
        rw [Algebra.smul_def, map_mul, mul_assoc]
        rfl
      rw [e, hc]
    | add c c' hc hc' => intro a; rw [mul_add, map_add, map_add, hc, hc']
  refine differentialOperatorsOn_ext (isAffineOpen_prodOpen H hA hB) (LinearMap.ext fun c => ?_)
  simpa using key c 1

variable {r s : ℕ} (c : CoordinateSystem k Γ(X.left, A) (Fin r))
  (e : CoordinateSystem k Γ(Y.left, B) (Fin s))

/-- A coordinate derivation of the first factor on the product. -/
theorem op_castAdd_prodCoordinates (i : Fin r) :
    (differentialFrameOn Z (isAffineOpen_prodOpen H hA hB) (prodCoordinates H hA hB c e)).op
        (Fin.castAdd s i) =
      extendOperator H.flip inf_le_left ((differentialFrameOn X hA c).op i) := by
  classical
  refine (eq_op_of_apply_coord _ _ ((isVectorField_factorOperatorsOn H.flip
    (isVectorField_op hA c i)).restrict inf_le_left) _ fun j => ?_).symm
  rw [prodCoordinates_coord]
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    refine ((isFactorOperator_extendOperator H.flip inf_le_left _).apply_pullback le_rfl le_rfl
      inf_le_left _).trans ?_
    rw [differentialFrameOn_op_apply, CoordinateSystem.deriv_coord,
      apply_ite (pullbackSections p _), map_one, map_zero]
    exact if_congr (eq_comm.trans (Fin.castAdd_inj).symm) rfl rfl
  | right j =>
    rw [Fin.append_right, if_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]
    exact extendOperator_apply_of_isVectorField H.flip inf_le_left (isVectorField_op hA c i)
      inf_le_right _

omit [Smooth X.hom] in
/-- A coordinate derivation of the second factor on the product. -/
theorem op_natAdd_prodCoordinates (i : Fin s) :
    (differentialFrameOn Z (isAffineOpen_prodOpen H hA hB) (prodCoordinates H hA hB c e)).op
        (Fin.natAdd r i) =
      extendOperator H inf_le_right ((differentialFrameOn Y hB e).op i) := by
  classical
  refine (eq_op_of_apply_coord _ _ ((isVectorField_factorOperatorsOn H
    (isVectorField_op hB e i)).restrict inf_le_right) _ fun j => ?_).symm
  rw [prodCoordinates_coord]
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left, if_neg fun h => absurd (congrArg Fin.val h) (by simp; omega)]
    exact extendOperator_apply_of_isVectorField H inf_le_right (isVectorField_op hB e i)
      inf_le_left _
  | right j =>
    rw [Fin.append_right]
    refine ((isFactorOperator_extendOperator H inf_le_right _).apply_pullback le_rfl le_rfl
      inf_le_right _).trans ?_
    rw [differentialFrameOn_op_apply, CoordinateSystem.deriv_coord,
      apply_ite (pullbackSections q _), map_one, map_zero]
    exact if_congr (eq_comm.trans (Fin.natAdd_inj r).symm) rfl rfl

/-- Over a product of opens an expression of a covariant derivative can be checked on the vector
fields of the factors. -/
theorem representsDerivative_of_factors {n : ℕ}
    {t : DSections E (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B)}
    {f : Fin n → Γ(Z.left, p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B)}
    {t' : Fin n → DSections E (p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B)}
    (h : ∀ {A' : X.left.Opens} {B' : Y.left.Opens} (hA : A' ≤ A) (hB : B' ≤ B),
      IsAffineOpen A' → IsAffineOpen B' →
        ∀ v : differentialOperatorsOn Z (p.left ⁻¹ᵁ A' ⊓ q.left ⁻¹ᵁ B'),
          ((∃ u, IsVectorField u ∧ v = extendOperator H.flip inf_le_left u) ∨
            ∃ w, IsVectorField w ∧ v = extendOperator H inf_le_right w) →
          operatorSMul E v (restrictDSection E
              (inf_le_inf (p.left.preimage_mono hA) (q.left.preimage_mono hB)) t) =
            ∑ i, functionSMul E (v.1 ⟨_, le_rfl⟩ (restrictSections Z
                (inf_le_inf (p.left.preimage_mono hA) (q.left.preimage_mono hB)) (f i)))
              (restrictDSection E
                (inf_le_inf (p.left.preimage_mono hA) (q.left.preimage_mono hB)) (t' i))) :
    RepresentsDerivative E _ t f t' := by
  refine representsDerivative_of_coordinates fun z hz => ?_
  obtain ⟨A', hzA, hA'A, hA', _, ⟨c⟩⟩ :=
    exists_coordinateSystem_le (Y := X) (V := A) (y := p.left z) hz.1
  obtain ⟨B', hzB, hB'B, hB', _, ⟨e⟩⟩ :=
    exists_coordinateSystem_le (Y := Y) (V := B) (y := q.left z) hz.2
  refine ⟨_, isAffineOpen_prodOpen H hA' hB', _, prodCoordinates H hA' hB' c e,
    inf_le_inf (p.left.preimage_mono hA'A) (q.left.preimage_mono hB'B), ⟨hzA, hzB⟩, fun l =>
      h hA'A hB'B hA' hB' _ ?_⟩
  induction l using Fin.addCases with
  | left i => exact .inl ⟨_, isVectorField_op hA' c i, op_castAdd_prodCoordinates H hA' hB' c e i⟩
  | right i => exact .inr ⟨_, isVectorField_op hB' e i, op_natAdd_prodCoordinates H hA' hB' c e i⟩

include hA hB in
/-- **The operators of the factors commute.** -/
theorem commute_extendOperator (P : differentialOperatorsOn X A) (Q : differentialOperatorsOn Y B) :
    extendOperator H.flip (inf_le_left : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _) P *
        extendOperator H inf_le_right Q =
      extendOperator H inf_le_right Q * extendOperator H.flip inf_le_left P := by
  refine operators_eq_of_eq_on_products H hA hB fun a b => ?_
  have hP := isFactorOperator_extendOperator H.flip
    (inf_le_left : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _) P
  have hQ := isFactorOperator_extendOperator H
    (inf_le_right : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _) Q
  generalize extendOperator H.flip (inf_le_left : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _) P = P' at hP ⊢
  generalize extendOperator H (inf_le_right : p.left ⁻¹ᵁ A ⊓ q.left ⁻¹ᵁ B ≤ _) Q = Q' at hQ ⊢
  change P'.1 ⟨_, le_rfl⟩ (Q'.1 ⟨_, le_rfl⟩ _) = Q'.1 ⟨_, le_rfl⟩ (P'.1 ⟨_, le_rfl⟩ _)
  rw [hQ.apply_mul le_rfl inf_le_left, hQ.apply_pullback le_rfl le_rfl inf_le_right,
    mul_comm, hP.apply_mul le_rfl inf_le_right, hP.apply_pullback le_rfl le_rfl inf_le_left,
    mul_comm (pullbackSections p _ a), hP.apply_mul le_rfl inf_le_right,
    hP.apply_pullback le_rfl le_rfl inf_le_left, mul_comm, mul_comm (pullbackSections q _ b),
    hQ.apply_mul le_rfl inf_le_left, hQ.apply_pullback le_rfl le_rfl inf_le_right]

end Chart

end SatakeTheory

end
