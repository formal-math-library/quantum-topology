/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TraceDual
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The trace of a spherical category has duality data

In a spherical category every object `X'` isomorphic to the right dual `Xᘁ` of an object `X`
carries duality data compatible with the trace, `StateSum.traceDualOfIso`: the exact pairing of
`X` with `Xᘁ` and the exact pairing of `Xᘁ` with `X` given by the pivotal structure, both
transported along the isomorphism.  The trace of a partial trace is the trace: the left trace is
compatible with left partial traces, the right trace with right partial traces, the two traces
agree by sphericity, and a partial trace does not depend on the two-sided dual that closes the
loop, as long as the dual is compatible with the pivotal structure.

## Main definitions

* `StateSum.TraceDual.ofExactPairing`: duality data from a two-sided dual whose partial traces
  have the trace of the morphism as their trace.
* `StateSum.traceDualOfIso`: duality data for the trace of a spherical category.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace StateSum

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

/-- Duality data compatible with a family `tr` of linear forms on endomorphisms, from a two-sided
dual `A'` of `A` such that the form of each of the four partial traces over `A` or `A'` is the
form of the morphism. -/
def TraceDual.ofExactPairing (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) (A A' : C) [ExactPairing A A']
    [ExactPairing A' A]
    (hr : ∀ (X : C) (g : X ⊗ A ⟶ X ⊗ A), tr X (Pivotal.rightPartialTrace A A' g) = tr (X ⊗ A) g)
    (hr' : ∀ (X : C) (g : X ⊗ A' ⟶ X ⊗ A'),
      tr X (Pivotal.rightPartialTrace A' A g) = tr (X ⊗ A') g)
    (hl : ∀ (X : C) (g : A ⊗ X ⟶ A ⊗ X), tr X (Pivotal.leftPartialTrace A A' g) = tr (A ⊗ X) g)
    (hl' : ∀ (X : C) (g : A' ⊗ X ⟶ A' ⊗ X),
      tr X (Pivotal.leftPartialTrace A' A g) = tr (A' ⊗ X) g) :
    TraceDual tr A A' where
  η := η_ A A'
  ε := ε_ A A'
  η' := η_ A' A
  ε' := ε_ A' A
  zig := ExactPairing.coevaluation_evaluation A A'
  zag := ExactPairing.evaluation_coevaluation A A'
  zig' := ExactPairing.coevaluation_evaluation A' A
  zag' := ExactPairing.evaluation_coevaluation A' A
  trace_right := hr
  trace_right' := hr'
  trace_left := hl
  trace_left' := hl'

end General

end StateSum

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

section Compatible

variable {A A' : C} [ExactPairing A A'] [ExactPairing A' A]

/-- The right trace of the right partial trace over `A`, closed with a two-sided dual of `A`
that is compatible with the pivotal structure, is the right trace. -/
theorem rightTrace_rightPartialTrace_of_matesAgree
    (h : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A)) {Y : C} (g : Y ⊗ A ⟶ Y ⊗ A) :
    rightTrace (Pivotal.rightPartialTrace A A' g) = rightTrace g := by
  rw [rightTrace_tensor g, Pivotal.rightPartialTrace_eq_of_matesAgree A A' (Aᘁ : C) h]

/-- The left trace of the left partial trace over `A`, closed with a two-sided dual of `A` that
is compatible with the pivotal structure, is the left trace. -/
theorem leftTrace_leftPartialTrace_of_matesAgree
    (h : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A)) {Y : C} (g : A ⊗ Y ⟶ A ⊗ Y) :
    leftTrace (Pivotal.leftPartialTrace A A' g) = leftTrace g := by
  rw [leftTrace_tensor g, Pivotal.leftPartialTrace_eq_of_matesAgree A A' (Aᘁ : C) h]

/-- In a spherical category the left trace of the right partial trace over `A`, closed with a
two-sided dual of `A` that is compatible with the pivotal structure, is the left trace. -/
theorem leftTrace_rightPartialTrace_of_matesAgree [IsSpherical C]
    (h : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A)) {Y : C} (g : Y ⊗ A ⟶ Y ⊗ A) :
    leftTrace (Pivotal.rightPartialTrace A A' g) = leftTrace g := by
  rw [IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
    rightTrace_rightPartialTrace_of_matesAgree h]

/-- A two-sided dual `A'` of `A` whose two coevaluations are those of the right dual `Aᘁ`,
transported along an isomorphism `A' ≅ Aᘁ`, is compatible with the pivotal structure. -/
theorem matesAgree_id_of_iso (φ : A' ≅ (Aᘁ : C)) (h₁ : η_ A A' = η_ A (Aᘁ : C) ≫ A ◁ φ.inv)
    (h₂ : η_ A' A = η_ (Aᘁ : C) A ≫ φ.inv ▷ A) :
    Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A) := by
  dsimp only [Pivotal.MatesAgree]
  rw [← CenterInduction.eq_rightMate_of_coevaluation A A' A (Aᘁ : C) (𝟙 A) φ.inv
      (by rw [h₁]; simp),
    ← CenterInduction.eq_leftMate_of_coevaluation A A' A (Aᘁ : C) (𝟙 A) φ.inv
      (by rw [h₂]; simp)]

/-- If the two coevaluations of a two-sided dual `A'` of `A` are those of the right dual `Aᘁ`,
transported along an isomorphism `A' ≅ Aᘁ`, then `A`, as a two-sided dual of `A'`, is compatible
with the pivotal structure. -/
theorem matesAgree_id_of_iso_symm (φ : A' ≅ (Aᘁ : C))
    (h₁ : η_ A A' = η_ A (Aᘁ : C) ≫ A ◁ φ.inv) (h₂ : η_ A' A = η_ (Aᘁ : C) A ≫ φ.inv ▷ A) :
    Pivotal.MatesAgree A' A A' (A'ᘁ : C) (𝟙 A') := by
  have s1 : Pivotal.MatesAgree A' A (Aᘁ : C) A φ.hom := by
    dsimp only [Pivotal.MatesAgree]
    rw [← CenterInduction.eq_rightMate_of_coevaluation A' A (Aᘁ : C) A φ.hom (𝟙 A)
        (by rw [h₂]; simp),
      ← CenterInduction.eq_leftMate_of_coevaluation A' A (Aᘁ : C) A φ.hom (𝟙 A)
        (by rw [h₁]; simp)]
  have s2 := CenterInduction.matesAgree_comp s1
    (CenterInduction.matesAgree_comp (matesAgree_id_rightDual A) (matesAgree φ.inv))
  rwa [Category.id_comp, Iso.hom_inv_id] at s2

end Compatible

end PivotalCategoryB

end CategoryTheory

namespace StateSum

open PivotalCategoryB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Endomorphisms with the same left trace have the same trace form. -/
theorem scalarTraceForm_congr {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y} (h : leftTrace f = leftTrace g) :
    scalarTraceForm k X f = scalarTraceForm k Y g := by
  unfold scalarTraceForm
  split_ifs
  · change scalarTrace k f = scalarTrace k g
    rw [scalarTrace, scalarTrace, h]
  · rfl

variable [IsSpherical C] {X X' : C} (φ : X' ≅ (Xᘁ : C))

/-- Duality data for the trace of a spherical category, for an object `X` and an object `X'`
isomorphic to the right dual of `X`: the exact pairing of `X` with its right dual and the exact
pairing of the right dual with `X` given by the pivotal structure, both transported along the
isomorphism. -/
noncomputable def traceDualOfIso : TraceDual (scalarTraceForm k) X X' :=
  letI : ExactPairing X X' := exactPairingCongrRight φ
  letI : ExactPairing X' X :=
    @exactPairingCongrLeft C _ _ X' (Xᘁ : C) X (leftDualPairing X) φ
  TraceDual.ofExactPairing (scalarTraceForm k) X X'
    (fun _ g => scalarTraceForm_congr k
      (leftTrace_rightPartialTrace_of_matesAgree (matesAgree_id_of_iso φ rfl rfl) g))
    (fun _ g => scalarTraceForm_congr k
      (leftTrace_rightPartialTrace_of_matesAgree (matesAgree_id_of_iso_symm φ rfl rfl) g))
    (fun _ g => scalarTraceForm_congr k
      (leftTrace_leftPartialTrace_of_matesAgree (matesAgree_id_of_iso φ rfl rfl) g))
    (fun _ g => scalarTraceForm_congr k
      (leftTrace_leftPartialTrace_of_matesAgree (matesAgree_id_of_iso_symm φ rfl rfl) g))

@[simp]
theorem traceDualOfIso_η : (traceDualOfIso k φ).η = η_ X (Xᘁ : C) ≫ X ◁ φ.inv :=
  rfl

@[simp]
theorem traceDualOfIso_ε : (traceDualOfIso k φ).ε = φ.hom ▷ X ≫ ε_ X (Xᘁ : C) :=
  rfl

@[simp]
theorem traceDualOfIso_η' :
    (traceDualOfIso k φ).η' =
      (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv) ≫ φ.inv ▷ X :=
  rfl

@[simp]
theorem traceDualOfIso_ε' :
    (traceDualOfIso k φ).ε' =
      X ◁ φ.hom ≫ (pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  rfl

end StateSum
