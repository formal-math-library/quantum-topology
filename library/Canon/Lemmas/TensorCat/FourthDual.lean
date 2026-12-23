/-
Quantum traces of morphisms to the double dual, and natural isomorphisms with the fourth dual.
-/
import Canon.TensorCat.Pivotal
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.RibbonOfSpherical

/-!
# Quantum traces and isomorphisms with the fourth dual

Let `C` be a monoidal category with right duals. A morphism `f : X ⟶ Xᘁᘁ` has a quantum trace
`TensorCat.quantumTraceB f`, the loop `𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙`; a morphism `h : Xᘁᘁ ⟶ X` has
the loop `𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙`, which is the quantum trace of `hᘁ`. Both are cyclic:

* `TensorCat.quantumTrace_comp`, `TensorCat.coevaluation_whiskerLeft_comp_evaluation`,
  `TensorCat.quantumTrace_eq_of_iso_comp_eq`.

Let `C` be a fusion category over an algebraically closed field and `g` a natural family of
isomorphisms `X ≅ Xᘁᘁᘁᘁ` whose component at a simple object `X` is `a ≫ aᘁᘁ` for every
isomorphism `a : X ≅ Xᘁᘁ` with equal quantum traces of `a` and of the dual of `a⁻¹`. Such
isomorphisms `a` exist (`TensorCat.exists_iso_quantumTrace_eq`), any two of them have the same
composite `a ≫ aᘁᘁ` (`TensorCat.comp_rightAdjointMate_eq_of_quantumTrace_eq`), and:

* `TensorCat.loop_eq_quantumTrace`: the loop of `fᘁᘁ ≫ g⁻¹` is the quantum trace of `f`, for
  every `f : V ⟶ Vᘁᘁ`;
* `TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`: if `ψ ≫ ψᘁᘁ = g`, the quantum traces of `ψ`
  and of the dual of `ψ⁻¹` agree;
* `TensorCat.comp_rightAdjointMate_eq_id`, `TensorCat.mate_inv_comp_eq`: `g` at a dual object
  is the inverse of the dual of `g`, and `ψ ≫ ψᘁᘁ = g` passes to the dual of `ψ⁻¹`;
* `TensorCat.hom_eq_of_natural_of_simple`: such a family `g` is unique;
* `TensorCat.eq_or_eq_neg_of_comp_eq`: on a simple object the solutions of `ψ ≫ ψᘁᘁ = g`
  differ by a sign.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Trace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The quantum trace of the dual of a morphism `h : Xᘁᘁ ⟶ X` is the loop
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙`. -/
theorem quantumTrace_mate_eq_loop {X : C} (h : ((Xᘁ : C)ᘁ : C) ⟶ X) :
    quantumTraceB (hᘁ) = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ h ≫ ε_ X (Xᘁ : C) := by
  unfold quantumTraceB
  rw [rightAdjointMate_comp_evaluation]

/-- Cyclicity of the quantum trace: a morphism `u : X ⟶ Y` passes from the front to the back
as its double dual. -/
theorem quantumTrace_comp {X Y : C} (u : X ⟶ Y) (f : Y ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB (u ≫ f) = quantumTraceB (f ≫ (uᘁ)ᘁ) := by
  unfold quantumTraceB
  calc η_ X (Xᘁ : C) ≫ (u ≫ f) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
      = (η_ X (Xᘁ : C) ≫ u ▷ (Xᘁ : C)) ≫ f ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [comp_whiskerRight, Category.assoc, Category.assoc]
    _ = (η_ Y (Yᘁ : C) ≫ Y ◁ (uᘁ)) ≫ f ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
        rw [coevaluation_comp_rightAdjointMate]
    _ = η_ Y (Yᘁ : C) ≫ f ▷ (Yᘁ : C) ≫
          (((Xᘁ : C)ᘁ : C) ◁ (uᘁ) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) := by
        rw [Category.assoc, whisker_exchange_assoc]
    _ = η_ Y (Yᘁ : C) ≫ f ▷ (Yᘁ : C) ≫
          (((uᘁ)ᘁ) ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = η_ Y (Yᘁ : C) ≫ (f ≫ (uᘁ)ᘁ) ▷ (Yᘁ : C) ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := by
        rw [comp_whiskerRight, Category.assoc]

/-- Cyclicity of the loop `𝟙 ⟶ Aᘁ ⊗ Aᘁᘁ ⟶ Aᘁ ⊗ A ⟶ 𝟙`: a morphism `u : A ⟶ B` passes from
the back to the front as its double dual. -/
theorem coevaluation_whiskerLeft_comp_evaluation {A B : C} (u : A ⟶ B)
    (m : ((Bᘁ : C)ᘁ : C) ⟶ A) :
    η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ ((uᘁ)ᘁ ≫ m) ≫ ε_ A (Aᘁ : C) =
      η_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) ≫ (Bᘁ : C) ◁ (m ≫ u) ≫ ε_ B (Bᘁ : C) := by
  calc η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ ((uᘁ)ᘁ ≫ m) ≫ ε_ A (Aᘁ : C)
      = (η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ≫ (Aᘁ : C) ◁ ((uᘁ)ᘁ)) ≫ (Aᘁ : C) ◁ m ≫ ε_ A (Aᘁ : C) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
    _ = (η_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) ≫ (uᘁ) ▷ ((Bᘁ : C)ᘁ : C)) ≫ (Aᘁ : C) ◁ m ≫
          ε_ A (Aᘁ : C) := by
        rw [coevaluation_comp_rightAdjointMate]
    _ = η_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) ≫ (Bᘁ : C) ◁ m ≫ ((uᘁ) ▷ A ≫ ε_ A (Aᘁ : C)) := by
        rw [Category.assoc, ← whisker_exchange_assoc]
    _ = η_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) ≫ (Bᘁ : C) ◁ m ≫ ((Bᘁ : C) ◁ u ≫ ε_ B (Bᘁ : C)) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = η_ (Bᘁ : C) ((Bᘁ : C)ᘁ : C) ≫ (Bᘁ : C) ◁ (m ≫ u) ≫ ε_ B (Bᘁ : C) := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The quantum trace of a morphism `f : X ⟶ Xᘁᘁ` equals that of its double dual. -/
theorem quantumTrace_rightAdjointMate_rightAdjointMate {X : C} (f : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB ((fᘁ)ᘁ) = quantumTraceB f := by
  rw [quantumTrace_mate_eq_loop, coevaluation_comp_rightAdjointMate_assoc]
  rfl

/-- Two morphisms `ψ : X ⟶ Xᘁᘁ` and `φ : Y ⟶ Yᘁᘁ` that correspond under an isomorphism
`e : X ≅ Y`, in that `e ≫ φ = ψ ≫ eᘁᘁ`, have the same quantum trace. -/
theorem quantumTrace_eq_of_iso_comp_eq {X Y : C} (e : X ≅ Y) (ψ : X ⟶ ((Xᘁ : C)ᘁ : C))
    (φ : Y ⟶ ((Yᘁ : C)ᘁ : C)) (h : e.hom ≫ φ = ψ ≫ (e.homᘁ)ᘁ) :
    quantumTraceB ψ = quantumTraceB φ := by
  have h1 : φ = e.inv ≫ ψ ≫ (e.homᘁ)ᘁ := by rw [← h, e.inv_hom_id_assoc]
  rw [h1, quantumTrace_comp, Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    e.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]

end Trace

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

open PivotalCategoryB in
/-- In a pivotal category the comparison of double duals is natural in both objects. -/
theorem doubleDualTensorHom_naturality {A B E F : C} (u : A ⟶ E) (v : B ⟶ F) :
    ((u ⊗ₘ v)ᘁ)ᘁ ≫ doubleDualTensorHom E F =
      doubleDualTensorHom A B ≫ ((uᘁ)ᘁ ⊗ₘ (vᘁ)ᘁ) := by
  rw [← cancel_epi (pivotalIso (A ⊗ B)).hom, ← Category.assoc, ← pivotalIso_naturality,
    Category.assoc, pivotalIso_tensor, ← Category.assoc, pivotalIso_tensor,
    MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    pivotalIso_naturality, pivotalIso_naturality]

end Pivotal

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- Taking dual morphisms commutes with scalar multiplication. -/
theorem rightAdjointMate_smul {X Y : C} (c : k) (f : X ⟶ Y) :
    rightAdjointMate (c • f) = c • rightAdjointMate f := by
  simp [rightAdjointMate, Linear.smul_comp, Linear.comp_smul]

/-- The quantum trace is linear. -/
theorem quantumTrace_const_smul {X : C} (c : k) (f : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB (c • f) = c • quantumTraceB f := by
  simp [quantumTraceB, Linear.smul_comp, Linear.comp_smul]

omit [Linear k C] [MonoidalLinear k C] in
/-- The quantum trace is additive over finite sums. -/
theorem quantumTrace_sum {X : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ ((Xᘁ : C)ᘁ : C))) :
    quantumTraceB (∑ j ∈ s, f j) = ∑ j ∈ s, quantumTraceB (f j) := by
  simp [quantumTraceB, Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight]

end Linear

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

include k in
/-- In a fusion category over an algebraically closed field, a simple object `X` has an
isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of its inverse. -/
theorem exists_iso_quantumTrace_eq (X : C) [Simple X] :
    ∃ a : X ≅ ((Xᘁ : C)ᘁ : C), quantumTraceB a.hom = quantumTraceB (a.invᘁ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  have hunit := IsTensor.unit_end (k := k) (C := C)
  have hne := endScalar_quantumTrace_mul_ne_zero k ψ
  set p := endScalar k (quantumTraceB ψ.hom) with hp
  set q := endScalar k (quantumTraceB (ψ.invᘁ)) with hq
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hne
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (q / p)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact div_ne_zero hq0 hp0 hc
  refine ⟨⟨c • ψ.hom, c⁻¹ • ψ.inv, ?_, ?_⟩, ?_⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      ψ.hom_inv_id]
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
      ψ.inv_hom_id]
  · change quantumTraceB (c • ψ.hom) = quantumTraceB ((c⁻¹ • ψ.inv)ᘁ)
    rw [rightAdjointMate_smul, quantumTrace_const_smul, quantumTrace_const_smul,
      ← endScalar_smul_id_eq hunit (quantumTraceB ψ.hom),
      ← endScalar_smul_id_eq hunit (quantumTraceB (ψ.invᘁ)), ← hp, ← hq, smul_smul, smul_smul]
    congr 1
    field_simp
    rw [div_eq_iff hp0] at hc
    rw [hc]
    ring

include k in
/-- In a fusion category over an algebraically closed field, the quantum trace of an
isomorphism of a simple object with its double dual is not zero. -/
theorem quantumTrace_hom_ne_zero {X : C} [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB a.hom ≠ 0 := by
  intro h
  have := endScalar_quantumTrace_mul_ne_zero k a
  rw [h, endScalar_zero, zero_mul] at this
  exact this rfl

include k in
/-- In a fusion category over an algebraically closed field, two isomorphisms `a`, `a'` of a
simple object `X` with its double dual, each with equal quantum traces of itself and of the
dual of its inverse, have the same composite `a ≫ aᘁᘁ`. -/
theorem comp_rightAdjointMate_eq_of_quantumTrace_eq {X : C} [Simple X]
    (a a' : X ≅ ((Xᘁ : C)ᘁ : C)) (ha : quantumTraceB a.hom = quantumTraceB (a.invᘁ))
    (ha' : quantumTraceB a'.hom = quantumTraceB (a'.invᘁ)) :
    a'.hom ≫ (a'.homᘁ)ᘁ = a.hom ≫ (a.homᘁ)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X)
    (a'.hom ≫ a.inv)
  have hf : a'.hom = c • a.hom := by
    rw [← Category.comp_id a'.hom, ← a.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hf
    exact id_nonzero X (by rw [← a'.hom_inv_id, hf, Limits.zero_comp])
  have hinv : a'.inv = c⁻¹ • a.inv := by
    rw [← cancel_epi a'.hom, a'.hom_inv_id, hf, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hc0, one_smul, a.hom_inv_id]
  have h1 : c • quantumTraceB a.hom = c⁻¹ • quantumTraceB a.hom := by
    have h := ha'
    rw [hf, hinv, rightAdjointMate_smul, quantumTrace_const_smul, quantumTrace_const_smul, ← ha] at h
    exact h
  have h2 : c * c = 1 := by
    have h3 : (c - c⁻¹) • quantumTraceB a.hom = 0 := by rw [sub_smul, h1, sub_self]
    have h4 : c - c⁻¹ = 0 :=
      (smul_eq_zero.mp h3).resolve_right (quantumTrace_hom_ne_zero k a)
    field_simp at h4
    linear_combination h4
  rw [hf, rightAdjointMate_smul, rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul, h2, one_smul]

variable {g : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}

include k in
/-- Let `g` be a family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a fusion category over an algebraically
closed field whose component at a simple object `X` is `a ≫ aᘁᘁ` for every isomorphism
`a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of its inverse. Then for a simple
object `X` and a morphism `f : X ⟶ Xᘁᘁ`, the loop of `fᘁᘁ ≫ g⁻¹ : Xᘁᘁ ⟶ X` is the quantum
trace of `f`. -/
theorem loop_eq_quantumTrace_of_simple
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (X : C) [Simple X] (f : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((fᘁ)ᘁ ≫ (g X).inv) ≫ ε_ X (Xᘁ : C) =
      quantumTraceB f := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨a, ha⟩ := exists_iso_quantumTrace_eq k X
  have hg := hsimple X a ha
  have hinv : (a.homᘁ)ᘁ ≫ (g X).inv = a.inv := by
    rw [← cancel_epi a.hom, ← Category.assoc, ← hg, Iso.hom_inv_id, Iso.hom_inv_id]
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) (f ≫ a.inv)
  have hf : f = c • a.hom := by
    rw [← Category.comp_id f, ← a.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  rw [hf, rightAdjointMate_smul, rightAdjointMate_smul, Linear.smul_comp, hinv,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    quantumTrace_const_smul, ha, quantumTrace_mate_eq_loop]

include k in
/-- Let `g` be a natural family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a fusion category over an
algebraically closed field whose component at a simple object `X` is `a ≫ aᘁᘁ` for every
isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of its inverse. Then for
every object `V` and every morphism `f : V ⟶ Vᘁᘁ`, the loop of `fᘁᘁ ≫ g⁻¹ : Vᘁᘁ ⟶ V` is the
quantum trace of `f`. -/
theorem loop_eq_quantumTrace
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (V : C) (f : V ⟶ ((Vᘁ : C)ᘁ : C)) :
    η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ ((fᘁ)ᘁ ≫ (g V).inv) ≫ ε_ V (Vᘁ : C) =
      quantumTraceB f := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  have hginv : ∀ j, (g V).inv ≫ D.π j = (((((D.π j)ᘁ)ᘁ)ᘁ)ᘁ) ≫ (g (D.idx j).out).inv := by
    intro j
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have key : ∀ j,
      η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (((fᘁ)ᘁ ≫ (g V).inv) ≫ D.π j ≫ D.ι j) ≫
          ε_ V (Vᘁ : C) = quantumTraceB (D.π j ≫ D.ι j ≫ f) := by
    intro j
    rw [quantumTrace_comp, ← loop_eq_quantumTrace_of_simple k hsimple (D.idx j).out,
      ← Category.assoc ((fᘁ)ᘁ ≫ (g V).inv), ← coevaluation_whiskerLeft_comp_evaluation]
    congr 3
    simp only [comp_rightAdjointMate, Category.assoc, hginv]
  calc η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ ((fᘁ)ᘁ ≫ (g V).inv) ≫ ε_ V (Vᘁ : C)
      = ∑ j, η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
          (Vᘁ : C) ◁ ((rightAdjointMate (rightAdjointMate f) ≫ (g V).inv) ≫ D.π j ≫ D.ι j) ≫
            ε_ V (Vᘁ : C) := by
        conv_lhs => rw [← Category.comp_id ((fᘁ)ᘁ ≫ (g V).inv), ← D.total]
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum]
    _ = ∑ j, quantumTraceB (D.π j ≫ D.ι j ≫ f) := Finset.sum_congr rfl fun j _ => key j
    _ = quantumTraceB f := by
        rw [← quantumTrace_sum, D.total_comp f]

include k in
/-- **Sphericity.** Let `g` be a natural family of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a fusion
category over an algebraically closed field whose component at a simple object `X` is
`a ≫ aᘁᘁ` for every isomorphism `a : X ≅ Xᘁᘁ` whose quantum trace equals that of the dual of
its inverse. If `ψ : V ≅ Vᘁᘁ` satisfies `ψ ≫ ψᘁᘁ = g`, the quantum trace of the dual of `ψ⁻¹`
equals the quantum trace of `ψ`. -/
theorem quantumTrace_mate_inv_eq_of_comp_eq
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom) :
    quantumTraceB (ψ.invᘁ) = quantumTraceB ψ.hom := by
  have hinv : ψ.inv = (ψ.homᘁ)ᘁ ≫ (g V).inv := by
    rw [← cancel_epi ψ.hom, ← Category.assoc, hψ, Iso.hom_inv_id, Iso.hom_inv_id]
  rw [quantumTrace_mate_eq_loop, hinv]
  exact loop_eq_quantumTrace k hnat hsimple V ψ.hom

include k in
/-- Let `g` be as in `TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`. On a simple object `X`
the component of `g` at the dual `Xᘁ` is the inverse of the dual of the component at `X`. -/
theorem comp_rightAdjointMate_eq_id_of_simple
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (X : C) [Simple X] : (g (Xᘁ : C)).hom ≫ ((g X).hom)ᘁ = 𝟙 (Xᘁ : C) := by
  have : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨a, ha⟩ := exists_iso_quantumTrace_eq k X
  let b : (Xᘁ : C) ≅ (((Xᘁ : C)ᘁ : C)ᘁ : C) :=
    ⟨a.invᘁ, a.homᘁ, by rw [← comp_rightAdjointMate, a.hom_inv_id, rightAdjointMate_id],
      by rw [← comp_rightAdjointMate, a.inv_hom_id, rightAdjointMate_id]⟩
  have hb : quantumTraceB b.hom = quantumTraceB (b.invᘁ) := by
    change quantumTraceB (a.invᘁ) = quantumTraceB ((a.homᘁ)ᘁ)
    rw [quantumTrace_rightAdjointMate_rightAdjointMate, ha]
  rw [hsimple X a ha, hsimple (Xᘁ : C) b hb]
  change (a.invᘁ ≫ ((a.invᘁ)ᘁ)ᘁ) ≫ (a.hom ≫ (a.homᘁ)ᘁ)ᘁ = 𝟙 (Xᘁ : C)
  have h1 : a.invᘁ ≫ a.homᘁ = 𝟙 (Xᘁ : C) := by
    rw [← comp_rightAdjointMate, a.hom_inv_id, rightAdjointMate_id]
  have h2 : (a.homᘁ)ᘁ ≫ (a.invᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, h1, rightAdjointMate_id]
  have h3 : ((a.invᘁ)ᘁ)ᘁ ≫ ((a.homᘁ)ᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, h2, rightAdjointMate_id]
  rw [comp_rightAdjointMate, Category.assoc, ← Category.assoc (((a.invᘁ)ᘁ)ᘁ), h3,
    Category.id_comp, h1]

include k in
/-- Let `g` be as in `TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`. The component of `g` at
the dual `Vᘁ` is the inverse of the dual of the component at `V`. -/
theorem comp_rightAdjointMate_eq_id
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (V : C) : (g (Vᘁ : C)).hom ≫ ((g V).hom)ᘁ = 𝟙 (Vᘁ : C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  have hid : 𝟙 (Vᘁ : C) = ∑ j, (D.ι j)ᘁ ≫ (D.π j)ᘁ := by
    rw [← rightAdjointMate_id, ← D.total, rightAdjointMate_sum]
    simp only [comp_rightAdjointMate]
  have key : ∀ j, (D.ι j)ᘁ ≫ (D.π j)ᘁ ≫ (g (Vᘁ : C)).hom ≫ ((g V).hom)ᘁ =
      (D.ι j)ᘁ ≫ (D.π j)ᘁ := by
    intro j
    rw [← Category.assoc ((D.π j)ᘁ), hnat, Category.assoc, ← comp_rightAdjointMate, ← hnat,
      comp_rightAdjointMate, ← Category.assoc ((g ((D.idx j).outᘁ : C)).hom),
      comp_rightAdjointMate_eq_id_of_simple k hsimple, Category.id_comp]
  calc (g (Vᘁ : C)).hom ≫ ((g V).hom)ᘁ
      = (∑ j, (D.ι j)ᘁ ≫ (D.π j)ᘁ) ≫ (g (Vᘁ : C)).hom ≫ ((g V).hom)ᘁ := by
        rw [← hid, Category.id_comp]
    _ = ∑ j, (D.ι j)ᘁ ≫ (D.π j)ᘁ := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, key j]
    _ = 𝟙 (Vᘁ : C) := hid.symm

include k in
/-- Let `g` be as in `TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`. If `ψ : V ≅ Vᘁᘁ`
satisfies `ψ ≫ ψᘁᘁ = g`, then the dual `(ψ⁻¹)ᘁ : Vᘁ ⟶ Vᘁᘁᘁ` of its inverse satisfies the same
equation at `Vᘁ`. -/
theorem mate_inv_comp_eq
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (g V).hom) :
    ψ.invᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ = (g (Vᘁ : C)).hom := by
  have h := comp_rightAdjointMate_eq_id k hnat hsimple V
  rw [← hψ, comp_rightAdjointMate] at h
  have h1 : ψ.homᘁ ≫ ψ.invᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, ψ.inv_hom_id, rightAdjointMate_id]
  have h2 : (ψ.invᘁ)ᘁ ≫ (ψ.homᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, h1, rightAdjointMate_id]
  have h3 : ((ψ.homᘁ)ᘁ)ᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, h2, rightAdjointMate_id]
  calc ψ.invᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ
      = ((g (Vᘁ : C)).hom ≫ ((ψ.homᘁ)ᘁ)ᘁ ≫ ψ.homᘁ) ≫ ψ.invᘁ ≫ ((ψ.invᘁ)ᘁ)ᘁ := by
        rw [h, Category.id_comp]
    _ = (g (Vᘁ : C)).hom := by
        rw [Category.assoc, Category.assoc, ← Category.assoc (ψ.homᘁ), h1, Category.id_comp, h3,
          Category.comp_id]

include k in
/-- **Uniqueness.** Two natural families of isomorphisms `X ≅ Xᘁᘁᘁᘁ` of a fusion category over
an algebraically closed field that are normalised on the simple objects, as in
`TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`, are equal. -/
theorem hom_eq_of_natural_of_simple {g' : ∀ X : C, X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C)}
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g Y).hom = (g X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (hnat' : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (g' Y).hom = (g' X).hom ≫ (((fᘁ)ᘁ)ᘁ)ᘁ)
    (hsimple' : ∀ (X : C) [Simple X] (a : X ≅ ((Xᘁ : C)ᘁ : C)),
      quantumTraceB a.hom = quantumTraceB (a.invᘁ) → (g' X).hom = a.hom ≫ (a.homᘁ)ᘁ)
    (V : C) : (g V).hom = (g' V).hom := by
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  have hS : ∀ j, (g (D.idx j).out).hom = (g' (D.idx j).out).hom := by
    intro j
    obtain ⟨a, ha⟩ := exists_iso_quantumTrace_eq k (D.idx j).out
    rw [hsimple _ a ha, hsimple' _ a ha]
  rw [← D.total_comp (g V).hom, ← D.total_comp (g' V).hom]
  exact Finset.sum_congr rfl fun j _ => by rw [hnat, hnat', hS j]

include k in
/-- Let `g` be normalised on the simple objects as in
`TensorCat.quantumTrace_mate_inv_eq_of_comp_eq`. On a simple object `X`, two isomorphisms
`ψ, ψ' : X ≅ Xᘁᘁ` with `ψ ≫ ψᘁᘁ = g = ψ' ≫ ψ'ᘁᘁ` differ at most by a sign. -/
theorem eq_or_eq_neg_of_comp_eq {X : C} [Simple X] (ψ ψ' : X ≅ ((Xᘁ : C)ᘁ : C))
    (hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = (g X).hom) (hψ' : ψ'.hom ≫ (ψ'.homᘁ)ᘁ = (g X).hom) :
    ψ'.hom = ψ.hom ∨ ψ'.hom = -ψ.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X)
    (ψ'.hom ≫ ψ.inv)
  have hf : ψ'.hom = c • ψ.hom := by
    rw [← Category.comp_id ψ'.hom, ← ψ.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have h1 : (c * c) • (g X).hom = (g X).hom := by
    conv_rhs => rw [← hψ', hf]
    rw [rightAdjointMate_smul, rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, hψ]
  have h2 : (c * c) • 𝟙 X = (1 : k) • 𝟙 X := by
    rw [one_smul, ← (g X).hom_inv_id, ← Linear.smul_comp, h1]
  have h3 : c * c = 1 := smul_id_injective k (id_nonzero X) h2
  rcases mul_self_eq_one_iff.mp h3 with rfl | rfl
  · left
    rw [hf, one_smul]
  · right
    rw [hf, neg_smul, one_smul]

end Fusion

end TensorCat
