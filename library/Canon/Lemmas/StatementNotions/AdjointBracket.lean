/-
The bracket of two sections of the adjoint bundle is a section of the adjoint bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.AdjointSection
import Mathlib.Algebra.Lie.BaseChange

/-!
# The pointwise bracket of equivariant functions with values in the Lie algebra

Conjugation by a point is a homomorphism of the group, so the convolution commutator of two
conjugation-covariant forms is covariant.

## Main results

* `StatementNotions.pointwiseForm_lie`: the form of a pointwise bracket.
* `StatementNotions.lie_mem_equivariantSections`: the bracket of two sections is a section.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry HopfAlgebra WithConv ClassicalLanglands

namespace StatementNotions

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : Type*} [CommRing A] [Algebra k A]

/-- The product `x ↦ (F ⊗ G)(Δ x)` of two forms with values in an algebra. -/
def formProduct (F G : H →ₗ[k] A) : H →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map F G ∘ₗ Coalgebra.comul

/-- The form `x ↦ z(x)` of a function with values in the Lie algebra. -/
def pointwiseForm : A ⊗[k] PointDerivation k H →ₗ[k] H →ₗ[k] A :=
  evalTensor k H A ∘ₗ (TensorProduct.comm k A (PointDerivation k H)).toLinearMap

omit [Algebra.FiniteType k H] in
/-- The form of a pure tensor. -/
@[simp]
theorem pointwiseForm_tmul (a : A) (ξ : PointDerivation k H) (x : H) :
    pointwiseForm (a ⊗ₜ[k] ξ) x = PointDerivation.toForm k H ξ x • a :=
  rfl

omit [Algebra.FiniteType k H] in
/-- The form of a pointwise bracket is the commutator of the forms. -/
theorem pointwiseForm_lie (z w : A ⊗[k] PointDerivation k H) :
    pointwiseForm ⁅z, w⁆ =
      formProduct (pointwiseForm z) (pointwiseForm w) -
        formProduct (pointwiseForm w) (pointwiseForm z) := by
  induction z with
  | zero =>
    rw [show ⁅(0 : A ⊗[k] PointDerivation k H), w⁆ = 0 from zero_lie w, map_zero]
    simp [formProduct]
  | add x y hx hy =>
    rw [show ⁅x + y, w⁆ = ⁅x, w⁆ + ⁅y, w⁆ from add_lie x y w, map_add, map_add, hx, hy]
    simp only [formProduct, TensorProduct.map_add_left, TensorProduct.map_add_right,
      LinearMap.comp_add, LinearMap.add_comp]
    abel
  | tmul a ξ =>
    induction w with
    | zero =>
      rw [show ⁅a ⊗ₜ[k] ξ, (0 : A ⊗[k] PointDerivation k H)⁆ = 0 from lie_zero (a ⊗ₜ[k] ξ), map_zero]
      simp [formProduct]
    | add x y hx hy =>
      rw [show ⁅a ⊗ₜ[k] ξ, x + y⁆ = ⁅a ⊗ₜ[k] ξ, x⁆ + ⁅a ⊗ₜ[k] ξ, y⁆ from lie_add (a ⊗ₜ[k] ξ) x y, map_add,
        map_add, hx, hy]
      simp only [formProduct, TensorProduct.map_add_left, TensorProduct.map_add_right,
        LinearMap.comp_add, LinearMap.add_comp]
      abel
    | tmul b η =>
      refine LinearMap.ext fun x ↦ ?_
      rw [LieAlgebra.ExtendScalars.bracket_tmul, pointwiseForm_tmul, PointDerivation.toForm_lie]
      simp only [formProduct, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.convMul_apply]
      induction Coalgebra.comul (R := k) x with
      | zero => simp
      | add p q hp hq =>
        simp only [map_add]
        linear_combination (norm := module) hp + hq
      | tmul p q =>
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, pointwiseForm_tmul,
          Algebra.smul_def, map_sub, map_mul]
        ring

omit [Algebra.FiniteType k H] in
/-- Conjugation by a point is multiplicative. -/
theorem map_comul_conjugationAlgHom (x : H) :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)
        (conjugationAlgHom k H x) =
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H))
          (AlgHom.id k H)).comp (conjugationAlgHom k H))
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H))
          (AlgHom.id k H)).comp (conjugationAlgHom k H))
        (fun _ _ ↦ Commute.all _ _) (Coalgebra.comul x) := by
  let p : (H →ₐ[k] (H ⊗[k] H) ⊗[k] H) → Points k H ((H ⊗[k] H) ⊗[k] H) := Points.ofAlgHom k H
  let c := conjugationAlgHom k H
  let i₁ := Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H)
  let i₂ := Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H)
  let e : H →ₐ[k] (H ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeRight
  let j : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeLeft
  have hσ : ∀ i : H →ₐ[k] H ⊗[k] H,
      p ((Algebra.TensorProduct.map i (AlgHom.id k H)).comp c) = p e * p (j.comp i) * (p e)⁻¹ := by
    intro i
    have hl : (Algebra.TensorProduct.map i (AlgHom.id k H)).comp
        Algebra.TensorProduct.includeLeft = j.comp i := AlgHom.ext fun a ↦ by simp [j]
    have hr : (Algebra.TensorProduct.map i (AlgHom.id k H)).comp
        Algebra.TensorProduct.includeRight = e := AlgHom.ext fun a ↦ by simp [e]
    simp only [p, c]
    rw [comp_conjugationAlgHom, hl, hr]
  have hL : p ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)).comp c) =
      p e * (p (j.comp i₁) * p (j.comp i₂)) * (p e)⁻¹ := by
    have hl : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)).comp
        Algebra.TensorProduct.includeLeft = j.comp (Bialgebra.comulAlgHom k H) :=
      AlgHom.ext fun a ↦ by simp [j]
    have hr : (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)).comp
        Algebra.TensorProduct.includeRight = e := AlgHom.ext fun a ↦ by simp [e]
    simp only [p, c]
    rw [comp_conjugationAlgHom, hl, hr, Points.ofAlgHom_comp_comul]
  let φ : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
    Algebra.TensorProduct.lift ((Algebra.TensorProduct.map i₁ (AlgHom.id k H)).comp c)
      ((Algebra.TensorProduct.map i₂ (AlgHom.id k H)).comp c) fun _ _ ↦ Commute.all _ _
  have hR : p (φ.comp (Bialgebra.comulAlgHom k H)) =
      (p e * p (j.comp i₁) * (p e)⁻¹) * (p e * p (j.comp i₂) * (p e)⁻¹) := by
    have hl : φ.comp Algebra.TensorProduct.includeLeft =
        (Algebra.TensorProduct.map i₁ (AlgHom.id k H)).comp c := AlgHom.ext fun a ↦ by simp [φ]
    have hr : φ.comp Algebra.TensorProduct.includeRight =
        (Algebra.TensorProduct.map i₂ (AlgHom.id k H)).comp c := AlgHom.ext fun a ↦ by simp [φ]
    rw [← hσ, ← hσ]
    simp only [p]
    rw [Points.ofAlgHom_comp_comul, hl, hr]
  have := hL.trans (Eq.trans (by group) hR.symm)
  simpa [p, c, φ, i₁, i₂, Points.val_ofAlgHom] using
    congrArg (fun g : Points k H ((H ⊗[k] H) ⊗[k] H) ↦ g.val.ofConv x) this

/-- The bracket of two sections of the adjoint bundle is a section. -/
theorem lie_mem_equivariantSections {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
    (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
    (hα : α ≫ π = pullback.fst _ _ ≫ π) (U : Y.Opens)
    {z w : totalSections f π U ⊗[k] PointDerivation k H}
    (hz : z ∈ equivariantSections f π α hα (adjointComodule k H) U)
    (hw : w ∈ equivariantSections f π α hα (adjointComodule k H) U) :
    (⁅z, w⁆ : totalSections f π U ⊗[k] PointDerivation k H) ∈
      equivariantSections f π α hα (adjointComodule k H) U := by
  refine (mem_equivariantSections_adjoint_iff f π α hα U _).2 fun x ↦ ?_
  have hz' := (mem_equivariantSections_adjoint_iff f π α hα U _).1 hz
  have hw' := (mem_equivariantSections_adjoint_iff f π α hα U _).1 hw
  have key : ∀ F G : H →ₗ[k] totalSections f π U,
      (∀ x, projMap (H := H) f π U (F x) =
        actPairing f π α hα U F (conjugationAlgHom k H x)) →
      (∀ x, projMap (H := H) f π U (G x) =
        actPairing f π α hα U G (conjugationAlgHom k H x)) →
      ∀ x, projMap (H := H) f π U (formProduct F G x) =
        actPairing f π α hα U (formProduct F G) (conjugationAlgHom k H x) := by
    intro F G hF hG x
    let Ψ : (H ⊗[k] H) ⊗[k] H →ₗ[k] productSections (H := H) f π U :=
      LinearMap.mul' k _ ∘ₗ TensorProduct.map
        ((actMap f π α hα U).toLinearMap ∘ₗ LinearMap.mul' k _ ∘ₗ TensorProduct.map F G)
        (groupMap f π U).toLinearMap
    have h₁ : ∀ v : H ⊗[k] H, actPairing f π α hα U (formProduct F G) v =
        Ψ (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) v) := fun v ↦ by
      induction v with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [actPairing, Ψ, formProduct]
    have h₂ : ∀ v v' : H ⊗[k] H, Ψ
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H) (B := H))
          (AlgHom.id k H) v *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight (R := k) (A := H) (B := H))
          (AlgHom.id k H) v') = actPairing f π α hα U F v * actPairing f π α hα U G v' := by
      intro v v'
      induction v with
      | zero => simp
      | add a b ha hb => simp only [map_add, add_mul, ha, hb]
      | tmul a b =>
        induction v' with
        | zero => simp
        | add a' b' ha hb => simp only [map_add, mul_add, ha, hb]
        | tmul a' b' =>
          simp [actPairing, Ψ]
          ring
    rw [h₁, map_comul_conjugationAlgHom, formProduct, LinearMap.comp_apply,
      LinearMap.comp_apply]
    induction Coalgebra.comul (R := k) x with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply, h₂, ← hF, ← hG]
      simp
  show projMap (H := H) f π U (pointwiseForm ⁅z, w⁆ x) =
    actPairing f π α hα U (pointwiseForm ⁅z, w⁆) (conjugationAlgHom k H x)
  rw [pointwiseForm_lie, LinearMap.sub_apply, map_sub]
  refine (congrArg₂ (· - ·) (key (pointwiseForm z) (pointwiseForm w) hz' hw' x)
    (key (pointwiseForm w) (pointwiseForm z) hw' hz' x)).trans ?_
  induction conjugationAlgHom k H x with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add]
    linear_combination (norm := module) ha + hb
  | tmul a b => simp [actPairing, sub_mul]

end StatementNotions
