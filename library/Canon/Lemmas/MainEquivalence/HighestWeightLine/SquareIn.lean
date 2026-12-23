import Canon.Lemmas.SatakeTheory.CentreAutomorphism.Points

/-!
# Vectors whose square lies in a subrepresentation

Let `V` be a representation of an affine group `G = Spec H`, `f : U → V ⊗ V` a map of
representations and `A` an algebra over the base field.  The vectors `v` of `A ⊗ V` whose square
lies in the image of `f` are kept by the points of `G` in `A`, and every bilinear map on `V` that is
zero on the image of `f` is zero on `(v, v)`.

## Main definitions and results

* `MainEquivalence.HasSquareIn`: the square lies in the image.
* `MainEquivalence.HasSquareIn.pointAct`: the points of `G` keep these vectors.
* `MainEquivalence.HasSquareIn.map`: maps of algebras keep them.
* `MainEquivalence.HasSquareIn.sum_smul_eq_zero`: the quadratic equations.
-/

noncomputable section

universe u

open FDComod SatakeTheory TensorProduct TensorProduct.AlgebraTensorModule
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

section Quadric

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The bilinear map `(x, y) ↦ c x • T y` over an algebra. -/
theorem baseChange_lift_smulRight (c : V →ₗ[k] k) (T : V →ₗ[k] W) (x y : A ⊗[k] V) :
    (TensorProduct.lift (c.smulRight T)).baseChange A
        ((distribBaseChange k A V V).symm (x ⊗ₜ[A] y)) =
      evalVectors V c x • T.baseChange A y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [TensorProduct.add_tmul, map_add, map_add, hx, hx', map_add, add_smul]
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy', map_add, smul_add]
    | tmul b w =>
      rw [distribBaseChange_symm_tmul, LinearMap.baseChange_tmul, lift.tmul,
        LinearMap.smulRight_apply, LinearMap.smul_apply, evalVectors_tmul,
        LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def]
      congr 1
      ring

end Quadric

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {U V : FDComod k H} (f : U ⟶ V.tensorObj V)

/-- The square of a vector of `A ⊗ V` lies in the image of `A ⊗ U → A ⊗ (V ⊗ V)`. -/
def HasSquareIn (v : A ⊗[k] V) : Prop :=
  ∃ u : A ⊗[k] U, (FDComod.Hom.toLinearMap f).baseChange A u =
    (distribBaseChange k A V V).symm (v ⊗ₜ[A] v)

variable {f} {v : A ⊗[k] V}

/-- The points of the group keep the vectors whose square lies in the image. -/
theorem HasSquareIn.pointAct (h : HasSquareIn f v) (g : H →ₐ[k] A) :
    HasSquareIn f (pointAct (A := H) g.toLinearMap V v) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨SatakeTheory.pointAct g.toLinearMap U u, ?_⟩
  rw [← LinearMap.comp_apply, pointAct_natural, LinearMap.comp_apply, hu]
  refine (LinearEquiv.eq_symm_apply _).2 ?_
  have := LinearMap.congr_fun (isTensorCompatible_pointAct g V V)
    ((distribBaseChange k A V V).symm (v ⊗ₜ[A] v))
  refine this.trans ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul]

/-- The condition on the square is kept by maps of algebras. -/
theorem HasSquareIn.map (h : HasSquareIn f v) {B : Type u} [CommRing B] [Algebra k B]
    (β : A →ₐ[k] B) : HasSquareIn f (β.toLinearMap.rTensor V v) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨β.toLinearMap.rTensor U u, ?_⟩
  have h1 : ∀ z : A ⊗[k] U, (FDComod.Hom.toLinearMap f).baseChange B (β.toLinearMap.rTensor U z) =
      β.toLinearMap.rTensor (V ⊗[k] V) ((FDComod.Hom.toLinearMap f).baseChange A z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x => rfl
  have h2 : ∀ x y : A ⊗[k] V, β.toLinearMap.rTensor (V ⊗[k] V)
      ((distribBaseChange k A V V).symm (x ⊗ₜ[A] y)) = (distribBaseChange k B V V).symm
        (β.toLinearMap.rTensor V x ⊗ₜ[B] β.toLinearMap.rTensor V y) := fun x y => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul a x =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul b y => simp
  rw [h1, hu, h2]

/-- **The quadratic equations.**  A bilinear map that is zero on the image is zero on the
vectors whose square lies in the image. -/
theorem HasSquareIn.sum_smul_eq_zero (h : HasSquareIn f v) {W : Type u} [AddCommGroup W]
    [Module k W] {κ : Type*} (s : Finset κ) (c : κ → V →ₗ[k] k) (T : κ → V →ₗ[k] W)
    (h0 : ∀ u, TensorProduct.lift (∑ i ∈ s, (c i).smulRight (T i))
      (FDComod.Hom.toLinearMap f u) = 0) :
    ∑ i ∈ s, evalVectors V (c i) v • (T i).baseChange A v = 0 := by
  obtain ⟨u, hu⟩ := h
  have h1 : (TensorProduct.lift (∑ i ∈ s, (c i).smulRight (T i))).baseChange A
      ((distribBaseChange k A V V).symm (v ⊗ₜ[A] v)) = 0 := by
    rw [← hu, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show TensorProduct.lift (∑ i ∈ s, (c i).smulRight (T i)) ∘ₗ FDComod.Hom.toLinearMap f = 0 from
        LinearMap.ext h0, LinearMap.baseChange_zero, LinearMap.zero_apply]
  have h2 : TensorProduct.lift (∑ i ∈ s, (c i).smulRight (T i)) =
      ∑ i ∈ s, TensorProduct.lift ((c i).smulRight (T i)) :=
    map_sum (TensorProduct.lift.equiv (.id k) V V W).toLinearMap _ _
  rw [← h1, h2]
  simp only [← baseChange_lift_smulRight]
  exact (LinearMap.sum_apply _ _ _).symm.trans
    (LinearMap.congr_fun (map_sum (LinearMap.baseChangeHom k A (V ⊗[k] V) W) _ _).symm _)

end MainEquivalence

end
