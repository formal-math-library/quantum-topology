import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# A twist with equal left and right dimensions is a ribbon structure

Let `θ` be a twist on a braided monoidal category with duals. It makes every right dual `Xᘁ` a
two-sided dual of `X` (`TensorCat.twistedPairing`), so that `X` has a right dimension, which is
`TensorCat.ribbonDim θ X`, and a left dimension `Pivotal.leftTrace X Xᘁ (𝟙 X)`.

* `Pivotal.eq_of_leftTrace_id_eq_rightTrace_id_twistedSwap`: for an object `X` on which the
  twist is a scalar `a` and whose dual carries the scalar `a'`, if the two dimensions of `X`
  agree and are not zero then `a' = a`.
* `TensorCat.IsTwist.isRibbon_of_leftTrace_id_eq`: in a semisimple tensor category whose simple
  objects have scalar endomorphisms (over an arbitrary field), a twist for which the left
  dimension of every simple object equals its dimension is a ribbon structure. This is one half
  of Proposition 8.10.12 of Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*: the pivotal
  structure of a twist is spherical only if the twist is a ribbon structure.

The proof compares two curls. Write `φ` and `φ'` for the coevaluation of `X` followed by the
braiding, respectively the inverse braiding, and the evaluation. The twist axiom for `X ⊗ Xᘁ`
and naturality at the coevaluation give `a a' φ = φ'`; the right dimension is `a φ` and the
left dimension is `a⁻¹ φ'`.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace Pivotal

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Let `(X, X')` be an exact pairing in a braided linear monoidal category, `t = a • 𝟙` an
automorphism of `X` and `a'` a scalar such that the coevaluation is fixed by the double
braiding followed by `t ⊗ (a' • 𝟙)` (as it is when `t` and `a' • 𝟙` are the components at `X`
and `X'` of a twist). If the left and the right dimension of `X` with respect to the pairing
`(X', X)` twisted by `t` agree and are not zero, then `a' = a`. -/
theorem eq_of_leftTrace_id_eq_rightTrace_id_twistedSwap (X X' : C) [ExactPairing X X']
    (t : X ≅ X) (a a' : k) (ht : t.hom = a • 𝟙 X)
    (hη : η_ X X' ≫ monodromy X X' ≫ (t.hom ⊗ₘ (a' • 𝟙 X')) = η_ X X')
    (hsph : @leftTrace C _ _ X X' _ (twistedSwap X X' t) (𝟙 X) =
      @rightTrace C _ _ X X' _ (twistedSwap X X' t) (𝟙 X))
    (hdim : @rightTrace C _ _ X X' _ (twistedSwap X X' t) (𝟙 X) ≠ 0) : a' = a := by
  let _ := twistedSwap X X' t
  have hR : rightTrace X X' (𝟙 X) = a • (η_ X X' ≫ (β_ X X').hom ≫ ε_ X X') := by
    dsimp only [rightTrace]
    rw [twistedSwap_evaluation, ht]
    simp [swapEvaluation]
  have ha : a ≠ 0 := by
    rintro rfl
    apply hdim
    rw [hR, zero_smul]
  have htinv : t.inv = a⁻¹ • 𝟙 X := by
    have h : t.inv = a⁻¹ • (t.hom ≫ t.inv) := by
      rw [ht]
      simp [smul_smul, inv_mul_cancel₀ ha]
    rw [h, t.hom_inv_id]
  have hL : leftTrace X X' (𝟙 X) = a⁻¹ • (η_ X X' ≫ (β_ X' X).inv ≫ ε_ X X') := by
    dsimp only [leftTrace]
    rw [twistedSwap_coevaluation, htinv]
    simp
  have h1 : (a * a') • (η_ X X' ≫ (β_ X X').hom ≫ ε_ X X') =
      η_ X X' ≫ (β_ X' X).inv ≫ ε_ X X' := by
    have h := congrArg (fun f => f ≫ (β_ X' X).inv ≫ ε_ X X') hη
    have hs : (a • 𝟙 X ⊗ₘ a' • 𝟙 X') = (a * a') • 𝟙 (X ⊗ X') := by
      simp [tensorHom_def, smul_smul, mul_comm]
    simp only [monodromy, ht, hs] at h
    rw [← h]
    simp
  have h2 : η_ X X' ≫ (β_ X' X).inv ≫ ε_ X X' =
      (a * a) • (η_ X X' ≫ (β_ X X').hom ≫ ε_ X X') := by
    rw [hL, hR] at hsph
    calc η_ X X' ≫ (β_ X' X).inv ≫ ε_ X X'
        = a • a⁻¹ • (η_ X X' ≫ (β_ X' X).inv ≫ ε_ X X') := by
          rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
      _ = _ := by rw [hsph, smul_smul]
  have hφ : η_ X X' ≫ (β_ X X').hom ≫ ε_ X X' ≠ 0 := by
    intro h
    apply hdim
    rw [hR, h, smul_zero]
  have h3 : (a * a' - a * a) • (η_ X X' ≫ (β_ X X').hom ≫ ε_ X X') = 0 := by
    rw [sub_smul, h1, ← h2, sub_self]
  exact mul_left_cancel₀ ha (sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hφ))

end Pivotal

namespace TensorCat

open CategoryTheory.Semisimple

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

/-- Taking dual morphisms commutes with finite sums. -/
theorem rightAdjointMate_sum {X Y : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    rightAdjointMate (∑ j ∈ s, f j) = ∑ j ∈ s, rightAdjointMate (f j) := by
  simp [rightAdjointMate, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum,
    sum_whiskerRight]

end

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Let `θ` be a twist on a braided semisimple tensor category whose simple objects have scalar
endomorphisms, and `X` a simple object whose left dimension, for the left duality of `X`
determined by `θ`, equals its dimension. Then the dual morphism of `θ_X` is `θ` at the dual
of `X`. -/
theorem IsTwist.rightAdjointMate_app_of_simple [IsTensor k C] [IsSemisimple C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsTwist θ) (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (X : C) [Simple X]
    (hsph : @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) = ribbonDim θ X) :
    rightAdjointMate (θ.hom.app X) = θ.hom.app (Xᘁ : C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨a, ha⟩ := hsplit X inferInstance (θ.hom.app X)
  obtain ⟨a', ha'⟩ := Pivotal.scalarEnd_dual X (Xᘁ : C) (hsplit X inferInstance)
    (θ.hom.app (Xᘁ : C))
  have hη : η_ X (Xᘁ : C) ≫ Pivotal.monodromy X (Xᘁ : C) ≫
      ((θ.app X).hom ⊗ₘ (a' • 𝟙 (Xᘁ : C))) = η_ X (Xᘁ : C) := by
    have hnat := θ.hom.naturality (η_ X (Xᘁ : C))
    rw [hθ.app_unit, hθ X (Xᘁ : C), ha'] at hnat
    simpa [Pivotal.monodromy] using hnat
  have hdim : @Pivotal.rightTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) ≠ 0 := by
    let _ := twistedPairing θ X
    exact rightTrace_id_ne_zero_of_simple k hsplit X (Xᘁ : C)
  have hsph' : @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) =
      @Pivotal.rightTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) := by
    rw [hsph, ribbonDim, ribbonTrace_eq_rightTrace]
  have haa := Pivotal.eq_of_leftTrace_id_eq_rightTrace_id_twistedSwap X (Xᘁ : C) (θ.app X) a a'
    ha hη hsph' hdim
  rw [ha, rightAdjointMate_smul_id k a X, ha', haa]

/-- **A twist with equal left and right dimensions is a ribbon structure** (one half of
Proposition 8.10.12 of Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*). Let `θ` be a twist
on a braided semisimple tensor category whose simple objects have scalar endomorphisms. If for
every simple object `X` the left dimension of `X`, for the left duality of `X` determined by
`θ`, equals its dimension, then `θ` is a ribbon structure: the dual morphism of `θ_X` is `θ`
at the dual of `X`, for every object `X`. -/
theorem IsTwist.isRibbon_of_leftTrace_id_eq [IsTensor k C] [IsSemisimple C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsTwist θ) (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hsph : ∀ X : C, Simple X →
      @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) = ribbonDim θ X) :
    IsRibbon θ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  refine ⟨hθ, fun X => ?_⟩
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  have hsimple : ∀ j, rightAdjointMate (θ.hom.app (D.idx j).out) =
      θ.hom.app ((D.idx j).out ᘁ : C) :=
    fun j => hθ.rightAdjointMate_app_of_simple k hsplit _ (hsph _ inferInstance)
  have hid : 𝟙 (Xᘁ : C) = ∑ j, rightAdjointMate (D.ι j) ≫ rightAdjointMate (D.π j) := by
    rw [← rightAdjointMate_id, ← D.total, rightAdjointMate_sum]
    exact Finset.sum_congr rfl fun j _ => comp_rightAdjointMate
  have hθX : θ.hom.app X = ∑ j, D.π j ≫ θ.hom.app (D.idx j).out ≫ D.ι j := by
    have hnat : ∀ j, θ.hom.app (D.idx j).out ≫ D.ι j = D.ι j ≫ θ.hom.app X := fun j =>
      (θ.hom.naturality (D.ι j)).symm
    simp only [hnat]
    exact (D.total_comp (θ.hom.app X)).symm
  calc rightAdjointMate (θ.hom.app X)
      = ∑ j, rightAdjointMate (D.ι j) ≫ rightAdjointMate (θ.hom.app (D.idx j).out) ≫
          rightAdjointMate (D.π j) := by
        rw [hθX, rightAdjointMate_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc]
    _ = ∑ j, rightAdjointMate (D.ι j) ≫ rightAdjointMate (D.π j) ≫ θ.hom.app (Xᘁ : C) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsimple j]
        exact congrArg _ (θ.hom.naturality (rightAdjointMate (D.π j))).symm
    _ = θ.hom.app (Xᘁ : C) := by
        simp only [← Category.assoc]
        rw [← Preadditive.sum_comp, ← hid, Category.id_comp]

end TensorCat
