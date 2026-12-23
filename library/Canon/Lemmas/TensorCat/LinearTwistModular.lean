/-
Modular categories with their scalars twisted by an automorphism of the field.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Published5.GaloisConjugate
import Canon.TensorCat.Modular

/-!
# Twisting the scalars of a modular category

When the scalars of a modular category act through an automorphism `σ` of the ground field, the
category stays modular, with the inverse images under `σ` of the entries of the S-matrix.

## Main results

* `TensorCat.LinearTwist.isModular`: the copy `TensorCat.LinearTwist σ C` of a modular category
  `C` is modular, for the same twist.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.LinearTwist

universe w v u

variable {k : Type w} [Field k] (σ : k ≃+* k) {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- The scalar of an endomorphism for the twisted scalars. -/
theorem endScalar_toTwist_map {X : C} (f : X ⟶ X) :
    endScalar k ((toTwist (σ : k →+* k) C).map f) = σ.symm (endScalar k f) := by
  by_cases hX : 𝟙 X = 0
  · have h0 : f = 0 := by rw [← Category.id_comp f, hX, Limits.zero_comp]
    rw [h0, Functor.map_zero, endScalar_zero, endScalar_zero, map_zero]
  by_cases h : ∃ a : k, a • 𝟙 X = f
  · obtain ⟨a, rfl⟩ := h
    rw [endScalar_smul_id k hX]
    have h1 : (toTwist (σ : k →+* k) C).map (a • 𝟙 X) =
        σ.symm a • 𝟙 ((toTwist (σ : k →+* k) C).obj X) :=
      congrArg (· • 𝟙 X) (σ.apply_symm_apply a).symm
    have h2 : 𝟙 ((toTwist (σ : k →+* k) C).obj X) ≠ 0 := hX
    rw [h1, endScalar_smul_id k h2]
  · have h1 : endScalar k f = 0 := dif_neg fun h' => h h'.exists
    rw [h1, map_zero]
    exact dif_neg fun ⟨a, ha, _⟩ => h ⟨σ a, ha⟩

variable [MonoidalCategory C]

instance rightRigidCategory (τ : k →+* k) [RightRigidCategory C] :
    RightRigidCategory (LinearTwist τ C) :=
  inferInstanceAs (RightRigidCategory C)

/-- A fusion category remains one when its scalars act through an automorphism of the field. -/
theorem isFusion (h : IsFusion k C) : IsFusion k (LinearTwist (σ : k →+* k) C) :=
  { Published5.isTensor_linearTwist σ C h.toIsTensor with
    isSemisimpleObject := h.isSemisimpleObject
    enoughProjectives := h.enoughProjectives
    finite_simples := h.finite_simples }

/-- A modular category remains one when its scalars act through an automorphism of the field. -/
theorem isModular [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) :
    IsModular k (show 𝟭 (LinearTwist (σ : k →+* k) C) ≅ 𝟭 _ from θ) := by
  classical
  obtain ⟨⟨hf, hr⟩, hs, hn⟩ := h
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (LinearTwist (σ : k →+* k) C)) := Fintype.ofFinite (SimpleClass C)
  refine ⟨⟨isFusion σ hf, hr⟩, hs, ?_⟩
  rw [Matrix.nondegenerate_iff_det_ne_zero] at hn ⊢
  have h1 : sMatrix k (show 𝟭 (LinearTwist (σ : k →+* k) C) ≅ 𝟭 _ from θ) =
      (σ.symm : k →+* k).mapMatrix (sMatrix k θ) :=
    Matrix.ext fun a b => endScalar_toTwist_map σ (sPairing θ a.out b.out)
  rw [h1]
  refine fun h0 => hn ((map_eq_zero (σ.symm : k →+* k)).1 ?_)
  exact ((σ.symm : k →+* k).map_det _).trans h0

end TensorCat.LinearTwist
