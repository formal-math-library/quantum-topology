/-
Strict C*-models of pivotal fusion categories.
-/
import Canon.Lemmas.DouglasReutter.Strictification.Unitary
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.TensorCat.CStar.TraceForm
import Canon.Lemmas.TensorCat.FiniteAbelianSmall
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Strict C*-models of pivotal fusion categories

If a pivotal fusion category is monoidally equivalent to a unitary fusion category and the
dimensions of its non-zero objects are positive, then it has a strict model with a dagger which
makes it a unitary fusion category and for which the forms of the transported trace are Hermitian
and positive definite.

## Main results

* `TensorCat.exists_traceMap`: the trace pulled back along a functor, as a number.
* `TensorCat.exists_strict_cstar_model_of_equivalence`: the strict model.
-/

universe v u v' u'

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [RightRigidCategory Q] [PivotalCategoryB Q] [IsFusion ℂ Q]

/-- The right trace of the image under a linear functor is the identity of the unit times a
linear functional which is cyclic. -/
theorem exists_traceMap {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] (F : D ⥤ Q)
    [F.Additive] [F.Linear ℂ] :
    ∃ τ : ∀ X : D, (X ⟶ X) →ₗ[ℂ] ℂ,
      (∀ (X : D) (e : X ⟶ X), PivotalCategoryB.rightTrace (F.map e) = τ X e • 𝟙 (𝟙_ Q)) ∧
      ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f) := by
  have : MonoidalPreadditive Q := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ Q := IsMultitensor.monoidalLinear
  have hb : Function.Bijective (algebraMap ℂ (End (𝟙_ Q))) := IsTensor.unit_end
  have := simple_unit_of_isSemisimple ℂ (C := Q)
  have hne : 𝟙 (𝟙_ Q) ≠ 0 := id_nonzero _
  refine ⟨fun X =>
    { toFun := fun e => endScalar ℂ (PivotalCategoryB.rightTrace (F.map e))
      map_add' := fun e e' => smul_id_injective ℂ hne ?_
      map_smul' := fun c e => smul_id_injective ℂ hne ?_ },
    fun X e => (endScalar_smul_id_eq hb _).symm, fun X Y f g => ?_⟩
  · dsimp only
    rw [add_smul, endScalar_smul_id_eq hb, endScalar_smul_id_eq hb, endScalar_smul_id_eq hb,
      F.map_add, PivotalCategoryB.rightTrace_eq, PivotalCategoryB.rightTrace_eq,
      PivotalCategoryB.rightTrace_eq]
    exact @Pivotal.rightTrace_add _ _ _ _ _ _ _ _ (PivotalCategoryB.leftDualPairing _) _ _
  · dsimp only
    rw [RingHom.id_apply, smul_eq_mul, mul_smul, endScalar_smul_id_eq hb, endScalar_smul_id_eq hb,
      F.map_smul, PivotalCategoryB.rightTrace_eq, PivotalCategoryB.rightTrace_eq]
    exact @Pivotal.rightTrace_smul _ _ _ _ _ _ _ _ _ _ _ _ (PivotalCategoryB.leftDualPairing _) _ _
  · show endScalar ℂ _ = endScalar ℂ _
    rw [F.map_comp, F.map_comp, PivotalCategoryB.rightTrace_comp_comm]

/-- A pivotal fusion category with positive dimensions which is monoidally equivalent to a
unitary fusion category has a strict C*-model in which the forms of the trace are positive. -/
theorem exists_strict_cstar_model_of_equivalence {U : Type u} [Category.{v} U] [Preadditive U]
    [Linear ℂ U] [MonoidalCategory U] [RightRigidCategory U] [IsFusion ℂ U] [DaggerCategory U]
    [IsUnitaryFusion U] (F : U ⥤ Q) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (hdim : ∀ X : Q, 𝟙 X ≠ 0 → ∃ r : ℝ, 0 < r ∧
      PivotalCategoryB.rightTrace (𝟙 X) = (r : ℂ) • 𝟙 (𝟙_ Q)) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : Bicategory.Strict (MonoidalSingleObj D))
      (_ : IsFusion ℂ D) (_ : DaggerCategory D) (E : Q ≌ D) (_ : E.functor.Monoidal),
      E.functor.Additive ∧ E.functor.Linear ℂ ∧ IsUnitaryFusion D ∧
      ∀ X Y : D,
        (∀ f h : X ⟶ Y, ∃ a : ℂ,
          PivotalCategoryB.rightTrace (E.inverse.map (f ≫ DaggerCategory.dagger h)) = a • 𝟙 _ ∧
          PivotalCategoryB.rightTrace (E.inverse.map (h ≫ DaggerCategory.dagger f)) =
            starRingEnd ℂ a • 𝟙 _) ∧
        ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
          PivotalCategoryB.rightTrace (E.inverse.map (f ≫ DaggerCategory.dagger f)) =
            (r : ℂ) • 𝟙 _ := by
  have hD : IsFusion ℂ (DouglasReutter.SignedWord U) := DouglasReutter.SignedWord.isFusion
  let _ : DaggerCategory (DouglasReutter.SignedWord U) :=
    DouglasReutter.SignedWord.daggerCategory
  have hDu : IsUnitaryFusion (DouglasReutter.SignedWord U) :=
    DouglasReutter.SignedWord.isUnitaryFusion
  have : IsCStarFusion (DouglasReutter.SignedWord U) :=
    FurtherNotions.isCStarFusion (DouglasReutter.SignedWord U)
  have : Finite (SimpleClass (DouglasReutter.SignedWord U)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let G := DouglasReutter.SignedWord.forget U ⋙ F
  have : G.asEquivalence.functor.Monoidal :=
    inferInstanceAs (DouglasReutter.SignedWord.forget U ⋙ F).Monoidal
  have : G.asEquivalence.functor.Additive :=
    inferInstanceAs (DouglasReutter.SignedWord.forget U ⋙ F).Additive
  have : G.asEquivalence.functor.Linear ℂ :=
    inferInstanceAs ((DouglasReutter.SignedWord.forget U ⋙ F).Linear ℂ)
  obtain ⟨τ, hτ, hcyc⟩ := exists_traceMap G
  have hform := trace_form_hermitian_pos τ hcyc fun X hX => by
    have : Simple X := hX
    have hne : 𝟙 (G.obj X) ≠ 0 := fun h0 => id_nonzero X (G.map_injective (by
      rw [CategoryTheory.Functor.map_id, h0, Functor.map_zero]))
    obtain ⟨r, hr, er⟩ := hdim (G.obj X) hne
    rw [← CategoryTheory.Functor.map_id G, hτ] at er
    have := simple_unit_of_isSemisimple ℂ (C := Q)
    exact ⟨r, hr, smul_id_injective ℂ (id_nonzero _) er⟩
  refine ⟨DouglasReutter.SignedWord U, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hD, inferInstance, G.asEquivalence.symm, G.asEquivalence.inverseMonoidal,
    inferInstanceAs G.asEquivalence.inverse.Additive,
    inferInstanceAs (G.asEquivalence.inverse.Linear ℂ), hDu, fun X Y => ?_⟩
  obtain ⟨h1, h2⟩ := hform X Y
  refine ⟨fun f h => ⟨τ X (f ≫ DaggerCategory.dagger h), hτ X _, ?_⟩, fun f hf => ?_⟩
  · rw [← h1 f h]
    exact hτ X _
  · obtain ⟨r, hr, er⟩ := h2 f hf
    exact ⟨r, hr, (hτ X _).trans (by rw [er])⟩

end TensorCat
