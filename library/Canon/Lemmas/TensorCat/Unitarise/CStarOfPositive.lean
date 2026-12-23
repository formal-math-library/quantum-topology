/-
The fusion categories with a positive proper monoidal dagger are the unitary fusion categories.
-/
import Canon.Lemmas.TensorCat.CStar.OfPositive
import Canon.Lemmas.TensorCat.Unitary.Positive

/-!
# A proper monoidal dagger is that of a unitary fusion category if and only if it is positive

Let `C` be a fusion category with a proper monoidal dagger which is positive
(`TensorCat.IsPositiveDagger`): the squared norms `f ≫ f†` of the non-zero morphisms out of simple
objects are positive multiples of the identity.  Then the Hermitian forms on the morphisms out of a
simple object are positive definite, so the dagger is C*-positive
(`TensorCat.isCStarPositive_of_isPositiveDagger`), and `C` is a unitary fusion category
(`FurtherNotions.isUnitaryFusion_of_isPositiveDagger`) and a C*-fusion category
(`TensorCat.isCStarFusion_of_isPositiveDagger`).

Conversely the dagger of a C*-category (`TensorCat.isPositiveDagger_of_isCStarCat`), and so that of
a unitary fusion category (`TensorCat.isPositiveDagger_of_isUnitaryFusion`), is positive.
-/

universe v u

open CategoryTheory MonoidalCategory FurtherNotions TensorCat DaggerCategory

section Proper

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsProperMonoidalDagger C]

/-- A positive proper monoidal dagger of a fusion category is C*-positive: every `f ≫ f†` is
`g ≫ g†` for an endomorphism `g`. -/
theorem TensorCat.isCStarPositive_of_isPositiveDagger (h : IsPositiveDagger C) :
    IsCStarPositive C :=
  isCStarPositive_of_forall_simple_nonneg IsProperMonoidalDagger.eq_zero_of_dagger_comp_self
    fun S _ Y u => by
      rw [daggerInner_re_eq_of_comp_dagger_self (comp_dagger_self_eq_daggerNormSq_smul u)]
      rcases eq_or_ne u 0 with rfl | hu
      · exact (daggerNormSq_zero S Y).ge
      · exact (h.daggerNormSq_pos hu).le

/-- A fusion category with a positive proper monoidal dagger is a unitary fusion category. -/
theorem FurtherNotions.isUnitaryFusion_of_isPositiveDagger (h : IsPositiveDagger C) :
    IsUnitaryFusion C :=
  { ‹IsProperMonoidalDagger C› with
    exists_comp_dagger_eq := fun f => isCStarPositive_of_isPositiveDagger h f }

/-- A fusion category with a positive proper monoidal dagger is a C*-fusion category. -/
theorem TensorCat.isCStarFusion_of_isPositiveDagger (h : IsPositiveDagger C) : IsCStarFusion C :=
  { isUnitaryFusion_of_isPositiveDagger h with
    cstarPositive := isCStarPositive_of_isPositiveDagger h }

end Proper

namespace TensorCat

section CStar

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

/-- In a semisimple category a non-zero morphism does not vanish on every morphism from a simple
object to its source. -/
theorem exists_simple_comp_ne_zero {Y Z : D} (f : Y ⟶ Z)
    (hf : f ≠ 0) : ∃ (S : D) (_ : Simple S) (w : S ⟶ Y), w ≫ f ≠ 0 := by
  obtain ⟨d, -, -⟩ := exists_isometricDecomposition_eigen (𝟙 Y) (dagger_id Y)
  by_contra! h
  apply hf
  rw [← Category.id_comp f, ← d.sum_dagger_comp, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun a _ => by
    rw [Category.assoc, h (d.cls a).out inferInstance (d.v a), Limits.comp_zero]

variable (D) in
/-- The dagger of a C*-category is positive. -/
theorem isPositiveDagger_of_isCStarCat : IsPositiveDagger D := by
  intro X Y ν c hm hν
  obtain ⟨S, hS, w, hw⟩ := exists_simple_comp_ne_zero ν hm
  have hw₀ : w ≠ 0 := fun h => hw (by rw [h, Limits.zero_comp])
  have e : daggerInner (w ≫ ν) (w ≫ ν) = c * daggerInner w w := by
    apply smul_id_injective ℂ (id_nonzero S)
    change daggerInner (w ≫ ν) (w ≫ ν) • 𝟙 S = (c * daggerInner w w) • 𝟙 S
    rw [← comp_dagger_eq_daggerInner_smul, dagger_comp, Category.assoc, reassoc_of% hν,
      Linear.smul_comp, Category.id_comp, Linear.comp_smul, comp_dagger_eq_daggerInner_smul,
      smul_smul]
  obtain ⟨a0, ai⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg (w ≫ ν))
  obtain ⟨b0, bi⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg w)
  have ha : daggerInner (w ≫ ν) (w ≫ ν) = ((daggerInner (w ≫ ν) (w ≫ ν)).re : ℂ) :=
    Complex.ext rfl (by simpa using ai.symm)
  have hb : daggerInner w w = ((daggerInner w w).re : ℂ) :=
    Complex.ext rfl (by simpa using bi.symm)
  have hbne : daggerInner w w ≠ 0 := fun h => hw₀ ((daggerInner_self_eq_zero_iff w).1 h)
  have hane : daggerInner (w ≫ ν) (w ≫ ν) ≠ 0 := fun h =>
    hw ((daggerInner_self_eq_zero_iff _).1 h)
  refine ⟨(daggerInner (w ≫ ν) (w ≫ ν)).re / (daggerInner w w).re, div_pos ?_ ?_, ?_⟩
  · exact a0.lt_of_ne fun h => hane (by rw [ha, ← h, Complex.ofReal_zero])
  · exact b0.lt_of_ne fun h => hbne (by rw [hb, ← h, Complex.ofReal_zero])
  · rw [Complex.ofReal_div, ← ha, ← hb, e, mul_div_cancel_right₀ _ hbne]

end CStar

/-- The dagger of a unitary fusion category is positive. -/
theorem isPositiveDagger_of_isUnitaryFusion (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] :
    IsPositiveDagger C :=
  isPositiveDagger_of_isCStarCat C

end TensorCat
