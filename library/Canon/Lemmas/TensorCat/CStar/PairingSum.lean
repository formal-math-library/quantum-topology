import Canon.Lemmas.TensorCat.CStar.Conjugate.Basic
import Canon.Lemmas.TensorCat.CStar.OrthogonalSum
import Canon.Lemmas.TensorCat.CStar.Trace
import Canon.Lemmas.TensorCat.ExactPairingSum

/-!
# C*-fusion categories: the pairing of an orthogonal sum

Suppose that every class `i` of simple objects of a unitary fusion category in the sense of
C*-categories has a dual class and an exact pairing of the chosen objects whose coevaluation and
evaluation have norm squared `w i`.  Then every object `a` has an exact pairing whose right and
left traces are the weighted trace with the weights `w`
(`TensorCat.exists_exactPairing_trace_eq_wTrace`): decompose `a` isometrically into simple
objects, take the orthogonal sum of their duals and add the pairings of the summands.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Direct sums of normalized pairings: if every class `i` of simple objects has a dual class
`dc i` and an exact pairing `P i` of the chosen objects whose coevaluation and evaluation have
norm squared `w i`, every object `a` has an exact pairing whose right and left traces are the
weighted trace with the weights `w`. -/
theorem exists_exactPairing_trace_eq_wTrace (dc : SimpleClass C → SimpleClass C)
    (P : ∀ i, ExactPairing i.out (dc i).out) (w : SimpleClass C → ℝ)
    (hη : ∀ i, (P i).coevaluation' ≫ dagger (P i).coevaluation' = (w i : ℂ) • 𝟙 (𝟙_ C))
    (hε : ∀ i, dagger (P i).evaluation' ≫ (P i).evaluation' = (w i : ℂ) • 𝟙 (𝟙_ C)) (a : C) :
    ∃ (a' : C) (p : ExactPairing a a'), rightTr p = wTrace w a ∧ leftTr p = wTrace w a := by
  classical
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  obtain ⟨d⟩ := nonempty_isometricDecomposition a
  obtain ⟨a', u, hu1, hu0, hu⟩ := exists_isometries_of_simpleClass fun j : d.J => dc (d.cls j)
  let _ : ∀ j : d.J, ExactPairing (d.cls j).out (dc (d.cls j)).out := fun j => P (d.cls j)
  let p : ExactPairing a a' := exactPairingOfSum (T := fun j : d.J => (d.cls j).out)
    (T' := fun j : d.J => (dc (d.cls j)).out) d.v (fun j => dagger (d.v j)) u
    (fun j => dagger (u j)) d.comp_dagger_self d.comp_dagger_of_ne d.sum_dagger_comp hu1 hu0 hu
  refine ⟨a', p, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ((rightTr_smul_id p x).trans ?_)
    have hterm : ∀ j k : d.J,
        ((P (d.cls j)).coevaluation' ≫ (d.v j ⊗ₘ u j)) ≫ x ▷ a' ≫
          dagger ((P (d.cls k)).coevaluation' ≫ (d.v k ⊗ₘ u k)) =
        if j = k then ((w (d.cls j) : ℂ) * daggerInner (d.v j ≫ x) (d.v j)) • 𝟙 (𝟙_ C)
        else 0 := by
      intro j k
      rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, Category.assoc, ← tensorHom_id,
        ← Category.assoc (d.v j ⊗ₘ u j), tensorHom_comp_tensorHom, ← Category.assoc (_ ⊗ₘ _),
        tensorHom_comp_tensorHom, Category.comp_id]
      by_cases h : j = k
      · subst h
        rw [if_pos rfl, hu1, Category.assoc, d.comp_comp_dagger_self x j, tensorHom_id,
          MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, hη, smul_smul, mul_comm]
      · rw [if_neg h, hu0 j k h, MonoidalPreadditive.tensor_zero, Limits.zero_comp,
          Limits.comp_zero]
    show sumCoevaluation d.v u ≫ x ▷ a' ≫ dagger (sumCoevaluation d.v u) = _
    rw [sumCoevaluation, map_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_sum]
    rw [wTrace_eq_sum w d x, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · exact (hterm j j).trans (if_pos rfl)
    · intro k _ hk
      exact (hterm j k).trans (if_neg (Ne.symm hk))
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ((leftTr_smul_id p x).trans ?_)
    have hterm : ∀ j k : d.J,
        dagger ((dagger (u j) ⊗ₘ dagger (d.v j)) ≫ (P (d.cls j)).evaluation') ≫ a' ◁ x ≫
          (dagger (u k) ⊗ₘ dagger (d.v k)) ≫ (P (d.cls k)).evaluation' =
        if j = k then ((w (d.cls j) : ℂ) * daggerInner (d.v j ≫ x) (d.v j)) • 𝟙 (𝟙_ C)
        else 0 := by
      intro j k
      rw [dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_dagger, dagger_dagger,
        Category.assoc, ← id_tensorHom, ← Category.assoc (𝟙 a' ⊗ₘ x), tensorHom_comp_tensorHom,
        ← Category.assoc (u j ⊗ₘ d.v j), tensorHom_comp_tensorHom, Category.id_comp]
      by_cases h : j = k
      · subst h
        rw [if_pos rfl, hu1, d.comp_comp_dagger_self x j, id_tensorHom,
          MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, hε, smul_smul, mul_comm]
      · rw [if_neg h, hu0 j k h, MonoidalPreadditive.zero_tensor, Limits.zero_comp,
          Limits.comp_zero]
    show dagger (sumEvaluation (fun j => dagger (d.v j)) (fun j => dagger (u j))) ≫ a' ◁ x ≫
      sumEvaluation (fun j => dagger (d.v j)) (fun j => dagger (u j)) = _
    rw [sumEvaluation, map_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_sum]
    rw [wTrace_eq_sum w d x, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · exact (hterm j j).trans (if_pos rfl)
    · intro k _ hk
      exact (hterm j k).trans (if_neg (Ne.symm hk))
    · intro hj
      exact absurd (Finset.mem_univ j) hj

end TensorCat
