/-
The eigenvalues of a self-braiding are those on simple summands.
-/
import Canon.CategoryTheory.Abelian.Semisimple
import Canon.TensorCat.BraidingEigenvalues
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Eigenvalues of a self-braiding on simple summands

* `TensorCat.mem_braidingEigenvalues_iff_exists_simple`: in a semisimple abelian category the
  eigenvalues of the braiding `c_{Y,Y}` are the scalars by which it acts on the simple subobjects
  of `Y ⊗ Y`.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In a semisimple abelian category `μ` is an eigenvalue of the braiding `c_{Y,Y}` exactly when
`c_{Y,Y}` is `μ` times the identity on a simple subobject `S` of `Y ⊗ Y`. -/
theorem mem_braidingEigenvalues_iff_exists_simple (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Abelian.IsSemisimple C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (Y : C) (μ : k) :
    μ ∈ braidingEigenvalues k Y ↔
      ∃ (S : C) (i : S ⟶ Y ⊗ Y), Simple S ∧ Mono i ∧ i ≫ (β_ Y Y).hom = μ • i := by
  refine ⟨?_, fun ⟨S, i, hS, hi, h⟩ => ⟨S, i, fun h0 => id_nonzero S ?_, h⟩⟩
  · rintro ⟨W, f, hf, h⟩
    obtain ⟨S, j, hS, hj⟩ : ∃ (S : C) (j : S ⟶ W), Simple S ∧ j ≫ f ≠ 0 := by
      by_contra! H
      obtain ⟨n, S, hS, ⟨e⟩⟩ | ⟨-, ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ :=
        Abelian.IsSemisimple.exists_iso_sum W
      · refine hf ((cancel_epi e.inv).1 (biproduct.hom_ext' _ _ fun i => ?_))
        simpa using H (S i) (biproduct.ι S i ≫ e.inv) (hS i)
      · refine hf ((cancel_epi e.inv).1 (hc.hom_ext fun i => ?_))
        simpa using H (S i.as) (c.ι.app i ≫ e.inv) (hS i.as)
    exact ⟨S, j ≫ f, hS, mono_of_nonzero_from_simple hj, by
      rw [Category.assoc, h, Linear.comp_smul]⟩
  · rw [← cancel_mono i, h0, comp_zero, comp_zero]

end TensorCat
