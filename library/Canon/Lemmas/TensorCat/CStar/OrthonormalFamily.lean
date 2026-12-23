/-
Orthonormal families of morphisms as orthonormal families of vectors.
-/
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.TensorCat.OrthonormalFamily

/-!
# Orthonormal families of morphisms

The morphisms from a simple object of a C*-category to another object have exactly one inner product
whose values are the scalars of the composites `u ≫ v†`. The orthonormal families of morphisms are
the orthonormal families of vectors of this inner product space.

## Main results

* `TensorCat.existsUnique_innerProductSpaceCore`: the inner product.
* `TensorCat.isOrthonormalFamily_iff_orthonormal`: the orthonormal families.
-/

open CategoryTheory

namespace TensorCat

open DaggerCategory

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The composites with adjoints give exactly one inner product of the morphisms from a simple
object to another object. -/
theorem existsUnique_innerProductSpaceCore [IsLocallyFinite ℂ C] [IsCStarCat C] (S Y : C)
    [Simple S] : ∃! c : InnerProductSpace.Core ℂ (S ⟶ Y),
      ∀ u v : S ⟶ Y, u ≫ dagger v = c.inner v u • 𝟙 S := by
  refine ⟨homInnerCore S Y, comp_dagger_eq_daggerInner_smul, fun c hc => ?_⟩
  have h : c.inner = (homInnerCore S Y).inner := by
    ext u v
    exact smul_id_injective ℂ (id_nonzero S)
      ((hc v u).symm.trans (comp_dagger_eq_daggerInner_smul v u))
  obtain ⟨⟨⟨f⟩, _, _, _, _⟩, _⟩ := c
  obtain rfl : f = _ := h
  rfl

/-- A family of morphisms is orthonormal exactly when it is an orthonormal family of vectors for an
inner product whose values are the scalars of the composites with adjoints. -/
theorem isOrthonormalFamily_iff_orthonormal {S Y : C} (hS : 𝟙 S ≠ 0)
    {c : InnerProductSpace.Core ℂ (S ⟶ Y)} (hc : ∀ u v : S ⟶ Y, u ≫ dagger v = c.inner v u • 𝟙 S)
    {ι : Type w} [DecidableEq ι] {v : ι → (S ⟶ Y)} :
    letI := c.toNormedAddCommGroup
    letI := InnerProductSpace.ofCore c.toCore
    IsOrthonormalFamily v ↔ Orthonormal ℂ v := by
  let _ : NormedAddCommGroup (S ⟶ Y) := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (S ⟶ Y) := .ofCore c.toCore
  rw [orthonormal_iff_ite, forall_comm]
  refine forall₂_congr fun i j => ?_
  have h : (if j = i then (1 : ℂ) else 0) • 𝟙 S = if i = j then 𝟙 S else 0 := by
    rw [ite_smul, one_smul, zero_smul, if_congr eq_comm rfl rfl]
  rw [hc, ← h]
  exact (smul_id_injective ℂ hS).eq_iff

end TensorCat
