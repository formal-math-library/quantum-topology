/-
The morphisms into a simple object as linear forms on the morphisms out of it.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Morphisms into a simple object

For a simple object `y` of a semisimple category over an algebraically closed field, composition
pairs the morphisms `y ⟶ T` and `T ⟶ y` perfectly, with values in the endomorphisms of `y`, which
are the scalars.

* `TensorCat.exists_comp_eq_smul_id`: every linear form on the morphisms `y ⟶ T` is composition with
  a morphism `T ⟶ y`.
* `TensorCat.homToSimpleEquiv`: the perfect pairing.
-/

universe w v u

noncomputable section

namespace TensorCat

open CategoryTheory Limits

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D] [IsSemisimple D]

/-- For every linear form on the morphisms from a simple object there is a morphism back that
has its values. -/
theorem exists_comp_eq_smul_id (T y : D) [Simple y] (φ : (y ⟶ T) →ₗ[k] k) :
    ∃ P : T ⟶ y, ∀ f : y ⟶ T, f ≫ P = φ f • 𝟙 y := by
  classical
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  obtain ⟨d⟩ := nonempty_decomposition_out k T
  refine ⟨∑ t, d.π t ≫ if h : Nonempty ((d.idx t).out ≅ y) then
      φ (h.some.inv ≫ d.ι t) • h.some.hom else 0, fun f => ?_⟩
  calc f ≫ ∑ t, d.π t ≫ _ = ∑ t, φ (f ≫ d.π t ≫ d.ι t) • 𝟙 y := by
        rw [Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Category.assoc, ← Category.assoc f (d.π t) (d.ι t)]
        generalize f ≫ d.π t = g
        by_cases h : Nonempty ((d.idx t).out ≅ y)
        · obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k y)
            (g ≫ h.some.hom)
          obtain rfl : g = c • h.some.inv := by
            rw [← Category.comp_id g, ← h.some.hom_inv_id, ← Category.assoc, ← hc,
              Linear.smul_comp, Category.id_comp]
          simp [dif_pos h, smul_smul, mul_comm]
        · obtain rfl : g = 0 := by
            by_contra hg
            have := isIso_of_hom_simple hg
            exact h ⟨(asIso g).symm⟩
          simp
    _ = φ f • 𝟙 y := by
        rw [← Finset.sum_smul, ← map_sum, ← Preadditive.comp_sum, d.total, Category.comp_id]

/-- Composition of the morphisms from and to a simple object is a perfect pairing. -/
theorem bijective_comp_simple (T y : D) [Simple y] :
    Function.Bijective (Linear.comp y T y : (y ⟶ T) →ₗ[k] (T ⟶ y) →ₗ[k] (y ⟶ y)).flip := by
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    obtain ⟨d⟩ := nonempty_decomposition_out k T
    rw [← Category.id_comp P, ← d.total, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra h
    have hι : d.ι t ≫ P ≠ 0 := fun h0 => h (by rw [Category.assoc, h0, comp_zero])
    have := isIso_of_hom_simple hι
    refine id_nonzero y ?_
    rw [← IsIso.inv_hom_id (d.ι t ≫ P), ← Category.assoc]
    exact LinearMap.congr_fun hP (inv (d.ι t ≫ P) ≫ d.ι t)
  · intro φ
    let e := LinearEquiv.ofBijective (Algebra.linearMap k (End y))
      (IsLocallyFinite.bijective_algebraMap_end k y)
    obtain ⟨P, hP⟩ := exists_comp_eq_smul_id k T y (e.symm.toLinearMap ∘ₗ φ)
    refine ⟨P, LinearMap.ext fun f => (hP f).trans ?_⟩
    rw [← algebraMap_end_apply]
    exact e.apply_symm_apply (φ f)

/-- A morphism `P : T ⟶ y` to a simple object is a linear map from the morphisms `f : y ⟶ T` to the
endomorphisms of `y`, which sends `f` to `f ≫ P`: in a semisimple category over an algebraically
closed field this is a bijection. -/
def homToSimpleEquiv (T y : D) [Simple y] : (T ⟶ y) ≃ₗ[k] (y ⟶ T) →ₗ[k] (y ⟶ y) :=
  LinearEquiv.ofBijective (Linear.comp y T y).flip (bijective_comp_simple k T y)

/-- The composite with the morphism to `y` that a linear map gives is the value of this map. -/
theorem comp_homToSimpleEquiv_symm (T y : D) [Simple y] (φ : (y ⟶ T) →ₗ[k] (y ⟶ y)) (f : y ⟶ T) :
    f ≫ (homToSimpleEquiv k T y).symm φ = φ f :=
  LinearMap.congr_fun ((homToSimpleEquiv k T y).apply_symm_apply φ) f

end TensorCat
