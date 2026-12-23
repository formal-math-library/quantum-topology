import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Bounds for the rank of a module from its semilinear images

Let `R` be a domain, `K` a field that contains it and `S` an `R`-module. If the image of a
semilinear map from `S` to a vector space over `K` spans it, the dimension of this space is at most
the rank of `S`.

## Main results

* `LinearMap.finrank_le_of_span_range_eq_top`: the bound.
* `LinearMap.not_finiteDimensional_of_forall_span_range`: a module with images of this kind in
  spaces of any large dimension has infinite rank.
-/

open TensorProduct

variable {R K S V : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [AddCommGroup S] [Module R S] [AddCommGroup V] [Module K V]

/-- The dimension of a space over `K` spanned by a semilinear image of `S` is at most the rank of
`S`. -/
theorem LinearMap.finrank_le_of_span_range_eq_top (f : S →ₛₗ[algebraMap R K] V)
    (hf : Submodule.span K (Set.range f) = ⊤)
    [FiniteDimensional (FractionRing R) (FractionRing R ⊗[R] S)] :
    Module.finrank K V ≤ Module.finrank (FractionRing R) (FractionRing R ⊗[R] S) := by
  let _ : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  have : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let _ : Module R V := Module.compHom V (algebraMap R K)
  have : IsScalarTower R K V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : K ⊗[R] S →ₗ[K] V := LinearMap.liftBaseChange K
    ({ toFun := f, map_add' := map_add f, map_smul' := map_smulₛₗ f } : S →ₗ[R] V)
  let e := AlgebraTensorModule.cancelBaseChange R (FractionRing R) K K S
  have hg : LinearMap.range (g ∘ₗ e.toLinearMap) = ⊤ := by
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, eq_top_iff, ← hf, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)⟩
  exact (LinearMap.finrank_le_finrank_of_surjective (LinearMap.range_eq_top.1 hg)).trans_eq
    (Module.finrank_baseChange)

/-- A module with semilinear images that span spaces of any large dimension has infinite rank. -/
theorem LinearMap.not_finiteDimensional_of_forall_span_range (h : ∀ n : ℕ, ∃ (V : Type*)
    (_ : AddCommGroup V) (_ : Module K V) (f : S →ₛₗ[algebraMap R K] V),
      Submodule.span K (Set.range f) = ⊤ ∧ n ≤ Module.finrank K V) :
    ¬ FiniteDimensional (FractionRing R) (FractionRing R ⊗[R] S) := fun _ => by
  obtain ⟨V, _, _, f, hf, hn⟩ := h (Module.finrank (FractionRing R) (FractionRing R ⊗[R] S) + 1)
  exact absurd (f.finrank_le_of_span_range_eq_top hf) (by omega)
