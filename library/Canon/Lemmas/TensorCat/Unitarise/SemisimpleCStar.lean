import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.CStar.Defs

/-!
# Categories with a proper dagger and finite-dimensional morphism spaces

In a `ℂ`-linear category with a dagger such that `f† ≫ f = 0` only for `f = 0` and with
finite-dimensional spaces of endomorphisms every morphism `f` has a range projection: a
self-adjoint idempotent `f ≫ g` that fixes `f`. So every morphism is regular, every idempotent
is similar to an orthogonal projection, and if the orthogonal projections split and the finite
biproducts exist the category is semisimple and locally finite abelian.

## Main results

* `TensorCat.exists_rangeProjection`: the range projection of a morphism.
* `TensorCat.isIdempotentComplete_of_projections_split`: the splitting of all idempotents from
  that of the orthogonal projections.
* `TensorCat.isSemisimple_of_proper_dagger`: semisimplicity.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- With a proper dagger, a morphism `f` whose source has finite-dimensional endomorphisms has
a range projection: a self-adjoint idempotent `q = f ≫ g` with `q ≫ f = f`. -/
theorem exists_rangeProjection
    (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0) {X Y : D} (f : X ⟶ Y)
    [FiniteDimensional ℂ (X ⟶ X)] :
    ∃ g : Y ⟶ X, dagger (f ≫ g) = f ≫ g ∧ (f ≫ g) ≫ (f ≫ g) = f ≫ g ∧
      (f ≫ g) ≫ f = f := by
  obtain ⟨a, ha⟩ : ∃ a, a = f ≫ dagger f := ⟨_, rfl⟩
  have hsa : dagger a = a := by rw [ha, dagger_comp, dagger_dagger]
  -- composition with `a` and with its square have the same kernel, hence the same range
  let L : (X ⟶ X) →ₗ[ℂ] (X ⟶ X) := Linear.leftComp ℂ X a
  have hker : LinearMap.ker (L ∘ₗ L) = LinearMap.ker L := by
    refine le_antisymm (fun u hu => ?_) (LinearMap.ker_le_ker_comp L L)
    have hu' : a ≫ a ≫ u = 0 := hu
    refine hproper (a ≫ u) ?_
    rw [dagger_comp, hsa, Category.assoc, hu', Limits.comp_zero]
  have hrange : LinearMap.range (L ∘ₗ L) = LinearMap.range L := by
    refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range L L) ?_
    have h₁ := LinearMap.finrank_range_add_finrank_ker (L ∘ₗ L)
    have h₂ := LinearMap.finrank_range_add_finrank_ker L
    rw [hker] at h₁
    omega
  obtain ⟨c, hc⟩ : a ∈ LinearMap.range (L ∘ₗ L) := hrange ▸ ⟨𝟙 X, Category.comp_id a⟩
  replace hc : a ≫ a ≫ c = a := hc
  have hq : dagger (a ≫ c) ≫ (a ≫ c) = dagger (a ≫ c) := by
    rw [dagger_comp, hsa, Category.assoc, hc]
  have hqsa : dagger (a ≫ c) = a ≫ c := by
    have h := congrArg dagger hq
    rw [dagger_comp, dagger_dagger] at h
    exact hq.symm.trans h
  have hqq : (a ≫ c) ≫ (a ≫ c) = a ≫ c := by
    conv_lhs => arg 1; rw [← hqsa]
    exact hq.trans hqsa
  have hqa : (a ≫ c) ≫ a = a := by
    have h := congrArg dagger hc
    rwa [dagger_comp, hqsa, hsa] at h
  have hqf : (a ≫ c) ≫ f = f := by
    obtain ⟨u, hu⟩ : ∃ u, u = (a ≫ c) ≫ f - f := ⟨_, rfl⟩
    have h1 : u ≫ dagger f = 0 := by
      rw [hu, Preadditive.sub_comp, Category.assoc, ← ha, hqa, sub_self]
    have h2 : u ≫ dagger u = 0 := by
      conv_lhs => arg 2; rw [hu]
      rw [map_sub, dagger_comp, Preadditive.comp_sub, ← Category.assoc, h1, zero_comp, sub_self]
    have h3 : dagger u = 0 := hproper (dagger u) (by rw [dagger_dagger]; exact h2)
    have h4 : u = 0 := by rw [← dagger_dagger u, h3, map_zero]
    exact sub_eq_zero.1 (hu.symm.trans h4)
  refine ⟨dagger f ≫ c, ?_⟩
  have hg : f ≫ dagger f ≫ c = a ≫ c := by rw [ha, Category.assoc]
  rw [hg]
  exact ⟨hqsa, hqq, hqf⟩

/-- With a proper dagger and finite-dimensional endomorphisms, every morphism is regular. -/
theorem exists_regular_of_proper_dagger
    (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
    (hend : ∀ X : D, Module.Finite ℂ (X ⟶ X)) {X Y : D} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have := hend X
  obtain ⟨g, -, -, hg⟩ := exists_rangeProjection hproper f
  exact ⟨g, (Category.assoc _ _ _).symm.trans hg⟩

/-- With a proper dagger and finite-dimensional endomorphisms, all idempotents split as soon
as the self-adjoint ones do. -/
theorem isIdempotentComplete_of_projections_split
    (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
    (hend : ∀ X : D, Module.Finite ℂ (X ⟶ X))
    (hsplit : ∀ ⦃X : D⦄ (p : X ⟶ X), p ≫ p = p → dagger p = p →
      ∃ (Z : D) (i : Z ⟶ X) (r : X ⟶ Z), i ≫ r = 𝟙 Z ∧ r ≫ i = p) :
    IsIdempotentComplete D := by
  refine ⟨fun X e he => ?_⟩
  have := hend X
  obtain ⟨g, hsa, hqq, hqe⟩ := exists_rangeProjection hproper e
  obtain ⟨Z, i, r, hir, hri⟩ := hsplit (e ≫ g) hqq hsa
  have heq : e ≫ e ≫ g = e ≫ g := by rw [← Category.assoc, he]
  refine ⟨Z, i ≫ e, r, ?_, ?_⟩
  · calc (i ≫ e) ≫ r = (i ≫ e) ≫ r ≫ i ≫ r := by rw [hir, Category.comp_id]
      _ = i ≫ (e ≫ r ≫ i) ≫ r := by simp only [Category.assoc]
      _ = i ≫ (r ≫ i) ≫ r := by rw [hri, heq]
      _ = 𝟙 Z := by rw [Category.assoc, reassoc_of% hir, hir]
  · rw [← Category.assoc, hri]
    exact hqe

/-- A category with a proper dagger, finite-dimensional endomorphism spaces and split orthogonal
projections is semisimple. -/
theorem isSemisimple_of_proper_dagger
    (hproper : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0)
    (hend : ∀ X : D, Module.Finite ℂ (X ⟶ X))
    (hsplit : ∀ ⦃X : D⦄ (p : X ⟶ X), p ≫ p = p → dagger p = p →
      ∃ (Z : D) (i : Z ⟶ X) (r : X ⟶ Z), i ≫ r = 𝟙 Z ∧ r ≫ i = p) :
    IsSemisimple D := by
  have := isIdempotentComplete_of_projections_split hproper hend hsplit
  exact SemisimpleAbelian.isSemisimple_of_regular ℂ
    (fun f => exists_regular_of_proper_dagger hproper hend f) hend

end TensorCat
