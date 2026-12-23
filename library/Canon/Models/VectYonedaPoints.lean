import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Canon.Models.VectYonedaPoints

open CategoryTheory MonoidalCategory

universe v u u'

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {C : Type u'} [Category.{v} C]
  [EnrichedOrdinaryCategory V C]

/-- Precomposition with the point of `f : a' ⟶ a` sends the point of `g : a ⟶ X` to the point
of `f ≫ g`. -/
theorem precomp_point {a' a X : C} (f : a' ⟶ a) (g : a ⟶ X) :
    eHomEquiv V g ≫ (λ_ (a ⟶[V] X)).inv ≫ eHomEquiv V f ▷ (a ⟶[V] X) ≫ eComp V a' a X =
      eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, tensorHom_def', leftUnitor_inv_naturality_assoc, Category.assoc]

/-- Postcomposition with the point of `f : b ⟶ b'` sends the point of `g : X ⟶ b` to the point
of `g ≫ f`. -/
theorem postcomp_point {X b b' : C} (g : X ⟶ b) (f : b ⟶ b') :
    eHomEquiv V g ≫ (ρ_ (X ⟶[V] b)).inv ≫ (X ⟶[V] b) ◁ eHomEquiv V f ≫ eComp V X b b' =
      eHomEquiv V (g ≫ f) := by
  rw [eHomEquiv_comp, tensorHom_def, unitors_inv_equal, rightUnitor_inv_naturality_assoc,
    Category.assoc]

end General

/-- No linear map `g : ℚ → ℚ` gives the second projection `ℚ² → ℚ` as `g ∘ fst`. -/
theorem fst_comp_ne_snd (g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :
    ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ) ≫ g ≠ ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ) := by
  intro h
  have h1 := congrArg (fun k => k.hom ((0, 1) : ℚ × ℚ)) h
  simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    LinearMap.coe_fst, Function.comp_apply, map_zero, LinearMap.snd_apply, zero_ne_one] at h1

/-- No linear map `g : ℚ → ℚ` gives the second inclusion `ℚ → ℚ²` as `inl ∘ g`. -/
theorem comp_inl_ne_inr (g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :
    g ≫ ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ) ≠ ModuleCat.ofHom (LinearMap.inr ℚ ℚ ℚ) := by
  intro h
  have h1 := congrArg (fun k : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℚ × ℚ) => (k.hom 1).2) h
  simp only [ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp,
    LinearMap.coe_inl, Function.comp_apply, LinearMap.coe_inr, zero_ne_one] at h1

/-- The dimension of the internal Hom `Hom(M, N)` in `ModuleCat ℚ` is the product of the
dimensions of `M` and `N`, for finite-dimensional `M` and `N`. -/
theorem finrank_ihom (M N : ModuleCat.{0} ℚ) [Module.Finite ℚ M] [Module.Finite ℚ N] :
    Module.finrank ℚ ((ihom M).obj N) = Module.finrank ℚ M * Module.finrank ℚ N :=
  (ModuleCat.homLinearEquiv (S := ℚ)).finrank_eq.trans (Module.finrank_linearMap ℚ ℚ M N)

/-- The line `Hom(ℚ, ℚ)` is not isomorphic to the plane `Hom(ℚ², ℚ)` in `ModuleCat ℚ`. -/
theorem not_iso_ihom_line_plane_left :
    ¬ Nonempty ((ihom (ModuleCat.of ℚ ℚ)).obj (ModuleCat.of ℚ ℚ) ≅
      (ihom (ModuleCat.of ℚ (ℚ × ℚ))).obj (ModuleCat.of ℚ ℚ)) := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [finrank_ihom, finrank_ihom] at h
  simp only [Module.finrank_self, Module.finrank_prod] at h
  norm_num at h

/-- The line `Hom(ℚ, ℚ)` is not isomorphic to the plane `Hom(ℚ, ℚ²)` in `ModuleCat ℚ`. -/
theorem not_iso_ihom_line_plane_right :
    ¬ Nonempty ((ihom (ModuleCat.of ℚ ℚ)).obj (ModuleCat.of ℚ ℚ) ≅
      (ihom (ModuleCat.of ℚ ℚ)).obj (ModuleCat.of ℚ (ℚ × ℚ))) := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [finrank_ihom, finrank_ihom] at h
  simp only [Module.finrank_self, Module.finrank_prod] at h
  norm_num at h

end Canon.Models.VectYonedaPoints
