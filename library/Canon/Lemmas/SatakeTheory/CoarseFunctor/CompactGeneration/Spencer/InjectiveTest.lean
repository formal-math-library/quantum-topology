import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Quasi-isomorphisms are tested on maps to injective objects

In an abelian category with enough injectives a map of complexes is a quasi-isomorphism as soon as
composition with it is bijective on the cohomology of the maps to injective objects.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.quasiIsoAt_of_injective`
-/

universe v u

open CategoryTheory Category Limits

namespace SatakeTheory.CoarseFunctor.Spencer

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] {ι : Type*}
  {c : ComplexShape ι} {X Y : HomologicalComplex C c} (u : X ⟶ Y)

/-- **A map of complexes is a quasi-isomorphism in a degree if composition with it is bijective on
the cohomology of the maps to injective objects.** -/
theorem quasiIsoAt_of_injective (i j k : ι) (hi : c.prev j = i) (hk : c.next j = k)
    (hsurj : ∀ (I : C) [Injective I] (f : X.X j ⟶ I), X.d i j ≫ f = 0 →
      ∃ g : Y.X j ⟶ I, Y.d i j ≫ g = 0 ∧ ∃ h : X.X k ⟶ I, f = u.f j ≫ g + X.d j k ≫ h)
    (hinj : ∀ (I : C) [Injective I] (g : Y.X j ⟶ I), Y.d i j ≫ g = 0 →
      ∀ h : X.X k ⟶ I, u.f j ≫ g = X.d j k ≫ h → ∃ h' : Y.X k ⟶ I, g = Y.d j k ≫ h') :
    QuasiIsoAt u j := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (HomologicalComplex.homologyMap u j) := by
    refine (HomologicalComplex.mono_homologyMap_iff_up_to_refinements u i j k hi hk).2
      fun A x hx y hy => ?_
    let S := ShortComplex.mk (X.d i j) (cokernel.π (X.d i j)) (cokernel.condition _)
    obtain ⟨g, hg, h, hf⟩ := hsurj (Injective.under S.X₃) (S.g ≫ Injective.ι S.X₃) (by
      rw [← assoc, S.zero, zero_comp])
    refine (ShortComplex.exact_cokernel (X.d i j)).exact_up_to_refinements x ?_
    rw [← cancel_mono (Injective.ι S.X₃), assoc]
    change x ≫ S.g ≫ Injective.ι S.X₃ = _
    rw [hf, Preadditive.comp_add, reassoc_of% hy, hg, comp_zero, reassoc_of% hx, zero_comp,
      add_zero, zero_comp]
  have : Epi (HomologicalComplex.homologyMap u j) := by
    refine (HomologicalComplex.epi_homologyMap_iff_up_to_refinements u i j k hi hk).2
      fun A y hy => ?_
    let m : kernel (X.d j k) ⊞ Y.X i ⟶ Y.X j := biprod.desc (kernel.ι _ ≫ u.f j) (Y.d i j)
    let S := ShortComplex.mk m (cokernel.π m) (cokernel.condition _)
    have hm : m ≫ S.g ≫ Injective.ι S.X₃ = 0 := by
      rw [← assoc, S.zero, zero_comp]
    have hK : (ShortComplex.mk _ _ (kernel.condition (X.d j k))).Exact :=
      ShortComplex.exact_kernel (X.d j k)
    have h₁ : kernel.ι (X.d j k) ≫ u.f j ≫ S.g ≫ Injective.ι S.X₃ = 0 := by
      have := biprod.inl ≫= hm
      rwa [comp_zero, biprod.inl_desc_assoc, assoc] at this
    obtain ⟨h', hh⟩ := hinj (Injective.under S.X₃) (S.g ≫ Injective.ι S.X₃) (by
      have := biprod.inr ≫= hm
      rwa [comp_zero, biprod.inr_desc_assoc] at this) (hK.descToInjective _ h₁)
      (hK.comp_descToInjective _ h₁).symm
    obtain ⟨A', π, hπ, z, hz⟩ := (ShortComplex.exact_cokernel m).exact_up_to_refinements y (by
      rw [← cancel_mono (Injective.ι S.X₃), assoc]
      change y ≫ S.g ≫ Injective.ι S.X₃ = _
      rw [hh, reassoc_of% hy, zero_comp, zero_comp])
    refine ⟨A', π, hπ, z ≫ biprod.fst ≫ kernel.ι _, by simp, z ≫ biprod.snd, ?_⟩
    exact hz.trans (by simp [m, biprod.desc_eq])
  exact isIso_of_mono_of_epi _

end SatakeTheory.CoarseFunctor.Spencer
