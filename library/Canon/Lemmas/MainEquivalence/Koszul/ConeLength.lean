import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Length

/-!
# The length of the homology of a cone

The homology of the cone of a map `f` of cochain complexes is an extension of the kernel of `f` on
homology in the next degree by the cokernel of `f` on homology.

## Main results

* `CochainComplex.exists_exact_homology_mappingCone`
* `CochainComplex.length_homology_mappingCone`
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Exactness is invariant under isomorphisms. -/
theorem exists_exact_of_iso {S : ShortComplex C} (hS : S.Exact) {A B D : C} {a : A ⟶ B} {b : B ⟶ D}
    (i : S.X₁ ≅ A) (j : S.X₂ ≅ B) (k : S.X₃ ≅ D) (ha : S.f ≫ j.hom = i.hom ≫ a)
    (hb : S.g ≫ k.hom = j.hom ≫ b) : ∃ w, (ShortComplex.mk a b w).Exact :=
  ⟨by rw [← cancel_epi i.hom, ← reassoc_of% ha, ← hb, S.zero_assoc, zero_comp, comp_zero],
    ShortComplex.exact_of_iso (ShortComplex.isoMk i j k ha.symm hb.symm) hS⟩

variable {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)

/-- The homology of a cone lies between the homology of the target and that of the source. -/
theorem exists_exact_homology_mappingCone :
    ∃ d : (mappingCone f).homology n ⟶ K.homology (n + 1),
      (∃ w, (ShortComplex.mk (homologyMap f n) (homologyMap (mappingCone.inr f) n) w).Exact) ∧
      (∃ w, (ShortComplex.mk (homologyMap (mappingCone.inr f) n) d w).Exact) ∧
      ∃ w, (ShortComplex.mk d (homologyMap f (n + 1)) w).Exact := by
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let e := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ)
  have hd := HomotopyCategory.mappingCone_triangleh_distinguished f
  have n₁ (i : ℤ) : (H.shift i).map (mappingCone.triangleh f).mor₁ ≫ (e i).hom.app L =
      (e i).hom.app K ≫ homologyMap f i := (e i).hom.naturality f
  have n₂ : (H.shift n).map (mappingCone.triangleh f).mor₂ ≫ (e n).hom.app (mappingCone f) =
      (e n).hom.app L ≫ homologyMap (mappingCone.inr f) n :=
    (e n).hom.naturality (mappingCone.inr f)
  have n₃ := ((e n).hom_inv_id_app_assoc (mappingCone f)
    (H.homologySequenceδ (mappingCone.triangleh f) n (n + 1) rfl ≫ (e (n + 1)).hom.app K)).symm
  exact ⟨_, exists_exact_of_iso (H.homologySequence_exact₂ _ hd n) ((e n).app K) ((e n).app L)
      ((e n).app _) (n₁ n) n₂,
    exists_exact_of_iso (H.homologySequence_exact₃ _ hd n (n + 1) rfl) ((e n).app L)
      ((e n).app _) ((e (n + 1)).app K) n₂ n₃,
    exists_exact_of_iso (H.homologySequence_exact₁ _ hd n (n + 1) rfl) ((e n).app _)
      ((e (n + 1)).app K) ((e (n + 1)).app L) n₃ (n₁ (n + 1))⟩

end Abelian

section Module

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) (n : ℤ)

/-- **The length of the homology of a cone** is that of a cokernel and of a kernel. -/
theorem length_homology_mappingCone :
    Module.length R ((mappingCone f).homology n) =
      Module.length R (L.homology n ⧸ LinearMap.range (homologyMap f n).hom) +
        Module.length R (LinearMap.ker (homologyMap f (n + 1)).hom) := by
  obtain ⟨d, ⟨w₁, h₁⟩, ⟨w₂, h₂⟩, w₃, h₃⟩ := exists_exact_homology_mappingCone f n
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h₁ h₂ h₃
  refine Module.length_eq_add_of_exact
    ((LinearMap.range (homologyMap f n).hom).liftQ (homologyMap (mappingCone.inr f) n).hom h₁.le)
    (d.hom.codRestrict (LinearMap.ker (homologyMap f (n + 1)).hom) fun x => h₃.le ⟨x, rfl⟩)
    ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot _ _ _ h₁.ge]
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := h₃.ge hx
    exact ⟨y, rfl⟩
  · rw [LinearMap.exact_iff, Submodule.range_liftQ, LinearMap.ker_codRestrict]
    exact h₂.symm

end Module

end CochainComplex

end
