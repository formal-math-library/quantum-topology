/-
The homology of a mapping cone next to a degree where the map is injective.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of a mapping cone

For a map of cochain complexes `f : K ⟶ L` the homology of the cone in degree `n` is the cokernel
of `H^n f` as soon as `H^(n+1) f` is injective.  For the restriction of cochains from a space to
the nearby fibre these are the classes of the fibre modulo those of the space.

## Main results

* `FarTopology.SkeinFloer.exact_homologyMap_coneInr`.
* `FarTopology.SkeinFloer.isIso_homologySequenceδ_mappingCone`: the case of an acyclic target.
* `FarTopology.SkeinFloer.surjective_homologyMap_coneInr`,
  `FarTopology.SkeinFloer.homologyMap_coneInr_eq_zero_iff`: the case of modules.
-/

universe v u

open CategoryTheory Limits CochainComplex

noncomputable section

namespace FarTopology.SkeinFloer

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {K L : CochainComplex C ℤ} (f : K ⟶ L)
  (n : ℤ)

/-- The composite of the map and the inclusion in its cone vanishes in homology. -/
theorem homologyMap_comp_coneInr :
    HomologicalComplex.homologyMap f n ≫ HomologicalComplex.homologyMap (mappingCone.inr f) n =
      0 :=
  ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((HomologicalComplex.homotopyCofiber.inrCompHomotopy f
      fun p => ⟨p - 1, sub_add_cancel p 1⟩).homologyMap_eq n)).trans
    (HomologicalComplex.homologyMap_zero _ _ n)

/-- The homology of the target, the source and the cone form an exact sequence. -/
theorem exact_homologyMap_coneInr :
    (ShortComplex.mk _ _ (homologyMap_comp_coneInr f n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequence_exact₂ _
      (HomotopyCategory.mappingCone_triangleh_distinguished f) n)
  let e := HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n
  exact ShortComplex.isoMk (e.app K) (e.app L) (e.app _) (e.hom.naturality f).symm
    (e.hom.naturality (mappingCone.inr f)).symm

/-- Where the map is injective one degree up, the inclusion in the cone is surjective. -/
theorem epi_homologyMap_coneInr [Mono (HomologicalComplex.homologyMap f (n + 1))] :
    Epi (HomologicalComplex.homologyMap (mappingCone.inr f) n) := by
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let e := fun i => HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i
  have hd := HomotopyCategory.mappingCone_triangleh_distinguished f
  have h1 : Mono ((H.shift (n + 1)).map (mappingCone.triangleh f).mor₁) :=
    @mono_of_mono_fac _ _ _ _ _ _ _ _
      (mono_comp' ((e (n + 1)).app K).isIso_hom.mono_of_iso
        (inferInstanceAs (Mono (HomologicalComplex.homologyMap f (n + 1)))))
      ((e (n + 1)).hom.naturality f)
  have h2 : Epi ((H.shift n).map (mappingCone.triangleh f).mor₂) :=
    (H.homologySequence_epi_shift_map_mor₂_iff _ hd n (n + 1) rfl).2
      ((H.homologySequence_mono_shift_map_mor₁_iff _ hd n (n + 1) rfl).1 h1)
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _
    (epi_comp' h2 (((e n).app (mappingCone f)).isIso_hom.epi_of_iso))
    ((e n).hom.naturality (mappingCone.inr f)).symm

/-- Where the target is acyclic next to `n`, the connecting map from the homology of the cone to
that of the source one degree up is an isomorphism. -/
theorem isIso_homologySequenceδ_mappingCone (hL : IsZero (L.homology n))
    (hL' : IsZero (L.homology (n + 1))) :
    IsIso ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
      (mappingCone.triangleh f) n (n + 1) rfl) := by
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  have hd := HomotopyCategory.mappingCone_triangleh_distinguished f
  have hz : ∀ i, IsZero (L.homology i) →
      IsZero ((H.shift i).obj (mappingCone.triangleh f).obj₂) := fun i hi =>
    hi.of_iso ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) i).app L)
  have := (H.homologySequence_exact₃ _ hd n (n + 1) rfl).mono_g ((hz n hL).eq_of_src _ _)
  have := (H.homologySequence_exact₁ _ hd n (n + 1) rfl).epi_f ((hz _ hL').eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Abelian

section Module

variable {R : Type u} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L) (n : ℤ)

/-- A class of the target dies in the cone exactly when it comes from the source. -/
theorem homologyMap_coneInr_eq_zero_iff (c : L.homology n) :
    HomologicalComplex.homologyMap (mappingCone.inr f) n c = 0 ↔
      ∃ a, HomologicalComplex.homologyMap f n a = c :=
  ⟨fun h => (ShortComplex.moduleCat_exact_iff _).1 (exact_homologyMap_coneInr f n) c h,
    fun ⟨a, ha⟩ => ha ▸ ConcreteCategory.congr_hom (homologyMap_comp_coneInr f n) a⟩

/-- Where the map is injective one degree up, every class of the cone comes from the target. -/
theorem surjective_homologyMap_coneInr
    (h : Function.Injective (HomologicalComplex.homologyMap f (n + 1))) :
    Function.Surjective (HomologicalComplex.homologyMap (mappingCone.inr f) n) := by
  have := (ModuleCat.mono_iff_injective _).2 h
  exact (ModuleCat.epi_iff_surjective _).1 (epi_homologyMap_coneInr f n)

end Module

end FarTopology.SkeinFloer
