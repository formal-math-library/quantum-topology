/-
The resolution by free modules as a replacement of complexes.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.CoverTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Totalisation

/-!
# The resolution by free modules as a replacement of complexes

The resolution by powers of the free cover is additive and keeps monomorphisms, so its totalisation
maps quasi-isomorphically to every complex, bounded or not.

## Main results

* `KernelCalculus.CategoryTheory.Linear.RightModule.totalisationCoverAug`, a natural
  quasi-isomorphism. -/

universe v

open CategoryTheory KernelCalculus.CategoryTheory Limits ComplexShape HomologicalComplex₂
  KernelCalculus.HomologicalComplex₂

noncomputable section

namespace KernelCalculus.CategoryTheory.Linear.RightModule

open _root_.CategoryTheory.Linear _root_.CategoryTheory.Linear.RightModule

open KernelCalculus

variable {k : Type v} [Field k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]

instance : (coverComplex k C).Additive where
  map_add {M N φ ψ} := HomologicalComplex.hom_ext _ _ fun p => by
    match p with
    | Int.negSucc n => exact powerMap_add φ ψ (n + 2)
    | Int.ofNat 0 => exact powerMap_add φ ψ 1
    | Int.ofNat (m + 1) => exact (isZero_zero _).eq_of_src _ _

instance : (freeCover k C).PreservesMonomorphisms where
  preserves f _ := (shortExact_map_familySum (corep k) (S := ShortComplex.mk f
    (cokernel.π f) (cokernel.condition f))
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }).mono_f

theorem mono_powerMap {M N : RightModule k C} (f : M ⟶ N) [Mono f] : ∀ n, Mono (powerMap f n)
  | 0 => ‹Mono f›
  | n + 1 =>
    have := mono_powerMap f n
    inferInstanceAs (Mono ((freeCover k C).map (powerMap f n)))

instance : (coverComplex k C).PreservesMonomorphisms where
  preserves {M N} f _ := by
    refine @HomologicalComplex.mono_of_mono_f _ _ _ _ _ _ _ _ fun p => ?_
    match p with
    | Int.negSucc n => exact mono_powerMap f (n + 2)
    | Int.ofNat 0 => exact mono_powerMap f 1
    | Int.ofNat (m + 1) => exact ⟨fun _ _ _ => (isZero_zero _).eq_of_tgt _ _⟩

variable (k C) in
/-- The totalised resolution maps to the complex. -/
def totalisationCoverAug :
    totalisation (coverComplex k C) ⟶ 𝟭 (CochainComplex (RightModule k C) ℤ) :=
  totalisationMap (coverComplexAug k C ≫ (Functor.leftUnitor _).inv) ≫
    (totalisationSingleIso (𝟭 (RightModule k C))).hom ≫
      (Functor.mapHomologicalComplexIdIso (RightModule k C) (up ℤ)).hom

/-- The augmentation is a quasi-isomorphism at every module. -/
theorem isQuasiIsoAt_coverComplexAug (M : RightModule k C) :
    (coverComplexAug k C ≫ (Functor.leftUnitor _).inv).IsQuasiIsoAt M := by
  rw [NatTrans.IsQuasiIsoAt, show (coverComplexAug k C ≫ (Functor.leftUnitor _).inv).app M =
    (coverComplexAug k C).app M from Category.comp_id _]
  exact quasiIso_coverComplexAug M

variable (k C) in
/-- **The totalised resolution is quasi-isomorphic to the complexes**, bounded or not. -/
theorem quasiIso_functorCategory_totalisationCoverAug :
    (HomologicalComplex.quasiIso (RightModule k C) (up ℤ)).functorCategory _
      (totalisationCoverAug k C) :=
  quasiIso_functorCategory_comp_iso (γ := totalisationCoverAug k C) rfl
    (quasiIso_totalisationMap_toSingle _ jointlyReflectIsomorphisms_valueAt _
      isQuasiIsoAt_coverComplexAug) inferInstance

/-- **The totalised resolution is quasi-isomorphic to the complex**, bounded or not. -/
theorem quasiIso_totalisationCoverAug (L : CochainComplex (RightModule k C) ℤ) :
    QuasiIso ((totalisationCoverAug k C).app L) :=
  (HomologicalComplex.mem_quasiIso_iff _).1 (quasiIso_functorCategory_totalisationCoverAug k C L)

end KernelCalculus.CategoryTheory.Linear.RightModule

end
