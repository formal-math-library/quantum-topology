import Canon.Lemmas.FurtherTheory.IntegralTransform.Invariance
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.Models.FurtherTheorems.PerfectStacks.TransformExistence

/-!
# Uniqueness of integral transforms between perfect complexes

The functors of underlying infinity-categories of a perfect transform are restrictions of those of
the transform of quasi-coherent sheaves.  As that one is unique up to natural equivalence, so is the
perfect transform.

## Main results

* `FurtherTheorems.PerfectStacks.perfForget_underlyingInclusion`: the underlying functors.
* `FurtherTheorems.PerfectStacks.areNaturallyEquivalent_of_isPerfectTransform`: uniqueness.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet Opposite
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open IntegralKernel (kernelPullback IsPushforward IsRestrictedFamily)
open FurtherTheory.SimplicialModules
open FurtherTheory.IntegralTransform (marked marked_ι underlyingFunctor underlyingFunctor_ι)

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' Y : Prestack k} {f : X ⟶ Y} {g : X' ⟶ Y}

/-- Perfect complexes on `X`, as sheaves. -/
noncomputable abbrev perfSheaf (f : X ⟶ Y) :
    perfUnderlying f ⟶ (deltaUnderlying 1 (associativeMonoidal (qcProj X)) : SSet.{u + 1}) :=
  marked (perfMonoidalPullback_proj f) ≫
    fibreMap (perfInclusion X) (perfInclusion_proj X) (NDelta.corolla 1)

/-- The functors of underlying infinity-categories of a family of exact functors. -/
noncomputable abbrev perfForget {T : SSet.{u + 1}} (Ψ : T ⟶ (perfFunctors f g : SSet.{u + 1})) :
    perfUnderlying f ⊗ T ⟶ perfUnderlying g :=
  MonoidalClosed.uncurry (Ψ ≫ Subcomplex.homOfLE (inf_le_left : perfFunctors f g ≤
    linearFunctors (associativeMonoidal (perfProj Y)) (perfActing f) (perfActing g)) ≫
      FurtherTheory.linearFunctorsForget _ _ _)

/-- They are restrictions. -/
theorem perfForget_ι {T : SSet.{u + 1}} (Ψ : T ⟶ (perfFunctors f g : SSet.{u + 1})) :
    perfForget Ψ ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ▷ T ≫ MonoidalClosed.uncurry (Ψ ≫ (perfFunctors f g).ι) := by
  rw [perfForget, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    FurtherTheory.linearFunctorsForget, MonoidalClosed.uncurry_curry, Category.assoc,
    Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left]
  rfl

/-- The inclusion of modules keeps the sheaf of an object without acting complexes. -/
theorem underlyingInclusion_marked {S} (hS : IsModuleInclusion f S) :
    underlyingInclusion hS ≫ marked (qcMonoidalPullback_proj f) = perfSheaf f := by
  rw [← cancel_mono (Subcomplex.ι _), Category.assoc, marked_ι,
    reassoc_of% underlyingInclusion_ι hS, isModuleInclusion_source hS, perfSheaf, Category.assoc,
    fibreMap, Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc, marked_ι]

/-- The underlying functors of a restricted family are restrictions of those of sheaves. -/
theorem perfForget_underlyingInclusion {T : SSet.{u + 1}} {Φ : T ⟶ (cocontinuousLinearFunctors.{u}
      (associativeMonoidal (qcProj Y)) (qcActing f) (qcActing g) : SSet.{u + 1})} {S R}
    {Ψ : T ⟶ (perfFunctors f g : SSet.{u + 1})}
    (hS : IsModuleInclusion f S) (hR : IsModuleInclusion g R) (hΨ : IsRestrictedFamily S R Φ Ψ) :
    perfForget Ψ ≫ underlyingInclusion hR = underlyingInclusion hS ▷ T ≫ underlyingFunctor Φ := by
  have hu : MonoidalClosed.uncurry (Ψ ≫ Subcomplex.ι _) ≫ R =
      S ▷ T ≫ MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_pre_app, Category.assoc,
      Category.assoc]
    exact congrArg MonoidalClosed.uncurry hΨ
  rw [← cancel_mono (Subcomplex.ι _), Category.assoc, underlyingInclusion_ι,
    reassoc_of% perfForget_ι Ψ, hu, Category.assoc, underlyingFunctor_ι, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, underlyingInclusion_ι]

/-- **Uniqueness on all sheaves.**  The transforms of sheaves that belong to perfect transforms are
naturally equivalent. -/
theorem areNaturallyEquivalent_sheaves {Φ Φ' Ψ Ψ'} (h : IsPerfectTransform f g Φ Ψ)
    (h' : IsPerfectTransform f g Φ' Ψ') : AreNaturallyEquivalent Φ Φ' := by
  obtain ⟨T, c, hT, -, ⟨_, _, -⟩, hc⟩ :=
    FurtherNotions.KernelTransform.exists_isEquivalence_linearQC f g
  have key : ∀ {Φ Ψ}, IsPerfectTransform f g Φ Ψ →
      ∃ Φ₀, IntegralKernel.IsKernelTransform f g Φ₀ ∧ AreNaturallyEquivalent (Φ₀ ≫ c) Φ := by
    rintro Φ Ψ ⟨⟨Φ₀, T', hΦ₀, hT', Φ₁, hΦ₁, e⟩, -⟩
    obtain rfl := FurtherTheory.moduleMap_ext (hT.1.trans hT'.1.symm) (hT.2.trans hT'.2.symm)
    refine ⟨Φ₀, hΦ₀, ?_⟩
    rw [Category.id_comp] at e
    refine (congrArg (AreNaturallyEquivalent · Φ) ((cancel_mono (Subcomplex.ι _)).1 ?_)).mp e
    rw [hΦ₁, Category.assoc, hc]
  obtain ⟨Φ₀, hΦ₀, e⟩ := key h
  obtain ⟨Φ₀', hΦ₀', e'⟩ := key h'
  have h₀ := FurtherTheory.IntegralTransform.areNaturallyEquivalent_of_isIntegralTransform
    (isDeltaMonoidal_qc _) (isDeltaMonoidal_qc X).isCoCartesianFibration (isDeltaMonoidal_qc _)
      (isDeltaMonoidal_qc _) hΦ₀ hΦ₀'
  exact e.symm.trans ((h₀.comp_right c).trans e')

/-- **Uniqueness.**  Two perfect transforms are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isPerfectTransform {Φ Φ' Ψ Ψ'} (h : IsPerfectTransform f g Φ Ψ)
    (h' : IsPerfectTransform f g Φ' Ψ') : AreNaturallyEquivalent Ψ Ψ' := by
  have hΦ := areNaturallyEquivalent_sheaves h h'
  obtain ⟨-, S, R, hS, hR, hΨ⟩ := h
  obtain ⟨-, S', R', hS', hR', hΨ'⟩ := h'
  obtain rfl := isModuleInclusion_unique hS hS'
  obtain rfl := isModuleInclusion_unique hR hR'
  let L := cocontinuousLinearFunctors.{u}
      (associativeMonoidal (qcProj Y)) (qcActing f) (qcActing g)
  let V := InfinityCat.fullSubcomplex (L : SSet.{u + 1}) {t | ∀ m, IsDualisable (qcProj X')
    ((underlyingFunctor (𝟙 (L : SSet.{u + 1})) ≫ qcSheaf g).app (op ⦋0⦌)
      ((underlyingInclusion hS).app _ m, t))}
  have e : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (L : SSet.{u + 1})),
      underlyingFunctor φ = _ ◁ φ ≫ underlyingFunctor (𝟙 (L : SSet.{u + 1})) := fun φ => by
    rw [← MonoidalClosed.uncurry_natural_left, Category.id_comp]
  obtain ⟨r, hr⟩ := exists_isRestrictedFamily V.ι hS hR fun m t => by
    have h := (vertex_mem_fullSubcomplex_iff _).1 t.2 m
    exact e V.ι ▸ h
  have key : ∀ {Φ : _ ⟶ (L : SSet.{u + 1})} {Ψ : _ ⟶ (perfFunctors f g : SSet.{u + 1})},
      IsRestrictedFamily S R (perfKernels f g ≫ Φ) Ψ →
        ∃ φ : _ ⟶ (V : SSet.{u + 1}), φ ≫ V.ι = perfKernels f g ≫ Φ ∧ φ ≫ r = Ψ := by
    intro Φ Ψ hΨ
    refine ⟨Subcomplex.lift (perfKernels f g ≫ Φ) (range_le_fullSubcomplex _ fun K m => ?_),
      Subcomplex.lift_ι _ _, isRestrictedFamily_unique hR ?_ hΨ⟩
    · have h := perfForget_underlyingInclusion hS hR hΨ
      rw [e] at h
      exact (exists_underlyingInclusion_iff hR).1 ⟨(perfForget Ψ).app (op ⦋0⦌) (m, K),
        congrArg (fun φ => φ.app (op ⦋0⦌) (m, K)) h⟩
    · rw [IsRestrictedFamily, Category.assoc, hr, reassoc_of% Subcomplex.lift_ι]
  obtain ⟨φ, hφ, rfl⟩ := key hΨ
  obtain ⟨φ', hφ', rfl⟩ := key hΨ'
  refine (areNaturallyEquivalent_of_comp_ι ?_).comp_right r
  rw [hφ, hφ']
  exact hΦ.comp_left _

end FurtherTheorems.PerfectStacks
