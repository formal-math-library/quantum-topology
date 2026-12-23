import Canon.Lemmas.InfinityCat.AdjunctionIdRetract
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreUniqueness
import Canon.Lemmas.InfinityCat.Operators.DualisableEquivalence
import Canon.Lemmas.InfinityCat.Operators.TensorDualisable
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.Models.FurtherTheorems.PerfectStacks.TransformExistence

/-!
# Perfect values of integral transforms

Pullbacks and tensor products of perfect complexes are perfect.  So the integral transform of
quasi-coherent sheaves restricts to one of perfect complexes as soon as the direct image to the
second factor keeps perfect complexes.

## Main results

* `FurtherTheorems.PerfectStacks.areNaturallyEquivalent_sheaf_formula`: the formula on all sheaves.
* `FurtherTheorems.PerfectStacks.exists_isPerfectTransform_of_isPushforward`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet Opposite
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open FurtherTheory.SimplicialModules
open IntegralKernel (kernelPullback IsPushforward IsKernelTransform)
open FurtherTheory.IntegralTransform (marked underlyingFunctor)

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' Y Z : Prestack k}

/-- A sheaf on `Y`, taken as an object underlying the monoidal infinity-category, is a perfect
complex. -/
def IsPerfectSheaf (a : (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) _⦋0⦌) :
    Prop :=
  IsDualisable (qcProj Y) ((associativeUnderlying (qcProj Y)).app _ a)

/-- The tensor product of perfect complexes is perfect. -/
theorem IsPerfectSheaf.monoidalProduct
    {P : (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) ⊗
      (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) ⟶
        (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1})}
    (hP : IsMonoidalProduct (associativeMonoidal (qcProj Y)) P) {a b}
    (ha : IsPerfectSheaf a) (hb : IsPerfectSheaf b) :
    IsPerfectSheaf (Y := Y) (P.app (op ⦋0⦌) (a, b)) := by
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcMonoidal Y)
  have := (qcMonoidal Y).isSymmetricMonoidal
  have := (isStableCategory_qc Y).quasicategory
  have := quasicategory_qc Y
  have := isIso_associativeUnderlying (qcProj Y)
  let U := associativeUnderlying (qcProj Y)
  have h := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hP
    hT.isMonoidalProduct).comp_right U
  simp only [Category.assoc] at h
  obtain ⟨e⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h (a, b)
  refine Operators.isDualisable_of_iso (C := qcMonoidal Y) e ?_
  have h := Operators.isDualisable_app_lift_tensor hT (fst _ _ ≫ U) (snd _ _ ≫ U) (a, b) ha hb
  simpa using h

/-- A sheaf is a perfect complex exactly when it lies in the image of these. -/
theorem isPerfectSheaf_iff
    {a : (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) _⦋0⦌} :
    IsPerfectSheaf a ↔ ∃ b, (perfInclusion Y).app _ b = a.1 :=
  mem_perfTensor_iff.symm.trans exists_perfInclusion_iff.symm

/-- Pullback keeps perfect complexes. -/
theorem IsPerfectSheaf.kernelPullback (f : Y ⟶ Z) {a} (ha : IsPerfectSheaf (Y := Z) a) :
    IsPerfectSheaf (Y := Y) ((kernelPullback f).app _ a) := by
  obtain ⟨b, hb⟩ := isPerfectSheaf_iff.1 ha
  refine isPerfectSheaf_iff.2 ⟨(perfMonoidalPullback f).app _ b, ?_⟩
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) b) (perfMonoidalPullback_inclusion f)).trans
    (congrArg ((qcMonoidalPullback f).app (op ⦋0⦌)) hb)

variable {f : X ⟶ Y} {g : X' ⟶ Y} {Φ₀ : integralKernels f g ⟶ _} {T : _}

/-- **The formula on all sheaves.**  An integral transform with values in the functors to sheaves on
`X'` sends `K` to the functor `F ↦ q_* (p^* F ⊗ K)`. -/
theorem areNaturallyEquivalent_sheaf_formula (hΦ₀ : IsKernelTransform f g Φ₀)
    (hT : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl g)) T)
    {Φ : integralKernels f g ⟶ (IntegralKernel.linearQC f g : SSet.{u + 1})}
    (hΦ : CommutesWithPostcomposition T (𝟙 _) Φ₀ Φ) {P}
    (hP : IsMonoidalProduct (associativeMonoidal (qcProj (fibreProduct f g))) P) {R}
    (hR : IsPushforward (fibreProduct.snd f g) R) :
    AreNaturallyEquivalent (underlyingFunctor Φ ≫ marked (qcMonoidalPullback_proj g))
      ((marked (qcMonoidalPullback_proj f) ≫ kernelPullback (fibreProduct.fst f g)) ▷ _ ≫
        P ≫ R) := by
  obtain ⟨Φ₁, hΦ₁, e⟩ := hΦ
  rw [Category.id_comp] at e
  have := hR.2.1
  exact ((e.comp_right _).uncurry.comp_right _).symm.trans
    (FurtherNotions.KernelTransform.areNaturallyEquivalent_of_induced hT hΦ₀ hΦ₁ hP hR)

/-- **Existence from perfect direct images.**  If the transform of quasi-coherent sheaves exists and
direct image to the second factor keeps perfect complexes, the transform restricts to these. -/
theorem exists_isPerfectTransform_of_isPushforward (hΦ₀ : IsKernelTransform f g Φ₀) {R}
    (hR : IsPushforward (fibreProduct.snd f g) R)
    (h : ∀ F, IsPerfectSheaf F → IsPerfectSheaf (Y := X') (R.app _ F)) :
    ∃ Φ Ψ, IsPerfectTransform f g Φ Ψ := by
  obtain ⟨T, c, hT, -, ⟨_, _, -⟩, hc⟩ :=
    FurtherNotions.KernelTransform.exists_isEquivalence_linearQC f g
  have hΦ : CommutesWithPostcomposition T (𝟙 _) Φ₀ (Φ₀ ≫ c) :=
    ⟨Φ₀ ≫ c, by rw [Category.assoc, hc],
      (Category.id_comp (Φ₀ ≫ c)).symm ▸ areNaturallyEquivalent_refl _⟩
  obtain ⟨S, hS⟩ := exists_isModuleInclusion f
  obtain ⟨P, hP⟩ := (isDeltaMonoidal_qc (Prestack.fibreProduct f g)).exists_isMonoidalProduct
  obtain ⟨R', Ψ, hR', hΨ⟩ := exists_isRestrictedFamily_perfKernels (Φ := Φ₀ ≫ c) hS fun m K => by
    have := (isStableCategory_qc X').quasicategory
    obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
      ((areNaturallyEquivalent_sheaf_formula hΦ₀ hT hΦ hP hR).comp_right
        (associativeUnderlying (qcProj X')))
      ((underlyingInclusion hS).app _ m, (perfKernels f g).app _ K)
    have hm : IsPerfectSheaf ((marked (qcMonoidalPullback_proj f)).app _
      ((underlyingInclusion hS).app _ m)) := (exists_underlyingInclusion_iff hS).1 ⟨m, rfl⟩
    exact Operators.isDualisable_of_iso (C := qcMonoidal X') i (h _ (.monoidalProduct hP
      (.kernelPullback _ hm) (isPerfectSheaf_iff.2 ⟨K.1, rfl⟩)))
  exact ⟨_, Ψ, ⟨Φ₀, T, hΦ₀, hT, hΦ⟩, S, R', hS, hR', hΨ⟩

end FurtherTheorems.PerfectStacks
