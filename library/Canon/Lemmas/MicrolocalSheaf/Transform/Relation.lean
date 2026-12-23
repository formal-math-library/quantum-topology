/-
The micro-support relation of the transforms and of the quantisation of a fragment.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.Projection
import Canon.Lemmas.MicrolocalSheaf.Geometry.Fragment
import Canon.Lemmas.MicrolocalSheaf.Transform.MicroSupport

/-!
# The micro-support relation of the transforms

The transforms of a small profile move the covectors of an admissible object by the transformation
of the profile, with the covariable added along the parameters; so the quantisations move them by
the fragment of the profile and its inverse.

## Main statements

* `MicrolocalSheaf.Transform.exists_mem_microSupport_of_forwardTransform`,
  `MicrolocalSheaf.Transform.exists_mem_microSupport_of_backwardTransform`.
* `MicrolocalSheaf.Transform.exists_mem_microSupport_of_quantization`,
  `MicrolocalSheaf.Transform.exists_mem_microSupport_of_inverseQuantization`.
-/

universe w u

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

/-- The zero profile is small. -/
theorem isSmallProfile_zero {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsSmallProfile (0 : P × E × E → ℝ) := by
  have hB : gradBase (0 : P × E × E → ℝ) = 0 :=
    funext fun q => ext_inner_right ℝ fun b => by simp [inner_gradBase]
  have hF : gradFib (0 : P × E × E → ℝ) = 0 :=
    funext fun q => ext_inner_right ℝ fun b => by simp [inner_gradFib]
  refine ⟨contDiff_const, fun q => by simp, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · exact (LipschitzWith.const (0 : ℝ)).weaken bot_le
  · rw [hB]; exact (LipschitzWith.const (0 : E)).weaken bot_le
  · rw [hF]; exact (LipschitzWith.const (0 : E)).weaken bot_le

/-- The transformation by the unit distance hypersurface. -/
theorem forward_zero {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {p : P} {x ξ : E}
    (hξ : ξ ≠ 0) :
    forward (0 : P × E × E → ℝ) (p, x, ξ) = (x + direction ξ, ξ) ∧
      covariable (0 : P × E × E → ℝ) (p, x, ξ) = 0 := by
  have h := (isSmallProfile_zero (P := P) (E := E)).fragment_eq_self (p := p) (x := x) hξ rfl
    (ext_inner_right ℝ fun b => by simp [inner_gradBase])
    (ext_inner_right ℝ fun b => by simp [inner_gradFib])
  simp only [fragment, Prod.mk.injEq] at h
  refine ⟨Prod.ext ((eq_add_of_sub_eq h.1).trans (by rw [h.2])) h.2, ?_⟩
  · ext dp
    simp [covariable, timeDeriv]

namespace Transform

variable {R : Type u} [Ring R]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {χ : P × E × E → ℝ} (hχ : IsSmallProfile χ) {ψ : C(P × E × E, ℝ)} (hψ : ∀ v, ψ v = χ v)
include hχ hψ

/-- The forward transform moves covectors by the transformation of the profile. -/
theorem exists_mem_microSupport_of_forwardTransform {F : DPlus R (base E P)}
    (hF : IsAdmissibleObject F) {z : E} {p : P} {ζ : E} {π' : P →L[ℝ] ℝ}
    (hne : ζ ≠ 0 ∨ π' ≠ 0)
    (hq : pairCovector z p ζ π' ∈ microSupport 𝓘(ℝ, E × P)
      (DerivedCategory.Plus.ι.obj ((forwardTransform R ψ).obj F))) :
    ∃ (x ξ : E) (π : P →L[ℝ] ℝ), ξ ≠ 0 ∧
      pairCovector x p ξ π ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) ∧
      (z, ζ) = forward χ (p, x, ξ) ∧ π' = π + covariable χ (p, x, ξ) := by
  obtain ⟨w, hw⟩ := exists_mem_microSupport_forwardCut hχ hψ F hq
  obtain ⟨L, hL, hLp, a, ha, haρ, heq⟩ := microSupport_cutOpen_inverseImage_fst_subset (F := F)
    (U := belowSurface hχ) (ρ := profileEquation χ) (hχ.contDiff_profileEquation.of_le (by simp))
    (fun v hv h0 => by
      obtain ⟨dw, hdw⟩ := hχ.exists_fderiv_profileEquation_ne_zero hv
      exact hdw (DFunLike.congr_fun h0 dw))
    (fun _ => Iff.rfl) hw
  refine exists_of_forward_decomposition hχ hF hne (Or.inr ?_) ha haρ heq
  convert hL using 1
  exact cotangent_ext hLp.symm rfl

/-- The backward transform moves covectors back by the transformation of the profile. -/
theorem exists_mem_microSupport_of_backwardTransform {F : DPlus R (base E P)}
    (hF : IsAdmissibleObject F) {x : E} {p : P} {ξ : E} {π' : P →L[ℝ] ℝ}
    (hne : ξ ≠ 0 ∨ π' ≠ 0)
    (hq : pairCovector x p ξ π' ∈ microSupport 𝓘(ℝ, E × P)
      (DerivedCategory.Plus.ι.obj ((backwardTransform R ψ).obj F))) :
    ∃ π : P →L[ℝ] ℝ, ξ ≠ 0 ∧
      pairCovector (forward χ (p, x, ξ)).1 p (forward χ (p, x, ξ)).2 π ∈
        microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) ∧
      π' = π - covariable χ (p, x, ξ) := by
  obtain ⟨w, hw⟩ := exists_mem_microSupport_backwardCut hχ hψ F hq
  set S : (E × P) × E →L[ℝ] (E × P) × E :=
    ((((ContinuousLinearMap.fst ℝ E P).comp (.fst ℝ (E × P) E) - .snd ℝ (E × P) E).prod
      ((ContinuousLinearMap.snd ℝ E P).comp (.fst ℝ (E × P) E)))).prod (.snd ℝ (E × P) E)
  have hd : ∀ v, HasFDerivAt (profileEquation χ ∘ S)
      ((fderiv ℝ (profileEquation χ) (S v)).comp S) v := fun v =>
    ((hχ.contDiff_profileEquation.differentiable (by simp)) (S v)).hasFDerivAt.comp v S.hasFDerivAt
  obtain ⟨L, hL, hLp, a, ha, haρ, heq⟩ := microSupport_cutClosed_inverseImage_fst_subset (F := F)
    (C := belowShiftedSurface hχ) (ρ := profileEquation χ ∘ S)
    ((hχ.contDiff_profileEquation.comp S.contDiff).of_le (by simp))
    (fun v hv h0 => by
      obtain ⟨hN, -⟩ := hχ.conormal_ne_zero (p := (S v).1.2) (x := (S v).1.1) (w := (S v).2) hv
      set dw := (2 : ℝ) • (S v).2 + gradBase χ ((S v).1.2, (S v).1.1, (S v).2) -
        gradFib χ ((S v).1.2, (S v).1.1, (S v).2)
      have h1 := DFunLike.congr_fun h0 dw
      simp only [(hd v).fderiv, ContinuousLinearMap.comp_apply] at h1
      rw [show S (ContinuousLinearMap.inr ℝ (E × P) E dw) = (((-dw : E), (0 : P)), dw) by simp [S],
        hχ.fderiv_profileEquation] at h1
      simp only [map_zero, neg_zero, zero_sub, inner_neg_right, neg_neg, zero_apply] at h1
      refine hN (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      simp only [dw, inner_sub_left, inner_add_left] at h1 ⊢
      linarith)
    (fun v => by rfl) hw
  refine exists_of_backward_decomposition hχ hF (w := w) (a := a) hne
    (L := (L.2 : E × P →L[ℝ] ℝ)) (Or.inr ?_) ha ?_ fun dz dp dw => ?_
  · convert hL using 1
    exact cotangent_ext hLp.symm rfl
  · simpa [S] using haρ
  · have heq' : coordCovector (backwardCoord E P) ξ π' =
        (L.2 : E × P →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (E × P) E) +
          a • fderiv ℝ (profileEquation χ ∘ S) ((x + w, p), w) := heq
    have h1 := DFunLike.congr_fun heq' ((dz, dp), dw)
    simp only [(hd _).fderiv, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] at h1
    simp [S] at h1
    exact h1

/-- The forward transform of an admissible object is admissible. -/
theorem isAdmissibleObject_forwardTransform {F : DPlus R (base E P)} (hF : IsAdmissibleObject F) :
    IsAdmissibleObject ((forwardTransform R ψ).obj F) := fun z p π hq => by
  by_contra hπ
  obtain ⟨x, ξ, -, hξ, -, hfw, -⟩ :=
    exists_mem_microSupport_of_forwardTransform hχ hψ hF (Or.inr hπ) hq
  exact hχ.forward_ne_zero (q := (p, x, ξ)) hξ (congrArg Prod.snd hfw).symm

/-- The quantisation moves covectors by the fragment of the profile. -/
theorem exists_mem_microSupport_of_quantization {F : DPlus R (base E P)}
    (hF : IsAdmissibleObject F) {y : E} {p : P} {η : E} {π' : P →L[ℝ] ℝ}
    (hne : η ≠ 0 ∨ π' ≠ 0)
    (hq : pairCovector y p η π' ∈ microSupport 𝓘(ℝ, E × P)
      (DerivedCategory.Plus.ι.obj ((quantization R ψ).obj F))) :
    ∃ (x ξ : E) (π : P →L[ℝ] ℝ), ξ ≠ 0 ∧
      pairCovector x p ξ π ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) ∧
      (y, η) = fragment χ (p, x, ξ) ∧ π' = π + covariable χ (p, x, ξ) := by
  obtain ⟨π₁, hη, h₁, hπ'⟩ := exists_mem_microSupport_of_backwardTransform
    (isSmallProfile_zero (P := P) (E := E)) (ψ := (0 : C(P × E × E, ℝ))) (fun _ => rfl)
    (F := (forwardTransform R ψ).obj F) (isAdmissibleObject_forwardTransform hχ hψ hF) hne hq
  obtain ⟨hf0, hc0⟩ := forward_zero (p := p) (x := y) hη
  rw [hf0] at h₁
  rw [hc0, sub_zero] at hπ'
  obtain ⟨x, ξ, π, hξ, h₂, hfw, hπ₁⟩ :=
    exists_mem_microSupport_of_forwardTransform hχ hψ hF (Or.inl hη) h₁
  refine ⟨x, ξ, π, hξ, h₂, ?_, by rw [hπ', hπ₁]⟩
  rw [fragment, ← hfw]
  simp

/-- The inverse quantisation moves covectors by the inverse of the fragment of the profile. -/
theorem exists_mem_microSupport_of_inverseQuantization {F : DPlus R (base E P)}
    (hF : IsAdmissibleObject F) {y : E} {p : P} {η : E} {π' : P →L[ℝ] ℝ}
    (hne : η ≠ 0 ∨ π' ≠ 0)
    (hq : pairCovector y p η π' ∈ microSupport 𝓘(ℝ, E × P)
      (DerivedCategory.Plus.ι.obj ((inverseQuantization R ψ).obj F))) :
    ∃ (x ξ : E) (π : P →L[ℝ] ℝ), ξ ≠ 0 ∧
      pairCovector x p ξ π ∈ microSupport 𝓘(ℝ, E × P) (DerivedCategory.Plus.ι.obj F) ∧
      (y, η) = fragmentInv χ (p, x, ξ) ∧ π' = π - covariable χ (p, y, η) := by
  have h0 := isSmallProfile_zero (P := P) (E := E)
  obtain ⟨π₁, hη, h₁, hπ'⟩ := exists_mem_microSupport_of_backwardTransform hχ hψ
    (F := (forwardTransform R (0 : C(P × E × E, ℝ))).obj F)
    (isAdmissibleObject_forwardTransform h0 (fun _ => rfl) hF) hne hq
  obtain ⟨x, ξ, π, hξ, h₂, hfw, hπ₁⟩ := exists_mem_microSupport_of_forwardTransform h0
    (ψ := (0 : C(P × E × E, ℝ))) (fun _ => rfl) hF (Or.inl (hχ.forward_ne_zero hη)) h₁
  obtain ⟨hf0, hc0⟩ := forward_zero (p := p) (x := x) hξ
  rw [hc0, add_zero] at hπ₁
  rw [hf0] at hfw
  refine ⟨x, ξ, π, hξ, h₂, ?_, by rw [hπ', hπ₁]⟩
  have hfr : fragment χ (p, y, η) = (x, ξ) := by
    rw [fragment, show forward χ (p, y, η) = (x + direction ξ, ξ) from hfw]
    simp
  rw [← hfr]
  exact (hχ.fragmentInv_fragment (q := (p, y, η)) hη).symm

end Transform

end MicrolocalSheaf
