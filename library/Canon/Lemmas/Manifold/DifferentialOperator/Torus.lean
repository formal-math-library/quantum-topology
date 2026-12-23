/-
Differential operators on the trivial line bundle of the flat torus.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.Basic
import Canon.Lemmas.Manifold.DifferentialOperator.SobolevBasic
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Manifold.TorusCoefficients
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# The trivial line bundle of the flat torus

* `Manifold.FlatTorus.partialDeriv i`: the derivative along the `i`-th coordinate field, an
  operator of order one on smooth complex functions, with
  `Manifold.FlatTorus.sectionInner_partialDeriv` its integration by parts.
* `Manifold.FlatTorus.phaseSection n`: the characters, as smooth sections.
* `Manifold.FlatTorus.denseRange_smoothFunToL2`: smooth functions are dense in `L²`.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The smooth complex functions on the torus, as sections of the trivial line bundle. -/
abbrev TorusFun (d : ℕ) : Type :=
  contMDiffSections (𝓡 d) ℂ ℂ (Bundle.Trivial (FlatTorus d) ℂ)

/-- The pull-back to `ℝᵈ` of a smooth function on the torus is smooth. -/
theorem contDiff_torusFun (s : TorusFun d) : ContDiff ℝ ∞ ((s.1 : FlatTorus d → ℂ) ∘ proj) :=
  (contMDiff_iff_contDiff_comp_proj _).1 (mem_contMDiffSections_trivial_iff.1 s.2)

/-- The derivative along the `i`-th coordinate field, on smooth complex functions. -/
def partialDeriv (i : Fin d) : TorusFun d →ₗ[ℂ] TorusFun d where
  toFun s := ⟨frameDeriv torusFrame i (s.1 : FlatTorus d → ℂ),
    mem_contMDiffSections_trivial_iff.2 <| (contMDiff_iff_contDiff_comp_proj _).2 <| by
      rw [show frameDeriv torusFrame i (s.1 : FlatTorus d → ℂ) ∘ proj =
        fun x => fderiv ℝ ((s.1 : FlatTorus d → ℂ) ∘ proj) x (EuclideanSpace.single i 1) from
        funext (frameDeriv_torusFrame_proj i _)]
      exact ((contDiff_torusFun s).fderiv_right (by simp)).clm_apply contDiff_const⟩
  map_add' s t := Subtype.ext <| funext fun q => by
    obtain ⟨x, rfl⟩ := proj_surjective q
    change frameDeriv torusFrame i ((s.1 : FlatTorus d → ℂ) + t.1) (proj x) =
      frameDeriv torusFrame i (s.1 : FlatTorus d → ℂ) (proj x) +
        frameDeriv torusFrame i (t.1 : FlatTorus d → ℂ) (proj x)
    simp only [frameDeriv_torusFrame_proj]
    have h := fderiv_add ((contDiff_torusFun s).differentiable (by simp) x)
      ((contDiff_torusFun t).differentiable (by simp) x)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h
  map_smul' c s := Subtype.ext <| funext fun q => by
    obtain ⟨x, rfl⟩ := proj_surjective q
    change frameDeriv torusFrame i (c • (s.1 : FlatTorus d → ℂ)) (proj x) =
      c • frameDeriv torusFrame i (s.1 : FlatTorus d → ℂ) (proj x)
    simp only [frameDeriv_torusFrame_proj]
    have h := fderiv_const_smul ((contDiff_torusFun s).differentiable (by simp) x) c
    exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h

/-- The Leibniz rule for the coordinate derivatives. -/
theorem partialDeriv_smulFun (i : Fin d) (f : C^∞⟮𝓡 d, FlatTorus d; 𝓘(ℝ, ℝ), ℝ⟯)
    (s : TorusFun d) (q : FlatTorus d) :
    (partialDeriv i (contMDiffSections.smulFun f s)).1 q =
      ((frameDeriv torusFrame i (f : FlatTorus d → ℝ) q : ℝ) : ℂ) * s.1 q +
        (f q : ℂ) * (partialDeriv i s).1 q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hf : ContDiff ℝ ∞ ((f : FlatTorus d → ℝ) ∘ proj) :=
    (contMDiff_iff_contDiff_comp_proj _).1 f.contMDiff
  change frameDeriv torusFrame i (fun q => (f q : ℂ) • (s.1 q : ℂ)) (proj x) =
    _ * _ + _ * frameDeriv torusFrame i (s.1 : FlatTorus d → ℂ) (proj x)
  simp only [frameDeriv_torusFrame_proj]
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp x
    ((hf.differentiable (by simp)) x).hasFDerivAt).mul
    ((contDiff_torusFun s).differentiable (by simp) x).hasFDerivAt).fderiv
  have h' := congrArg
    (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ => L (EuclideanSpace.single i 1)) h
  refine h'.trans ?_
  simp
  ring

/-- The coordinate derivatives have order one. -/
theorem isDifferentialOperator_partialDeriv (i : Fin d) :
    IsDifferentialOperator 1 (partialDeriv i) := by
  intro f
  refine isDifferentialOperator_zero_iff.2 fun h s x => ?_
  have key : ∀ t : TorusFun d, (commutatorFun (partialDeriv i) f t).1 x =
      ((frameDeriv torusFrame i (f : FlatTorus d → ℝ) x : ℝ) : ℂ) * t.1 x := by
    intro t
    change (partialDeriv i (contMDiffSections.smulFun f t)).1 x -
      (f x : ℂ) * (partialDeriv i t).1 x = _
    rw [partialDeriv_smulFun]
    ring
  rw [key, key]
  change _ * ((h x : ℂ) * s.1 x) = (h x : ℂ) * (_ * s.1 x)
  ring

/-- Integration by parts: the coordinate derivative is skew for the `L²` product. -/
theorem sectionInner_partialDeriv (i : Fin d) (s t : TorusFun d) :
    sectionInner (metric d) (partialDeriv i s) t =
      -sectionInner (metric d) s (partialDeriv i t) := by
  have hs := contDiff_torusFun s
  have ht := contDiff_torusFun t
  set u : FlatTorus d → ℂ := fun q => ⟪(s.1 q : ℂ), (t.1 q : ℂ)⟫_ℂ
  have hu : ContDiff ℝ 1 (u ∘ proj) := (hs.inner ℂ ht).of_le (by exact_mod_cast le_top)
  have hd : ∀ q, frameDeriv torusFrame i u q =
      ⟪((partialDeriv i s).1 q : ℂ), (t.1 q : ℂ)⟫_ℂ +
        ⟪(s.1 q : ℂ), ((partialDeriv i t).1 q : ℂ)⟫_ℂ := by
    intro q
    obtain ⟨x, rfl⟩ := proj_surjective q
    change _ = ⟪frameDeriv torusFrame i (s.1 : FlatTorus d → ℂ) (proj x), _⟫_ℂ +
      ⟪_, frameDeriv torusFrame i (t.1 : FlatTorus d → ℂ) (proj x)⟫_ℂ
    simp only [frameDeriv_torusFrame_proj]
    have h := fderiv_inner_apply (𝕜 := ℂ) ((hs.differentiable (by simp)) x)
      ((ht.differentiable (by simp)) x) (EuclideanSpace.single i 1)
    refine Eq.trans ?_ (h.trans (add_comm _ _))
    rfl
  have h0 := integral_frameDeriv_torusFrame hu i
  simp only [hd] at h0
  have hi : ∀ a b : TorusFun d, Integrable (fun q => ⟪(a.1 q : ℂ), (b.1 q : ℂ)⟫_ℂ) (haar d) :=
    fun a b => (IsSmoothHermitianBundle.contMDiff_inner a b).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hi _ _) (hi _ _)] at h0
  rw [sectionInner, sectionInner, volumeMeasure_metric]
  exact eq_neg_of_add_eq_zero_left h0

/-- The character with frequency `n`, as a smooth section. -/
def phaseSection (n : Fin d → ℤ) : TorusFun d :=
  ⟨torusPhase n, mem_contMDiffSections_trivial_iff.2
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase n))⟩

/-- The derivative of a character. -/
theorem partialDeriv_phaseSection (i : Fin d) (n : Fin d → ℤ) :
    partialDeriv i (phaseSection n) = (2 * Real.pi * (n i) * Complex.I : ℂ) • phaseSection n :=
  Subtype.ext (funext fun q => frameDeriv_torusPhase n i q)

/-- The smooth functions are dense in `L²` of the torus. -/
theorem denseRange_smoothFunToL2 :
    DenseRange (smoothFunToL2 (metric d) (𝕜 := ℂ)) := by
  have := Riemannian.volumeMeasure_isFiniteMeasure (metric d)
  have hdense := ContinuousMap.toLp_denseRange ℂ (Riemannian.volumeMeasure (metric d)) ℂ
    (p := 2) ENNReal.ofNat_ne_top
  let J : TorusFun d →ₗ[ℂ] C(FlatTorus d, ℂ) :=
    { toFun := fun u => ⟨u.1, continuous_contMDiffSections_trivial u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hJ : DenseRange J := by
    have hspan : (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin d)))) ≤
        LinearMap.range J := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨phaseSection n, rfl⟩
    intro f
    have hf : f ∈ (Submodule.span ℂ
        (range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      trivial
    exact closure_mono (fun u hu => hspan hu) hf
  exact hdense.comp hJ (ContinuousLinearMap.continuous _)

end FlatTorus

end Manifold
