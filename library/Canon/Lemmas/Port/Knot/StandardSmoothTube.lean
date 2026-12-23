import Canon.Lemmas.Port.Knot.StandardTube
import Canon.Lemmas.Port.Manifold.LocalDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Notions.Manifold.Tube
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The standard tube is smooth

The open standard tube about the great circle, with its disc factor scaled, is smooth with
injective differential: its inverse extends smoothly to a neighbourhood in four-space. It
preserves orientation when the factor is positive.
-/

noncomputable section

open Filter Topology Set Metric
open scoped Manifold ContDiff

namespace Port

attribute [local instance] finrank_real_complex_fact'

private abbrev cyl : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- The standard open tube with the disc factor scaled by `c`. -/
def scaledStandardTubeMap (c : ℝ) (p : Circle × ℂ) : SphereThree :=
  standardTubeMap (p.1, (c : ℂ) * p.2)

private def tubeFormula (c : ℝ) (x : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 + ‖(c : ℂ) * x.2‖ ^ 2))⁻¹ •
    !₂[x.1.re, x.1.im, ((c : ℂ) * x.2).re, ((c : ℂ) * x.2).im]

private def tubeInverse (c : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹ • ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I),
    (c * Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹ • ((y 2 : ℂ) + (y 3 : ℂ) * Complex.I))

private lemma coe_scaledStandardTubeMap (c : ℝ) (p : Circle × ℂ) :
    (scaledStandardTubeMap c p).1 = tubeFormula c ((p.1 : ℂ), p.2) := by
  ext i
  fin_cases i <;>
    simp [scaledStandardTubeMap, standardTubeMap, SphereThree.mk', tubeFormula, div_eq_inv_mul,
      Complex.normSq_eq_norm_sq, -Complex.normSq_mul, -norm_mul]

private lemma contDiff_tubeFormula (c : ℝ) : ContDiff ℝ ∞ (tubeFormula c) := by
  have hn : ContDiff ℝ ∞ fun x : ℂ × ℂ => Real.sqrt (1 + ‖(c : ℂ) * x.2‖ ^ 2) :=
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp (contDiff_const.mul contDiff_snd))).sqrt
      fun x => (by positivity : (0 : ℝ) < 1 + ‖(c : ℂ) * x.2‖ ^ 2).ne'
  refine (hn.inv fun x => (Real.sqrt_pos.2 (by positivity)).ne').smul
    (contDiff_euclidean.2 fun i => ?_)
  have hw : ContDiff ℝ ∞ fun x : ℂ × ℂ => (c : ℂ) * x.2 := contDiff_const.mul contDiff_snd
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp hw
  · exact Complex.imCLM.contDiff.comp hw

private lemma contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
  contMDiff_coe_sphere (n := 1)

/-- The scaled standard tube is smooth. -/
theorem contMDiff_scaledStandardTubeMap (c : ℝ) :
    ContMDiff cyl (𝓡 3) ∞ (scaledStandardTubeMap c) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff cyl 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p => (scaledStandardTubeMap c p).1 := by
    rw [show (fun p => (scaledStandardTubeMap c p).1) =
      tubeFormula c ∘ fun p : Circle × ℂ => ((p.1 : ℂ), p.2) from
        funext (coe_scaledStandardTubeMap c)]
    exact (contDiff_tubeFormula c).contMDiff.comp
      ((contMDiff_coe_circle.comp contMDiff_fst).prodMk_space contMDiff_snd)
  exact h.codRestrict_sphere (n := 3) _

private lemma tubeInverse_tubeFormula {c : ℝ} (hc : c ≠ 0) (p : Circle × ℂ) :
    tubeInverse c (tubeFormula c ((p.1 : ℂ), p.2)) = ((p.1 : ℂ), p.2) := by
  set s := Real.sqrt (1 + ‖(c : ℂ) * p.2‖ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hr : Real.sqrt ((s⁻¹ * (p.1 : ℂ).re) ^ 2 + (s⁻¹ * (p.1 : ℂ).im) ^ 2) = s⁻¹ := by
    rw [mul_pow, mul_pow, ← mul_add, sq_re_add_sq_im, mul_one, Real.sqrt_sq (inv_pos.2 hs).le]
  simp only [tubeInverse, tubeFormula, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hr, s]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp <;> field_simp

/-- The scaled standard tube has injective differential. -/
theorem injective_mfderiv_scaledStandardTubeMap {c : ℝ} (hc : c ≠ 0) (p : Circle × ℂ) :
    Function.Injective (mfderiv cyl (𝓡 3) (scaledStandardTubeMap c) p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set y := (scaledStandardTubeMap c p).1
  have hpos : 0 < y 0 ^ 2 + y 1 ^ 2 := axisRadiusSq_standardTubeMap_pos (p.1, (c : ℂ) * p.2)
  have hsq : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => y 0 ^ 2 + y 1 ^ 2) y :=
    (((contDiff_piLp_apply (p := 2)).pow 2).add ((contDiff_piLp_apply (p := 2)).pow 2)).contDiffAt
  have hlin : ∀ i j : Fin 4, ContDiffAt ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin 4) => (y i : ℂ) + (y j : ℂ) * Complex.I) y := fun i j =>
    ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_piLp_apply (p := 2))).mul contDiff_const)).contDiffAt
  have hg : ContDiffAt ℝ ∞ (tubeInverse c) y :=
    (((hsq.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul (hlin 0 1)).prodMk
      (((contDiffAt_const.mul (hsq.sqrt hpos.ne')).inv
        (mul_ne_zero hc (Real.sqrt_pos.2 hpos).ne')).smul (hlin 2 3))
  have hF := contMDiff_scaledStandardTubeMap c
  let H : SphereThree → ℂ × ℂ := fun q => tubeInverse c q.1
  have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) H (scaledStandardTubeMap c p) :=
    (hg.contMDiffAt.comp (scaledStandardTubeMap c p)
      contMDiff_coe_sphere.contMDiffAt).mdifferentiableAt (by simp)
  have e : H ∘ scaledStandardTubeMap c = fun q : Circle × ℂ => ((q.1 : ℂ), q.2) :=
    funext fun q => by
      simp only [H, Function.comp_apply, coe_scaledStandardTubeMap,
        tubeInverse_tubeFormula hc]
  have hcomp := mfderiv_comp p hH (hF.mdifferentiableAt (by simp))
  rw [e] at hcomp
  have hinj : Function.Injective
      (mfderiv cyl 𝓘(ℝ, ℂ × ℂ) (fun q : Circle × ℂ => ((q.1 : ℂ), q.2)) p) := by
    have h1 : MDifferentiableAt cyl 𝓘(ℝ, ℂ) (fun q : Circle × ℂ => (q.1 : ℂ)) p :=
      (contMDiff_coe_circle.comp contMDiff_fst).mdifferentiableAt (by simp) (x := p)
    have h2 : MDifferentiableAt cyl 𝓘(ℝ, ℂ) (fun q : Circle × ℂ => q.2) p :=
      mdifferentiableAt_snd
    have h1' := mfderiv_comp p (I := cyl) (f := Prod.fst)
      (contMDiff_coe_circle.mdifferentiableAt (by simp) (x := p.1)) mdifferentiableAt_fst
    intro a b hab
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMk h1 h2] at hab
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hab
    rw [show mfderiv cyl 𝓘(ℝ, ℂ) (fun q : Circle × ℂ => (q.1 : ℂ)) p = _ from h1',
      mfderiv_fst] at ha
    refine Prod.ext (mfderiv_coe_sphere_injective p.1 ha) ?_
    rw [mfderiv_snd] at hb
    exact hb
  intro a b hab
  refine hinj ?_
  rw [hcomp]
  exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) H (scaledStandardTubeMap c p)) hab

/-- The scaled standard tube is an open embedding. -/
theorem isOpenEmbedding_scaledStandardTubeMap {c : ℝ} (hc : c ≠ 0) :
    IsOpenEmbedding (scaledStandardTubeMap c) :=
  isOpenEmbedding_standardTubeMap.comp
    ((Homeomorph.refl Circle).prodCongr
      (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc))).isOpenEmbedding

private abbrev E := EuclideanSpace ℝ (Fin 3)

end Port

end
