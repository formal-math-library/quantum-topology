/-
The lens space surgeries on torus knots as oriented manifolds.
-/
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold3.LensSpace.OrientedModel
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryTubeChange
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensComplement
import Canon.Lemmas.Manifold3.UnitFramedBracket

/-!
# The oriented lens space surgeries on a torus knot

Surgery of coefficient `p / q`, `|r s q - p| = 1`, on the torus knot `T(s, r)` is the oriented
surgery of coefficient `p / (q r²)` on the great circle, hence an oriented lens space.

## Main results

* `Manifold3.TorusKnotLens.isOrientedDehnSurgery_tube_zero`: the surgery on the great circle.
* `Manifold3.TorusKnotLens.isOrientedLensSpace`: the oriented lens space.
-/

open Set
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Manifold3.TorusKnotSum Knot

noncomputable section

namespace Manifold3.TorusKnotLens

variable {u v r s : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- The inclusion of the 3-sphere is smooth. -/
private theorem contMDiff_val_sphere :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact contMDiff_coe_sphere

/-- The matrix with four given rows. -/
private def frameMat (x p q w : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => ((![x, p, q, w] : Fin 4 → EuclideanSpace ℝ (Fin 4)) a).ofLp b

private theorem det_frameMat (x p q w : EuclideanSpace ℝ (Fin 4)) (a a' b b' d d' : ℝ) :
    (frameMat x (p + a • q + a' • w) (b • q + b' • w) (d • q + d' • w)).det =
      (b * d' - b' * d) * (frameMat x p q w).det := by
  have h : frameMat x (p + a • q + a' • w) (b • q + b' • w) (d • q + d' • w) =
      !![1, 0, 0, 0; 0, 1, a, a'; 0, 0, b, b'; 0, 0, d, d'] * frameMat x p q w := by
    ext i j
    fin_cases i <;> simp [frameMat, Matrix.mul_apply, Fin.sum_univ_four]
  have h' : (!![1, 0, 0, 0; 0, 1, a, a'; 0, 0, b, b'; 0, 0, d, d'] :
      Matrix (Fin 4) (Fin 4) ℝ).det = b * d' - b' * d := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three]
  rw [h, Matrix.det_mul, h']

/-- The frame of a map stays positive under a positive change of the fibre coordinate. -/
private theorem frame_pos {F G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ × ℂ → ℂ}
    {ψ' : ℝ × ℂ →L[ℝ] ℂ} {z : ℝ × ℂ} (hF : Differentiable ℝ F)
    (hG : ∀ y, G y = F (y.1, ψ y)) (hψ : HasFDerivAt ψ ψ' z)
    (hd : 0 < (ψ' (0, 1)).re * (ψ' (0, Complex.I)).im - (ψ' (0, 1)).im * (ψ' (0, Complex.I)).re)
    (h0 : 0 < (frameMat (F (z.1, ψ z)) (fderiv ℝ F (z.1, ψ z) (1, 0))
      (fderiv ℝ F (z.1, ψ z) (0, 1)) (fderiv ℝ F (z.1, ψ z) (0, Complex.I))).det) :
    0 < (frameMat (G z) (fderiv ℝ G z (1, 0)) (fderiv ℝ G z (0, 1))
      (fderiv ℝ G z (0, Complex.I))).det := by
  have hG' : G = fun y => F (y.1, ψ y) := funext hG
  have hφ : HasFDerivAt (fun y : ℝ × ℂ => (y.1, ψ y))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ψ') z := hasFDerivAt_fst.prodMk hψ
  have hF' : HasFDerivAt F (fderiv ℝ F (z.1, ψ z)) (z.1, ψ z) := (hF _).hasFDerivAt
  have hc : fderiv ℝ G z =
      (fderiv ℝ F (z.1, ψ z)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ψ') := by
    rw [hG']
    exact (HasFDerivAt.comp (f := fun y : ℝ × ℂ => (y.1, ψ y)) z hF' hφ).fderiv
  rw [hG z, hc]
  generalize fderiv ℝ F (z.1, ψ z) = L at h0 ⊢
  have hsplit : ∀ c : ℂ, L (0, c) = c.re • L (0, 1) + c.im • L (0, Complex.I) := fun c => by
    have e : ((0, c) : ℝ × ℂ) = c.re • ((0, 1) : ℝ × ℂ) + c.im • ((0, Complex.I) : ℝ × ℂ) :=
      Prod.ext (by simp) (Complex.ext (by simp) (by simp))
    rw [e, map_add, map_smul, map_smul]
  have r1 : (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ψ')) (1, 0) =
      L (1, 0) + (ψ' (1, 0)).re • L (0, 1) + (ψ' (1, 0)).im • L (0, Complex.I) := by
    have e : ((1, ψ' (1, 0)) : ℝ × ℂ) = (1, 0) + (0, ψ' (1, 0)) :=
      Prod.ext (by simp) (by simp)
    change L (1, ψ' (1, 0)) = _
    rw [add_assoc, ← hsplit (ψ' (1, 0)), ← map_add, ← e]
  have r2 : (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ψ')) (0, 1) =
      (ψ' (0, 1)).re • L (0, 1) + (ψ' (0, 1)).im • L (0, Complex.I) := hsplit (ψ' (0, 1))
  have r3 : (L.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ψ')) (0, Complex.I) =
      (ψ' (0, Complex.I)).re • L (0, 1) + (ψ' (0, Complex.I)).im • L (0, Complex.I) :=
    hsplit (ψ' (0, Complex.I))
  rw [r1, r2, r3, det_frameMat]
  exact mul_pos hd h0

private theorem rotation_pos {g : ℂ} (hg : g ≠ 0) :
    0 < (g * 1).re * (g * Complex.I).im - (g * 1).im * (g * Complex.I).re := by
  have h := Complex.normSq_pos.2 hg
  rw [Complex.normSq_apply] at h
  have e : (g * 1).re * (g * Complex.I).im - (g * 1).im * (g * Complex.I).re =
      g.re * g.re + g.im * g.im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [e]
  exact h

/-- Twisting a tube preserves its orientation. -/
private theorem preservesOrientation_twist (h : Int.gcd s r = 1)
    {T : Tube (Knot.torusKnot s r h)}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (k : ℤ) :
    (T.twist fun _ => k).PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Tube.preservesOrientation_sphere_iff _).2 fun i z => ?_
  have hG : ∀ y : ℝ × ℂ, (T.twist fun _ => k) i y =
      T i (y.1, Complex.exp ((y.1 : ℂ) * ((k : ℂ) * Complex.I)) * y.2) := by
    rintro ⟨t, w⟩
    refine congrArg (T i) (Prod.ext rfl ?_)
    change (_ : ℂ) * _ = _ * _
    refine congrArg₂ (· * ·) (congrArg Complex.exp ?_) rfl
    push_cast
    ring
  have hF1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun y => (T i y).1) :=
    contMDiff_val_sphere.comp (T.contMDiff_self i)
  have hF : Differentiable ℝ (fun y => (T i y).1) := hF1.contDiff.differentiable (by simp)
  obtain ⟨γ', hγ⟩ : ∃ γ' : ℝ →L[ℝ] ℂ, HasFDerivAt
      (fun t : ℝ => Complex.exp ((t : ℂ) * ((k : ℂ) * Complex.I))) γ' z.1 := by
    have h1 : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) z.1 :=
      Complex.ofRealCLM.differentiableAt
    exact ⟨_, (h1.mul_const ((k : ℂ) * Complex.I)).cexp.hasFDerivAt⟩
  have hψ : HasFDerivAt
      (fun y : ℝ × ℂ => Complex.exp ((y.1 : ℂ) * ((k : ℂ) * Complex.I)) * y.2)
      (Complex.exp ((z.1 : ℂ) * ((k : ℂ) * Complex.I)) • ContinuousLinearMap.snd ℝ ℝ ℂ +
        z.2 • γ'.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) z :=
    (hγ.comp z hasFDerivAt_fst).mul hasFDerivAt_snd
  have hv : ∀ g w : ℂ, (g • ContinuousLinearMap.snd ℝ ℝ ℂ +
      z.2 • γ'.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (0, w) = g * w := fun g w => by simp
  have h0 := (Tube.preservesOrientation_sphere_iff _).1 hT i
    (z.1, Complex.exp ((z.1 : ℂ) * ((k : ℂ) * Complex.I)) * z.2)
  have h1 := frame_pos (F := fun y => (T i y).1) (G := fun y => ((T.twist fun _ => k) i y).1)
    hF (fun y => congrArg Subtype.val (hG y)) hψ
    (by rw [hv, hv]; exact rotation_pos (Complex.exp_ne_zero _))
    (by first | exact h0 | simpa [frameMat] using h0)
  exact h1

/-- Twisting the tube of a surgery changes the coefficient by the twist. -/
private theorem isOrientedDehnSurgery_twist (h : Int.gcd s r = 1)
    {T : Tube (Knot.torusKnot s r h)} {k p q : ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p + k * q)
      (fun _ => q) oM) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.twist fun _ => k)
      (fun _ => p) (fun _ => q) oM := by
  obtain ⟨h2, hT, f, g, r', s', hf, hfs, hfo, hgs, hgo, hcov, hdet, hgl⟩ := hM
  refine ⟨h2, ?_, f, g, fun i => r' i - k * s' i, s', hf, hfs, hfo, hgs, hgo, hcov,
    fun i => ?_, fun i y t a θ hy => hgl i y t a θ (hy.trans ?_)⟩
  · exact preservesOrientation_twist h hT k
  · have e := hdet i
    try beta_reduce at e
    try beta_reduce
    linear_combination e
  · refine congrArg (T i) (Prod.ext rfl ?_)
    change (_ : ℂ) * _ = _
    rw [← Complex.exp_add]
    refine congrArg Complex.exp ?_
    push_cast
    ring

private theorem det_radial (c : ℝ) (f' : ℂ →L[ℝ] ℝ) (w : ℂ) :
    ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) 1).re *
        ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) Complex.I).im -
      ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) 1).im *
        ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) Complex.I).re =
      c * (c + f' 1 * w.re + f' Complex.I * w.im) := by
  have e1 : ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) 1).re = c + f' 1 * w.re := by
    simp
  have e2 : ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) 1).im = f' 1 * w.im := by
    simp
  have e3 : ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) Complex.I).re =
      f' Complex.I * w.re := by
    simp
  have e4 : ((c • ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) Complex.I).im =
      c + f' Complex.I * w.im := by
    simp
  rw [e1, e2, e3, e4]
  ring

/-- The radial shrinking maps have derivatives of positive determinant. -/
private theorem exists_hasFDerivAt_radialShrink {S : ℝ} (hS : 0 ≤ S) (w : ℂ) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (radialShrink S) L w ∧
      0 < (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  have hpos : 0 < 1 + S * Complex.normSq w := by
    have := mul_nonneg hS (Complex.normSq_nonneg w)
    linarith
  have hs := Real.sqrt_pos.2 hpos
  obtain ⟨q', hq, hq1, hqI⟩ : ∃ q' : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun z : ℂ => Complex.normSq z) q' w ∧ q' 1 = w.re + w.re ∧
        q' Complex.I = w.im + w.im := by
    have hr : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
    have hi : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
    exact ⟨_, ((hr.mul hr).add (hi.mul hi)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => Complex.normSq_apply z), by simp, by simp⟩
  have h4 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt w
    (((hq.const_mul S).const_add 1).sqrt hpos.ne')
  obtain ⟨f', hf, hf'⟩ : ∃ f' : ℂ →L[ℝ] ℝ,
      HasFDerivAt (fun z : ℂ => (√(1 + S * Complex.normSq z))⁻¹) f' w ∧
      ∀ v, f' v = -(√(1 + S * Complex.normSq w) ^ 2)⁻¹ *
        (1 / (2 * √(1 + S * Complex.normSq w)) * (S * q' v)) := ⟨_, h4, fun _ => rfl⟩
  have h6 : HasFDerivAt (radialShrink S) ((√(1 + S * Complex.normSq w))⁻¹ •
      ContinuousLinearMap.id ℝ ℂ + f'.smulRight w) w := hf.smul (hasFDerivAt_id w)
  have alg : ∀ t s x y n : ℝ, t * s = 1 → s ^ 2 = 1 + S * n → n = x * x + y * y →
      t + -(t ^ 3 * (S * x)) * x + -(t ^ 3 * (S * y)) * y = t ^ 3 :=
    fun t s x y n hi hs2 hn => by
      linear_combination t ^ 3 * hs2 + t ^ 3 * S * hn - t * (t * s + 1) * hi
  have e : (√(1 + S * Complex.normSq w))⁻¹ + f' 1 * w.re + f' Complex.I * w.im =
      (√(1 + S * Complex.normSq w))⁻¹ ^ 3 := by
    have a := alg _ _ w.re w.im _ (inv_mul_cancel₀ hs.ne') (Real.sq_sqrt hpos.le)
      (Complex.normSq_apply w)
    rw [hf' 1, hf' Complex.I, hq1, hqI]
    linear_combination a
  refine ⟨_, h6, ?_⟩
  rw [det_radial, e]
  exact mul_pos (inv_pos.2 hs) (pow_pos (inv_pos.2 hs) 3)

private theorem injective_of_det_pos {L : ℂ →L[ℝ] ℂ}
    (hd : 0 < (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
  have e : x = x.re • (1 : ℂ) + x.im • Complex.I := Complex.ext (by simp) (by simp)
  have hx' : x.re • L 1 + x.im • L Complex.I = 0 := by
    have h1 : L (x.re • (1 : ℂ) + x.im • Complex.I) = x.re • L 1 + x.im • L Complex.I := by
      rw [map_add, map_smul, map_smul]
    exact h1.symm.trans ((congrArg L e.symm).trans hx)
  have h1 : x.re * (L 1).re + x.im * (L Complex.I).re = 0 := by
    simpa using congrArg Complex.re hx'
  have h2 : x.re * (L 1).im + x.im * (L Complex.I).im = 0 := by
    simpa using congrArg Complex.im hx'
  have h3 : ((L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) * x.re = 0 := by
    linear_combination (L Complex.I).im * h1 - (L Complex.I).re * h2
  have h4 : ((L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) * x.im = 0 := by
    linear_combination (L 1).re * h2 - (L 1).im * h1
  exact Complex.ext ((mul_eq_zero.1 h3).resolve_left hd.ne')
    ((mul_eq_zero.1 h4).resolve_left hd.ne')

private theorem injective_mfderiv_comp {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (ℝ × ℂ) H} [ChartedSpace H (ℝ × ℂ)]
    {f : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {φ : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    {φ' : TangentSpace I p →L[ℝ] TangentSpace I (φ p)}
    (hf : MDifferentiableAt I (𝓡 3) f (φ p)) (hφ : HasMFDerivAt I I φ p φ')
    (hi : Function.Injective φ') (hfi : Function.Injective (mfderiv I (𝓡 3) f (φ p))) :
    Function.Injective (mfderiv I (𝓡 3) (fun z => f (φ z)) p) := by
  have h : HasMFDerivAt I (𝓡 3) (fun z => f (φ z)) p ((mfderiv I (𝓡 3) f (φ p)).comp φ') :=
    hf.hasMFDerivAt.comp p hφ
  rw [h.mfderiv]
  exact hfi.comp hi

/-- The standard tube of the great circle, shrunk radially. -/
private def squashTube (S : ℝ) (hS : 0 ≤ S) : Tube SphereTube.greatCircle := by
  have hr : ContDiff ℝ ∞ fun w : ℂ => radialShrink S w :=
    contDiff_radialShrink contDiff_const contDiff_id fun _ => hS
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : ℝ × ℂ => (z.1, radialShrink S z.2)) :=
    contMDiff_fst.prodMk (hr.contMDiff.comp contMDiff_snd)
  have hinj := radialShrink_injective hS
  fapply Knot.Tube.mk
  · exact fun i z => SphereTube.tube 0 i (z.1, radialShrink S z.2)
  case contMDiff' => exact fun i => ((SphereTube.tube 0).contMDiff' i).comp hsm
  case injective' =>
    intro i j a b w w' e
    obtain ⟨h1, h2, h3⟩ := (SphereTube.tube 0).injective' i j a b _ _ e
    exact ⟨h1, hinj h2, h3⟩
  case mfderiv_injective' =>
    intro i p
    obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_radialShrink hS p.2
    have hLi := injective_of_det_pos hd
    have hi : Function.Injective fun z : ℝ × ℂ => (z.1, L z.2) := fun x y e =>
      Prod.ext (Prod.mk.inj e).1 (hLi (Prod.mk.inj e).2)
    have a1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℂ → ℝ) p
        (ContinuousLinearMap.fst ℝ ℝ ℂ) := by
      first | exact hasMFDerivAt_fst p | exact hasMFDerivAt_fst
    have a2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd : ℝ × ℂ → ℂ) p
        (ContinuousLinearMap.snd ℝ ℝ ℂ) := by
      first | exact hasMFDerivAt_snd p | exact hasMFDerivAt_snd
    have hφ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun z : ℝ × ℂ => (z.1, radialShrink S z.2)) p
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
      a1.prodMk (hL.hasMFDerivAt.comp p a2)
    have hφ' : HasFDerivAt (fun z : ℝ × ℂ => (z.1, radialShrink S z.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
      hasFDerivAt_fst.prodMk (hL.comp p hasFDerivAt_snd)
    exact injective_mfderiv_comp (f := (SphereTube.tube 0).toFun i)
      (((SphereTube.tube 0).contMDiff' i _).mdifferentiableAt (by simp))
      hφ hi ((SphereTube.tube 0).mfderiv_injective' i _)
  all_goals first
    | exact fun i t => (congrArg (fun w => SphereTube.tube 0 i (t, w))
        (radialShrink_zero S)).trans ((SphereTube.tube 0).core i t)
    | exact fun i t w => (SphereTube.tube 0).periodic i t _

private theorem squashTube_apply (S : ℝ) (hS : 0 ≤ S) (t : ℝ) (w : ℂ) :
    squashTube S hS 0 (t, w) = SphereTube.tubeMap 0 (t, radialShrink S w) := rfl

private theorem squashTube_preservesOrientation (S : ℝ) (hS : 0 ≤ S) :
    (squashTube S hS).PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Tube.preservesOrientation_sphere_iff _).2 fun i z => ?_
  have h0 := (Tube.preservesOrientation_sphere_iff _).1 (SphereTube.preservesOrientation_tube 0) i
    (z.1, radialShrink S z.2)
  obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_radialShrink hS z.2
  have hψ : HasFDerivAt (fun y : ℝ × ℂ => radialShrink S y.2)
      (L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) z := hL.comp z hasFDerivAt_snd
  have hF1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun y => (SphereTube.tube 0 i y).1) :=
    contMDiff_val_sphere.comp ((SphereTube.tube 0).contMDiff_self i)
  have hF : Differentiable ℝ (fun y => (SphereTube.tube 0 i y).1) :=
    hF1.contDiff.differentiable (by simp)
  have h1 := frame_pos (F := fun y => (SphereTube.tube 0 i y).1)
    (G := fun y => (squashTube S hS i y).1) hF (fun _ => rfl) hψ hd
    (by first | exact h0 | simpa [frameMat] using h0)
  exact h1

/-- A surgery on the torus knot with coefficient `p / q`, in the tube of its orbit coordinate. -/
theorem isOrientedDehnSurgery_sumTube (h : Int.gcd s r = 1) (huv : u * r + v * s = 1)
    {T : Tube (Knot.torusKnot s r h)} (hT : T.IsZeroFramed) {p q : ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (sumTube h huv)
      (fun _ => p - r * s * q) (fun _ => q) oM := by
  have hv : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  have h1 : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (T.twist fun _ => r * s)
      (fun _ => p - r * s * q) (fun _ => q) oM := by
    refine isOrientedDehnSurgery_twist h ?_
    rw [hv, hv] at hM
    simpa using hM
  obtain ⟨Φ, hΦ, hTT⟩ := (sumTube h huv).exists_diffeomorph_of_sphereLinkingNumber_eq
    (T.twist fun _ => r * s) (preservesOrientation_sumTube h huv) h1.2.1 fun i => by
      rw [sphereLinkingNumber_sumTube,
        Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hM.2.1,
        (T.abelianization_parallel_eq_one_iff i (T.parallelLoop i) fun _ => rfl).1 (hT i)]
      ring
  exact h1.of_eqOn_closedBall (preservesOrientation_sumTube h huv) Φ hΦ hTT

/-- The fibre and orbit coordinates of the points of the tube around the axis. -/
theorem coord_tubeMap (t a θ : ℝ) :
    fstCoord (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) ≠ 0 ∧
    sndCoord (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) ≠ 0 ∧
    fibreCoord u v (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) =
      Complex.exp (((u * t + v * θ : ℝ) : ℂ) * Complex.I) ∧
    orbitCoord r s (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) =
      Complex.exp ((a : ℂ) + ((r * θ - s * t : ℝ) : ℂ) * Complex.I) := by
  have hρ : 0 < (SphereTube.rho (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)))⁻¹ :=
    inv_pos.2 (SphereTube.rho_pos _)
  have ea := fstCoord_tubeMap t (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))
  have eb := sndCoord_tubeMap t (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))
  have da : dir (fstCoord (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) *
      Complex.I)))) = Complex.exp (t * Complex.I) := by
    rw [ea, dir_ofReal_mul hρ, dir_of_norm_eq_one (norm_exp_mul_I t)]
  have db : dir (sndCoord (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) *
      Complex.I)))) = Complex.exp (θ * Complex.I) := by
    rw [eb, dir_ofReal_mul hρ, dir_exp_add_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ea]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  · rw [eb]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  · rw [fibreCoord, da, db, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  · have hn : ‖sndCoord (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) *
        Complex.I)))‖ / ‖fstCoord (SphereTube.tubeMap 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) *
          Complex.I)))‖ = Real.exp a := by
      rw [ea, eb, norm_mul, norm_mul, norm_exp_mul_I, mul_one,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 (Complex.ofReal_ne_zero.2 hρ.ne')),
        Complex.norm_exp]
      simp
    rw [orbitCoord, hn, da, db, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add,
      Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf

/-- The complement of the great circle is the set of points off the axis. -/
theorem mem_complement_greatCircle_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ SphereTube.greatCircle.complement ↔ sndCoord x ≠ 0 := by
  rw [Link.mem_complement]
  refine ⟨fun h hx => h 0 _ (tubeMap_arg_fstCoord hx), fun h i t ht => h ?_⟩
  rw [← ht]
  exact (sndCoord_tubeMap_eq_zero_iff t 0).2 rfl

/-- The vector `(z, c)` of the plane of two complex coordinates. -/
private def discVec (c : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![z.re, z.im, c, 0]

private theorem continuous_discVec (c : ℝ) : Continuous (discVec c) := by
  have h : Continuous fun z : ℂ => (![z.re, z.im, c, 0] : Fin 4 → ℝ) :=
    continuous_pi fun j => by
      fin_cases j
      exacts [Complex.continuous_re, Complex.continuous_im, continuous_const, continuous_const]
  exact (PiLp.continuous_toLp 2 _).comp h

/-- A tube of the great circle whose parallel is a standard one is zero-framed. -/
private theorem isZeroFramed_of_apply_one {T : Tube SphereTube.greatCircle} {c : ℝ} (hc : 0 < c)
    (hT : ∀ t : ℝ, T 0 (t, 1) = SphereTube.tubeMap 0 (t, (c : ℂ))) : T.IsZeroFramed := by
  have k0 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (fstCoord x).re = x.1.ofLp 0 :=
    fun x => by first | rfl | simp [fstCoord]
  have k1 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (fstCoord x).im = x.1.ofLp 1 :=
    fun x => by first | rfl | simp [fstCoord]
  have k2 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (sndCoord x).re = x.1.ofLp 2 :=
    fun x => by first | rfl | simp [sndCoord]
  have k3 : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (sndCoord x).im = x.1.ofLp 3 :=
    fun x => by first | rfl | simp [sndCoord]
  have hv : ∀ z, discVec c z ≠ 0 := fun z h => by
    have e : (discVec c z).ofLp 2 = c := rfl
    rw [h] at e
    exact hc.ne (by simpa using e)
  have hmem : ∀ z, ‖discVec c z‖⁻¹ • discVec c z ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun z => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv z))]
  have hvc := continuous_discVec c
  refine Tube.isZeroFramed_of_disc T
    (fun _ z => ⟨‖discVec c z‖⁻¹ • discVec c z, hmem z⟩)
    (fun _ => (Continuous.subtype_mk
      ((hvc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hv z)).smul hvc) hmem).continuousOn)
    (fun i t => ?_) (fun i z _ => ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Eq.trans (Subtype.ext ?_) (hT t).symm
    have hρ : 0 < (SphereTube.rho (t, (c : ℂ)))⁻¹ := inv_pos.2 (SphereTube.rho_pos _)
    have c0 : (SphereTube.tubeMap 0 (t, (c : ℂ))).1.ofLp 0 =
        (SphereTube.rho (t, (c : ℂ)))⁻¹ * (Complex.exp (t * Complex.I)).re :=
      (k0 _).symm.trans (by rw [fstCoord_tubeMap, Complex.re_ofReal_mul])
    have c1 : (SphereTube.tubeMap 0 (t, (c : ℂ))).1.ofLp 1 =
        (SphereTube.rho (t, (c : ℂ)))⁻¹ * (Complex.exp (t * Complex.I)).im :=
      (k1 _).symm.trans (by rw [fstCoord_tubeMap, Complex.im_ofReal_mul])
    have c2 : (SphereTube.tubeMap 0 (t, (c : ℂ))).1.ofLp 2 =
        (SphereTube.rho (t, (c : ℂ)))⁻¹ * c :=
      (k2 _).symm.trans (by rw [sndCoord_tubeMap, Complex.re_ofReal_mul, Complex.ofReal_re])
    have c3 : (SphereTube.tubeMap 0 (t, (c : ℂ))).1.ofLp 3 =
        (SphereTube.rho (t, (c : ℂ)))⁻¹ * 0 :=
      (k3 _).symm.trans (by rw [sndCoord_tubeMap, Complex.im_ofReal_mul, Complex.ofReal_im])
    have hx : (SphereTube.tubeMap 0 (t, (c : ℂ))).1 =
        (SphereTube.rho (t, (c : ℂ)))⁻¹ • discVec c (Complex.exp (t * Complex.I)) := by
      ext j
      fin_cases j
      exacts [c0, c1, c2, c3]
    have hn : ‖(SphereTube.tubeMap 0 (t, (c : ℂ))).1‖ = 1 :=
      mem_sphere_zero_iff_norm.1 (SphereTube.tubeMap 0 (t, (c : ℂ))).2
    rw [hx, norm_smul, Real.norm_of_nonneg hρ.le] at hn
    rw [hx]
    exact congrArg (fun a : ℝ => a • discVec c (Complex.exp (t * Complex.I)))
      (inv_eq_of_mul_eq_one_left hn)
  · rintro ⟨t, ht⟩
    have hne : sndCoord (⟨‖discVec c z‖⁻¹ • discVec c z, hmem z⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 := fun h => by
      have e : ‖discVec c z‖⁻¹ * c = 0 := (k2 _).symm.trans (congrArg Complex.re h)
      exact (mul_pos (inv_pos.2 (norm_pos_iff.2 (hv z))) hc).ne' e
    have hm := (mem_complement_greatCircle_iff _).2 hne
    rw [Link.mem_complement] at hm
    exact hm i t ht

private theorem sphereLinkingNumber_squashTube (S : ℝ) (hS : 0 ≤ S) (i : Fin 1) :
    ((squashTube S hS).corePair i).sphereLinkingNumber 0 1 =
      ((SphereTube.tube 0).corePair i).sphereLinkingNumber 0 1 := by
  have hpos : 0 < 1 + S * Complex.normSq 1 := by
    have := mul_nonneg hS (Complex.normSq_nonneg 1)
    linarith
  have h1 : (squashTube S hS).IsZeroFramed :=
    isZeroFramed_of_apply_one (c := (√(1 + S * Complex.normSq 1))⁻¹)
      (inv_pos.2 (Real.sqrt_pos.2 hpos)) fun t =>
        (squashTube_apply S hS t 1).trans (congrArg (fun w => SphereTube.tubeMap 0 (t, w))
          (by rw [radialShrink, Complex.real_smul, mul_one]))
  have h2 : (SphereTube.tube 0).IsZeroFramed :=
    isZeroFramed_of_apply_one (c := 1) one_pos fun t =>
      congrArg (fun w => SphereTube.tubeMap 0 (t, w)) Complex.ofReal_one.symm
  exact ((Tube.isZeroFramed_iff_corePair _).1 h1 i).trans
    ((Tube.isZeroFramed_iff_corePair _).1 h2 i).symm

/-- **The lens space surgeries as surgeries on the great circle.**  For `|r s q - p| = 1` the
oriented surgery of coefficient `p / q` on the torus knot `T(s, r)` is the oriented surgery of
coefficient `p / (q r²)` on the great circle. -/
theorem isOrientedDehnSurgery_tube_zero (h : Int.gcd s r = 1)
    {T : Tube (Knot.torusKnot s r h)} (hT : T.IsZeroFramed) {p q : ℤ} (hd : |r * s * q - p| = 1)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (SphereTube.tube 0) ![p]
      ![q * r ^ 2] oM := by
  obtain ⟨v, u, hvu⟩ := Int.isCoprime_iff_gcd_eq_one.2 h
  have huv : u * r + v * s = 1 := by linarith
  have huvC : (u : ℂ) * r + v * s = 1 := by exact_mod_cast huv
  have : T2Space M := hM.1
  -- the coefficient `1 / m` in the tube of the orbit coordinate
  obtain ⟨ε, hε, hp⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ p = r * s * q + ε := by
    rcases (abs_eq zero_le_one).1 hd with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  set m := ε * q with hm
  have h1 : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (sumTube h huv)
      (fun _ => 1) (fun _ => m) oM := by
    refine (isOrientedDehnSurgery_sumTube h huv hT hM).neg_coefficients fun _ => ?_
    rcases hε with rfl | rfl
    · exact Or.inl ⟨by rw [hp]; ring, by rw [hm]; ring⟩
    · exact Or.inr ⟨by rw [hp]; ring, by rw [hm]; ring⟩
  obtain ⟨g, k, hg, hgi, hks, hko, hc, hgl, hki, hav⟩ := h1.exists_data_of_det
    (r := fun _ => 0) (s := fun _ => 1) (fun _ => by norm_num)
  obtain ⟨E, N, hN, hN1, hE, hEi, hE0, hEc⟩ := exists_complementMap (m := m) (k := k 0) h huv hg hgi
    (hks 0) (hko 0) (fun z => (hc z).imp_right fun ⟨i, t, ht⟩ => ⟨t, by
      rwa [Subsingleton.elim i 0] at ht⟩)
    (fun t a θ => by simpa [sumTube_apply] using hgl 0 t a θ)
    (fun t t' e => (hki 0 0 t t' 0 0 e).2.2) (hav 0)
  -- the small tube around the axis
  have hS : 0 ≤ N⁻¹ ^ 2 := by positivity
  set U := squashTube (N⁻¹ ^ 2) hS
  have hUo : U.PreservesOrientation (Manifold.sphereOrientation 3) :=
    squashTube_preservesOrientation _ hS
  have hmem := mem_complement_greatCircle_iff
  have hnorm : ∀ a θ : ℝ, ‖Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp a :=
    fun a θ => by simp [Complex.norm_exp]
  -- its points in polar coordinates
  have hUp : ∀ a : ℝ, ∃ a' : ℝ, Real.exp a' < N ∧ ∀ t θ : ℝ,
      U 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        SphereTube.tubeMap 0 (t, Complex.exp ((a' : ℂ) + (θ : ℂ) * Complex.I)) := by
    intro a
    set c := √(1 + N⁻¹ ^ 2 * Real.exp a ^ 2) with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hsh : ∀ θ : ℝ, radialShrink (N⁻¹ ^ 2) (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.exp (((a - Real.log c : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
      intro θ
      rw [radialShrink, Complex.normSq_eq_norm_sq, hnorm, ← hc, Complex.exp_add, Complex.exp_add,
        ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_sub, Real.exp_log hc0,
        Complex.real_smul]
      push_cast
      field_simp
    refine ⟨a - Real.log c, ?_, fun t θ => ?_⟩
    · have hlt : N⁻¹ * Real.exp a < c := by
        rw [hc]
        exact Real.lt_sqrt_of_sq_lt (by rw [mul_pow]; linarith)
      rw [Real.exp_sub, Real.exp_log hc0, div_lt_iff₀ hc0]
      calc Real.exp a = N * (N⁻¹ * Real.exp a) := (mul_inv_cancel_left₀ hN.ne' _).symm
        _ < N * c := mul_lt_mul_of_pos_left hlt hN
    · exact (squashTube_apply _ hS t _).trans (congrArg (fun w => SphereTube.tubeMap 0 (t, w))
        (hsh θ))
  have hUK : ∀ z, U 0 z ∈ (Knot.torusKnot s r h).complement := by
    rintro ⟨t, w⟩
    rcases eq_or_ne w 0 with rfl | hw
    · refine mem_complement_torusKnot h huv (Or.inr (Or.inl ?_))
      rw [U.core]
      exact (sndCoord_tubeMap_eq_zero_iff t 0).2 rfl
    · obtain ⟨a, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
      obtain ⟨a', ha', hUa⟩ := hUp a
      rw [hUa]
      obtain ⟨-, -, -, c4⟩ := coord_tubeMap (u := u) (v := v) (r := r) (s := s) t a' θ
      refine mem_complement_torusKnot h huv (Or.inr (Or.inr fun h1 => ?_))
      rw [← hnorm a' (r * θ - s * t), ← c4, h1, norm_one] at ha'
      exact hN1.not_gt ha'
  have hgU : ∀ t a θ : ℝ, E (U 0 ((m * r ^ 2 : ℤ) * θ + (1 - m * r * s : ℤ) * t,
      Complex.exp ((a : ℂ) + (((1 + m * r * s : ℤ) * θ + (-(m * s ^ 2) : ℤ) * t : ℝ) : ℂ) *
        Complex.I))) = g (U 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I))) := by
    intro t a θ
    obtain ⟨a', ha', hUa⟩ := hUp a
    rw [hUa, hUa]
    obtain ⟨c1, c2, c3, c4⟩ := coord_tubeMap (u := u) (v := v) (r := r) (s := s)
      ((m * r ^ 2 : ℤ) * θ + (1 - m * r * s : ℤ) * t) a'
      ((1 + m * r * s : ℤ) * θ + (-(m * s ^ 2) : ℤ) * t)
    obtain ⟨d1, d2, d3, d4⟩ := coord_tubeMap (u := u) (v := v) (r := r) (s := s) t a' θ
    rw [hE0 _ c1 c2 (by rwa [c4, hnorm]), c3, c4, dir_exp_add_mul_I,
      ← point_coord huv d1 d2, d3, d4, ← Complex.exp_int_mul, ← Complex.exp_add]
    refine congrArg g (congrArg₂ (point u v r s) (congrArg Complex.exp ?_)
      (congrArg Complex.exp ?_))
    · push_cast
      linear_combination (m * r * θ - m * s * t : ℂ) * Complex.I * huvC
    · push_cast
      ring
  have hsurg : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 1 + m * r * s)
      (fun _ => m * r ^ 2) oM := by
    have hEs : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : SphereTube.greatCircle.complement => E y) :=
      fun y => (hE _ ((hmem y).1 y.2)).1.comp y (contMDiff_subtype_val y)
    have hEo : ((Manifold.sphereOrientation 3).restrictOpens
        SphereTube.greatCircle.complement).Preserves oM
          (fun y : SphereTube.greatCircle.complement => E y) := fun y =>
      Manifold.Orientation.PreservesAt.comp
        (f := (Subtype.val : SphereTube.greatCircle.complement → _))
        (hE _ ((hmem y).1 y.2)).2
        ((Manifold.sphereOrientation 3).restrictOpens_preserves SphereTube.greatCircle.complement y)
        ((hE _ ((hmem y).1 y.2)).1.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := ∞) (by simp))
    have hUs : ∀ z, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (U 0) z := U.contMDiff_self 0
    refine ⟨inferInstance, hUo, fun y : SphereTube.greatCircle.complement => E y,
      fun _ z => g (U 0 z), fun _ => -(m * s ^ 2), fun _ => 1 - m * r * s, ?_, hEs,
      ⟨_, (Manifold.sphereOrientation 3).restrictOpens_preserves _, hEo⟩,
      fun _ z => (hg _ (hUK z)).1.comp z (hUs z), fun _ z => (hg _ (hUK z)).2.comp (hUo 0 z)
        ((hg _ (hUK z)).1.mdifferentiableAt (by simp)) ((hUs z).mdifferentiableAt (by simp)),
      eq_univ_of_forall fun z => ?_, fun _ => by ring, fun i y t a θ hy => ?_⟩
    · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hEs.continuous
        (fun y y' e => Subtype.ext (hEi ((hmem y).1 y.2) ((hmem y').1 y'.2) e))
        (Manifold.isOpenMap_of_bijective_mfderiv (hEs.of_le (by simp)) fun y =>
          SurgeryData.bijective_mfderiv_of_preservesAt (hEo y))
    · rcases hEc z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨⟨x, (hmem x).2 hx⟩, rfl⟩
      · refine Or.inr (mem_iUnion.2 ⟨0, (Complex.arg (fstCoord y), 0), ?_⟩)
        exact congrArg g ((U.core 0 _).trans (tubeMap_arg_fstCoord hy))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (congrArg E hy).trans (hgU t a θ)
  -- the standard tube
  obtain ⟨Φ, hΦ, hTT⟩ := (SphereTube.tube 0).exists_diffeomorph_of_sphereLinkingNumber_eq U
    (SphereTube.preservesOrientation_tube 0) hUo fun i =>
      (sphereLinkingNumber_squashTube _ hS i).symm
  refine (hsurg.of_eqOn_closedBall (SphereTube.preservesOrientation_tube 0) Φ hΦ
    hTT).neg_coefficients fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases hε with rfl | rfl
  · exact Or.inl ⟨by simp [hp, hm]; ring, by simp [hm]⟩
  · exact Or.inr ⟨by simp [hp, hm]; ring, by simp [hm]⟩

attribute [local instance] finrank_real_complexPlane_eq_three_add_one in
/-- **The lens space surgeries on torus knots, oriented.**  For `|r s q - p| = 1` the oriented
surgery of coefficient `p / q` on the torus knot `T(s, r)` is the lens space `L(|p|, q s²)` with
the orientation of the quotient reversed if `p > 0`, and with that of `L(|p|, q s²)` if `p < 0`. -/
theorem isOrientedLensSpace (h : Int.gcd s r = 1) {T : Tube (Knot.torusKnot s r h)}
    (hT : T.IsZeroFramed) {p q : ℤ} (hd : |r * s * q - p| = 1) (hp : p ≠ 0)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    IsOrientedLensSpace p.natAbs (-(p.sign * q * s ^ 2)) oM := by
  have h1 : (r * s * q - p) ^ 2 = 1 := by rw [← sq_abs, hd, one_pow]
  have hco : IsCoprime p (q * s ^ 2) := ⟨p - 2 * (r * s * q), q * r ^ 2, by linear_combination h1⟩
  have hs : p.sign = 1 ∧ (p.natAbs : ℤ) = p ∨ p.sign = -1 ∧ (p.natAbs : ℤ) = -p := by
    rcases lt_or_gt_of_ne hp with h0 | h0
    · exact Or.inr ⟨Int.sign_eq_neg_one_of_neg h0, by omega⟩
    · exact Or.inl ⟨Int.sign_eq_one_of_pos h0, by omega⟩
  have h2 : p.sign ^ 2 = 1 := by rcases hs with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  obtain ⟨N, _, _, _, o, hN⟩ := exists_isOrientedLensSpace (p := p.natAbs)
    (q := -(p.sign * q * s ^ 2)) (Int.natAbs_pos.2 hp) (by
      rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩
      · simpa [e, e'] using hco.neg_right
      · simpa [e, e'] using hco.neg_left)
  have hN' := FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero
    (FarFloer.LensSpace.isOrientedLensSpace_of_mul_modEq_one (q' := -(p.sign * q * r ^ 2)) hN
      (Int.modEq_iff_dvd.2 (Int.natAbs_dvd.2 ⟨p - 2 * (r * s * q), by
        linear_combination -h1 - (q ^ 2 * r ^ 2 * s ^ 2) * h2⟩)))
  obtain ⟨φ, hφ⟩ := (hN'.neg_coefficients (p' := ![p]) (q' := ![q * r ^ 2])
    (Fin.forall_fin_one.2 (by
      rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e']))).exists_diffeomorph
    (isOrientedDehnSurgery_tube_zero h hT hd hM)
  obtain ⟨hp', π, hπ, ho⟩ := hN
  have hπs : ContMDiff (𝓡 3) (𝓡 3) ∞ π := by
    rw [show complexCoordinates = coordSphere from funext fun _ => Subtype.ext rfl] at hπ
    exact (isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff
  exact ⟨hp', φ ∘ π, hπ.comp_diffeomorph φ, fun x => (hφ (π x)).comp (ho x)
    ((φ.contMDiff _).mdifferentiableAt (by simp)) ((hπs x).mdifferentiableAt (by simp))⟩

end Manifold3.TorusKnotLens
