/-
Linear tubes as coordinates on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvature
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFrame

/-!
# Linear tubes as coordinates on the product with the line

Let the field `v` be the first field of the frame in a linear tube. Then the almost complex
structure on the product with the line that belongs to `v` is standard along the cylinder over the
closed orbit, in the coordinates `(s + i t, z)` of the tube. Away from the cylinder it contains the
linear flow.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.lineBox`: these coordinates.
* `SeibergWitten.VortexLine.LinearTube.lineStructure`: the almost complex structure in them.

## Main results

* `SeibergWitten.VortexLine.LinearTube.boxQuaternion_lineBox`: the differential of the coordinates.
* `SeibergWitten.VortexLine.LinearTube.isBox_lineBox`: the almost complex structure.
-/

open Complex EmbeddedContact SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)

/-- The point of the product of the line with the tube that has the coordinates `(s + i t, z)`. -/
def lineBox (c : ℂ × ℂ) : ℝ × Y := (c.1.re, T (c.1.im, c.2))

/-- The almost complex structure with `∂ₛ ↦ ∂ₜ + A(t) z` and `1 ↦ i`. -/
def lineStructure (c : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  I • ContinuousLinearMap.id ℝ (ℂ × ℂ) + flow (T.rotation c.1.im) (T.shear c.1.im) c.2 •
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem lineStructure_apply (c u : ℂ × ℂ) : T.lineStructure c u =
    (I * u.1, I * u.2 + flow (T.rotation c.1.im) (T.shear c.1.im) c.2 * conj u.1) :=
  Prod.ext (by simp [lineStructure]) (by simp [lineStructure])

theorem lineStructure_lineStructure (c u : ℂ × ℂ) :
    T.lineStructure c (T.lineStructure c u) = -u := by
  simp only [lineStructure_apply, map_mul, conj_I]
  refine Prod.ext ?_ ?_
  · change _ = -u.1
    linear_combination u.1 * I_mul_I
  · change _ = -u.2
    linear_combination u.2 * I_mul_I

theorem contDiff_lineStructure : ContDiff ℝ ∞ T.lineStructure :=
  contDiff_const.add (((contDiff_field (T := T) 0).snd.comp
    ((imCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)).smul contDiff_const)

variable {T} [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}

/-- The components of tangent vectors in the frame. -/
theorem equivFun_mfderiv {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) (a : ℝ) (z : ℂ) :
    (he.toBasisAt (mem_univ (T p))).equivFun (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
      (a, a * flow (T.rotation p.1) (T.shear p.1) p.2 + z)) = ![a, z.re, z.im] := by
  have h1 : ((a, a * flow (T.rotation p.1) (T.shear p.1) p.2 + z) : ℝ × ℂ) =
      a • T.field 0 p + z.re • T.field 1 p + z.im • T.field 2 p := by
    refine Prod.ext ?_ ?_
    · simp [field]
    · change _ = a • flow (T.rotation p.1) (T.shear p.1) p.2 + z.re • (1 : ℂ) + z.im • I
      rw [real_smul, real_smul, real_smul, mul_one, add_assoc, re_add_im]
  rw [← LinearEquiv.eq_symm_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp only [IsLocalFrameOn.toBasisAt_coe, ← mfderiv_field hp]
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
  change D _ = a • D _ + z.re • D _ + z.im • D _
  rw [h1, map_add, map_add, map_smul, map_smul, map_smul]

omit [IsManifold (𝓡 3) ∞ Y] in
theorem boxDeriv_lineBox {c : ℂ × ℂ} (hc : ‖c.2‖ < T.radius) (u : ℂ × ℂ) :
    boxDeriv T.lineBox c u =
      (u.1.re, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (c.1.im, c.2) (u.1.im, u.2)) := by
  let L : ℂ × ℂ →L[ℝ] ℝ × ℂ := (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have h1 := mfderiv_comp c ((contMDiffAt (p := L c) hc).mdifferentiableAt (by simp))
    L.hasMFDerivAt.mdifferentiableAt
  rw [L.mfderiv_eq] at h1
  exact Prod.ext (DFunLike.congr_fun (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).fderiv u)
    (DFunLike.congr_fun h1 u)

/-- The components of the differential of the coordinates. -/
theorem equivFun_boxDeriv {c : ℂ × ℂ} (hc : ‖c.2‖ < T.radius) (u : ℂ × ℂ) :
    (he.toBasisAt (mem_univ (T.lineBox c).2)).equivFun (boxDeriv T.lineBox c u).2 =
      ![u.1.im, (u.2 - u.1.im * flow (T.rotation c.1.im) (T.shear c.1.im) c.2).re,
        (u.2 - u.1.im * flow (T.rotation c.1.im) (T.shear c.1.im) c.2).im] := by
  rw [boxDeriv_lineBox hc, ← equivFun_mfderiv (he := he) (p := (c.1.im, c.2)) hc, add_sub_cancel]
  rfl

/-- The differential of the coordinates. -/
theorem boxQuaternion_lineBox {c : ℂ × ℂ} (hc : ‖c.2‖ < T.radius) (u : ℂ × ℂ) :
    boxQuaternion he T.lineBox c u = ⟨u.1.re, u.1.im,
      (u.2 - u.1.im * flow (T.rotation c.1.im) (T.shear c.1.im) c.2).re,
      (u.2 - u.1.im * flow (T.rotation c.1.im) (T.shear c.1.im) c.2).im⟩ := by
  have h1 (k : Fin 3) : boxComponent he T.lineBox c (some k) u = _ :=
    congrFun (equivFun_boxDeriv (he := he) hc u) k
  have h2 : boxComponent he T.lineBox c none u = u.1.re := congrArg Prod.fst (boxDeriv_lineBox hc u)
  ext <;> simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK, h1, h2]

/-- **Linear tubes as coordinates.** -/
theorem isBox_lineBox (hv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → v (T p) = ![1, 0, 0]) (t : ℝ) :
    IsBox (leftMul he v) {c : ℂ × ℂ | ‖c.2‖ < T.radius ∧ |c.1.im - t| < T.period / 2} T.lineBox
      T.lineStructure := by
  refine ⟨fun c hc => ?_, fun c hc c' hc' h => ?_, fun c hc => ?_,
    T.contDiff_lineStructure.contDiffOn, fun c hc u => ?_⟩
  · exact ((reCLM.contDiff.comp contDiff_fst).contMDiff.contMDiffAt.prodMk
      ((contMDiffAt (p := (c.1.im, c.2)) hc.1).comp c ((imCLM.contDiff.comp contDiff_fst).prodMk
        contDiff_snd).contMDiff.contMDiffAt)).contMDiffWithinAt
  · obtain ⟨h1, k, h2⟩ := (T.eq_iff _ _ hc.1 hc'.1).1 (congrArg Prod.snd h)
    have h3 : c'.1.im = c.1.im + k * T.period := h2
    have h4 : k = 0 := by
      have h5 := abs_lt.1 hc.2
      have h6 := abs_lt.1 hc'.2
      have h7 : |(k : ℝ)| < 1 := by
        rw [← mul_lt_mul_iff_left₀ T.period_pos, one_mul, ← abs_of_pos T.period_pos, ← abs_mul,
          abs_of_pos T.period_pos, abs_lt]
        constructor <;> linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    rw [h4, Int.cast_zero, zero_mul, add_zero] at h3
    exact Prod.ext (Complex.ext (congrArg Prod.fst h) h3.symm) h1
  · intro u u' h
    have h1 := congrArg (fun w => (he.toBasisAt (mem_univ (T.lineBox c).2)).equivFun w.2) h
    rw [equivFun_boxDeriv hc.1, equivFun_boxDeriv hc.1] at h1
    have h2 : u.1 = u'.1 := Complex.ext (by simpa [boxDeriv_lineBox hc.1] using congrArg Prod.fst h)
      (congrFun h1 0)
    have h3 := Complex.ext (congrFun h1 1) (congrFun h1 2)
    rw [h2, sub_left_inj] at h3
    exact Prod.ext h2 h3
  · have h1 := equivFun_boxDeriv (he := he) hc.1 u
    have h2 := equivFun_boxDeriv (he := he) hc.1 (T.lineStructure c u)
    have h3 := hv (c.1.im, c.2) hc.1
    refine Prod.ext ?_ ((he.toBasisAt (mem_univ (T.lineBox c).2)).equivFun.injective (h2.trans
      (Eq.trans ?_ ((he.toBasisAt (mem_univ (T.lineBox c).2)).equivFun.apply_symm_apply _).symm)))
    · change (boxDeriv T.lineBox c (T.lineStructure c u)).1 = -(v (T (c.1.im, c.2)) ⬝ᵥ
        (he.toBasisAt (mem_univ (T.lineBox c).2)).equivFun (boxDeriv T.lineBox c u).2)
      rw [h1, h3, boxDeriv_lineBox hc.1, lineStructure_apply]
      simp
    · change _ = (boxDeriv T.lineBox c u).1 • v (T (c.1.im, c.2)) + v (T (c.1.im, c.2)) ⨯₃
        (he.toBasisAt (mem_univ (T.lineBox c).2)).equivFun (boxDeriv T.lineBox c u).2
      rw [h1, h3, boxDeriv_lineBox hc.1, lineStructure_apply]
      funext k
      fin_cases k
      · simp [cross_apply]
      · simp [cross_apply]
        ring
      · simp [cross_apply]
        ring

end SeibergWitten.VortexLine.LinearTube
