/-
The clock in coordinates along a surface.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Flux
import Canon.Lemmas.SeibergWitten.MovingPath.AxisChart
import Canon.Lemmas.SeibergWitten.MovingPath.ClockVariation

/-!
# The clock in coordinates

The clock of a solution of the Seiberg-Witten equations is a mean of its curvature. In coordinates
along a surface the difference of the clocks of two solutions is the product of a fixed two-form and
the difference of their curvatures. The exterior derivative of this two-form gives the variation of
the clock when the surface is moved.

## Main definitions

* `SeibergWitten.MovingPath.wedgeForm`: the exterior product of two one-forms.
* `SeibergWitten.MovingPath.pullForm`: a path of one-forms in coordinates.

## Main results

* `SeibergWitten.MovingPath.IsAxisChart.det_boxMatrix_pos`: the coordinates preserve the
  orientation.
* `SeibergWitten.MovingPath.curvatureMean_eq_integral`: the clock as an integral over the product.
* `SeibergWitten.MovingPath.IsAxisChart.exists_clockForm`: the clock in coordinates.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface (clockField curvatureMean imPart)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

section Wedge

/-- The exterior product of two one-forms. -/
def wedgeForm (A B : ℂ × ℂ →L[ℝ] ℝ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  .alternatizeUncurryFin (A.smulRight (.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) B))

theorem wedgeForm_apply (A B : ℂ × ℂ →L[ℝ] ℝ) (x y : ℂ × ℂ) :
    wedgeForm A B ![x, y] = A x * B y - A y * B x := by
  have r0 : Fin.removeNth (0 : Fin 2) ![x, y] = ![y] := by
    funext j
    fin_cases j
    rfl
  have r1 : Fin.removeNth (1 : Fin 2) ![x, y] = ![x] := by
    funext j
    fin_cases j
    rfl
  rw [wedgeForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, r0, r1]
  simp
  ring

theorem wedgeForm_zero (A : ℂ × ℂ →L[ℝ] ℝ) : wedgeForm A 0 = 0 := by
  have h : ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) 0 = 0 := rfl
  rw [wedgeForm, h, ContinuousLinearMap.smulRight_zero]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℂ × ℂ) ℝ)

variable {A B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {V : Set (ℂ × ℂ)} {p : ℂ × ℂ}

theorem contDiffOn_wedgeForm (hA : ContDiffOn ℝ ∞ A V) (hB : ContDiffOn ℝ ∞ B V) :
    ContDiffOn ℝ ∞ (fun p => wedgeForm (A p) (B p)) V := by
  have h := hA.smulRight ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ)
    (F := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn hB)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℂ × ℂ) ℝ).contDiff.comp_contDiffOn h

/-- The exterior derivative of the product of a differential with a one-form. -/
theorem extDeriv_wedgeForm {f : ℂ × ℂ → ℝ} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hB : ContDiffOn ℝ ∞ B V) (hp : p ∈ V) (x y z : ℂ × ℂ) :
    _root_.extDeriv (fun q => wedgeForm (fderiv ℝ f q) (B q)) p ![x, y, z] =
      fderiv ℝ f p y * connectionCurvature B p x z - fderiv ℝ f p x * connectionCurvature B p y z -
        fderiv ℝ f p z * connectionCurvature B p x y := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) V := hf.fderiv_of_isOpen hV (by simp)
  have h2 : DifferentiableAt ℝ (fun q => wedgeForm (fderiv ℝ f q) (B q)) p :=
    ((contDiffOn_wedgeForm h1 hB).contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have h4 := ((h1.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h5 := ((hB.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h3 (x y z : ℂ × ℂ) : fderiv ℝ (fun q => wedgeForm (fderiv ℝ f q) (B q) ![y, z]) p x =
      fderiv ℝ (fderiv ℝ f) p x y * B p z + fderiv ℝ f p y * fderiv ℝ B p x z -
        (fderiv ℝ (fderiv ℝ f) p x z * B p y + fderiv ℝ f p z * fderiv ℝ B p x y) := by
    have h6 (y z : ℂ × ℂ) := (h4.clm_apply (hasFDerivAt_const y p)).fun_mul
      (h5.clm_apply (hasFDerivAt_const z p))
    simp only [wedgeForm_apply]
    rw [((h6 y z).fun_sub (h6 z y)).fderiv]
    simp
    ring
  have hs := (hf.contDiffAt (hV.mem_nhds hp)).isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have r0 : Fin.removeNth (0 : Fin 3) ![x, y, z] = ![y, z] := by
    funext j
    fin_cases j <;> rfl
  have r1 : Fin.removeNth (1 : Fin 3) ![x, y, z] = ![x, z] := by
    funext j
    fin_cases j <;> rfl
  have r2 : Fin.removeNth (2 : Fin 3) ![x, y, z] = ![x, y] := by
    funext j
    fin_cases j <;> rfl
  rw [extDeriv_apply h2, Fin.sum_univ_three, r0, r1, r2]
  simp only [Matrix.cons_val, h3, connectionCurvature, hs x y, hs x z, hs y z]
  norm_num
  ring

end Wedge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Ψ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ} {V : Set (ℂ × ℂ)}
  {a : ℝ → Y → Fin 3 → ℝ}

/-- A path of one-forms in coordinates. -/
def pullForm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (a : ℝ → Y → Fin 3 → ℝ) (Ψ : ℂ × ℂ → ℝ × Y) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  ∑ k, a (Ψ p).1 (Ψ p).2 k • boxComponent he Ψ p (some k)

theorem contDiffOn_pullForm (ha : IsSmoothFunctionFamily a) (hV : IsOpen V)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ V) :
    ContDiffOn ℝ ∞ (pullForm he a Ψ) V :=
  ContDiffOn.sum fun k _ => (contDiffOn_pi.1 (contDiffOn_comp_box ha hΨ) k).smul
    (contDiffOn_boxComponent he hV hΨ (some k))

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The exterior derivative of a path of one-forms in coordinates. -/
theorem connectionCurvature_pullForm [CompactSpace Y] [T2Space Y] (ha : IsSmoothFunctionFamily a)
    (hV : IsOpen V) (hΨ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ V) (hp : p ∈ V)
    (x y : ℂ × ℂ) : connectionCurvature (pullForm he a Ψ) p x y =
      ∑ i, ∑ j, boxComponent he Ψ p i x * boxComponent he Ψ p j y *
        (pathCurvature he u a i j (Ψ p).1 (Ψ p).2 - pathCurvature he u 0 i j (Ψ p).1 (Ψ p).2) := by
  have hq : ContDiffOn ℝ ∞ (fun _ : ℂ × ℂ => (1 : ℍ[ℝ])) V := contDiffOn_const
  have h1 := connectionCurvature_lineConnection hdir hn ha hV hΨ hq (fun _ _ => norm_one) hp x y
  have h2 : pullForm he a Ψ =ᶠ[𝓝 p] fun p => (2 : ℝ) •
      (lineConnection he u a Ψ (fun _ => 1) p - lineConnection he u 0 Ψ (fun _ => 1) p) := by
    refine eventually_of_mem (hV.mem_nhds hp) fun p hp => ?_
    beta_reduce
    rw [lineConnection_eq_add hn (q := fun _ => 1) norm_one, add_sub_cancel_left, Finset.smul_sum,
      pullForm]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_div_cancel₀ _ two_ne_zero]
  have h3 (a : ℝ → Y → Fin 3 → ℝ) (ha : IsSmoothFunctionFamily a) :=
    (((contDiffOn_lineConnection hdir hV hΨ hq ha).contDiffAt
      (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h4 := (((h3 a ha).sub (h3 0 contMDiff_const)).const_smul (2 : ℝ)).congr_of_eventuallyEq h2
  rw [connectionCurvature, h4.fderiv]
  simp only [connectionCurvature] at h1
  simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  linarith

/-- The components of the differential of coordinates. -/
private theorem boxQuaternion_re (x : ℂ × ℂ) :
    (boxQuaternion he Ψ p x).re = boxComponent he Ψ p none x ∧
    (boxQuaternion he Ψ p x).imI = boxComponent he Ψ p (some 0) x ∧
    (boxQuaternion he Ψ p x).imJ = boxComponent he Ψ p (some 1) x ∧
    (boxQuaternion he Ψ p x).imK = boxComponent he Ψ p (some 2) x := by
  simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK]

/-- The volume as a determinant. -/
private theorem lineVolume_eq (v f : Fin 3 → ℝ) (X Y : ℍ[ℝ]) (s t : ℝ) :
    lineVolume v (imQ f) (X + s • Y + t • (imQ v * Y)) Y =
      Y.re * (f ⬝ᵥ (imPart X ⨯₃ imPart (imQ v * Y))) -
        X.re * (f ⬝ᵥ (imPart Y ⨯₃ imPart (imQ v * Y))) -
          (imQ v * Y).re * (f ⬝ᵥ (imPart X ⨯₃ imPart Y)) := by
  have h : ‖Y‖ ^ 2 = Y.re ^ 2 + Y.imI ^ 2 + Y.imJ ^ 2 + Y.imK ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Quaternion.inner_def]
    simp
    ring
  simp only [lineVolume, h, imPart, Quaternion.inner_def, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, dotProduct, cross_apply, Fin.sum_univ_three, smul_eq_mul]
  simp
  ring

include hdir hn in
/-- The exterior derivative of the product of the time and a path of one-forms. -/
theorem extDeriv_eq_lineVolume [CompactSpace Y] [T2Space Y]
    (ha : IsSmoothFunctionFamily a) (hV : IsOpen V)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ V) (hp : p ∈ V) {v : Fin 3 → ℝ}
    (hv : boxQuaternion he Ψ p (I, 0) = imQ v * boxQuaternion he Ψ p (1, 0)) (c d : ℂ) :
    _root_.extDeriv (fun q => wedgeForm (boxComponent he Ψ q none) (pullForm he a Ψ q)) p
        ![(0, c), (1, 0), (I, 0)] =
      lineVolume v (imQ fun k => Manifold.frameCurl he (fun i y => a (Ψ p).1 y i) k (Ψ p).2)
        (boxQuaternion he Ψ p (d, c)) (boxQuaternion he Ψ p (1, 0)) := by
  have h1 : boxQuaternion he Ψ p (d, c) = boxQuaternion he Ψ p (0, c) +
      d.re • boxQuaternion he Ψ p (1, 0) + d.im • (imQ v * boxQuaternion he Ψ p (1, 0)) := by
    rw [← hv, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext <;> simp
  rw [h1, lineVolume_eq, ← hv]
  refine (extDeriv_wedgeForm (f := fun q => (Ψ q).1) hV
    (contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hΨ))
    (contDiffOn_pullForm ha hV hΨ) hp _ _ _).trans ?_
  let C : Option (Fin 3) → Option (Fin 3) → ℝ := fun i j =>
    pathCurvature he u a i j (Ψ p).1 (Ψ p).2 - pathCurvature he u 0 i j (Ψ p).1 (Ψ p).2
  have h2 (x y : ℂ × ℂ) : connectionCurvature (pullForm he a Ψ) p x y = ∑ i, ∑ j,
      boxComponent he Ψ p i x * boxComponent he Ψ p j y * C i j :=
    connectionCurvature_pullForm hdir hn ha hV hΨ hp x y
  have h3 (i j) : C i j = -C j i := by
    simp only [C]
    rw [pathCurvature_swap i j, pathCurvature_swap (a := 0) i j]
    ring
  have h4 (i) : C i i = 0 := self_eq_neg.1 (h3 i i)
  have h5 (k : Fin 3) : C (some (k + 1)) (some (k + 2)) =
      Manifold.frameCurl he (fun i y => a (Ψ p).1 y i) k (Ψ p).2 := by
    have h6 (i : Fin 3) := frameDeriv_fun_const (V := ℝ) e i 0 (Ψ p).2
    refine (congrArg₂ (· - ·) (starCurvature_eq_frameCurl_sub he u (a (Ψ p).1) (Ψ p).2 k)
      (starCurvature_eq_frameCurl_sub he u 0 (Ψ p).2 k)).trans ?_
    simp [Manifold.frameCurl, h6]
  have h6 := h5 0
  have h7 := h5 1
  have h8 := h5 2
  simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h6 h7 h8
  change boxComponent he Ψ p none (1, 0) * _ - boxComponent he Ψ p none (0, c) * _ -
    boxComponent he Ψ p none (I, 0) * _ = _
  simp only [h2, Fintype.sum_option, Fin.sum_univ_three, h4, h3 (some _) none, h3 (some 1) (some 0),
    h3 (some 2) (some 1), h3 (some 0) (some 2), h6, h7, h8, (boxQuaternion_re _).1,
    (boxQuaternion_re _).2.1, (boxQuaternion_re _).2.2.1, (boxQuaternion_re _).2.2.2, dotProduct,
    imPart, cross_apply, Matrix.cons_val]
  ring

/-- A determinant in terms of the minors of the first two rows. -/
private theorem det_four (m : Matrix (Fin 4) (Fin 4) ℝ) : m.det =
    (m 0 0 * m 1 1 - m 0 1 * m 1 0) * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
    (m 0 0 * m 1 2 - m 0 2 * m 1 0) * (m 2 1 * m 3 3 - m 2 3 * m 3 1) +
    (m 0 0 * m 1 3 - m 0 3 * m 1 0) * (m 2 1 * m 3 2 - m 2 2 * m 3 1) +
    (m 0 1 * m 1 2 - m 0 2 * m 1 1) * (m 2 0 * m 3 3 - m 2 3 * m 3 0) -
    (m 0 1 * m 1 3 - m 0 3 * m 1 1) * (m 2 0 * m 3 2 - m 2 2 * m 3 0) +
    (m 0 2 * m 1 3 - m 0 3 * m 1 2) * (m 2 0 * m 3 1 - m 2 1 * m 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- The product of the time, a one-form and a two-form in coordinates. -/
private theorem formProduct_eq {β : Fin 3 → ℝ} {C : Option (Fin 3) → Option (Fin 3) → ℝ}
    (hC : ∀ i j, C j i = -C i j) :
    formProduct (fun x y => boxComponent he Ψ p none x *
          ∑ k, β k * boxComponent he Ψ p (some k) y - boxComponent he Ψ p none y *
            ∑ k, β k * boxComponent he Ψ p (some k) x)
        (fun x y => ∑ i, ∑ j, boxComponent he Ψ p i x * boxComponent he Ψ p j y * C i j) =
      (boxMatrix he Ψ p).det * ∑ k, β k * C (some (k + 1)) (some (k + 2)) := by
  have h0 (i) : C i i = 0 := by linarith [hC i i]
  have h2 (j : Fin 4) : boxMatrix he Ψ p 0 j = boxComponent he Ψ p none (boxBasis j) ∧
      boxMatrix he Ψ p 1 j = boxComponent he Ψ p (some 0) (boxBasis j) ∧
      boxMatrix he Ψ p 2 j = boxComponent he Ψ p (some 1) (boxBasis j) ∧
      boxMatrix he Ψ p 3 j = boxComponent he Ψ p (some 2) (boxBasis j) := ⟨rfl, rfl, rfl, rfl⟩
  simp only [det_four, (h2 _).1, (h2 _).2.1, (h2 _).2.2.1, (h2 _).2.2.2, coe_boxBasis,
    Matrix.cons_val]
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [formProduct, Fin.sum_univ_three, Fintype.sum_option, h0, hC none (some _),
    hC (some 0) (some 1), hC (some 0) (some 2), hC (some 1) (some 2), zero_add, e1, e2, e3, e4]
  ring

/-- Coordinates in which the almost complex structure is standard preserve the orientation. -/
private theorem det_boxMatrix_nonneg {v : Fin 3 → ℝ}
    (h : ∀ x, boxQuaternion he Ψ p (I • x) = imQ v * boxQuaternion he Ψ p x) :
    0 ≤ (boxMatrix he Ψ p).det := by
  have h2 (j : Fin 4) : boxMatrix he Ψ p 0 j = (boxQuaternion he Ψ p (boxBasis j)).re ∧
      boxMatrix he Ψ p 1 j = (boxQuaternion he Ψ p (boxBasis j)).imI ∧
      boxMatrix he Ψ p 2 j = (boxQuaternion he Ψ p (boxBasis j)).imJ ∧
      boxMatrix he Ψ p 3 j = (boxQuaternion he Ψ p (boxBasis j)).imK := by
    obtain ⟨a, b, c, d⟩ := boxQuaternion_re (he := he) (Ψ := Ψ) (p := p) (boxBasis j)
    exact ⟨a.symm, b.symm, c.symm, d.symm⟩
  have h3 := h (1, 0)
  have h4 := h (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero] at h3 h4
  simp only [det_four, (h2 _).1, (h2 _).2.1, (h2 _).2.2.1, (h2 _).2.2.2, coe_boxBasis,
    Matrix.cons_val, h3, h4]
  set X := boxQuaternion he Ψ p (1, 0)
  set Z := boxQuaternion he Ψ p (0, 1)
  set q := Z * star X
  calc (0 : ℝ) ≤ (q.imJ * v 2 - q.imK * v 1) ^ 2 + (q.imK * v 0 - q.imI * v 2) ^ 2 +
      (q.imI * v 1 - q.imJ * v 0) ^ 2 := by positivity
    _ = _ := by
      simp only [q, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, imQ_re,
        imQ_imI, imQ_imJ, imQ_imK]
      ring

/-- The coordinates along a surface preserve the orientation. -/
theorem IsAxisChart.det_boxMatrix_pos {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)} {K : ℝ}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he d K S Ψ J) (hp : p ∈ ball 0 2) :
    Function.Injective (boxDeriv Ψ p) ∧ 0 < (boxMatrix he Ψ p).det := by
  have h1 (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : Function.Injective (boxDeriv Ψ p) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => norm_le_zero_iff.1 ?_
    have h2 (i : Option (Fin 3)) : boxComponent he Ψ p i x = 0 := by
      rcases i with _ | k
      · exact congrArg Prod.fst hx
      · exact (congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (he.toBasisAt (mem_univ (Ψ p).2)).equivFun w.2 k) hx).trans
            (congrFun (map_zero (he.toBasisAt (mem_univ (Ψ p).2)).equivFun) k)
    simpa [boxQuaternion, h2] using h.norm_le p hp x
  have h0 : (0 : ℂ × ℂ) ∈ ball 0 2 := mem_ball_self two_pos
  have h2 : 0 ≤ (boxMatrix he Ψ 0).det := det_boxMatrix_nonneg (v := d (Ψ 0).1 (Ψ 0).2) fun x => by
    rw [← h.boxQuaternion_apply 0 h0 x]
    exact congrArg _ (h.apply_eq 0 (by simp) x).symm
  refine ⟨h1 p hp, lt_of_not_ge fun h3 => ?_⟩
  obtain ⟨q, hq, hq0⟩ := (convex_ball (0 : ℂ × ℂ) 2).isPreconnected.intermediate_value hp h0
    (continuousOn_det_boxMatrix he isOpen_ball h.contMDiffOn) ⟨h3, h2⟩
  exact (isUnit_det_boxMatrix he (h1 q hq)).ne_zero hq0

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

include hdir in
/-- The mean of the curvature as an integral over the product. -/
theorem curvatureMean_eq_integral {b : ℝ → ℝ} (hb : Continuous b)
    (hbc : HasCompactSupport b) {η : Y → Fin 3 → ℝ} (hη : Continuous η)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    Integrable (fun x : ℝ × Y => b x.1 * (η x.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z x.1).1 x.2))
      (volume.prod (frameVolume e)) ∧ curvatureMean he u b η z =
        ∫ x : ℝ × Y, b x.1 * (η x.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z x.1).1 x.2)
          ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have h1 : Continuous fun x : ℝ × Y =>
      b x.1 * (η x.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z x.1).1 x.2) :=
    (hb.comp continuous_fst).mul ((hη.comp continuous_snd).dotProduct (continuous_pi fun k =>
      (contMDiff_starCurvature_family he hdir hz k).continuous))
  have h2 : Integrable (fun x : ℝ × Y =>
      b x.1 * (η x.2 ⬝ᵥ MonopoleFloer.starCurvature he u (z x.1).1 x.2))
        (volume.prod (frameVolume e)) := by
    refine h1.integrable_of_hasCompactSupport (.intro (hbc.isCompact.prod isCompact_univ)
      fun p hp => ?_)
    have h7 : b p.1 = 0 := image_eq_zero_of_notMem_tsupport fun h => hp ⟨h, mem_univ _⟩
    exact (congrArg (· * _) h7).trans (zero_mul _)
  refine ⟨h2, ?_⟩
  rw [integral_prod _ h2]
  simp only [integral_const_mul]
  rfl

include hdir hn in
/-- **The clock in coordinates** along a surface is the product with a two-form. -/
theorem IsAxisChart.exists_clockForm {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    {η : Y → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) {d : ℝ → Y → Fin 3 → ℝ}
    {S : Set (ℝ × Y)} {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (h : IsAxisChart he d K S Ψ J) (hs : tsupport b ×ˢ tsupport η ⊆ Ψ '' ball 0 1) :
    ∃ θ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ ball 0 1 ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ∀ a c : ℂ, _root_.extDeriv θ (ζ, 0) ![(0, c), (1, 0), (I, 0)] =
        lineVolume (d (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2) (clockField he b η (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2).fst
          (boxQuaternion he Ψ (ζ, 0) (a, c)) (boxQuaternion he Ψ (ζ, 0) (1, 0))) ∧
      ∀ (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (q : ℂ × ℂ → ℍ[ℝ]), (∀ j, IsSmoothFamily (z j)) →
        ContDiffOn ℝ ∞ q (ball 0 2) → (∀ p ∈ ball 0 2, ‖q p‖ = 1) →
        let A j := lineConnection he u (fun t => (z j t).1) Ψ q
        curvatureMean he u b η (z 1) - curvatureMean he u b η (z 0) =
          ∫ p, formProduct (fun x y => θ p ![x, y]) fun x y =>
            connectionCurvature (A 1) p x y - connectionCurvature (A 0) p x y := by
  have h12 : ball (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  let a : ℝ → Y → Fin 3 → ℝ := fun t y => (2 * b t) • η y
  have ha : IsSmoothFunctionFamily a := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × Y => 2 * b x.1 :=
      (contDiff_const.mul hb).contMDiff.comp contMDiff_fst
    exact h1.smul (hη.comp contMDiff_snd)
  let θ₀ (p : ℂ × ℂ) := wedgeForm (boxComponent he Ψ p none) (pullForm he a Ψ p)
  have hθ₀ : ContDiffOn ℝ ∞ θ₀ (ball 0 2) := contDiffOn_wedgeForm
    (contDiffOn_boxComponent he isOpen_ball h.contMDiffOn none)
      (contDiffOn_pullForm ha isOpen_ball h.contMDiffOn)
  set Q : Set (ℂ × ℂ) := closedBall 0 1 ∩ Ψ ⁻¹' (tsupport b ×ˢ tsupport η)
  have hQc : IsClosed Q := (h.contMDiffOn.continuousOn.mono
    (closedBall_subset_ball one_lt_two)).preimage_isClosed_of_isClosed isClosed_closedBall
      ((isClosed_tsupport b).prod (isClosed_tsupport η))
  have hQ1 : Q ⊆ ball 0 1 := by
    intro p hp
    obtain ⟨p', hp', h1⟩ := hs hp.2
    rwa [← h.injOn (h12 hp') (closedBall_subset_ball one_lt_two hp.1) h1]
  have hQ0 (p : ℂ × ℂ) (hpQ : p ∉ Q) : (ball 0 1).indicator θ₀ p = 0 := by
    refine indicator_apply_eq_zero.2 fun hp => ?_
    have h1 : a (Ψ p).1 (Ψ p).2 = 0 := by
      by_contra h1
      refine hpQ ⟨ball_subset_closedBall hp, subset_tsupport _ fun h2 => h1 ?_,
        subset_tsupport _ fun h2 => h1 ?_⟩
      · simp [a, h2]
      · simp [a, h2]
    simp [θ₀, pullForm, h1, wedgeForm_zero]
  have hQs : tsupport ((ball 0 1).indicator θ₀) ⊆ Q :=
    closure_minimal (fun p hp => by_contra fun h1 => hp (hQ0 p h1)) hQc
  have hθ (p : ℂ × ℂ) (hp : p ∈ ball 0 1) : (ball 0 1).indicator θ₀ =ᶠ[𝓝 p] θ₀ :=
    (eqOn_indicator.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp))
  refine ⟨(ball 0 1).indicator θ₀, contDiff_iff_contDiffAt.2 fun p => ?_, ?_, hQs.trans hQ1,
    fun ζ hζ c₁ c₂ => ?_, fun z q hz hq hq1 => ?_⟩
  · by_cases hp : p ∈ ball 0 1
    · exact (hθ₀.contDiffAt (isOpen_ball.mem_nhds (h12 hp))).congr_of_eventuallyEq (hθ p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (hQc.isOpen_compl.mem_nhds fun h1 => hp (hQ1 h1)) hQ0)
  · exact (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
      (hQs.trans inter_subset_left)
  · have hp : (ζ, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 1 := by simpa [Prod.norm_def] using hζ
    have h1 := h.boxQuaternion_apply (ζ, 0) (h12 hp) (1, 0)
    rw [h.apply_eq ζ ((mem_ball_zero_iff.1 hζ).trans one_lt_two), Prod.smul_mk, smul_eq_mul,
      mul_one, smul_zero] at h1
    rw [(hθ _ hp).extDeriv_eq]
    refine (extDeriv_eq_lineVolume hdir hn ha isOpen_ball h.contMDiffOn (h12 hp) h1 c₂ c₁).trans ?_
    refine congrArg (lineVolume _ · _ _) ?_
    have h2 (i j : Fin 3) : frameDeriv e i (fun y => a (Ψ (ζ, 0)).1 y j) (Ψ (ζ, 0)).2 =
        (2 * b (Ψ (ζ, 0)).1) * frameDeriv e i (fun y => η y j) (Ψ (ζ, 0)).2 :=
      MonopoleFloer.frameDeriv_const_smul i _ ((contMDiff_pi_space.1 hη j).mdifferentiableAt
        (by simp))
    rw [clockField, WithLp.toLp_fst, ← imQ_smul]
    refine congrArg imQ (funext fun k => ?_)
    simp only [Manifold.frameCurl, h2]
    simp only [a, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum, mul_left_comm]
  · intro A
    obtain ⟨i1, e1⟩ := curvatureMean_eq_integral hdir hb.continuous hbc hη.continuous (hz 1)
    obtain ⟨i0, e0⟩ := curvatureMean_eq_integral hdir hb.continuous hbc hη.continuous (hz 0)
    rw [e1, e0, ← integral_sub i1 i0]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm.trans
      ((setIntegral_image_eq he isOpen_ball h.contMDiffOn measurableSet_ball h12 (h.injOn.mono h12)
        (fun p hp => (h.det_boxMatrix_pos (h12 hp)).1)
          (i1.sub i0).aestronglyMeasurable.restrict).trans
            ((setIntegral_congr_fun measurableSet_ball fun p hp => ?_).trans
              (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_)))
    · rcases not_and_or.1 fun h1 => hx (hs h1) with h1 | h1
      · simp [image_eq_zero_of_notMem_tsupport h1]
      · simp [image_eq_zero_of_notMem_tsupport h1]
    · let C (i j : Option (Fin 3)) : ℝ := (pathCurvature he u (fun t => (z 1 t).1) i j (Ψ p).1
        (Ψ p).2 - pathCurvature he u (fun t => (z 0 t).1) i j (Ψ p).1 (Ψ p).2) / 2
      have h1 (x y : ℂ × ℂ) : connectionCurvature (A 1) p x y - connectionCurvature (A 0) p x y =
          ∑ i, ∑ j, boxComponent he Ψ p i x * boxComponent he Ψ p j y * C i j := by
        have h2 (j : Fin 2) := connectionCurvature_lineConnection (a := fun t => (z j t).1) hdir hn
          (hz j).1 isOpen_ball h.contMDiffOn hq hq1 (h12 hp) x y
        rw [h2, h2, add_sub_add_left_eq_sub, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [C]
        ring
      have h2 (x y : ℂ × ℂ) : (ball 0 1).indicator θ₀ p ![x, y] = boxComponent he Ψ p none x *
          ∑ k, a (Ψ p).1 (Ψ p).2 k * boxComponent he Ψ p (some k) y - boxComponent he Ψ p none y *
            ∑ k, a (Ψ p).1 (Ψ p).2 k * boxComponent he Ψ p (some k) x := by
        rw [indicator_of_mem hp, wedgeForm_apply]
        simp [pullForm]
      have h3 (i j) : C j i = -C i j := by
        simp only [C]
        rw [pathCurvature_swap j i, pathCurvature_swap (a := fun t => (z 0 t).1) j i]
        ring
      simp only [h1, h2]
      rw [formProduct_eq h3, abs_of_pos (h.det_boxMatrix_pos (h12 hp)).2, smul_eq_mul]
      refine congrArg (_ * ·) ?_
      have h4 (k : Fin 3) : C (some (k + 1)) (some (k + 2)) =
          (MonopoleFloer.starCurvature he u (z 1 (Ψ p).1).1 (Ψ p).2 k -
            MonopoleFloer.starCurvature he u (z 0 (Ψ p).1).1 (Ψ p).2 k) / 2 := rfl
      simp only [h4, a, dotProduct, Finset.mul_sum, Pi.sub_apply, ← Finset.sum_sub_distrib,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp [indicator_of_notMem hp, formProduct]

end SeibergWitten.MovingPath
