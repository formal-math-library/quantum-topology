/-
One-forms with components in a frame which vanish on the rays of a chart.
-/
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One-forms in radial gauge

In linear coordinates of a chart a one-form given by its components in a frame is a field of
functionals.  If it vanishes on the rays from a point, its derivative along the rays is bounded by
its exterior derivative and itself.

## Main definitions and results

* `Manifold.frameCoordinateForm`: the form in the coordinates.
* `Manifold.exists_bound_radialDeriv`: the bound on the derivative along the rays.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : M) (L : E ≃L[ℝ] F)

/-- The field `e j` in the linear coordinates `L` of the chart at `p`. -/
def frameCoordinateField (e : Fin 3 → (x : M) → TangentSpace I x) (j : Fin 3) (y : F) : F :=
  L (chartVectorField (e j) p (L.symm y))

/-- The combination of the fields with given coefficients. -/
def frameCoordinateFrame (e : Fin 3 → (x : M) → TangentSpace I x) (y : F) : (Fin 3 → ℝ) →L[ℝ] F :=
  ∑ j, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (frameCoordinateField p L e j y)

/-- The one-form with components `g` in the frame, in the coordinates. -/
def frameCoordinateForm (e : Fin 3 → (x : M) → TangentSpace I x) (g : M → Fin 3 → ℝ) (y : F) :
    F →L[ℝ] ℝ :=
  (∑ j, g ((extChartAt I p).symm (L.symm y)) j •
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp
    (frameCoordinateFrame p L e y).inverse

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The combination of the fields on coefficients. -/
theorem frameCoordinateFrame_apply (y : F) (c : Fin 3 → ℝ) :
    frameCoordinateFrame p L e y c = ∑ j, c j • frameCoordinateField p L e j y := by
  simp [frameCoordinateFrame]

variable {p L}

/-- The fields form a basis in the domain of the coordinates. -/
theorem isInvertible_frameCoordinateFrame (he : IsLocalFrameOn I E ∞ e univ) {y : F}
    (hy : L.symm y ∈ (extChartAt I p).target) : (frameCoordinateFrame p L e y).IsInvertible := by
  have : FiniteDimensional ℝ F := L.toLinearEquiv.finiteDimensional
  obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he p hy
  refine ⟨(B.map L.toLinearEquiv).equivFun.symm.toContinuousLinearEquiv, ?_⟩
  ext c
  simp [frameCoordinateFrame_apply, frameCoordinateField, hB, Basis.equivFun_symm_apply]

/-- The form takes the components as values on the fields. -/
theorem frameCoordinateForm_apply_field (he : IsLocalFrameOn I E ∞ e univ) (g : M → Fin 3 → ℝ)
    {y : F}
    (hy : L.symm y ∈ (extChartAt I p).target) (j : Fin 3) :
    frameCoordinateForm p L e g y (frameCoordinateField p L e j y) =
      g ((extChartAt I p).symm (L.symm y)) j := by
  have h : frameCoordinateFrame p L e y (Pi.single j 1) = frameCoordinateField p L e j y := by
    simp [frameCoordinateFrame_apply, Pi.single_apply]
  rw [frameCoordinateForm, ContinuousLinearMap.comp_apply, ← h,
    (isInvertible_frameCoordinateFrame he hy).inverse_apply_self]
  simp [Pi.single_apply]

/-- Two functionals agree if they agree on the fields. -/
theorem eq_of_apply_frameCoordinateField (he : IsLocalFrameOn I E ∞ e univ) {y : F}
    (hy : L.symm y ∈ (extChartAt I p).target) {A B : F →L[ℝ] ℝ}
    (h : ∀ j, A (frameCoordinateField p L e j y) = B (frameCoordinateField p L e j y)) : A = B := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← (isInvertible_frameCoordinateFrame he hy).self_apply_inverse v, frameCoordinateFrame_apply]
  simp [map_sum, h]

/-- The fields are smooth. -/
theorem contDiffOn_frameCoordinateField (he : IsLocalFrameOn I E ∞ e univ) {Ω : Set F}
    (hsub : ∀ y ∈ Ω, L.symm y ∈ (extChartAt I p).target) (j : Fin 3) :
    ContDiffOn ℝ ∞ (frameCoordinateField p L e j) Ω :=
  L.contDiff.comp_contDiffOn ((contDiffOn_chartVectorField
    (contMDiff_totalSpace_of_isLocalFrameOn he j) p).comp L.symm.contDiff.contDiffOn hsub)

/-- The coefficients in the frame are smooth. -/
theorem contDiffOn_inverse_frameCoordinateFrame (he : IsLocalFrameOn I E ∞ e univ) {Ω : Set F}
    (hsub : ∀ y ∈ Ω, L.symm y ∈ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (fun y => (frameCoordinateFrame p L e y).inverse) Ω := by
  have : FiniteDimensional ℝ F := L.toLinearEquiv.finiteDimensional
  have hT : ContDiffOn ℝ ∞ (frameCoordinateFrame p L e) Ω := ContDiffOn.sum fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) F
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      (contDiffOn_frameCoordinateField he hsub j)
  intro y hy
  obtain ⟨T, hTy⟩ := isInvertible_frameCoordinateFrame he (hsub y hy)
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (frameCoordinateFrame p L e y) :=
    hTy ▸ contDiffAt_map_inverse T
  exact h.comp_contDiffWithinAt y (hT y hy)

/-- The form of smooth components is smooth. -/
theorem contDiffOn_frameCoordinateForm (he : IsLocalFrameOn I E ∞ e univ) {g : M → Fin 3 → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ g) {Ω : Set F}
    (hsub : ∀ y ∈ Ω, L.symm y ∈ (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (frameCoordinateForm p L e g) Ω := by
  have hr : ContDiffOn ℝ ∞ (fun y => g ((extChartAt I p).symm (L.symm y))) Ω :=
    (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))).comp
      L.symm.contDiff.contDiffOn hsub
  exact (ContDiffOn.sum fun j _ => ((contDiffOn_pi.1 hr j).smul contDiffOn_const)).clm_comp
    (contDiffOn_inverse_frameCoordinateFrame he hsub)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The difference of the crossed derivatives of the components is bounded by the curl and the
components. -/
theorem abs_frameDeriv_sub_frameDeriv_le (he : IsLocalFrameOn I E ∞ e univ) (g : M → Fin 3 → ℝ)
    (x : M) (i j : Fin 3) :
    |frameDeriv e i (fun z => g z j) x - frameDeriv e j (fun z => g z i) x| ≤
      (∑ k, |frameCurl he (fun l z => g z l) k x|) +
        ∑ k, ∑ l, |structureFunction he (k + 1) (k + 2) l x| * |g x l| := by
  set D : Fin 3 → Fin 3 → ℝ := fun i j =>
    frameDeriv e i (fun z => g z j) x - frameDeriv e j (fun z => g z i) x
  set S := (∑ k, |frameCurl he (fun l z => g z l) k x|) +
    ∑ k, ∑ l, |structureFunction he (k + 1) (k + 2) l x| * |g x l|
  have hadj : ∀ k : Fin 3, |D (k + 1) (k + 2)| ≤ S := fun k => by
    have h : D (k + 1) (k + 2) = frameCurl he (fun l z => g z l) k x +
        ∑ l, structureFunction he (k + 1) (k + 2) l x * g x l := by
      simp only [frameCurl, D]
      ring
    rw [h]
    refine (abs_add_le _ _).trans (add_le_add
      (Finset.single_le_sum (fun k _ => abs_nonneg (frameCurl he (fun l z => g z l) k x))
        (Finset.mem_univ k)) ?_)
    exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun l _ => abs_mul _ _)).trans
      (Finset.single_le_sum (f := fun k : Fin 3 => ∑ l,
        |structureFunction he (k + 1) (k + 2) l x| * |g x l|)
        (fun k _ => Finset.sum_nonneg fun l _ => by positivity) (Finset.mem_univ k))
  have hanti : ∀ a b, |D a b| = |D b a| := fun a b => abs_sub_comm _ _
  have h0 : ∀ a, |D a a| ≤ S := fun a => by
    simp only [D, sub_self, abs_zero, S]
    positivity
  have h01 : |D 0 1| ≤ S := hadj 2
  have h12 : |D 1 2| ≤ S := hadj 0
  have h20 : |D 2 0| ≤ S := hadj 1
  show |D i j| ≤ S
  fin_cases i <;> fin_cases j <;>
    first
      | exact h0 _
      | exact h01
      | exact h12
      | exact h20
      | exact (hanti _ _).trans_le h01
      | exact (hanti _ _).trans_le h12
      | exact (hanti _ _).trans_le h20

/-- **The derivative along the rays of a form in radial gauge** is bounded by the exterior
derivative and the form. -/
theorem exists_bound_radialDeriv (he : IsLocalFrameOn I E ∞ e univ) {g : M → Fin 3 → ℝ}
    (hg : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ g) {Ω : Set F} (hΩ : IsOpen Ω)
    (hsub : ∀ y ∈ Ω, L.symm y ∈ (extChartAt I p).target) {q : F}
    (hrad : ∀ y ∈ Ω, frameCoordinateForm p L e g y (y - q) = 0) :
    ∃ f : F → ℝ, ContinuousOn f Ω ∧ ∀ y ∈ Ω, ‖fderiv ℝ (frameCoordinateForm p L e g) y (y - q)‖ ≤
      f y * ((∑ k, |frameCurl he (fun l z => g z l) k ((extChartAt I p).symm (L.symm y))|) +
        ‖frameCoordinateForm p L e g y‖) := by
  set G := frameCoordinateForm p L e g
  set b := frameCoordinateField p L e
  set C : F → F →L[ℝ] (Fin 3 → ℝ) := fun y => (frameCoordinateFrame p L e y).inverse
  set c : Fin 3 → Fin 3 → M → ℝ := fun k l x => structureFunction he (k + 1) (k + 2) l x
  set φ : F → M := fun y => (extChartAt I p).symm (L.symm y)
  have hb := contDiffOn_frameCoordinateField (p := p) (L := L) he hsub
  have hG := contDiffOn_frameCoordinateForm (p := p) (L := L) he hg hsub
  have hφc : ContinuousOn φ Ω :=
    (continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hsub
  set K : F → ℝ := fun y => 1 + (∑ k, ∑ l, |c k l (φ y)| * ‖b l y‖) +
    2 * ∑ i, ∑ j, ‖fderiv ℝ (b j) y (b i y)‖
  refine ⟨fun y => 1 + 9 * ‖C y‖ ^ 2 * ‖y - q‖ * K y, ?_, fun y hy => ?_⟩
  · refine continuousOn_const.add (((continuousOn_const.mul
      (((contDiffOn_inverse_frameCoordinateFrame he hsub).continuousOn.norm).pow 2)).mul
        (continuousOn_id.sub continuousOn_const).norm).mul ?_)
    refine (continuousOn_const.add (continuousOn_finsetSum _ fun k _ =>
      continuousOn_finsetSum _ fun l _ => ?_)).add (continuousOn_const.mul
        (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_))
    · exact (((contMDiff_structureFunction he (k + 1) (k + 2) l).continuous.comp_continuousOn
        hφc).abs).mul (hb l).continuousOn.norm
    · exact (((hb j).continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply
        (hb i).continuousOn).norm
  have hyt := hsub y hy
  set S := (∑ k, |frameCurl he (fun l z => g z l) k (φ y)|) + ‖G y‖
  have hS : 0 ≤ S := by positivity
  have hinv := isInvertible_frameCoordinateFrame (p := p) (L := L) he hyt
  have hGd : DifferentiableAt ℝ G y := (hG.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hbd : ∀ j, DifferentiableAt ℝ (b j) y := fun j =>
    ((hb j).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  -- the derivative of the values on the fields
  have hd : ∀ i j, fderiv ℝ G y (b i y) (b j y) + G y (fderiv ℝ (b j) y (b i y)) =
      frameDeriv e i (fun z => g z j) (φ y) := fun i j => by
    have h1 := (hGd.hasFDerivAt.clm_apply (hbd j).hasFDerivAt).fderiv
    have h2 : (fun z => G z (b j z)) =ᶠ[𝓝 y]
        ((fun z => g z j) ∘ (extChartAt I p).symm) ∘ L.symm :=
      (hΩ.eventually_mem hy).mono fun z hz => frameCoordinateForm_apply_field he g (hsub z hz) j
    rw [h2.fderiv_eq] at h1
    have h3 := congrArg (fun T : F →L[ℝ] ℝ => T (b i y)) h1
    simp only [L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, b, frameCoordinateField, L.symm_apply_apply, add_apply,
      ContinuousLinearMap.flip_apply] at h3
    rw [fderiv_comp_extChartAt_symm_chartVectorField (e i) p hyt
      (((contMDiff_pi_space.1 hg j) _).mdifferentiableAt (by simp))] at h3
    exact (add_comm _ _).trans h3.symm
  have hA : ∀ i j, |fderiv ℝ G y (b i y) (b j y) - fderiv ℝ G y (b j y) (b i y)| ≤ K y * S := by
    intro i j
    have hD := abs_frameDeriv_sub_frameDeriv_le he g (φ y) i j
    have hgl : ∀ l, |g (φ y) l| ≤ ‖G y‖ * ‖b l y‖ := fun l => by
      rw [← frameCoordinateForm_apply_field (p := p) (L := L) he g hyt l]
      exact (G y).le_opNorm _
    have h1 : ∑ k, ∑ l, |c k l (φ y)| * |g (φ y) l| ≤
        (∑ k, ∑ l, |c k l (φ y)| * ‖b l y‖) * ‖G y‖ := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      rw [mul_assoc, mul_comm ‖b l y‖]
      exact mul_le_mul_of_nonneg_left (hgl l) (abs_nonneg _)
    have h2 : ∀ i j, |G y (fderiv ℝ (b j) y (b i y))| ≤
        ‖G y‖ * ∑ i, ∑ j, ‖fderiv ℝ (b j) y (b i y)‖ := fun i j =>
      ((G y).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (f := fun j => ‖fderiv ℝ (b j) y (b i y)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖fderiv ℝ (b j) y (b i y)‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)))
        (norm_nonneg _))
    have h3 := h2 i j
    have h4 := h2 j i
    have h5 : fderiv ℝ G y (b i y) (b j y) - fderiv ℝ G y (b j y) (b i y) =
        (frameDeriv e i (fun z => g z j) (φ y) - frameDeriv e j (fun z => g z i) (φ y)) -
          G y (fderiv ℝ (b j) y (b i y)) + G y (fderiv ℝ (b i) y (b j y)) := by
      linarith [hd i j, hd j i]
    rw [h5]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    simp only [K, S]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ ∑ k, ∑ l, |c k l (φ y)| * ‖b l y‖ by positivity)
        (show (0 : ℝ) ≤ ∑ k, |frameCurl he (fun l z => g z l) k (φ y)| by positivity),
      mul_nonneg (show (0 : ℝ) ≤ ∑ i, ∑ j, ‖fderiv ℝ (b j) y (b i y)‖ by positivity)
        (show (0 : ℝ) ≤ ∑ k, |frameCurl he (fun l z => g z l) k (φ y)| by positivity),
      norm_nonneg (G y)]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ?_ hS) fun a => ?_
  · positivity
  -- differentiate the gauge condition
  have hr : fderiv ℝ G y a (y - q) + G y a = 0 := by
    have h1 := congrArg (fun T : F →L[ℝ] ℝ => T a)
      (hGd.hasFDerivAt.clm_apply ((hasFDerivAt_id y).sub_const q)).fderiv
    have h2 : (fun z => G z (z - q)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      (hΩ.eventually_mem hy).mono hrad
    simp only [id_eq, h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply] at h1
    linarith
  have hexp : ∀ (T : F →L[ℝ] F →L[ℝ] ℝ) (v w : F),
      T v w = ∑ i, ∑ j, C y v i * (C y w j * T (b i y) (b j y)) := fun T v w => by
    conv_lhs => rw [← hinv.self_apply_inverse v, ← hinv.self_apply_inverse w,
      frameCoordinateFrame_apply, frameCoordinateFrame_apply]
    simp [C, b, map_sum, Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  have hbil : fderiv ℝ G y (y - q) a - fderiv ℝ G y a (y - q) = ∑ i, ∑ j,
      C y (y - q) i * (C y a j *
        (fderiv ℝ G y (b i y) (b j y) - fderiv ℝ G y (b j y) (b i y))) := by
    have h := hexp (fderiv ℝ G y - (fderiv ℝ G y).flip) (y - q) a
    simpa using h
  have hC : ∀ v i, |C y v i| ≤ ‖C y‖ * ‖v‖ := fun v i =>
    (norm_le_pi_norm (C y v) i).trans ((C y).le_opNorm v)
  have hsum : |∑ i, ∑ j, C y (y - q) i * (C y a j *
      (fderiv ℝ G y (b i y) (b j y) - fderiv ℝ G y (b j y) (b i y)))| ≤
      ∑ _i : Fin 3, ∑ _j : Fin 3, ‖C y‖ * ‖y - q‖ * (‖C y‖ * ‖a‖ * (K y * S)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul, abs_mul]
    gcongr
    exacts [hC _ i, hC a j, hA i j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have hGa : |G y a| ≤ S * ‖a‖ := ((G y).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (norm_nonneg _))
  rw [Real.norm_eq_abs, show fderiv ℝ G y (y - q) a = (fderiv ℝ G y (y - q) a -
    fderiv ℝ G y a (y - q)) - G y a by linarith, hbil]
  refine (abs_sub _ _).trans ?_
  calc _ ≤ 3 * (3 * (‖C y‖ * ‖y - q‖ * (‖C y‖ * ‖a‖ * (K y * S)))) + S * ‖a‖ :=
        add_le_add hsum hGa
    _ = _ := by ring

end Manifold
