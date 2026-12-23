/-
Frames adapted around the core of a solid torus turn oddly along the meridian.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndFrame
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Meridian
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.TorusEnd
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CoreCoordinates

/-!
# The angle of a frame around a core

Let a frame of a manifold be adapted to the collar of the boundary of an open solid torus in it,
read in the polar coordinates around the core with the meridian an angle.  The frame restricted to
a meridian disc shows that the angle makes an odd number of turns along the meridian.

## Main results

* `SeibergWitten.Cylinder.odd_angle_coreMeridian`: the parity.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Gauge Manifold Matrix

noncomputable section

namespace SeibergWitten.Cylinder

open TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- The collar of the boundary of the solid torus around its core, the meridian an angle. -/
def coreCollar {M : Type*} (g : Circle × ℂ → M) (σ : ℝ) (y : Fin 3 → ℝ) : M :=
  g (coreCoordinates (torusCover ![σ * y 0, y 1 / (2 * Real.pi), y 2]))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The turns along the meridian are odd.** -/
theorem odd_angle_coreMeridian {g : Circle × ℂ → M}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ g)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : ℝ} (hσ : σ ≠ 0)
    {L : AddSubgroup (Fin 3 → ℝ)} {w : ℝ} (hw : 0 < w) {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (h : IsAdaptedFrame I (coreCollar g σ) L w e φ) {l : ℤ}
    (hl : φ (Pi.single 1 (2 * Real.pi)) = l * (2 * Real.pi)) : Odd l := by
  set K : (Fin 3 → ℝ) → Circle × ℂ :=
    fun u => (Circle.exp (2 * Real.pi * (σ * u 0)), ⟨u 1, u 2⟩) with hK
  have hKs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ K := by
    refine (contMDiff_circleExp.comp
      (contDiff_const.mul (contDiff_const.mul (contDiff_apply ℝ ℝ 0))).contMDiff).prodMk ?_
    exact ((Complex.equivRealProdCLM.symm.contDiff).comp
      ((contDiff_apply ℝ ℝ 1).prodMk (contDiff_apply ℝ ℝ 2))).contMDiff
  set G : (Fin 3 → ℝ) → M := g ∘ K with hG
  have hGs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ G := hg.contMDiff.comp hKs
  -- `G` is an immersion
  have hKinj : ∀ u v : Fin 3 → ℝ,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) K u v = 0 → v = 0 := by
    intro u v hv
    let J : Circle × ℂ → ℂ × ℂ := fun q => ((q.1 : ℂ), q.2)
    have hJ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ J := by
      exact ContMDiff.prodMk_space ((contMDiff_coe_sphere (n := 1) (E := ℂ)).comp contMDiff_fst)
        contMDiff_snd
    set a : ℝ := 2 * Real.pi * σ with ha
    have h0 : HasFDerivAt (fun z : Fin 3 → ℝ => ((a * z 0 : ℝ) : ℂ) * Complex.I)
        ((a : ℂ) • (Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)))) u := by
      refine HasFDerivAt.congr_of_eventuallyEq (f := fun z : Fin 3 → ℝ =>
        ((a : ℂ) • (Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)))) z)
        (ContinuousLinearMap.hasFDerivAt _) (Eventually.of_forall fun z => ?_)
      simp
      ring
    have h12 : HasFDerivAt (fun z : Fin 3 → ℝ => (⟨z 1, z 2⟩ : ℂ))
        (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).prod
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2))) u :=
      (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq
        (Eventually.of_forall fun z => rfl)
    have hcomp := h0.cexp.prodMk h12
    have hfun : J ∘ K = fun z : Fin 3 → ℝ =>
        (Complex.exp (((a * z 0 : ℝ) : ℂ) * Complex.I), (⟨z 1, z 2⟩ : ℂ)) := funext fun z => by
      simp [J, K, ha, Circle.coe_exp, mul_assoc]
    have hd := mfderiv_comp u (hJ.mdifferentiableAt (by simp)) (hKs.mdifferentiableAt (by simp))
    rw [hfun, mfderiv_eq_fderiv] at hd
    have h1' : fderiv ℝ (fun z : Fin 3 → ℝ =>
        (Complex.exp (((a * z 0 : ℝ) : ℂ) * Complex.I), (⟨z 1, z 2⟩ : ℂ))) u v = 0 :=
      (DFunLike.congr_fun hd v).trans
        ((congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) J (K u)) hv).trans (map_zero _))
    rw [hcomp.fderiv] at h1'
    have h2 := congrArg Prod.fst h1'
    have h3 := congrArg Prod.snd h1'
    simp at h2 h3
    funext i
    fin_cases i
    · simpa [ha, hσ, Real.pi_ne_zero, Complex.exp_ne_zero] using h2
    · exact h3.1
    · exact h3.2
  have hdet : ∀ u, (collarMatrix he G u).det ≠ 0 := by
    intro u h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I G u
    have hDj : ∀ j, D (Pi.single j 1) = ∑ k, collarMatrix he G u j k •
        (e k (G u) : EuclideanSpace ℝ (Fin 3)) := fun j =>
      (IsTorusCollar.sum_collarMatrix_smul he u j).symm
    have h1 : D c = 0 := by
      conv_lhs => rw [pi_eq_sum_univ' c]
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ => (map_smul D _ _).trans
        ((congrArg (c j • ·) (hDj j)).trans
          (Finset.smul_sum (N := EuclideanSpace ℝ (Fin 3))))).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      refine (Finset.sum_congr rfl fun j _ => smul_smul (c j) (collarMatrix he G u j k)
        (e k (G u) : EuclideanSpace ℝ (Fin 3))).trans ?_
      rw [← Finset.sum_smul, show ∑ j, c j * collarMatrix he G u j k = 0 from congrFun hc0 k]
      exact zero_smul ℝ (e k (G u) : EuclideanSpace ℝ (Fin 3))
    refine hc (hKinj u c ?_)
    have h2 := DFunLike.congr_fun (mfderiv_comp u ((hg (K u)).mdifferentiableAt (by simp))
      (hKs.mdifferentiableAt (by simp))) c
    exact (((hg (K u)).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff).1
      (h2.symm.trans h1)
  -- the frame on the meridian disc
  set A : ℂ → Matrix (Fin 3) (Fin 3) ℝ := fun z => collarMatrix he G ![0, z.re, z.im] with hA
  have hAs : ∀ i j, ContDiff ℝ ∞ fun z => A z i j := fun i j =>
    (Manifold.contDiff_coeff_mfderiv he hGs j (Pi.single i 1)).comp (contDiff_pi.2 fun k => by
      fin_cases k <;> simp
      · exact contDiff_const
      · exact Complex.reCLM.contDiff
      · exact Complex.imCLM.contDiff)
  have hval : ∀ t : ℝ, A (Circle.exp t) = rotationMatrix (normalQuat (t + Real.pi / 2)) *
      axisRotation (((-l : ℤ) : ℝ) * t + 0) := by
    intro t
    set y : Fin 3 → ℝ := ![0, t, 0] with hy
    set W : (Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun z => ![z 0, Real.exp (-z 2) * Real.cos (z 1), Real.exp (-z 2) * Real.sin (z 1)] with hW
    have hGW : coreCollar g σ = G ∘ W := by
      funext z
      have h2π : 2 * Real.pi * (z 1 / (2 * Real.pi)) = z 1 := by field_simp
      refine congrArg g (Prod.ext ?_ (Complex.ext ?_ ?_)) <;>
        simp [K, W, coreCoordinates, torusCover, h2π, Circle.coe_exp, Complex.exp_re,
          Complex.exp_im]
    set Q : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, 0, 0; 0, -Real.sin t, Real.cos t; 0, -Real.cos t, -Real.sin t] with hQ
    have hWs : ContDiff ℝ ∞ W := contDiff_pi.2 fun c => by
      fin_cases c <;> simp [W] <;> fun_prop
    have he2 : HasFDerivAt (fun z : Fin 3 → ℝ => Real.exp (-z 2)) _ y :=
      (hasFDerivAt_apply 2 y).fun_neg.exp
    have hW' : ∀ j, fderiv ℝ W y (Pi.single j 1) = Q j := by
      intro j
      funext c
      refine (DFunLike.congr_fun (fderiv_apply (hWs.differentiable (by simp) y) c)
        (Pi.single j 1)).symm.trans ?_
      fin_cases c
      · show fderiv ℝ (fun z : Fin 3 → ℝ => z 0) y (Pi.single j 1) = Q j 0
        rw [(hasFDerivAt_apply 0 y).fderiv]
        fin_cases j <;> simp [Q]
      · show fderiv ℝ (fun z : Fin 3 → ℝ => Real.exp (-z 2) * Real.cos (z 1)) y
          (Pi.single j 1) = Q j 1
        rw [(he2.fun_mul (hasFDerivAt_apply 1 y).cos).fderiv]
        fin_cases j <;> simp [Q, y]
      · show fderiv ℝ (fun z : Fin 3 → ℝ => Real.exp (-z 2) * Real.sin (z 1)) y
          (Pi.single j 1) = Q j 2
        rw [(he2.fun_mul (hasFDerivAt_apply 1 y).sin).fderiv]
        fin_cases j <;> simp [Q, y]
    have hWy : W y = ![0, ((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im] := by
      funext c
      fin_cases c <;> simp [W, y, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
    have hC : collarMatrix he (coreCollar g σ) y = Q * A (Circle.exp t) := by
      ext j k
      have hc := mfderiv_comp y (hGs.mdifferentiableAt (by simp))
        (hWs.contMDiff.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hc
      set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) I G (W y) with hD
      have h1 : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (coreCollar g σ) y (Pi.single j 1) :
          EuclideanSpace ℝ (Fin 3)) = D (Q j) := by
        rw [hGW, ← hW' j]
        exact DFunLike.congr_fun hc (Pi.single j 1)
      show he.coeff k (coreCollar g σ y) _ = _
      refine (congrArg (he.coeff k (coreCollar g σ y)) h1).trans
        ((coeff_congr he (congrFun hGW y) k _).trans ?_)
      conv_lhs => rw [pi_eq_sum_univ' (Q j)]
      rw [map_sum D, Matrix.mul_apply]
      refine (map_sum (he.coeff k ((G ∘ W) y)) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
      refine (congrArg (he.coeff k ((G ∘ W) y)) (map_smul D _ _)).trans
        ((map_smul (he.coeff k ((G ∘ W) y)) _ _).trans ?_)
      simp only [hA, ← hWy]
      rfl
    have hrot := h.axisRotation_mul_collarMatrix he (y := y) (by simpa [mem_slab, y] using hw)
    have hinv : axisRotation (-φ y) * axisRotation (φ y) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [axisRotation_eq, Matrix.mul_apply, Fin.sum_univ_three,
        ← sq, mul_comm]
    have hφy : φ y = l * t := by
      have : y = (t / (2 * Real.pi)) • Pi.single 1 (2 * Real.pi) := by
        funext c
        fin_cases c <;> simp [y, Real.pi_ne_zero]
      rw [this, map_smul, hl, smul_eq_mul]
      field_simp
    have hQt : Qᵀ * Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three, ← sq,
        mul_comm]
    have hQn : rotationMatrix (normalQuat (t + Real.pi / 2)) = Qᵀ := by
      rw [rotationMatrix_normalQuat]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have hCv : collarMatrix he (coreCollar g σ) y = axisRotation (-φ y) := by
      rw [← Matrix.one_mul (collarMatrix he _ y), ← hinv, Matrix.mul_assoc, hrot, Matrix.mul_one]
    rw [hQn, show ((-l : ℤ) : ℝ) * t + 0 = -φ y by rw [hφy]; push_cast; ring, ← hCv, hC,
      ← Matrix.mul_assoc, hQt, Matrix.one_mul]
  have hpos : ∀ z, 0 < (A z).det := by
    intro z
    have hc : Continuous fun z => (A z).det := by
      simp only [Matrix.det_fin_three]
      have hA' : ∀ i j, Continuous fun z => A z i j := fun i j => (hAs i j).continuous
      fun_prop
    refine (hdet _).lt_or_gt.resolve_left fun hlt => ?_
    have h1 : (A (Circle.exp 0 : Circle)).det = 1 := by
      rw [hval, Matrix.det_mul, rotationMatrix_normalQuat, axisRotation_eq]
      simp [Matrix.det_fin_three]
    obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value (mem_univ z)
      (mem_univ ((Circle.exp 0 : Circle) : ℂ)) hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le, by rw [h1]; exact zero_le_one⟩)
    exact hdet _ hq
  exact odd_neg.1 (odd_of_meridian hAs hpos hval)

end SeibergWitten.Cylinder

end
