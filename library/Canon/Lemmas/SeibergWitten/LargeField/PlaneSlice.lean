/-
Plane slices of solutions of the vortex equations across a field.
-/
import Canon.Lemmas.Manifold.FrameCoordinateCurl
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearVortex

/-!
# Plane slices

On a three-manifold with a frame let `f` be a complex function and `A` a one-form that obey the
vortex equations across a unit field `v`, up to terms of lower order in `ρ`. In linear coordinates
of a chart in which the frame is standard at the centre, small discs in the planes across `v` are
near vortices.

## Main results

* `SeibergWitten.LargeField.isNearVortex_slice`: the slices are near vortices.
-/

open Complex Set Filter Topology Manifold Metric StableMappingClass.Moduli SeibergWitten.PlaneVortex
open scoped Manifold ContDiff Matrix

noncomputable section

namespace SeibergWitten.LargeField

section Plane

variable {F : ℝ × ℂ → ℂ} {a : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ} {t ρ : ℝ} {z ζ : ℂ}

/-- The restriction of a one-form to a plane, in lengths `ρ⁻¹`. -/
def sliceForm (a : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ) (t : ℝ) (z : ℂ) (ρ : ℝ) (ζ : ℂ) : ℂ :=
  (a (t, z + ζ / ρ) (0, 1) + I * a (t, z + ζ / ρ) (0, I)) / ρ

theorem hasFDerivAt_slice (t ρ : ℝ) (z ζ : ℂ) : HasFDerivAt (fun ζ : ℂ => ((t, z + ζ / ρ) : ℝ × ℂ))
    ((ρ⁻¹ : ℝ) • ContinuousLinearMap.inr ℝ ℝ ℂ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ℂ => z + ζ / ρ) ((ρ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) ζ := by
    refine (((hasFDerivAt_id ζ).const_smul (ρ⁻¹ : ℝ)).const_add z).congr_of_eventuallyEq
      (.of_forall fun w => ?_)
    simp [div_eq_inv_mul]
  refine ((hasFDerivAt_const t ζ).prodMk h1).congr_fderiv ?_
  ext <;> simp

theorem fderiv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℂ → V}
    (hf : DifferentiableAt ℝ f (t, z + ζ / ρ)) (w : ℂ) :
    fderiv ℝ (fun ζ : ℂ => f (t, z + ζ / ρ)) ζ w = ρ⁻¹ • fderiv ℝ f (t, z + ζ / ρ) (0, w) := by
  have h1 := (hf.hasFDerivAt.comp ζ (hasFDerivAt_slice t ρ z ζ)).fderiv
  rw [Function.comp_def] at h1
  rw [h1]
  simp

/-- The operators of a slice. -/
theorem dbar_slice (hF : DifferentiableAt ℝ F (t, z + ζ / ρ)) :
    dbar (sliceForm a t z ρ) (fun ζ => F (t, z + ζ / ρ)) ζ = ρ⁻¹ *
      (fderiv ℝ F (t, z + ζ / ρ) (0, 1) - I * a (t, z + ζ / ρ) (0, 1) * F (t, z + ζ / ρ) +
        I * (fderiv ℝ F (t, z + ζ / ρ) (0, I) - I * a (t, z + ζ / ρ) (0, I) * F (t, z + ζ / ρ))) ∧
    del (sliceForm a t z ρ) (fun ζ => F (t, z + ζ / ρ)) ζ = ρ⁻¹ *
      (fderiv ℝ F (t, z + ζ / ρ) (0, 1) - I * a (t, z + ζ / ρ) (0, 1) * F (t, z + ζ / ρ) -
        I * (fderiv ℝ F (t, z + ζ / ρ) (0, I) -
          I * a (t, z + ζ / ρ) (0, I) * F (t, z + ζ / ρ))) := by
  have h1 (w : ℂ) := fderiv_slice hF w
  constructor
  · rw [dbar, wirtingerBar, h1, h1, sliceForm]
    simp only [real_smul, ofReal_inv]
    ring
  · rw [del, wirtinger, h1, h1, sliceForm]
    simp only [real_smul, ofReal_inv, map_div₀, map_add, map_mul, conj_ofReal, conj_I]
    ring

/-- The curvature of a slice. -/
theorem two_mul_im_wirtinger_slice (ha : DifferentiableAt ℝ a (t, z + ζ / ρ)) :
    2 * (wirtinger (sliceForm a t z ρ) ζ).im = (ρ⁻¹) ^ 2 *
      (fderiv ℝ a (t, z + ζ / ρ) (0, 1) (0, I) - fderiv ℝ a (t, z + ζ / ρ) (0, I) (0, 1)) := by
  have h1 (X : ℝ × ℂ) : HasFDerivAt (fun ζ : ℂ => (a (t, z + ζ / ρ) X : ℂ))
      (ofRealCLM.comp (((fderiv ℝ a (t, z + ζ / ρ)).comp
        ((ρ⁻¹ : ℝ) • ContinuousLinearMap.inr ℝ ℝ ℂ)).flip X)) ζ := by
    have h2 := (ha.hasFDerivAt.comp ζ (hasFDerivAt_slice t ρ z ζ)).clm_apply (hasFDerivAt_const X ζ)
    refine (ofRealCLM.hasFDerivAt.comp ζ h2).congr_fderiv ?_
    ext
    simp
  have h2 := (((h1 (0, 1)).add ((h1 (0, I)).const_mul I)).mul_const (ρ : ℂ)⁻¹).fderiv
  have h3 : sliceForm a t z ρ = fun ζ => (((a (t, z + ζ / ρ) (0, 1) : ℝ) : ℂ) +
      I * (a (t, z + ζ / ρ) (0, I) : ℝ)) * (ρ : ℂ)⁻¹ := funext fun ζ => div_eq_mul_inv _ _
  have h4 : fderiv ℝ (sliceForm a t z ρ) ζ = _ := (congrArg (fderiv ℝ · ζ) h3).trans h2
  rw [wirtinger, h4]
  simp
  ring

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- At the point `y` the function `f` and the form `A` obey the vortex equations across `v`, up to
terms of lower order in `ρ`. -/
structure IsVortexAt (v : Y → Fin 3 → ℝ) (C ρ : ℝ) (f : Y → ℂ) (A : Y → Fin 3 → ℝ) (y : Y) :
    Prop where
  norm_sq_le : ‖f y‖ ^ 2 ≤ 1 + C / ρ
  norm_deriv_le (k : Fin 3) : ‖frameDeriv e k f y - I * A y k * f y‖ ≤ C * ρ
  norm_dbar_le (c : Fin 3 → ℝ) : ‖∑ k, (c k + I * (v y ⨯₃ c) k) *
    (frameDeriv e k f y - I * A y k * f y)‖ ≤ C * ‖c‖
  abs_curl_sub_le (k : Fin 3) :
    |frameCurl he (fun l y => A y l) k y - ρ ^ 2 / 2 * (1 - ‖f y‖ ^ 2) * v y k| ≤ C * ρ

/-- In the coordinates `L` of the chart at `x₀` the field `v`, of length `1` in the frame `e`, has
the speed `1` at `p`, and the plane `t = const` is orthogonal to it and has the standard metric, up
to multiples of `δ`: read in the frame, the vector `1` of the plane is orthogonal to `v`, the vector
`I` is its quarter turn round `v`, and the two span the area `1`. -/
structure IsFlatAt (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (v : Y → Fin 3 → ℝ) (x₀ : Y)
    (L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (δ : ℝ) (p : ℝ × ℂ) : Prop where
  mem_target : L.symm p ∈ (extChartAt (𝓡 3) x₀).target
  abs_speed_sub_le :
    |(frameCoordinateFrame x₀ L e p (v ((extChartAt (𝓡 3) x₀).symm (L.symm p)))).1 - 1| ≤ δ
  norm_one_le : ‖(frameCoordinateFrame x₀ L e p).inverse (0, 1)‖ ≤ 2
  norm_I_le : ‖(frameCoordinateFrame x₀ L e p).inverse (0, I)‖ ≤ 2
  abs_dotProduct_le : |(frameCoordinateFrame x₀ L e p).inverse (0, 1) ⬝ᵥ
    v ((extChartAt (𝓡 3) x₀).symm (L.symm p))| ≤ δ
  norm_sub_cross_le : ‖(frameCoordinateFrame x₀ L e p).inverse (0, I) -
    v ((extChartAt (𝓡 3) x₀).symm (L.symm p)) ⨯₃ (frameCoordinateFrame x₀ L e p).inverse (0, 1)‖ ≤ δ
  abs_area_sub_le : |((frameCoordinateFrame x₀ L e p).inverse (0, 1) ⨯₃
    (frameCoordinateFrame x₀ L e p).inverse (0, I)) ⬝ᵥ
      v ((extChartAt (𝓡 3) x₀).symm (L.symm p)) - 1| ≤ δ

variable {he} {v : Y → Fin 3 → ℝ} {x₀ : Y} {L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ}

/-- **The slices are near vortices.** -/
theorem isNearVortex_slice [T2Space Y] {f : Y → ℂ} {A : Y → Fin 3 → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (hA : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ A) {C δ ρ t R : ℝ}
    {z : ℂ} (hC : 0 ≤ C) (hCρ : C ≤ ρ) (hδ : 0 < δ) (hρ : δ⁻¹ ≤ ρ)
    (hp : ∀ ζ ∈ ball (0 : ℂ) R, IsFlatAt e v x₀ L δ (t, z + ζ / ρ))
    (h : ∀ ζ ∈ ball (0 : ℂ) R, IsVortexAt he v C ρ f A
      ((extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ)))) :
    IsNearVortex (1 / 2) (1 + 24 * C) δ⁻¹ 0 R (sliceForm (frameCoordinateForm x₀ L e A) t z ρ)
      fun ζ => f ((extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ))) := by
  have hρ0 : 0 < ρ := (inv_pos.2 hδ).trans_le hρ
  have hρδ : ρ⁻¹ ≤ δ := inv_le_of_inv_le₀ hδ hρ
  set Ω : Set (ℝ × ℂ) := L.symm ⁻¹' (extChartAt (𝓡 3) x₀).target
  have hΩ : IsOpen Ω := (isOpen_extChartAt_target x₀).preimage L.symm.continuous
  set F : ℝ × ℂ → ℂ := fun p => f ((extChartAt (𝓡 3) x₀).symm (L.symm p)) with hF
  set a := frameCoordinateForm x₀ L e A
  have hFs : ContDiffOn ℝ ∞ F Ω := (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm x₀))).comp L.symm.contDiff.contDiffOn fun p hp => hp
  have has : ContDiffOn ℝ ∞ a Ω := contDiffOn_frameCoordinateForm he hA fun p hp => hp
  have hi : ContDiff ℝ ∞ fun ζ : ℂ => ((t, z + ζ / ρ) : ℝ × ℂ) := by fun_prop
  have hFd (ζ) (hζ : ζ ∈ ball (0 : ℂ) R) : DifferentiableAt ℝ F (t, z + ζ / ρ) :=
    (hFs.contDiffAt (hΩ.mem_nhds (hp ζ hζ).mem_target)).differentiableAt (by simp)
  have had (ζ) (hζ : ζ ∈ ball (0 : ℂ) R) : DifferentiableAt ℝ a (t, z + ζ / ρ) :=
    (has.contDiffAt (hΩ.mem_nhds (hp ζ hζ).mem_target)).differentiableAt (by simp)
  have hD (ζ) (hζ : ζ ∈ ball (0 : ℂ) R) (X : ℝ × ℂ) :
      fderiv ℝ F (t, z + ζ / ρ) X - I * a (t, z + ζ / ρ) X * F (t, z + ζ / ρ) =
        ∑ k, ((frameCoordinateFrame x₀ L e (t, z + ζ / ρ)).inverse X k : ℂ) *
          (frameDeriv e k f ((extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ))) -
            I * A ((extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ))) k * F (t, z + ζ / ρ)) := by
    have h1 := fderiv_coordinates he (hp ζ hζ).mem_target (hf.mdifferentiableAt (by simp)) X
    have h2 : a (t, z + ζ / ρ) X = ∑ k, A ((extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ))) k *
        (frameCoordinateFrame x₀ L e (t, z + ζ / ρ)).inverse X k := by
      simp [a, frameCoordinateForm]
    rw [hF, h1, h2]
    simp only [real_smul, ofReal_sum, ofReal_mul, Finset.mul_sum, Finset.sum_mul, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsum (c : Fin 3 → ℝ) (D : Fin 3 → ℂ) {m : ℝ} (hD : ∀ k, ‖D k‖ ≤ m) :
      ‖∑ k, (c k : ℂ) * D k‖ ≤ 3 * (‖c‖ * m) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖c‖ * m) fun k _ => ?_).trans_eq
      (by simp))
    rw [norm_mul, norm_real]
    exact mul_le_mul (norm_le_pi_norm c k) (hD k) (norm_nonneg _) (norm_nonneg _)
  exact {
    contDiffOn_connection := by
      have h1 (X : ℝ × ℂ) : ContDiffOn ℝ ∞ (fun ζ : ℂ => (a (t, z + ζ / ρ) X : ℂ)) (ball 0 R) :=
        ofRealCLM.contDiff.comp_contDiffOn ((has.comp hi.contDiffOn fun ζ hζ =>
          (hp ζ hζ).mem_target).clm_apply contDiffOn_const)
      exact ((h1 (0, 1)).add (contDiffOn_const.mul (h1 (0, I)))).div_const _
    contDiffOn_section := hFs.comp hi.contDiffOn fun ζ hζ => (hp ζ hζ).mem_target
    norm_dbar_le := fun ζ hζ => by
      rw [(dbar_slice (a := a) (hFd ζ hζ)).1, hD ζ hζ, hD ζ hζ]
      have h1 := hp ζ hζ
      have h2 := h ζ hζ
      set y := (extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ))
      set c₁ := (frameCoordinateFrame x₀ L e (t, z + ζ / ρ)).inverse (0, 1)
      set c₂ := (frameCoordinateFrame x₀ L e (t, z + ζ / ρ)).inverse (0, I)
      set D : Fin 3 → ℂ := fun k => frameDeriv e k f y - I * A y k * f y
      have h3 : ∑ k, (c₁ k : ℂ) * D k + I * ∑ k, (c₂ k : ℂ) * D k =
          ∑ k, (c₁ k + I * (v y ⨯₃ c₁) k) * D k +
            I * ∑ k, ((c₂ - v y ⨯₃ c₁) k : ℝ) * D k := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.sub_apply, ofReal_sub]
        ring
      have h4 : ‖∑ k, (c₁ k : ℂ) * D k + I * ∑ k, (c₂ k : ℂ) * D k‖ ≤
          C * 2 + 3 * (δ * (C * ρ)) := by
        rw [h3]
        refine (norm_add_le _ _).trans (add_le_add ((h2.norm_dbar_le c₁).trans
          (mul_le_mul_of_nonneg_left h1.norm_one_le hC)) ?_)
        rw [norm_mul, norm_I, one_mul]
        refine (hsum _ D h2.norm_deriv_le).trans ?_
        gcongr
        exact h1.norm_sub_cross_le
      rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le), div_inv_eq_mul]
      calc _ ≤ ρ⁻¹ * (C * 2 + 3 * (δ * (C * ρ))) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 * C * ρ⁻¹ + 3 * C * δ := by field_simp
        _ ≤ 2 * C * δ + 3 * C * δ := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hC hδ.le]
    abs_curvature_sub_le := fun ζ hζ => by
      rw [two_mul_im_wirtinger_slice (had ζ hζ), fderiv_frameCoordinateForm_sub he hA
        (hp ζ hζ).mem_target]
      have h1 := hp ζ hζ
      have h2 := h ζ hζ
      set y := (extChartAt (𝓡 3) x₀).symm (L.symm (t, z + ζ / ρ))
      set c₁ := (frameCoordinateFrame x₀ L e (t, z + ζ / ρ)).inverse (0, 1)
      set c₂ := (frameCoordinateFrame x₀ L e (t, z + ζ / ρ)).inverse (0, I)
      set X := c₁ ⨯₃ c₂
      have h3 (k : Fin 3) : |X k| ≤ 8 := by
        have h4 (i j : Fin 3) : |c₁ i * c₂ j| ≤ 4 := by
          rw [abs_mul]
          exact (mul_le_mul ((norm_le_pi_norm c₁ i).trans h1.norm_one_le)
            ((norm_le_pi_norm c₂ j).trans h1.norm_I_le) (abs_nonneg _) two_pos.le).trans_eq
              (by norm_num)
        have h5 (i j : Fin 3) : |c₁ i * c₂ j - c₁ j * c₂ i| ≤ 8 :=
          (abs_sub _ _).trans ((add_le_add (h4 i j) (h4 j i)).trans_eq (by norm_num))
        fin_cases k
        · exact h5 1 2
        · exact h5 2 0
        · exact h5 0 1
      set m := 1 - ‖f y‖ ^ 2
      set D : Fin 3 → ℝ := fun k => frameCurl he (fun l y => A y l) k y - ρ ^ 2 / 2 * m * v y k
      have h4 : |∑ k, X k * D k| ≤ 24 * (C * ρ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (8 * (C * ρ))
          fun k _ => ?_).trans_eq (by simp; ring))
        rw [abs_mul]
        exact mul_le_mul (h3 k) (h2.abs_curl_sub_le k) (abs_nonneg _) (by norm_num)
      have h5 : ρ⁻¹ ^ 2 * ∑ k, X k * frameCurl he (fun l y => A y l) k y - 1 / 2 * m =
          1 / 2 * m * (X ⬝ᵥ v y - 1) + ρ⁻¹ ^ 2 * ∑ k, X k * D k := by
        have h6 : ∑ k, X k * D k = ∑ k, X k * frameCurl he (fun l y => A y l) k y -
            ρ ^ 2 / 2 * m * (X ⬝ᵥ v y) := by
          simp only [D, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [h6]
        field_simp
        ring
      have hm : |m| ≤ 1 := by
        have h6 := h2.norm_sq_le
        have h7 : C / ρ ≤ 1 := (div_le_one hρ0).2 hCρ
        exact abs_le.2 ⟨by simp only [m]; linarith, by simp only [m]; linarith [sq_nonneg ‖f y‖]⟩
      refine (congrArg abs h5).trans_le ((abs_add_le _ _).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, div_inv_eq_mul, abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ 2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h6 : ρ⁻¹ ^ 2 * |∑ k, X k * D k| ≤ 24 * C * δ :=
        calc _ ≤ ρ⁻¹ ^ 2 * (24 * (C * ρ)) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 24 * C * ρ⁻¹ := by field_simp
          _ ≤ _ := by gcongr
      have h7 : 1 / 2 * |m| * |X ⬝ᵥ v y - 1| ≤ 1 / 2 * 1 * δ := by
        gcongr
        exact h1.abs_area_sub_le
      linarith
    norm_sq_le := fun ζ hζ => by
      refine (h ζ hζ).norm_sq_le.trans ?_
      rw [div_inv_eq_mul, div_eq_mul_inv]
      have h1 : C * ρ⁻¹ ≤ C * δ := mul_le_mul_of_nonneg_left hρδ hC
      nlinarith [mul_nonneg hC hδ.le]
    norm_del_le := fun ζ hζ => by
      rw [(dbar_slice (a := a) (hFd ζ hζ)).2, hD ζ hζ, hD ζ hζ]
      have h1 := hp ζ hζ
      have h2 := (h ζ hζ).norm_deriv_le
      rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
      have h3 := (hsum _ _ h2).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1.norm_one_le (by positivity)) (by norm_num))
      have h4 := (hsum _ _ h2).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1.norm_I_le (by positivity)) (by norm_num))
      calc _ ≤ ρ⁻¹ * (3 * (2 * (C * ρ)) + 3 * (2 * (C * ρ))) := by
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h3 ?_))
              (by positivity)
            rw [norm_mul, norm_I, one_mul]
            exact h4
        _ = 12 * C := by field_simp; ring
        _ ≤ _ := by linarith }

end SeibergWitten.LargeField
