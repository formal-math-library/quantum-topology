import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspEnergy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TranslationGrowth

/-!
# Potentials of square integrable forms in a cusp

In the frame of a cusp the meridian translates by a unit along the first coordinate. A potential
in the horoball of a square integrable equivariant one-form changes under it by the action on the
Lie algebra and a constant, whose lower-left coordinate in the frame vanishes.

## Main results

* `Canon.IsCuspData.chartMap_add_single`
* `Canon.IsCuspData.frameAdjoint_two_eq_zero_of_increment`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped MatrixGroups ContDiff

namespace Canon.IsCuspData

open UpperHalfSpace3 EquivariantForm

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- In the frame of a cusp the unit translation along the first coordinate is the meridian. -/
theorem chartMap_add_single (i : ι) {w : Space} (hw : w ∈ upperHalf) :
    chartMap (toIsometryEquiv (g i)) (w + EuclideanSpace.single 0 1) =
      chartMap (m i).1 (chartMap (toIsometryEquiv (g i)) w) := by
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hw
  have hp : p.toEuclidean + EuclideanSpace.single 0 1 = (translationMatrix 1 • p).toEuclidean := by
    refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [UpperHalfSpace3.toEuclidean, translationMatrix_smul_base,
      translationMatrix_smul_height]
  rw [hp, chartMap_toEuclidean, chartMap_toEuclidean, chartMap_toEuclidean]
  exact congrArg toEuclidean (hD.meridian_smul i p).symm

/-- **The increment of a potential in a cusp has no class**: if a potential in the horoball, in
the frame of the cusp, of a square integrable equivariant form changes along the meridian by its
action and a constant, the lower-left coordinate of the constant in the frame is zero. -/
theorem frameAdjoint_two_eq_zero_of_increment {η : Form 1} (hη : IsSquareIntegrable Γ η) (i : ι)
    {a : ℝ} (ha : h i ≤ a) {k : Form 0}
    (hk : IsWeakPrimitive {w : Space | a < w 2}
      (fun w => (η (chartMap (toIsometryEquiv (g i)) w)).compContinuousLinearMap
        (fderiv ℝ (chartMap (toIsometryEquiv (g i))) w)) k)
    (hloc : LocallyIntegrableOn (fun w => η (chartMap (toIsometryEquiv (g i)) w)
      ![fderiv ℝ (chartMap (toIsometryEquiv (g i))) w (EuclideanSpace.single 0 1)])
      {w : Space | a < w 2})
    {D : Sl2} (htr : ∀ᵐ w : Space, a < w 2 →
      k (w + EuclideanSpace.single 0 1) ![] = Sl2.adjoint (m i).1 (k w ![]) + D) :
    Sl2.frameAdjoint (g i) D 2 = 0 := by
  set T := toIsometryEquiv (g i)
  let L : Sl2 →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (2 : Fin 3)).restrictScalars ℝ).comp (Sl2.frameAdjoint (g i))
  refine eq_zero_of_translate_eq_add ((hD.height_pos i).trans_le ha) (k := fun w => L (k w ![]))
    (b := fun w => -L (η (chartMap T w) ![fderiv ℝ (chartMap T) w (EuclideanSpace.single 0 1)]))
    ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨U, hU, hint⟩ := hk.1 ![] w hw
    exact ⟨U, hU, L.integrable_comp hint⟩
  · intro φ hφ hφc hφs
    have h := hk.2 φ hφ hφc hφs ![EuclideanSpace.single 0 1]
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul] at h
    have hu : (![EuclideanSpace.single 0 1] : Fin 1 → Space) ∘ (0 : Fin 1).succAbove = ![] :=
      Subsingleton.elim _ _
    rw [hu] at h
    have hint : Integrable fun w => fderiv ℝ φ w (EuclideanSpace.single 0 1) • k w ![] := by
      have hc : Continuous fun w => fderiv ℝ φ w (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have h1 : IntegrableOn (fun w => fderiv ℝ φ w (EuclideanSpace.single 0 1) • k w ![])
          (tsupport φ) :=
        ((hk.1 ![]).integrableOn_compact_subset hφs hφc).continuousOn_smul hc.continuousOn hφc
      refine h1.integrable_of_forall_notMem_eq_zero fun w hw => ?_
      rw [fderiv_of_notMem_tsupport ℝ hw]
      simp
    have hcomm : ∫ w, fderiv ℝ φ w (EuclideanSpace.single 0 1) • L (k w ![]) =
        L (∫ w, fderiv ℝ φ w (EuclideanSpace.single 0 1) • k w ![]) := by
      rw [← L.integral_comp_comm hint]
      simp only [map_smul]
    have hval : ∀ w, ((η (chartMap T w)).compContinuousLinearMap (fderiv ℝ (chartMap T) w))
        ![EuclideanSpace.single 0 1] =
          η (chartMap T w) ![fderiv ℝ (chartMap T) w (EuclideanSpace.single 0 1)] := fun w => by
      show η (chartMap T w) _ = _
      congr 1
      funext j
      fin_cases j
      rfl
    simp only [hval, Matrix.cons_val_zero] at h
    have hi : Integrable fun w => φ w •
        η (chartMap T w) ![fderiv ℝ (chartMap T) w (EuclideanSpace.single 0 1)] := by
      have h1 : IntegrableOn (fun w => φ w •
          η (chartMap T w) ![fderiv ℝ (chartMap T) w (EuclideanSpace.single 0 1)]) (tsupport φ) :=
        (hloc.integrableOn_compact_subset hφs hφc).continuousOn_smul hφ.continuous.continuousOn hφc
      refine h1.integrable_of_forall_notMem_eq_zero fun w hw => ?_
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
    rw [hcomm, ← neg_eq_iff_eq_neg.2 h, map_neg, ← L.integral_comp_comm hi, ← integral_neg]
    simp only [map_smul, smul_neg]
  · filter_upwards [htr] with w hw hwa
    have h2 := hD.frameAdjoint_lattice_two i 1 0 (k w ![])
    simp only [zpow_one, zpow_zero, mul_one] at h2
    simp [L, hw hwa, map_add, h2]
  · intro R
    refine lt_of_le_of_lt ?_ (hD.lintegral_frameAdjoint_two_lt_top hη i R)
    refine le_trans (le_of_eq ?_) (lintegral_mono_set
      (s := {w : Space | ‖horizontal w‖ ≤ R ∧ a ≤ w 2}) fun w hw => ⟨hw.1, ha.trans hw.2⟩)
    simp [L, T]

end Canon.IsCuspData

end
