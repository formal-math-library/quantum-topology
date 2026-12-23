/-
A closed two-form on which a non-zero class is positive.
-/
import Canon.Lemmas.Manifold.CircleLattice.ExactCombination
import Canon.Lemmas.SeibergWitten.Chambers.PairingCriterion
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# A closed form in the positive half space of a class

On a closed piece the combination of the angular forms of coordinate maps given by a non-zero
real class is not exact, so its harmonic part is non-zero, and pairs positively with its dual
two-form.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_form_pairing_pos`: the form.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.FrameHodge MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

variable (P : TorusManifold) [CompactSpace P.carrier] {e : Fin 3 → P.Field}

/-- **A closed form on which a non-zero class is positive.** -/
theorem exists_form_pairing_pos
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {n : ℕ} {b : Basis (Fin n) ℤ P.H} {F : Fin n → P.carrier → ℂ}
    (hF : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F j))
    (hw : ∀ j, IsWindingHom (F j) ((b.coord j).toAddMonoidHom.comp P.classMap))
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ (η : ℝ → P.TwoForm) (κ : ℝ), 0 < κ ∧ ∀ c, IsSmoothForm (𝓡 3) (η c) ∧
      (∀ w : P.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w → HasCompactSupport w →
        ∫ p, ∑ i : Fin 3, frameDeriv e i w p * η c p ![e (i + 1) p, e (i + 2) p]
          ∂frameVolume e = 0) ∧
      ∑ j, x j * Manifold.integral (𝓡 3) P.orientation
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (F j)) (η c)) =
          c * κ := by
  have : LocallyConnectedSpace P.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) P.carrier
  choose h f hh hf hhf using fun j => exists_harmonic_angularForm he (hF j) (hw j).2.1
  set H : P.carrier → Fin 3 → ℝ := ∑ j, x j • h j with hH
  have hHm : H ∈ harmonicForms he :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hh j)
  have hHa : ∀ p i, H p i = ∑ j, x j * h j p i := fun p i => by
    simp [hH, Finset.sum_apply]
  have hne : H ≠ 0 := fun h0 => hx <| funext fun k => by
    obtain ⟨t, ht⟩ := P.surjective_classMap (b k)
    have hex := CircleLattice.sum_mul_eq_zero_of_exact (I := 𝓡 3) x hF hw
      (f := fun p => ∑ j, x j * f j p + 0)
      ((ContMDiff.sum fun j _ => contMDiff_const.mul (hf j)).add contMDiff_const) (fun p v => by
        have hsum := CircleLattice.mvfderiv_sum_mul_add (I := 𝓡 3) x (f := f)
          (g := fun _ => (0 : ℝ)) (x := p) (fun j => (hf j).mdifferentiableAt (by simp))
          mdifferentiableAt_const v
        rw [hsum, mvfderiv_const]
        simp only [zero_apply, add_zero]
        -- both sides are linear in `v`, so compare them on the frame
        have hL : ∀ i, ∑ j, x j * angularForm (𝓡 3) (F j) p ![e i p] =
            ∑ j, x j * mvfderiv (𝓡 3) (f j) p (e i p) := fun i => by
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
          refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
            ((hHa p i).symm.trans (congrFun (congrFun h0 p) i))
          rw [show (![e i p] : Fin 1 → TangentSpace (𝓡 3) p) = fun _ => e i p from
            funext fun l => by fin_cases l; rfl, hhf j p i]
          show x j * (h j p i + mvfderiv (𝓡 3) (f j) p (e i p)) -
            x j * mvfderiv (𝓡 3) (f j) p (e i p) = _
          ring
        let A : TangentSpace (𝓡 3) p →L[ℝ] ℝ := ∑ j, x j •
          ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) p) ℝ
            (0 : Fin 1)).symm (angularForm (𝓡 3) (F j) p) - mvfderiv (𝓡 3) (f j) p)
        have hA : ∀ w, A w = ∑ j, x j * angularForm (𝓡 3) (F j) p ![w] -
            ∑ j, x j * mvfderiv (𝓡 3) (f j) p w := fun w => by
          rw [← Finset.sum_sub_distrib]
          refine (sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
          rw [show (![w] : Fin 1 → TangentSpace (𝓡 3) p) = fun _ => w from
            funext fun l => by fin_cases l; rfl]
          exact mul_sub _ _ _
        have h1 : A v = 0 := by
          refine (congrArg A ((he.toBasisAt (mem_univ p)).sum_repr v)).symm.trans ?_
          refine (map_sum A _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
          refine (map_smul A _ _).trans ?_
          rw [he.toBasisAt_coe, hA, hL, sub_self, smul_zero]
        rw [hA] at h1
        linarith) t
    refine (?_ : x k = ∑ j, x j * ((b.coord j (P.classMap t) : ℤ) : ℝ)).trans hex
    simp [ht, Basis.coord_apply, Finsupp.single_apply]
  have hHc : Continuous H := (contMDiff_and_signature_eq_zero hHm).1.continuous
  have hint : ∀ j, Integrable (fun p => x j * ∑ i, H p i * h j p i) (frameVolume e) := fun j =>
    have := isLocallyFiniteMeasure_frameVolume he
    (continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hHc).mul
      ((continuous_apply i).comp (contMDiff_and_signature_eq_zero (hh j)).1.continuous))
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ∀ p, ∑ j, x j * ∑ i, H p i * h j p i = ∑ i, H p i ^ 2 := fun p => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    conv_rhs => enter [2]; rw [hHa]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hc : Continuous fun p => ∑ i, H p i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hHc).pow 2
  refine ⟨fun c => frameTwoForm he (c • H), ∫ p, ∑ i, H p i ^ 2 ∂frameVolume e,
    lt_of_le_of_ne (integral_nonneg fun p => Finset.sum_nonneg fun i _ => sq_nonneg _)
      fun h0 => hne ?_, fun c => ?_⟩
  · have := isOpenPosMeasure_frameVolume he
    have := isLocallyFiniteMeasure_frameVolume he
    have h1 : (fun p => ∑ i, H p i ^ 2) = 0 := (hc.ae_eq_iff_eq _ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun p => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h0.symm)
    funext p i
    exact pow_eq_zero_iff (two_ne_zero) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (H p i)).1 (congrFun h1 p) i
        (Finset.mem_univ i))
  have hcm : c • H ∈ harmonicForms he := Submodule.smul_mem _ c hHm
  have hη : frameTwoForm he (c • H) ∈ closedTwoForms he 0 :=
    Chambers.frameTwoForm_mem_closedTwoForms hcm 0
  refine ⟨isSmoothForm_frameTwoForm he
    (contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero hcm).1),
    fun w hw' hws => (hη.2 w hw' hws).2, ?_⟩
  have hj : ∀ j, Manifold.integral (𝓡 3) P.orientation (wedgeOne (𝓡 3)
      (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (F j)) (frameTwoForm he (c • H))) =
      c * ∫ p, ∑ i, H p i * h j p i ∂frameVolume e := fun j => by
    rw [integral_wedgeOne_angularForm_eq P.orientation he ho (hF j) hη,
      Chambers.integral_mul_of_harmonic_add_frameDeriv (hh j) (c := 1) (hf j)
        (fun p i => by rw [one_mul]; exact hhf j p i) hη, one_mul, ← integral_const_mul]
    simp only [frameTwoForm_apply_succ, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
  simp only [hj, mul_left_comm _ c, ← Finset.mul_sum]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => hint j]
  simp only [hsq, integral_const_mul]

end SeibergWitten.TorsionSide.TorusManifold
