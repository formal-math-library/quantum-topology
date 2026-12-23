/-
Flat coordinates of a chart along a field.
-/
import Canon.Lemmas.Manifold.FrameCoordinateVolume
import Canon.Lemmas.SeibergWitten.LargeField.PlaneSlice
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Flat coordinates along a field

Near every point of a three-manifold with a frame there are linear coordinates of a chart in which a
unit field is nearly the first coordinate field and the frame is nearly standard.

## Main result

* `SeibergWitten.LargeField.exists_flat_coordinates`: these coordinates.
-/

open Complex Set Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.LargeField

/-- The supremum norm of a unit vector. -/
theorem norm_le_one_of_dotProduct_self {c : Fin 3 → ℝ} (hc : c ⬝ᵥ c = 1) : ‖c‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le_one_iff_mul_self_le_one.2 ?_
  exact (Finset.single_le_sum (f := fun i => c i * c i) (fun i _ => mul_self_nonneg (c i))
    (Finset.mem_univ i)).trans_eq hc

/-- Standard coordinates of space with a given first axis. -/
theorem exists_axis_coordinates {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ (B : (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℂ) (a : Fin 3 → ℝ), a ⬝ᵥ a = 1 ∧ a ⬝ᵥ v = 0 ∧ B v = (1, 0) ∧
      B a = (0, 1) ∧ B (v ⨯₃ a) = (0, I) ∧
      volume (parallelepiped fun j => B (Pi.single j 1)) = 1 := by
  obtain ⟨a, ha, hav⟩ : ∃ a : Fin 3 → ℝ, a ⬝ᵥ a = 1 ∧ a ⬝ᵥ v = 0 := by
    by_cases h : v 0 ^ 2 + v 1 ^ 2 = 0
    · have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
        by simp [dotProduct, Fin.sum_univ_three, h0]⟩
    · have hs : √(v 0 ^ 2 + v 1 ^ 2) ≠ 0 := by positivity
      refine ⟨(√(v 0 ^ 2 + v 1 ^ 2))⁻¹ • ![-v 1, v 0, 0], ?_, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv,
          Real.mul_self_sqrt (by positivity)]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul]
        field_simp
        ring
      · rw [smul_dotProduct]
        simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul]
        ring
  have hw : (v ⨯₃ a) ⬝ᵥ (v ⨯₃ a) = 1 := by
    rw [cross_dot_cross, hv, ha, dotProduct_comm v a, hav]
    norm_num
  set B : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ :=
    { toFun := fun c => (v ⬝ᵥ c, a ⬝ᵥ c + (v ⨯₃ a) ⬝ᵥ c * I)
      map_add' := fun c c' => Prod.ext (by simp) (by simp; ring)
      map_smul' := fun t c => Prod.ext (by simp) (by simp [mul_assoc]) }
  have hB (c : Fin 3 → ℝ) : B c = (v ⬝ᵥ c, a ⬝ᵥ c + (v ⨯₃ a) ⬝ᵥ c * I) := rfl
  have h1 : B v = (1, 0) := by
    rw [hB, hv, hav, dotProduct_comm, dot_self_cross]
    simp
  have h2 : B a = (0, 1) := by
    rw [hB, ha, dotProduct_comm v, hav, dotProduct_comm, dot_cross_self]
    simp
  have h3 : B (v ⨯₃ a) = (0, I) := by
    rw [hB, hw, dot_self_cross, dot_cross_self]
    simp
  have hs : Function.Surjective B := fun p => ⟨p.1 • v + p.2.re • a + p.2.im • (v ⨯₃ a), by
    rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
    ext <;> simp⟩
  have hd : finrank ℝ (Fin 3 → ℝ) = finrank ℝ (ℝ × ℂ) := by simp
  set B' := (LinearEquiv.ofBijective B ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hd).2 hs, hs⟩).toContinuousLinearEquiv
  refine ⟨B', a, ha, hav, h1, h2, h3, ?_⟩
  -- the volume
  set L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℂ :=
    { toFun := fun v => (v 0, v 1 + v 2 * I)
      map_add' := fun v w => Prod.ext rfl (by simp; ring)
      map_smul' := fun c v => Prod.ext rfl (by simp; ring) }
  set E : (Fin 3 → ℝ) ≃ᵐ ℝ × ℂ := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr measurableEquivPi.symm)
  have hLE : ⇑L = ⇑E := funext fun v => Prod.ext rfl (by simp [L, E]; rfl)
  have hEm : MeasurePreserving E volume volume :=
    ((MeasurePreserving.id volume).prod volume_preserving_equiv_pi.symm).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)
  set A : Matrix (Fin 3) (Fin 3) ℝ := fun j => ![v j, a j, (v ⨯₃ a) j]
  have hA : (fun j => B' (Pi.single j 1)) = L ∘ A := funext fun j => by
    change B (Pi.single j 1) = L (A j)
    simp [hB, L, A]
  have hdet : A.det = 1 := by
    rw [← hw, Matrix.det_fin_three]
    simp [A, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [hA, ← image_parallelepiped L, hLE, E.image_eq_preimage_symm, hEm.symm.measure_preimage_equiv,
    ← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def,
    Measure.addHaar_parallelepiped, Pi.basisFun_det_apply]
  change ENNReal.ofReal |A.det| = 1
  simp [hdet]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **Flat coordinates along a field.** -/
theorem exists_flat_coordinates (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {v : Y → Fin 3 → ℝ} (hv : Continuous v) {x₀ : Y} (hx₀ : v x₀ ⬝ᵥ v x₀ = 1) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ,
      volume (parallelepiped fun j =>
        frameCoordinateField x₀ L e j (L (extChartAt (𝓡 3) x₀ x₀))) = 1 ∧
      ∀ δ > 0, ∀ᶠ p in 𝓝 (L (extChartAt (𝓡 3) x₀ x₀)), IsFlatAt e v x₀ L δ p := by
  obtain ⟨B, a, ha, hav, h1, h2, h3, hB⟩ := exists_axis_coordinates hx₀
  obtain ⟨L, hL⟩ := exists_frameCoordinateFrame_eq he x₀ B
  set p₀ := L (extChartAt (𝓡 3) x₀ x₀)
  have hp₀ : L.symm p₀ ∈ (extChartAt (𝓡 3) x₀).target := by
    rw [L.symm_apply_apply]
    exact mem_extChartAt_target x₀
  refine ⟨L, ?_, fun δ hδ => ?_⟩
  · rw [← hB]
    congr 2
    funext j
    have h4 := frameCoordinateFrame_apply x₀ L (e := e) p₀ (Pi.single j 1)
    rw [hL] at h4
    refine Eq.trans ?_ h4.symm
    simp [Pi.single_apply, p₀]
  set Ω : Set (ℝ × ℂ) := L.symm ⁻¹' (extChartAt (𝓡 3) x₀).target
  have hΩ : Ω ∈ 𝓝 p₀ :=
    ((isOpen_extChartAt_target x₀).preimage L.symm.continuous).mem_nhds hp₀
  set C : ℝ × ℂ → ℝ × ℂ →L[ℝ] Fin 3 → ℝ := fun p => (frameCoordinateFrame x₀ L e p).inverse
  have hC (X : ℝ × ℂ) : ContinuousAt (fun p => C p X) p₀ :=
    ((contDiffOn_inverse_frameCoordinateFrame he fun z hz => hz).continuousOn.continuousAt
      hΩ).clm_apply continuousAt_const
  have hC₀ (c : Fin 3 → ℝ) : C p₀ (B c) = c := by
    simp only [C]
    rw [hL, ContinuousLinearMap.inverse_equiv]
    exact B.symm_apply_apply c
  set w : ℝ × ℂ → Fin 3 → ℝ := fun p => v ((extChartAt (𝓡 3) x₀).symm (L.symm p))
  have hw₀ : w p₀ = v x₀ := by
    simp only [w, p₀, L.symm_apply_apply, extChartAt_to_inv]
  have hw : ContinuousAt w p₀ := hv.continuousAt.comp
    ((continuousAt_extChartAt_symm'' hp₀).comp L.symm.continuous.continuousAt)
  have hT : ContinuousAt (fun p => (frameCoordinateFrame x₀ L e p (w p)).1) p₀ := by
    simp only [frameCoordinateFrame_apply]
    refine continuous_fst.continuousAt.comp (tendsto_finsetSum _ fun j _ => ?_)
    exact ((continuousAt_pi.1 hw j).smul
      ((contDiffOn_frameCoordinateField he (fun z hz => hz) j).continuousOn.continuousAt hΩ))
  have hn {c : Fin 3 → ℝ} (hc : c ⬝ᵥ c = 1) : ‖c‖ < 2 :=
    (norm_le_one_of_dotProduct_self hc).trans_lt one_lt_two
  have hva : (v x₀ ⨯₃ a) ⬝ᵥ (v x₀ ⨯₃ a) = 1 := by
    rw [cross_dot_cross, hx₀, ha, dotProduct_comm (v x₀) a, hav]
    norm_num
  have hcr {f g : ℝ × ℂ → Fin 3 → ℝ} (hf : ContinuousAt f p₀) (hg : ContinuousAt g p₀) :
      ContinuousAt (fun p => f p ⨯₃ g p) p₀ := by
    have h4 (i j : Fin 3) : ContinuousAt (fun p => f p i * g p j - f p j * g p i) p₀ :=
      ((continuousAt_pi.1 hf i).mul (continuousAt_pi.1 hg j)).sub
        ((continuousAt_pi.1 hf j).mul (continuousAt_pi.1 hg i))
    refine continuousAt_pi.2 fun k => ?_
    fin_cases k
    · exact h4 1 2
    · exact h4 2 0
    · exact h4 0 1
  have hlt {f : ℝ × ℂ → ℝ} (hf : ContinuousAt f p₀) {c d : ℝ} (h4 : f p₀ = c) (h5 : c < d) :
      ∀ᶠ p in 𝓝 p₀, f p < d := hf.eventually_lt_const (h4.trans_lt h5)
  have e1 := hlt (hC (0, 1)).norm (congrArg norm (h2 ▸ hC₀ a)) (hn ha)
  have e2 := hlt (hC (0, I)).norm (congrArg norm (h3 ▸ hC₀ _)) (hn hva)
  have e3 := hlt (f := fun p => ‖C p (0, I) - w p ⨯₃ C p (0, 1)‖)
    ((hC (0, I)).sub (hcr hw (hC (0, 1)))).norm
    (by rw [← h3, ← h2, hC₀, hC₀, hw₀, sub_self, norm_zero]) hδ
  have e4 := hlt (f := fun p => |(C p (0, 1) ⨯₃ C p (0, I)) ⬝ᵥ w p - 1|)
    ((tendsto_finsetSum _ fun i _ => (continuousAt_pi.1 (hcr (hC (0, 1)) (hC (0, I))) i).mul
      (continuousAt_pi.1 hw i)).sub continuousAt_const).abs (by
      rw [← h3, ← h2, hC₀, hC₀, hw₀, dotProduct_comm, triple_product_permutation,
        triple_product_permutation, hva, sub_self, abs_zero]) hδ
  have e5 := hlt (f := fun p => |(frameCoordinateFrame x₀ L e p (w p)).1 - 1|)
    (hT.sub continuousAt_const).abs (by
      rw [hw₀, hL]
      simp [h1]) hδ
  have e6 := hlt (f := fun p => |C p (0, 1) ⬝ᵥ w p|)
    (tendsto_finsetSum _ fun i _ => (continuousAt_pi.1 (hC (0, 1)) i).mul
      (continuousAt_pi.1 hw i)).abs (by rw [← h2, hC₀, hw₀, hav, abs_zero]) hδ
  filter_upwards [hΩ, e1, e2, e3, e4, e5, e6] with p g0 g1 g2 g3 g4 g5 g6
  exact ⟨g0, g5.le, g1.le, g2.le, g6.le, g3.le, g4.le⟩

end SeibergWitten.LargeField
