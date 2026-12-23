/-
Spinors whose vectors are near a moving field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.FieldVacuumExists
import Canon.Lemmas.SeibergWitten.MovingPath.FieldPhase

/-!
# Spinors near the vacuum

If the vectors of a path of spinors are near a moving field, then the spinors are near the vacuum of
this field.

## Main result

* `SeibergWitten.MovingPath.exists_isNearVacuumAt`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn in
omit [CompactSpace Y] in
/-- The part of a spinor across the vacuum of a field, if the vector of the spinor is near the
field. -/
private theorem abs_sub_norm_sq_le {D B : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (hv : IsFieldAt e D l v t y)
    (hB : ‖(z t).2 y‖ ≤ B) :
    let δ := ‖l t y • v t y - spinorVector (direction he u y) ((z t).2 y)‖
    |l t y - ‖(z t).2 y‖ ^ 2| ≤ ‖imQCLM‖ * δ ∧
      ‖betaField he u v z t y‖ ≤ D * ‖imQCLM‖ * B * δ := by
  obtain ⟨hD, hl, -⟩ := hv.length_bounds
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  set c := ‖imQCLM‖
  set φ := (z t).2 y
  set w := spinorVector (direction he u y) φ
  intro δ
  have h3 : ‖imQ (l t y • v t y - w)‖ ≤ c * δ := imQCLM.le_opNorm _
  have h4 : |l t y - ‖φ‖ ^ 2| ≤ c * δ := by
    have e1 : ‖imQ (l t y • v t y)‖ = l t y := by
      rw [← imQCLM_apply, map_smul, norm_smul, imQCLM_apply, norm_imQ hv1, mul_one,
        Real.norm_of_nonneg hl.le]
    rw [← norm_imQ_spinorVector (hn y) φ]
    nth_rw 1 [← e1]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq_of_le ?_ h3)
    rw [← imQCLM_apply, ← imQCLM_apply, ← map_sub, imQCLM_apply]
  refine ⟨h4, ?_⟩
  have h5 : (2 * l t y) • betaField he u v z t y =
      (l t y - ‖φ‖ ^ 2) • φ + imQ (l t y • v t y - w) * φ * imQ (direction he u y) := by
    have e1 : imQ w * φ * imQ (direction he u y) = -(‖φ‖ ^ 2 • φ) := by
      rw [imQ_spinorVector_mul_self, smul_mul_assoc, mul_assoc,
        imQ_mul_self_of_dotProduct_self (hn y), mul_neg_one, smul_neg]
    have e2 : imQ (l t y • v t y - w) = l t y • imQ (v t y) - imQ w := by
      rw [← imQCLM_apply, map_sub, map_smul, imQCLM_apply, imQCLM_apply]
    rw [e2, sub_mul, sub_mul, e1, smul_mul_assoc, smul_mul_assoc, betaField, betaPart]
    module
  have h6 : 2 * l t y * ‖betaField he u v z t y‖ ≤ 2 * (c * δ * B) := by
    rw [← abs_of_pos (by positivity : 0 < 2 * l t y), ← Real.norm_eq_abs, ← norm_smul, h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn y), mul_one, two_mul, Real.norm_eq_abs]
    gcongr
  have h7 : ‖betaField he u v z t y‖ ≤ D * l t y * ‖betaField he u v z t y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hv.one_le
  have h8 : D * (l t y * ‖betaField he u v z t y‖) ≤ D * (c * δ * B) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

include hdir hn in
/-- **Spinors whose vectors are near a field** are near the vacuum. -/
theorem exists_isNearVacuumAt (D B : ℝ) : ∃ S C, 0 ≤ C ∧ ∀ l v z t y, IsFieldAt e D l v t y →
    MonopoleFloer.IsSmoothFamily z → ‖(z t).2 y‖ ≤ B →
    (∀ i, ‖covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y‖ ≤ B) →
      IsNearVacuumAt he u l v S
        (C * ‖l t y • v t y - spinorVector (direction he u y) ((z t).2 y)‖) z t y := by
  obtain ⟨Q, hQ, h1⟩ := exists_norm_unitPath_imQ_le he D
  have hc : 0 ≤ ‖imQCLM‖ := imQCLM.opNorm_nonneg
  refine ⟨(6 + Q) * |B| + 1, |D| * ‖imQCLM‖ * (1 + |B| + |D| * B ^ 2), by positivity,
    fun l v z t y hv hz hB hB' => ?_⟩
  obtain ⟨hD, hl, -⟩ := hv.length_bounds
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hD0 : 0 ≤ D := by linarith
  rw [abs_of_nonneg hB0, abs_of_nonneg hD0]
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have h2 : ‖(z t).2 y‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2 :=
    norm_sq_eq hv1 (hn y)
  obtain ⟨h4, h6⟩ := abs_sub_norm_sq_le (he := he) hn hv hB
  set c := ‖imQCLM‖
  set φ := (z t).2 y
  set δ := ‖l t y • v t y - spinorVector (direction he u y) φ‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hb0 := norm_nonneg (betaField he u v z t y)
  have hbB : ‖betaField he u v z t y‖ ≤ B := by
    refine (abs_le_of_sq_le_sq' ?_ hB0).2
    have := pow_le_pow_left₀ (norm_nonneg φ) hB 2
    linarith [sq_nonneg ‖alphaField he u v z t y‖]
  have h7 (i : Option (Fin 3)) :
      ‖covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y‖ ≤ (1 + Q) * B := by
    have e1 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
    have e2 : IsSmoothFunctionFamily fun t y => imQ (v t y) * (z t).2 y :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (isSmoothFunctionFamily_imQ hv.smooth_direction) e1
    have e3 : IsSmoothFunctionFamily fun t y => imQ (v t y) * (z t).2 y * imQ (direction he u y) :=
      isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) e2
        (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
    have e4 := congrFun (congrFun (covariantPath_const_smul (he := he) (u := u)
      (a := fun t => (z t).1) (1 / 2) i (e1.add e3)) t) y
    rw [covariantPath_add i e1 e3, covariantPath_mul_direction hdir hn i e2,
      covariantPath_mul (isSmoothFunctionFamily_imQ hv.smooth_direction) e1] at e4
    refine (congrArg norm e4).trans_le ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have e5 : ‖(unitPath he i (fun t y => imQ (v t y)) t y * (z t).2 y + imQ (v t y) *
        covariantPath he u (fun t => (z t).1) i (fun t => (z t).2) t y) * imQ (direction he u y)‖ ≤
          Q * B + B := by
      rw [norm_mul, norm_imQ (hn y), mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_imQ hv1, one_mul]
      exact add_le_add (mul_le_mul (h1 l v t y hv i) hB (norm_nonneg _) hQ) (hB' i)
    have e6 : 0 ≤ Q * B := by positivity
    have e7 := (norm_add_le _ _).trans (add_le_add (hB' i) e5)
    linarith
  have h8 (i : Option (Fin 3)) :
      ‖covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y‖ ≤ (2 + Q) * B := by
    have e1 : (fun t => (z t).2) = fun t y => alphaField he u v z t y + betaField he u v z t y :=
      funext fun t => funext fun y => (alphaField_add_betaField t y).symm
    have e2 := hB' i
    rw [e1, covariantPath_add i (isSmoothFunctionFamily_alphaField hdir hv.smooth_direction hz)
      (isSmoothFunctionFamily_betaField hdir hv.smooth_direction hz)] at e2
    linarith [h7 i, norm_le_add_norm_add (covariantPath he u (fun t => (z t).1) i
      (alphaField he u v z) t y) (covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y)]
  have hQB : 0 ≤ Q * B := by positivity
  have hm : D * c * B * δ ≤ D * c * (1 + B + D * B ^ 2) * δ := by
    gcongr
    linarith [(by positivity : 0 ≤ D * B ^ 2)]
  have hm0 : 0 ≤ D * c * B * δ := by positivity
  refine ⟨hz, ?_, ?_, h6.trans (hm.trans (le_mul_of_one_le_left (hm0.trans hm) (by linarith))),
    fun i => (h7 i).trans (by linarith), fun i => ?_, ?_⟩
  · have e1 : 1 - ‖alphaField he u v z t y‖ ^ 2 / l t y =
        (l t y - ‖φ‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2) / l t y := by
      rw [h2]
      field_simp
      ring
    have e2 : ‖betaField he u v z t y‖ ^ 2 ≤ B * (D * c * B * δ) := by
      rw [sq]
      exact mul_le_mul hbB h6 hb0 hB0
    rw [e1, abs_div, abs_of_pos hl, div_le_iff₀ hl]
    calc _ ≤ c * δ + B * (D * c * B * δ) := (abs_add_le _ _).trans
          (add_le_add h4 ((abs_of_nonneg (sq_nonneg _)).trans_le e2))
      _ ≤ D * l t y * (c * δ * (1 + B + D * B ^ 2)) := by
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hv.one_le)
        linarith [(by positivity : 0 ≤ c * δ * B)]
      _ = _ := by ring
  · refine (abs_le_of_sq_le_sq' (b := B) ?_ hB0).2.trans (by linarith)
    have := pow_le_pow_left₀ (norm_nonneg φ) hB 2
    linarith [sq_nonneg ‖betaField he u v z t y‖]
  · exact mul_le_mul ((h8 i).trans (by linarith)) (h6.trans hm) hb0 (by positivity)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => ?_).trans ?_)
    · rw [norm_mul, norm_star, norm_pathUnit, one_mul]
      exact hB' i
    · simp
      linarith

include hn in
omit [CompactSpace Y] in
/-- The product of the part of a spinor along the vacuum of a near field with a given quaternion. -/
theorem exists_abs_inner_alphaField_sub_le (D B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v z t y (X : ℍ[ℝ]),
    IsFieldAt e D l v t y → ‖(z t).2 y‖ ≤ B → 1 ≤ B * ‖(z t).2 y‖ →
      |⟪alphaField he u v z t y * imQ (direction he u y), X⟫ / l t y -
        ⟪(z t).2 y * imQ (direction he u y), X⟫ / ‖(z t).2 y‖ ^ 2| ≤
          C * ‖l t y • v t y - spinorVector (direction he u y) ((z t).2 y)‖ * ‖X‖ := by
  have hc : 0 ≤ ‖imQCLM‖ := imQCLM.opNorm_nonneg
  refine ⟨|D| * ‖imQCLM‖ * |B| * (|D| + 1), by positivity, fun l v z t y X hv hB hB' => ?_⟩
  obtain ⟨hD, hl, -⟩ := hv.length_bounds
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hD0 : 0 ≤ D := by linarith
  rw [abs_of_nonneg hB0, abs_of_nonneg hD0]
  obtain ⟨h4, h6⟩ := abs_sub_norm_sq_le (he := he) hn hv hB
  have h7 : alphaField he u v z t y = (z t).2 y - betaField he u v z t y :=
    eq_sub_of_add_eq (alphaField_add_betaField t y)
  set c := ‖imQCLM‖
  set φ := (z t).2 y
  set δ := ‖l t y • v t y - spinorVector (direction he u y) φ‖
  have hφ : 0 < ‖φ‖ := pos_of_mul_pos_right (one_pos.trans_le hB') hB0
  have e1 : ⟪alphaField he u v z t y * imQ (direction he u y), X⟫ / l t y -
      ⟪φ * imQ (direction he u y), X⟫ / ‖φ‖ ^ 2 =
        ⟪φ * imQ (direction he u y), X⟫ * (‖φ‖ ^ 2 - l t y) / (l t y * ‖φ‖ ^ 2) -
          ⟪betaField he u v z t y * imQ (direction he u y), X⟫ / l t y := by
    rw [h7, sub_mul, inner_sub_left]
    field_simp
    ring
  have e2 : |⟪φ * imQ (direction he u y), X⟫ * (‖φ‖ ^ 2 - l t y) / (l t y * ‖φ‖ ^ 2)| ≤
      D * B * (c * δ * ‖X‖) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < l t y * ‖φ‖ ^ 2), div_le_iff₀ (by positivity),
      abs_mul, abs_sub_comm]
    have e3 : |⟪φ * imQ (direction he u y), X⟫| ≤ ‖φ‖ * ‖X‖ := by
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [norm_mul, norm_imQ (hn y), mul_one]
    calc _ ≤ ‖φ‖ * ‖X‖ * (c * δ) := mul_le_mul e3 h4 (abs_nonneg _) (by positivity)
      _ = 1 * (1 * (c * δ * ‖X‖ * ‖φ‖)) := by ring
      _ ≤ D * l t y * (B * ‖φ‖ * (c * δ * ‖X‖ * ‖φ‖)) := by gcongr; exact hv.one_le
      _ = _ := by ring
  have e4 : |⟪betaField he u v z t y * imQ (direction he u y), X⟫ / l t y| ≤
      D * (D * c * B * δ * ‖X‖) := by
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    have e3 := abs_real_inner_le_norm (betaField he u v z t y * imQ (direction he u y)) X
    rw [norm_mul, norm_imQ (hn y), mul_one] at e3
    calc _ ≤ 1 * (D * c * B * δ * ‖X‖) := by
          rw [one_mul]
          exact e3.trans (by gcongr)
      _ ≤ D * l t y * (D * c * B * δ * ‖X‖) := by gcongr; exact hv.one_le
      _ = _ := by ring
  rw [e1]
  exact (abs_sub _ _).trans ((add_le_add e2 e4).trans_eq (by ring))

/-- The derivative of the vector of a spinor. -/
theorem hasDerivAt_spinorVector {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]} {t : ℝ} (hf : HasDerivAt f f' t)
    (n : Fin 3 → ℝ) (k : Fin 3) : HasDerivAt (fun s => spinorVector n (f s) k)
      (2 * ⟪f t * imQ n, imQ (Pi.single k 1) * f'⟫) t := by
  refine ((hf.const_mul (imQ (Pi.single k 1))).inner ℝ (hf.mul_const (imQ n))).congr_deriv ?_
  rw [inner_imQ_mul_comm, real_inner_comm]
  ring

end SeibergWitten.MovingPath
