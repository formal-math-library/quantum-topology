/-
The modes of the second type of a curve in the frame to which an isometry carries it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallModes

/-!
# Carried modes of the second type

An isometry carries a holomorphic curve with functions on a wide strip to a curve in another frame.
The modes of the second type of this curve are the carried ones, up to a small error.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_pathMean_comode_sub_le`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Traces do not depend on the frame. -/
private theorem sum_unit_mul_rotQ (A : Matrix (Fin 3) (Fin 3) ℝ) (G : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :
    ∑ k, unit k * G (rotQ Aᵀ (unit k)) = ∑ k, rotQ A (unit k) * G (unit k) := by
  have h1 (x y : ℍ[ℝ]) : ⟪x, rotQ Aᵀ y⟫ = ⟪y, rotQ A x⟫ := by
    have h2 (x y : ℍ[ℝ]) : ⟪x, y⟫ = x.re * y.re + imVec x ⬝ᵥ imVec y := by
      simp [Quaternion.inner_def, imVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [h2, h2, imVec_rotQ, imVec_rotQ, rotQ_re, rotQ_re, mul_comm, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, dotProduct_comm]
  have h2 (k : Fin 4) : unit k * G (rotQ Aᵀ (unit k)) =
      ∑ j, (⟪unit k, rotQ A (unit j)⟫ • unit k) * G (unit j) := by
    conv_lhs => rw [← sum_inner_unit_smul (rotQ Aᵀ (unit k)), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h1, mul_smul_comm, smul_mul_assoc]
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sum_inner_unit_smul]

/-- A bound for the one-forms of modes of the second type. -/
private theorem norm_sum_im_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {D : Fin 4 → ℍ[ℝ]} {M : Fin 4 → ℝ}
    (h : ∀ k, ‖D k‖ ≤ M k) (w : ℍ[ℝ]) :
    ‖-(1 / 2 : ℝ) • (∑ k, unit k * w * imQ n * star (D k)).im‖ ≤ (∑ k, M k) * ‖w‖ := by
  have h1 : ‖∑ k, unit k * w * imQ n * star (D k)‖ ≤ (∑ k, M k) * ‖w‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_unit, one_mul, norm_imQ hn, mul_one, norm_star, mul_comm]
    exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg w)
  have h2 := (norm_im_le _).trans h1
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos one_half_pos]
  linarith [norm_nonneg (∑ k, unit k * w * imQ n * star (D k)).im]

namespace FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {T : FrameTurn Y}

omit [CompactSpace Y] in
/-- The product of a spinor and the conjugate of another one is rotated. -/
theorem turn_mul_star_turn (hT : T.Carries he u he' u') (y : Y) (p q : ℍ[ℝ]) :
    T.turn y p * star (T.turn y q) = rotQ (T.matrix y) (p * star q) := by
  have h1 : T.unit y * star (T.unit y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hT.norm_unit, mul_one,
      Quaternion.coe_one]
  show rotQ _ p * T.unit y * star (rotQ _ q * T.unit y) = _
  rw [star_mul, mul_assoc, ← mul_assoc (T.unit y), h1, one_mul, ← rotQ_star,
    ← rotQ_mul (hT.mul_transpose y) (hT.det_eq_one y)]

/-- The one-form of a carried spinor is nearly the carried one-form. -/
private theorem exists_norm_comodeForm_sub_le (hT : T.Carries he u he' u')
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hn1 : ∀ y, direction he' u' y ⬝ᵥ direction he' u' y = 1) : ∃ C, 0 ≤ C ∧ ∀ t y w,
      ‖comodeForm e' (direction he' u' y) (T.spinor σ) t y (T.turn y w) -
          rotQ (T.matrix y) (comodeForm e (direction he u (T.map y)) σ t (T.map y) w)‖ ≤
        C * ‖σ t (T.map y)‖ * ‖w‖ := by
  choose M hM using fun k : Fin 4 =>
    (hasBoundedDerivs_const he' hT.contMDiff_turn).exists_norm_le [k]
  refine ⟨∑ k, |M k|, by positivity, fun t y w => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ], ∀ h, D h = pathDeriv e σ t (T.map y) h :=
    ⟨(isLinearMap_pathDeriv σ t (T.map y)).mk' _, fun _ => rfl⟩
  have h1 (k : Fin 4) : VortexSurface.unit k * T.turn y w * imQ (direction he' u' y) *
      star (pathDeriv e' (T.spinor σ) t y (VortexSurface.unit k)) =
      VortexSurface.unit k * rotQ (T.matrix y) (w * imQ (direction he u (T.map y)) *
        star (D (rotQ (T.matrix y)ᵀ (VortexSurface.unit k)))) + VortexSurface.unit k * T.turn y w *
          imQ (direction he' u' y) * star (pathDeriv e' (fun _ => T.turn) t y
            (VortexSurface.unit k) (σ t (T.map y))) := by
    rw [hT.pathDeriv_spinor (hσ.mdifferentiableAt (by simp)), star_add, mul_add, ← hD,
      mul_assoc (VortexSurface.unit k), ← hT.turn_mul_direction, mul_assoc (VortexSurface.unit k),
      hT.turn_mul_star_turn, mul_assoc (VortexSurface.unit k) (T.turn y _)]
  have h2 : rotQ (T.matrix y) (comodeForm e (direction he u (T.map y)) σ t (T.map y) w) =
      -(1 / 2 : ℝ) • (∑ k, VortexSurface.unit k * rotQ (T.matrix y)
        (w * imQ (direction he u (T.map y)) *
          star (D (rotQ (T.matrix y)ᵀ (VortexSurface.unit k))))).im := by
    let G : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
      { toFun := fun h => rotQ (T.matrix y) (w * imQ (direction he u (T.map y)) * star (D h))
        map_add' := fun h h' => by rw [map_add, star_add, mul_add, rotQ_add]
        map_smul' := fun c h => by
          rw [map_smul, Quaternion.star_smul, mul_smul_comm, rotQ_smul, RingHom.id_apply] }
    have h3 (q : ℍ[ℝ]) : rotQ (T.matrix y) q.im = (rotQ (T.matrix y) q).im :=
      ext_re_imVec rfl rfl
    rw [comodeForm, rotQ_smul, h3, rotQ_sum]
    refine congrArg (fun q : ℍ[ℝ] => -(1 / 2 : ℝ) • q.im) (Eq.trans ?_
      (sum_unit_mul_rotQ (T.matrix y) G).symm)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc (VortexSurface.unit k), mul_assoc (VortexSurface.unit k),
      rotQ_mul (hT.mul_transpose y) (hT.det_eq_one y), ← hD]
    rfl
  rw [h2, comodeForm, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib,
    Quaternion.im_add, smul_add, add_sub_cancel_left]
  refine (norm_sum_im_le (hn1 y) (fun k => ContinuousLinearMap.le_of_opNorm_le _
    ((hM k t y).trans (le_abs_self _)) (σ t (T.map y))) _).trans_eq ?_
  rw [hT.norm_turn, ← Finset.sum_mul]

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ} {X : WideCurve Y g}
  {K κ A r ℓ α β k κ' : ℝ} {p q q' : Fin g → Bool → ℝ} {f : ℂ → ℝ}

/-- **The carried modes of the second type** are nearly the modes of the carried curve. -/
theorem exists_pathMean_comode_sub_le (hT : T.Carries he u he' u')
    (hX : X.IsWide he u K κ A r ℓ α β k p q q')
    (hX' : (T.curve X).IsWide he' u' K κ A r ℓ α β k p q q') (hf : IsProfile κ' f) (hκ : 0 < κ') :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      pathMean e' (fun t y => (T.curve X).comode he' u' κ' f ρ a t y -
        T.pair (X.comode he u κ' f ρ a) t y) ≤ C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  have hS := hX'.isCurveSetting
  have hn1 (y : Y) := dotProduct_direction_self he' u' (hS.field_ne_zero y)
  obtain ⟨C₁, h1⟩ := hS.exists_norm_sub_retraction_le hX'.isTransverseSection
    (hasBoundedDerivs_const he' hT.contMDiff_turn)
  obtain ⟨C₂, hC₂, h2⟩ := hT.exists_norm_comodeForm_sub_le hX.isTransverseSection.contMDiff hn1
  obtain ⟨C₃, hC₃, h3⟩ : ∃ C, 0 ≤ C ∧ ∀ t y w,
      ‖comodeForm e' (direction he' u' y) (T.spinor X.σ) t y w‖ ≤ C * ‖w‖ := by
    choose M hM using fun k : Fin 4 => hS.isNormalSection.exists_norm_le [k]
    exact ⟨∑ k, |M k|, by positivity, fun t y =>
      norm_sum_im_le (hn1 y) fun k => (hM k t y).1.trans (le_abs_self _)⟩
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s = (√(∫ z : ℂ, ‖modeValue κ' f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ ∧ 0 ≤ s :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C, hC, h4⟩ := hX'.exists_pathMean_modeValue_le hf hκ (s * (C₂ + C₃ * |C₁| + |C₁|))
  refine ⟨C, hC, fun ρ a hρ ha => h4 ρ a hρ ha _ (.inr rfl) _ fun t y => ?_⟩
  obtain ⟨W, hW⟩ : ∃ W, W =
    spread X.σ X.d X.foot (fun t y => X.L' (t, y) (a (X.π (t, y)))) t (T.map y) := ⟨_, rfl⟩
  have e1 : ‖(T.curve X).σ t y‖ = ‖X.σ t (T.map y)‖ := hT.norm_turn y _
  have e2 : spread (T.curve X).σ (T.curve X).d (T.curve X).foot (fun t y =>
      (T.curve X).L' (t, y) (a ((T.curve X).π (t, y)))) t y =
        T.turn ((T.curve X).foot (t, y)).2 W := by
    have h5 : T.point ((T.curve X).foot (t, y)) = X.foot (t, T.map y) :=
      Prod.ext rfl (T.map.apply_symm_apply _)
    rw [hW, spread, spread, map_smul, tubeCutoff, e1, ← h5]
    rfl
  have h5 (r : ℝ) (q w : ℍ[ℝ]) : (.toLp 2 (rotQ (T.matrix y) (modeValue κ' f ρ r q w).fst,
      T.turn y (modeValue κ' f ρ r q w).snd) : SpinorPair) =
        modeValue κ' f ρ r (rotQ (T.matrix y) q) (T.turn y w) := by
    refine pair_ext ?_ ?_
    · simp only [modeValue, WithLp.smul_fst, WithLp.toLp_fst, rotQ_smul]
    · simp only [modeValue, WithLp.smul_snd, WithLp.toLp_snd, map_smul]
  have h6 : (T.curve X).comode he' u' κ' f ρ a t y = s • modeValue κ' f ρ ‖(T.curve X).σ t y‖
      (comodeForm e' (direction he' u' y) (T.spinor X.σ) t y
        (T.turn ((T.curve X).foot (t, y)).2 W)) (T.turn ((T.curve X).foot (t, y)).2 W) := by
    rw [← e2, hs]
    rfl
  have h7 : X.comode he u κ' f ρ a t (T.map y) = s • modeValue κ' f ρ ‖(T.curve X).σ t y‖
      (comodeForm e (direction he u (T.map y)) X.σ t (T.map y) W) W := by
    rw [hW, hs, e1]
    rfl
  rw [e2, hT.norm_turn]
  refine ⟨_, _, by rw [h6, FrameTurn.pair, h7, ← modeValue_smul, ← modeValue_smul, h5,
    modeValue_sub, rotQ_smul, map_smul, ← smul_sub, ← smul_sub], ?_⟩
  have h8 : ‖T.turn ((T.curve X).foot (t, y)).2 W - T.turn y W‖ ≤
      |C₁| * ‖(T.curve X).σ t y‖ * ‖W‖ := by
    rcases lt_or_ge ‖(T.curve X).σ t y‖ X.d with h9 | h9
    · rw [norm_sub_rev]
      exact (T.turn y - T.turn _).le_of_opNorm_le ((h1 t y h9).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _))) W
    · have h10 : 0 < X.d := hS.isRetraction.pos
      rw [hW, spread, tubeCutoff_eq_zero h10 (by linarith), zero_smul]
      simp
  have h9 := (h3 t y _).trans (mul_le_mul_of_nonneg_left h8 hC₃)
  have h10 := h2 t y W
  rw [(isLinearMap_comodeForm _ _ _).map_sub] at h9
  rw [← e1] at h10
  have h11 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h9 h10)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, ← mul_max_of_nonneg _ _ hs0, mul_assoc s,
    mul_assoc s]
  refine mul_le_mul_of_nonneg_left (max_le (h11.trans ?_) (h8.trans ?_)) hs0
  · rw [← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul, add_comm _ C₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (abs_nonneg C₁)) (norm_nonneg _)) (norm_nonneg W)
  · gcongr
    exact le_add_of_nonneg_left (by positivity)

end FrameTurn.Carries

end SeibergWitten.VortexSurface
