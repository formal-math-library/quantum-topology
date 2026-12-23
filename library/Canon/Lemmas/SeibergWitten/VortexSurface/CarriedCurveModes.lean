/-
The modes of the first type of a curve in the frame to which an isometry carries it.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedSections
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallModes

/-!
# Carried modes of the first type

An isometry carries a holomorphic curve with functions on a wide strip to a curve in another frame.
The modes of the first type of this curve are the carried ones, up to a small error.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_pathMean_mode_sub_le`: these modes are near
  each other.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y} {g : ℕ} {X : WideCurve Y g}
  {K κ A r ℓ α β k κ' : ℝ} {p q q' : Fin g → Bool → ℝ} {f : ℂ → ℝ}

/-- **The carried modes of the first type** are nearly the modes of the carried curve. -/
theorem exists_pathMean_mode_sub_le (hT : T.Carries he u he' u')
    (hX : X.IsWide he u K κ A r ℓ α β k p q q')
    (hX' : (T.curve X).IsWide he' u' K κ A r ℓ α β k p q q') (hf : IsProfile κ' f) (hκ : 0 < κ') :
    ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      pathMean e' (fun t y => (T.curve X).mode he' u' κ' f ρ a t y -
        T.pair (X.mode he u κ' f ρ a) t y) ≤ C / ρ * √(∫ z, ‖a z‖ ^ 2) := by
  have hS := hX'.isCurveSetting
  have hn1 (y : Y) := dotProduct_direction_self he' u' (hS.field_ne_zero y)
  obtain ⟨C₁, h1⟩ := hS.exists_norm_sub_retraction_le hX'.isTransverseSection
    (hasBoundedDerivs_const he' hT.contMDiff_turn)
  obtain ⟨C₂, hC₂, h2⟩ := hT.exists_norm_normalVector_sub_le
  obtain ⟨M, hM⟩ := hS.isNormalSection.exists_fieldBounds
    (contMDiff_direction he' u' hS.contMDiff_field hS.field_ne_zero) hn1 hS.contMDiff
    hS.exists_norm_pathDerivs_le
  have hM0 := hM.one_le
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s = (√(∫ z : ℂ, ‖modeValue κ' f 1 ‖z‖ 1 1‖ ^ 2))⁻¹ ∧ 0 ≤ s :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C, hC, h3⟩ := hX'.exists_pathMean_modeValue_le hf hκ (s * (4 * M * |C₁| + C₂))
  refine ⟨C, hC, fun ρ a hρ ha => h3 ρ a hρ ha _ (.inl rfl) _ fun t y => ?_⟩
  -- the normal field of the curve
  obtain ⟨W, hW⟩ : ∃ W, W =
    spread X.σ X.d X.foot (fun t y => X.L (t, y) (a (X.π (t, y)))) t (T.map y) := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = T.turn ((T.curve X).foot (t, y)).2 W := ⟨_, rfl⟩
  have e1 : ‖(T.curve X).σ t y‖ = ‖X.σ t (T.map y)‖ := hT.norm_turn y _
  have e2 : spread (T.curve X).σ (T.curve X).d (T.curve X).foot (fun t y =>
      (T.curve X).L (t, y) (a ((T.curve X).π (t, y)))) t y = W' := by
    have h4 : T.point ((T.curve X).foot (t, y)) = X.foot (t, T.map y) :=
      Prod.ext rfl (T.map.apply_symm_apply _)
    rw [hW', hW, spread, spread, map_smul, tubeCutoff, e1, ← h4]
    rfl
  have h4 : ‖W' - T.turn y W‖ ≤ |C₁| * ‖(T.curve X).σ t y‖ * ‖W‖ := by
    rcases lt_or_ge ‖(T.curve X).σ t y‖ X.d with h5 | h5
    · rw [norm_sub_rev, hW']
      exact (T.turn y - T.turn _).le_of_opNorm_le ((h1 t y h5).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) (norm_nonneg _))) W
    · have h6 : 0 < X.d := hS.isRetraction.pos
      rw [hW', hW, spread, tubeCutoff_eq_zero h6 (by linarith), zero_smul]
      simp
  -- its part in the line bundle
  obtain ⟨η, hη⟩ : ∃ η, η = alphaPart (X.v t (T.map y)) (direction he u (T.map y)) W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = alphaMap ((T.curve X).v t y) (direction he' u' y) := ⟨_, rfl⟩
  have hP1 (w : ℍ[ℝ]) : ‖P w‖ ≤ ‖w‖ := by
    rw [hP]
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (norm_sq_eq (hS.dotProduct_self t y) (hn1 y)).symm) (norm_nonneg _)
  have h5 : T.turn y η = P (T.turn y W) := by
    rw [hη, alphaPart, map_smul, map_sub, hT.turn_mul_direction, hT.turn_mul, rotQ_imQ, hP]
    rfl
  have h6 : ‖P W' - T.turn y η‖ ≤ |C₁| * ‖(T.curve X).σ t y‖ * ‖W‖ := by
    rw [h5, ← map_sub]
    exact (hP1 _).trans h4
  have h7 : ‖η‖ ≤ ‖W‖ := by
    rw [← hT.norm_turn y, h5, ← hT.norm_turn y W]
    exact hP1 _
  -- the modes
  obtain ⟨N, hN⟩ : ∃ N, N = normalVector e X.σ t (T.map y) η := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = normalVector e' (T.curve X).σ t y (P W') := ⟨_, rfl⟩
  have h8 : ‖N' - rotQ (T.matrix y) N‖ ≤ (4 * M * |C₁| + C₂) * ‖(T.curve X).σ t y‖ * ‖W‖ := by
    have h9 : N' = normalVector e' (T.curve X).σ t y (P W' - T.turn y η) +
        normalVector e' (T.spinor X.σ) t y (T.turn y η) :=
      hN'.trans ((congrArg _ (sub_add_cancel _ _).symm).trans (normalVector_add _ _))
    rw [h9, add_sub_assoc, hN]
    refine (norm_add_le _ _).trans ((add_le_add ((hM.norm_normalVector_le t y _).trans
      (mul_le_mul_of_nonneg_left h6 (by positivity))) ((h2 hX.isTransverseSection.contMDiff t y
        η).trans (mul_le_mul_of_nonneg_left h7 (by positivity)))).trans_eq ?_)
    rw [e1]
    ring
  have h9 : (T.curve X).mode he' u' κ' f ρ a t y = s • modeValue κ' f ρ ‖(T.curve X).σ t y‖
      (star N' * imQ ((T.curve X).v t y)) (P W') := by
    rw [hN', hP, ← e2, hs]
    rfl
  have h10 : T.pair (X.mode he u κ' f ρ a) t y = s • modeValue κ' f ρ ‖(T.curve X).σ t y‖
      (star (rotQ (T.matrix y) N) * imQ ((T.curve X).v t y)) (T.turn y η) := by
    have h11 : X.mode he u κ' f ρ a t (T.map y) = s • modeValue κ' f ρ ‖(T.curve X).σ t y‖
        (star N * imQ (X.v t (T.map y))) η := by
      rw [hN, hη, hW, hs, e1]
      rfl
    rw [FrameTurn.pair, h11, ← rotQ_star]
    refine pair_ext ?_ ?_
    · simp only [modeValue, WithLp.smul_fst, WithLp.toLp_fst, rotQ_smul,
        rotQ_mul (hT.mul_transpose y) (hT.det_eq_one y), rotQ_imQ]
      rfl
    · simp only [modeValue, WithLp.smul_snd, WithLp.toLp_snd, map_smul]
  rw [e2, hW', hT.norm_turn]
  refine ⟨_, _, by rw [h9, h10, ← modeValue_smul, ← modeValue_smul, modeValue_sub, ← smul_sub,
    ← smul_sub, ← sub_mul, ← star_sub], ?_⟩
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, ← mul_max_of_nonneg _ _ hs0, mul_assoc s,
    mul_assoc s, norm_mul, norm_star, norm_imQ (hS.dotProduct_self t y), mul_one]
  refine mul_le_mul_of_nonneg_left (max_le h8 (h6.trans ?_)) hs0
  gcongr
  linarith [mul_le_mul_of_nonneg_right hM0 (abs_nonneg C₁), abs_nonneg C₁]

end SeibergWitten.VortexSurface.FrameTurn.Carries
