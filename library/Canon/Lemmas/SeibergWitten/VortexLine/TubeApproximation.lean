/-
Fields near the vortices along closed orbits in linear tubes.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Decay
import Canon.Lemmas.SeibergWitten.VortexLine.PairNorm
import Canon.Lemmas.SeibergWitten.VortexLine.SmallFamily
import Canon.Lemmas.SeibergWitten.VortexLine.SmallFields
import Canon.Lemmas.SeibergWitten.VortexLine.TruncatedSolution
import Canon.Lemmas.SeibergWitten.VortexLine.TubeGradient

/-!
# Fields near vortices in tubes

A pair of a connection and a spinor that is in a linear tube the vortex along the orbit with the
terms of a formal solution, and off the orbit the vacuum, nearly solves the Seiberg-Witten
equations. We prove the bounds which it satisfies.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_norm_gradient_le`: the equations.
* `SeibergWitten.VortexLine.LinearTube.exists_norm_sub_le`: the field near the orbit.
* `SeibergWitten.VortexLine.LinearTube.exists_norm_vacuum_le`: the field off the orbit.
* `SeibergWitten.VortexLine.LinearTube.exists_le_norm`: the size of the field.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

theorem HasDecay.exists_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ × ℂ → E} (h : HasDecay u) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖u p‖ ≤ C := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg 0
  refine ⟨C, hC0, fun p => ?_⟩
  have h1 := hC p
  rw [norm_iteratedFDeriv_zero] at h1
  refine h1.trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 ?_))
  have := norm_nonneg p.2
  nlinarith

/-- The terms of a truncated series after the first one. -/
theorem exists_norm_sum_sub_le {x : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hx : ∀ k, IsDecaying (x k)) (hx0 : x 0 = 0) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ t z,
      ‖∑ k ∈ Finset.range (n + 2), ρ⁻¹ ^ k • x k t z - ρ⁻¹ • x 1 t z‖ ≤ C * ρ⁻¹ ^ 2 := by
  choose C hC0 hC using fun k => (isDecaying_iff.1 (hx k)).exists_norm_le
  refine ⟨∑ k ∈ Finset.range n, C (k + 2), Finset.sum_nonneg fun k _ => hC0 _,
    fun ρ hρ t z => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hx0, zero_add, pow_one]
  simp only [Pi.zero_apply, smul_zero, add_zero, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul (hC (k + 2) (t, z)) (pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hρ) (by lia)) (by positivity) (hC0 _)

theorem IsSmallFamily.exists_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ × ℂ → E} (h : IsSmallFamily f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ p,
      ‖f ρ p‖ ≤ C * ρ⁻¹ := by
  obtain ⟨-, c, C, hc, hC, h⟩ := h
  refine ⟨C, hC, fun ρ hρ p => (h ρ hρ p).1.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)) hC)⟩
  have := norm_nonneg p.2
  nlinarith

section Plane

variable {κ ρ t : ℝ} {q α : ℂ → ℂ} {ν : ℝ → ℝ} {μ : ℝ → ℂ} {z : ℂ}
  {x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The equations depend on the germs of the fields. -/
theorem line_congr (hx : ∀ s, x s =ᶠ[𝓝 z] x' s) (hy : ∀ s, y s =ᶠ[𝓝 z] y' s) :
    lineFirst κ q α ρ ν μ x y t z = lineFirst κ q α ρ ν μ x' y' t z ∧
      lineSecond κ q α ρ ν μ x y t z = lineSecond κ q α ρ ν μ x' y' t z := by
  have h1 : (fun s => x s z) = fun s => x' s z := funext fun s => (hx s).eq_of_nhds
  have h2 : (fun s => y s z) = fun s => y' s z := funext fun s => (hy s).eq_of_nhds
  have h3 (i : Fin 2) : fderiv ℝ (fun w => x t w i) z = fderiv ℝ (fun w => x' t w i) z :=
    ((hx t).fun_comp fun v => v i).fderiv_eq
  have h4 (i : Fin 2) : fderiv ℝ (fun w => y t w i) z = fderiv ℝ (fun w => y' t w i) z :=
    ((hy t).fun_comp fun v => v i).fderiv_eq
  simp only [lineFirst, lineSecond, transport, cotransport, along, del, dbar, wirtinger,
    wirtingerBar, linearised, adjointLinearised, h1, h2, h3, h4, (hx t).eq_of_nhds,
    (hy t).eq_of_nhds, and_self]

/-- The variation of a vortex under translations decays. -/
theorem exists_norm_translationMode_le (h : IsVortex κ q α) (hκ : 0 < κ) : ∃ c C : ℝ, 0 < c ∧
    0 ≤ C ∧ ∀ z, ‖translationMode κ q α z‖ ≤ C * Real.exp (-c * ‖z‖) := by
  obtain ⟨c, hc, ⟨C₁, h1⟩, h2⟩ := h.exists_decay hκ
  obtain ⟨C₂, h2⟩ := h2 0
  refine ⟨c, |C₁| + √(κ / 2) * |C₂|, hc, by positivity, fun z => ?_⟩
  have h3 := (h1 z).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le)
  have h4 := (h2 z).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.exp_pos _).le)
  rw [norm_iteratedFDeriv_zero] at h4
  have h5 : translationMode κ q α z = EuclideanSpace.single 0 (I * √(κ / 2) * (1 - ‖α z‖ ^ 2)) +
      EuclideanSpace.single 1 (del q α z / 2) := by
    ext i
    fin_cases i <;> simp [translationMode]
  have h6 : ‖(1 - (‖α z‖ : ℂ) ^ 2)‖ = ‖1 - ‖α z‖ ^ 2‖ := by
    rw [← norm_real]
    push_cast
    rfl
  rw [h5]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single, norm_mul, norm_mul, norm_I, one_mul,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h6, norm_div, Complex.norm_ofNat]
  have h7 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (κ / 2))
  have h8 := norm_nonneg (del q α z)
  linarith

end Plane

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {κ : ℝ} {q α : ℂ → ℂ} {m : ℕ}
  {x y : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {X Z : ℝ → ℝ × ℂ → EuclideanSpace ℂ (Fin 2)}

theorem dropMultiplier_vortexSection (κ : ℝ) (q α : ℂ → ℂ) (ρ ν : ℝ) (μ z : ℂ) :
    dropMultiplier (vortexSection κ q α ρ ν μ z) = vortexSection κ q α ρ ν μ z :=
  dropMultiplier_pairValue (by simp)

/-- Near the orbit the field is the vortex with its correction. -/
theorem LinearTube.exists_norm_sub_le {l : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hxy : IsFormalSolution κ q α l ν μ x y) (hy : ∀ t z, (y 1 t z 0).re = 0) (n : ℕ)
    (hXZ : ∀ ρ, 0 < ρ → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ ρ * (T.radius / 3) →
      X ρ p = ∑ k ∈ Finset.range (n + 2), ρ⁻¹ ^ k • x k p.1 p.2 ∧
        Z ρ p = ∑ k ∈ Finset.range (n + 2), ρ⁻¹ ^ k • y k p.1 p.2) :
    ∃ C, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ w : Extended Y,
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection w (T p) =
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
          (ρ * √(2 * κ)) • pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2))) →
      ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 3 → ‖extendedSection (0, w.2) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
          √(2 * κ) • pairValue 0 (y 1 p.1 (ρ * p.2))‖ * ρ ≤ C := by
  obtain ⟨C, hC, h1⟩ := exists_norm_sum_sub_le (fun k => (hxy.isDecaying k).1) hxy.first_zero n
  obtain ⟨C', hC', h2⟩ := exists_norm_sum_sub_le (fun k => (hxy.isDecaying k).2) hxy.second_zero n
  refine ⟨√(2 * κ) * (C + C'), by positivity, fun ρ hρ w hw p hp => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hr := T.radius_pos
  have h3 := h1 ρ hρ p.1 (ρ * p.2)
  have h4 := h2 ρ hρ p.1 (ρ * p.2)
  obtain ⟨h5, h6⟩ := hXZ ρ hρ0 (p.1, ρ * p.2) (by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    exact mul_le_mul_of_nonneg_left hp.le hρ0.le)
  simp only [hxy.first_one, Pi.zero_apply, smul_zero, sub_zero] at h3
  simp only at h5 h6
  rw [← h5] at h3
  rw [← h6] at h4
  have h7 : extendedSection (0, w.2) (T p) -
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (y 1 p.1 (ρ * p.2)) = dropMultiplier ((ρ * √(2 * κ)) •
          pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2) - ρ⁻¹ • y 1 p.1 (ρ * p.2))) := by
    have h8 : pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2) - ρ⁻¹ • y 1 p.1 (ρ * p.2)) =
        pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2)) -
          ρ⁻¹ • pairValue 0 (y 1 p.1 (ρ * p.2)) := by
      rw [← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← map_smul,
        ← map_sub]
      simp
    rw [extendedSection_snd, hw p (by linarith), map_add, dropMultiplier_vortexSection,
      add_sub_cancel_left, h8, smul_sub, map_sub, smul_smul, map_smul _ (ρ * √(2 * κ) * ρ⁻¹),
      dropMultiplier_pairValue (hy _ _)]
    congr 2
    field_simp
  rw [h7]
  have h8 := (norm_dropMultiplier_le ((ρ * √(2 * κ)) •
    pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2) - ρ⁻¹ • y 1 p.1 (ρ * p.2))))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h8
  have h9 := h8.trans (mul_le_mul_of_nonneg_left ((norm_pairValue_le_add _ _).trans
    (add_le_add h3 h4)) (by positivity))
  refine (mul_le_mul_of_nonneg_right h9 hρ0.le).trans_eq ?_
  field_simp

/-- Off the orbit the field is near the vacuum. -/
theorem LinearTube.exists_norm_vacuum_le {f g : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)}
    (hf : HasDecay f) (hg : HasDecay g) (hX : IsSmallFamily X) (hZ : IsSmallFamily Z)
    {x : MonopoleFloer.Field Y} {d : ℝ} (hd : 0 < d)
    (hx : ∀ ρ, 0 < ρ → ∀ p : ℝ × ℂ, 1 ≤ ρ * ‖p.2‖ → ‖p.2‖ < T.radius →
      extendedSection (0, (x.1, (ρ * √(2 * κ)) • x.2)) (T p) =
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
          (ρ * √(2 * κ)) • pairValue (f (p.1, ρ * p.2)) (ρ⁻¹ • g (p.1, ρ * p.2))) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w : Extended Y,
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection w (T p) =
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
          (ρ * √(2 * κ)) • pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2))) →
      ∀ p : ℝ × ℂ, d ≤ ‖p.2‖ → ‖p.2‖ < T.radius → ‖w.2.1 (T p) - x.1 (T p)‖ ≤ C ∧
        ‖w.2.2 (T p) - (ρ * √(2 * κ)) • x.2 (T p)‖ ≤ C := by
  obtain ⟨C₁, hC₁, h1⟩ := hX.exists_norm_le
  obtain ⟨C₂, hC₂, h2⟩ := hZ.exists_norm_le
  obtain ⟨C₃, hC₃, h3⟩ := hg.exists_norm_le
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨C₄, hC₄, h4⟩ := hf.exists_nonneg 0
  obtain ⟨C₅, hC₅, h5⟩ := exists_mul_exp_le hc hd 1
  set K := √(2 * κ) * (C₁ + C₂ + C₃ + C₄ * C₅) with hK
  refine ⟨2 * K, max 1 d⁻¹, by positivity, fun ρ hρ w hw p hpd hp => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hρd : 1 ≤ ρ * ‖p.2‖ := by
    have h6 := mul_le_mul ((le_max_right _ _).trans hρ) hpd hd.le hρ0.le
    rwa [inv_mul_cancel₀ hd.ne'] at h6
  have hnorm : ‖(ρ * p.2 : ℂ)‖ = ρ * ‖p.2‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
  set v : Extended Y := (0, (x.1, (ρ * √(2 * κ)) • x.2)) with hv
  have h6 : extendedSection (0, (w - v).2) (T p) = dropMultiplier ((ρ * √(2 * κ)) •
      pairValue (X ρ (p.1, ρ * p.2) - f (p.1, ρ * p.2))
        (Z ρ (p.1, ρ * p.2) - ρ⁻¹ • g (p.1, ρ * p.2))) := by
    rw [extendedSection_snd, map_sub, Pi.sub_apply, hw p hp, hx ρ hρ0 p hρd hp,
      add_sub_add_left_eq_sub, ← smul_sub]
    congr 2
    exact (map_sub pairEquiv (_, _) (_, _)).symm
  have h7 : ‖extendedSection (0, (w - v).2) (T p)‖ ≤ K := by
    rw [h6]
    refine (norm_dropMultiplier_le _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h8 := h4 (p.1, ρ * p.2)
    rw [norm_iteratedFDeriv_zero] at h8
    have h9 := h5 ρ hρ1 ‖(ρ * p.2 : ℂ)‖ (by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hpd hρ0.le)
    have h10 : ‖f (p.1, ρ * p.2)‖ ≤ C₄ * (C₅ * ρ⁻¹) := by
      refine h8.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (h9.trans_eq (by rw [pow_one]))) hC₄)
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [norm_nonneg (ρ * p.2 : ℂ)])
    have h11 : ‖ρ⁻¹ • g (p.1, ρ * p.2)‖ ≤ C₃ * ρ⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (h3 _) (by positivity)
    have h12 := norm_pairValue_le_add (X ρ (p.1, ρ * p.2) - f (p.1, ρ * p.2))
        (Z ρ (p.1, ρ * p.2) - ρ⁻¹ • g (p.1, ρ * p.2))
    have h13 := norm_sub_le (X ρ (p.1, ρ * p.2)) (f (p.1, ρ * p.2))
    have h14 := norm_sub_le (Z ρ (p.1, ρ * p.2)) (ρ⁻¹ • g (p.1, ρ * p.2))
    have h15 := h1 ρ hρ1 (p.1, ρ * p.2)
    have h16 := h2 ρ hρ1 (p.1, ρ * p.2)
    have h17 : ‖pairValue (X ρ (p.1, ρ * p.2) - f (p.1, ρ * p.2))
        (Z ρ (p.1, ρ * p.2) - ρ⁻¹ • g (p.1, ρ * p.2))‖ ≤ (C₁ + C₂ + C₃ + C₄ * C₅) * ρ⁻¹ := by
      linarith
    refine (mul_le_mul_of_nonneg_left h17 (by positivity)).trans_eq ?_
    rw [hK]
    field_simp
  obtain ⟨h8, h9⟩ := norm_le_extendedSection (0, (w - v).2) (T p)
  have h10 : ‖(extendedSection (0, (w - v).2) (T p)).fst‖ ≤
      ‖extendedSection (0, (w - v).2) (T p)‖ := WithLp.norm_fst_le _ _
  have h11 : ‖(extendedSection (0, (w - v).2) (T p)).snd‖ ≤
      ‖extendedSection (0, (w - v).2) (T p)‖ := WithLp.norm_snd_le _ _
  have hK0 : 0 ≤ K := by positivity
  constructor
  · exact h8.trans (by linarith)
  · exact h9.trans_le (by linarith)

/-- The sizes of the spinor, the connection and the derivatives at distance `R / ρ` of the orbit. -/
theorem LinearTube.exists_le_norm (h : IsFramed κ m q α) (hκ : 0 < κ) (hX : IsSmallFamily X)
    (hZ : IsSmallFamily Z) : ∃ C, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ → ∀ w : Extended Y, IsSmoothExtended w →
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection w (T p) =
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
          (ρ * √(2 * κ)) • pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2))) →
      ∀ R, 0 < R → ∀ p : ℝ × ℂ, R ≤ ρ * ‖p.2‖ → ‖p.2‖ < T.radius →
        ρ * √(2 * κ) * (1 - C / R - C / ρ) ≤ ‖w.2.2 (T p)‖ ∧ ‖w.2.1 (T p)‖ ≤ C * (1 + ρ / R) ∧
          ∀ k, ‖frameDeriv e k w.2.2 (T p)‖ ≤ C * ρ * (1 + ρ / R) := by
  obtain ⟨B, hB⟩ := T.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := h.exists_norm_mul_le
  obtain ⟨c, C₃, hc, hC₃, h3⟩ := hX.exists_common hZ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hC₁0 : 0 ≤ C₁ := (by positivity : 0 ≤ ‖q 0‖ * ‖(0 : ℂ)‖).trans (hC₁ 0).1
  have hr := T.radius_pos
  set s := √(2 * κ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set F := 1 + 2 * B * T.radius with hF
  have hF0 : 0 ≤ F := by positivity
  set C := C₁ + 2 * C₃ + 2 * (F * C₁) + (B + 4 * (s * C₃)) + s * (F * C₁) +
    4 * (s * (C₃ * F)) with hC
  refine ⟨C, by positivity, fun ρ hρ w hw hwT R hR p hpR hp => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hnorm : ‖(ρ * p.2 : ℂ)‖ = ρ * ‖p.2‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
  obtain ⟨h4, h5, h6⟩ := hC₁ (ρ * p.2)
  rw [hnorm] at h4 h5 h6
  have hdiv {a : ℝ} (ha : a * (ρ * ‖p.2‖) ≤ C₁) : a ≤ C₁ / R := by
    rw [le_div_iff₀ hR]
    rcases le_or_gt 0 a with h | h
    · exact (mul_le_mul_of_nonneg_left hpR h).trans ha
    · nlinarith
  replace h4 := hdiv h4
  replace h5 := hdiv h5
  replace h6 := hdiv h6
  have hflow := norm_flow_le (hB p.1).1 (hB p.1).2 hp.le
  obtain ⟨⟨h7, h8⟩, h9, h10⟩ := h3 ρ hρ (p.1, ρ * p.2)
  have hexp : C₃ * (ρ⁻¹ * Real.exp (-c * ‖((p.1, ρ * p.2) : ℝ × ℂ).2‖)) ≤ C₃ / ρ := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 ?_)) hC₃
    have := norm_nonneg ((p.1, ρ * p.2) : ℝ × ℂ).2
    nlinarith
  replace h7 := h7.trans hexp
  replace h8 := h8.trans hexp
  replace h9 := h9.trans hexp
  replace h10 := h10.trans hexp
  have hρR : 0 ≤ ρ / R := by positivity
  have hsum (v w : EuclideanSpace ℂ (Fin 2)) (r : ℝ) (hr : 0 ≤ r) (i : Fin 2) :
      ‖(v + r • w) i‖ ≤ ‖v i‖ + r * ‖w‖ := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    change ‖r • w i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) hr
  have h11 : extendedSection w (T p) = pairValue
      (!₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] + (ρ * s) • X ρ (p.1, ρ * p.2))
      (!₂[I * lineConnection T ρ q p, 0] + (ρ * s) • Z ρ (p.1, ρ * p.2)) := by
    refine (hwT p hp).trans ?_
    rw [← pairEquiv_apply (X ρ (p.1, ρ * p.2), Z ρ (p.1, ρ * p.2)), ← map_smul]
    exact (map_add pairEquiv (_, _) _).symm
  have hX1 : (ρ * s) * ‖X ρ (p.1, ρ * p.2)‖ ≤ s * C₃ := by
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
    field_simp
  have hZ1 : (ρ * s) * ‖Z ρ (p.1, ρ * p.2)‖ ≤ s * C₃ := by
    refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨h12, h13⟩ := norm_le_extendedSection w (T p)
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [h13, h11]
    refine le_trans ?_ (norm_pairValue_fst_le _ _).2.2
    have h14 : ‖(ρ * s * α (ρ * p.2) : ℂ)‖ = ρ * s * ‖α (ρ * p.2)‖ := by
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hρ0.le,
        Real.norm_of_nonneg hs0]
    have h15 : ‖(ρ * s * α (ρ * p.2) : ℂ)‖ - ρ * s * ‖X ρ (p.1, ρ * p.2)‖ ≤
        ‖(!₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] + (ρ * s) • X ρ (p.1, ρ * p.2)) 1‖ := by
      have h16 := hsum (!₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] +
        (ρ * s) • X ρ (p.1, ρ * p.2)) (-X ρ (p.1, ρ * p.2)) (ρ * s) (by positivity) 1
      rw [smul_neg, add_neg_cancel_right, norm_neg] at h16
      have h17 : (!₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] : EuclideanSpace ℂ (Fin 2)) 1 =
        ρ * s * α (ρ * p.2) := rfl
      rw [h17] at h16
      linarith
    refine le_trans ?_ h15
    rw [h14]
    have h16 : 0 ≤ ρ * s := by positivity
    have h17 : C₁ / R ≤ C / R := by
      gcongr
      rw [hC]
      have : 0 ≤ 2 * C₃ + 2 * (F * C₁) + (B + 4 * (s * C₃)) + s * (F * C₁) +
        4 * (s * (C₃ * F)) := by positivity
      linarith
    have h18 : C₃ / ρ ≤ C / ρ := by
      gcongr
      rw [hC]
      have : 0 ≤ C₁ + C₃ + 2 * (F * C₁) + (B + 4 * (s * C₃)) + s * (F * C₁) +
        4 * (s * (C₃ * F)) := by positivity
      linarith
    have h19 : 1 - C / R - C / ρ ≤ ‖α (ρ * p.2)‖ - ‖X ρ (p.1, ρ * p.2)‖ := by linarith
    have := mul_le_mul_of_nonneg_left h19 h16
    linarith
  · refine h12.trans ?_
    rw [h11]
    have h14 := (norm_pairValue_fst_le
      (!₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] + (ρ * s) • X ρ (p.1, ρ * p.2))
      (!₂[I * lineConnection T ρ q p, 0] + (ρ * s) • Z ρ (p.1, ρ * p.2))).1
    have h15 := hsum !₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] (X ρ (p.1, ρ * p.2)) (ρ * s)
      (by positivity) 0
    have h16 := hsum !₂[I * lineConnection T ρ q p, 0] (Z ρ (p.1, ρ * p.2)) (ρ * s)
      (by positivity) 0
    have h17 : ‖(!₂[ρ * q (ρ * p.2), ρ * s * α (ρ * p.2)] : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        C₁ * (ρ / R) := by
      change ‖(ρ * q (ρ * p.2) : ℂ)‖ ≤ _
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_mul_of_nonneg_left h4 hρ0.le).trans_eq (by ring)
    have h18 : ‖(!₂[I * lineConnection T ρ q p, 0] : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
        C₁ * (ρ / R) * (2 * B * T.radius) + B / 2 := by
      change ‖(I * lineConnection T ρ q p : ℂ)‖ ≤ _
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, lineConnection]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul h17 hflow (norm_nonneg _) (by positivity)
      · rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right (hB _).1 two_pos.le
    have h19 : 0 ≤ C₁ + 2 * C₃ + s * (F * C₁) + 4 * (s * (C₃ * F)) := by positivity
    have h20 : 0 ≤ C₁ + 2 * C₃ + (B + 4 * (s * C₃)) + s * (F * C₁) + 4 * (s * (C₃ * F)) := by
      positivity
    have h21 : 0 ≤ 2 * (F * C₁) := by positivity
    have h22 : 2 * (F * C₁) * (ρ / R) ≤ C * (ρ / R) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hρR
    have h23 : C₁ * (ρ / R) + C₁ * (ρ / R) * (2 * B * T.radius) = F * C₁ * (ρ / R) := by
      rw [hF]
      ring
    rw [mul_add, mul_one]
    linarith
  · have h14 : frameDeriv e k w.2.2 (T p) = (frameDeriv e k (extendedSection w) (T p)).snd :=
      frameDeriv_clm_apply e k (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ])
        ((contMDiff_extendedSection hw).mdifferentiableAt (by simp))
    have h15 := (LinearTube.frameDeriv_vortexSection (x := fun t z => X ρ (t, z))
      (y := fun t z => Z ρ (t, z)) h.isVortex.contDiff_connection h.isVortex.contDiff_section hκ hρ0
      (contMDiff_extendedSection hw) hwT hp).2.2 k
    rw [h14, h15]
    refine (norm_pairValue_fst_le _ _).2.1.trans ?_
    have hfield : |(T.field k p).1| ≤ 1 ∧ ‖(T.field k p).2‖ ≤ F := by
      have h16 : 0 ≤ 2 * B * T.radius := by positivity
      fin_cases k
      · exact ⟨by simp [LinearTube.field], hflow.trans (by rw [hF]; linarith)⟩
      · simp [LinearTube.field, hF, h16]
      · simp [LinearTube.field, hF, h16]
    have hmain {U : ℝ × ℂ → EuclideanSpace ℂ (Fin 2)} (hU : ContDiff ℝ ∞ U)
        (hU' : ‖fderiv ℝ U (p.1, ρ * p.2)‖ ≤ C₃ / ρ) :
        (ρ * s) * ‖(T.field k p).1 • deriv (fun t => U (t, ρ * p.2)) p.1 +
          ρ • fderiv ℝ (fun z => U (p.1, z)) (ρ * p.2) (T.field k p).2‖ ≤
            2 * (s * (C₃ * F)) * ρ := by
      rw [(hasDerivAt_time (x := fun t z => U (t, z)) hU p.1 (ρ * p.2)).deriv,
        fderiv_slice (x := fun t z => U (t, z)) hU p.1 (ρ * p.2)]
      have h16 : ‖fderiv ℝ U (p.1, ρ * p.2) (1, 0)‖ ≤ C₃ / ρ := by
        refine ((fderiv ℝ U (p.1, ρ * p.2)).le_opNorm _).trans ?_
        simpa using hU'
      have h17 : ‖fderiv ℝ U (p.1, ρ * p.2) (0, (T.field k p).2)‖ ≤ C₃ / ρ * F := by
        refine ((fderiv ℝ U (p.1, ρ * p.2)).le_opNorm _).trans ?_
        refine mul_le_mul hU' ?_ (norm_nonneg _) (by positivity)
        simpa using hfield.2
      have h18 : ‖(T.field k p).1 • fderiv ℝ U (p.1, ρ * p.2) (1, 0) +
          ρ • fderiv ℝ U (p.1, ρ * p.2) (0, (T.field k p).2)‖ ≤ 2 * (C₃ * F) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hρ0.le, Real.norm_eq_abs]
        have h19 := mul_le_mul hfield.1 h16 (norm_nonneg _) zero_le_one
        have h20 := mul_le_mul_of_nonneg_left h17 hρ0.le
        have h21 : ρ * (C₃ / ρ * F) = C₃ * F := by field_simp
        have h22 : 1 * (C₃ / ρ) ≤ C₃ * F := by
          rw [one_mul]
          refine (div_le_self hC₃ hρ).trans (le_mul_of_one_le_right hC₃ ?_)
          rw [hF]
          have : 0 ≤ 2 * B * T.radius := by positivity
          linarith
        linarith
      exact (mul_le_mul_of_nonneg_left h18 (by positivity)).trans_eq (by ring)
    have h16 := hsum !₂[ρ * (ρ * fderiv ℝ q (ρ * p.2) (T.field k p).2),
      ρ * s * (ρ * fderiv ℝ α (ρ * p.2) (T.field k p).2)]
      ((T.field k p).1 • deriv (fun t => X ρ (t, ρ * p.2)) p.1 +
        ρ • fderiv ℝ (fun z => X ρ (p.1, z)) (ρ * p.2) (T.field k p).2) (ρ * s) (by positivity) 1
    have h17 := hsum !₂[I * fderiv ℝ (lineConnection T ρ q) p (T.field k p), 0]
      ((T.field k p).1 • deriv (fun t => Z ρ (t, ρ * p.2)) p.1 +
        ρ • fderiv ℝ (fun z => Z ρ (p.1, z)) (ρ * p.2) (T.field k p).2) (ρ * s) (by positivity) 1
    have h18 : ‖(!₂[ρ * (ρ * fderiv ℝ q (ρ * p.2) (T.field k p).2),
        ρ * s * (ρ * fderiv ℝ α (ρ * p.2) (T.field k p).2)] : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
        s * (F * C₁) * ρ * (ρ / R) := by
      change ‖(ρ * s * (ρ * fderiv ℝ α (ρ * p.2) (T.field k p).2) : ℂ)‖ ≤ _
      rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hρ0.le,
        Real.norm_of_nonneg hs0]
      have h19 := ((fderiv ℝ α (ρ * p.2)).le_opNorm (T.field k p).2).trans
        (mul_le_mul h5 hfield.2 (norm_nonneg _) (by positivity))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h19 hρ0.le)
        (by positivity)).trans_eq ?_
      ring
    have h19 : ‖(!₂[I * fderiv ℝ (lineConnection T ρ q) p (T.field k p), 0] :
        EuclideanSpace ℂ (Fin 2)) 1‖ = 0 := norm_zero
    have h20 := hmain (hX.1 ρ) h8
    have h21 := hmain (hZ.1 ρ) h10
    have h22 : 0 ≤ C₁ + 2 * C₃ + 2 * (F * C₁) + (B + 4 * (s * C₃)) + s * (F * C₁) := by positivity
    have h23 : 0 ≤ C₁ + 2 * C₃ + 2 * (F * C₁) + (B + 4 * (s * C₃)) + 4 * (s * (C₃ * F)) := by
      positivity
    have h24 : 4 * (s * (C₃ * F)) * ρ ≤ C * ρ :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hρ0.le
    have h25 : s * (F * C₁) * (ρ * (ρ / R)) ≤ C * (ρ * (ρ / R)) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
    have h26 : C * ρ * (1 + ρ / R) = C * ρ + C * (ρ * (ρ / R)) := by ring
    rw [h26]
    linarith

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- **The equations in a tube** hold up to terms of size `ρ⁻¹ ^ n`. -/
theorem LinearTube.IsAdapted.exists_norm_gradient_le (hT : T.IsAdapted he u v b)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (h : IsFramed κ m q α) (hκ : 0 < κ)
    (hxy : IsFormalSolution κ q α T.period T.rotation T.shear x y) (n : ℕ) (hX : IsSmallFamily X)
    (hZ : IsSmallFamily Z)
    (hXZ : ∀ ρ, 0 < ρ → ∀ p : ℝ × ℂ, ‖p.2‖ ≤ ρ * (T.radius / 3) →
      X ρ p = ∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • x k p.1 p.2 ∧
        Z ρ p = ∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • y k p.1 p.2) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w : Extended Y, IsSmoothExtended w →
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection w (T p) =
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
          (ρ * √(2 * κ)) • pairValue (X ρ (p.1, ρ * p.2)) (Z ρ (p.1, ρ * p.2))) →
      ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ‖extendedSection (0,
        gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w.2 + orbitDirection he u w.2 w.1)
          (T p)‖ ≤ C * ρ * ρ⁻¹ ^ n := by
  obtain ⟨B, hB⟩ := T.exists_norm_le
  obtain ⟨C₁, hC₁⟩ := hxy.exists_norm_line_sum_le h n
  obtain ⟨C₂, hC₂⟩ := h.exists_norm_line_le (fun t => (hB t).1) (fun t => (hB t).2)
  obtain ⟨c, C₃, hc, hC₃, h3⟩ := hX.exists_common hZ
  obtain ⟨c', C₄, hc', hC₄, h4⟩ := exists_norm_translationMode_le h.isVortex hκ
  obtain ⟨C₅, hC₅, h5⟩ := exists_mul_exp_le (lt_min hc hc')
    (div_pos T.radius_pos three_pos) n
  have hs : 0 ≤ √(2 * κ) := Real.sqrt_nonneg _
  refine ⟨√(2 * κ) * (2 * (|C₁| + |C₂| * (C₃ + C₄) * C₅)), max 1 C₃, by positivity,
    fun ρ hρ w hw hwT p hp => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨c₀, h6⟩ := hT.exists_gradient_eq (x := fun t z => X ρ (t, z)) (y := fun t z => Z ρ (t, z))
    h.isVortex hκ hρ0 hn hw hwT hp
  have h7 := congrArg dropMultiplier h6
  rw [← extendedSection_snd] at h7
  rw [h7]
  refine (norm_dropMultiplier_le _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have key : ‖lineFirst κ q α ρ T.rotation T.shear (fun t z => X ρ (t, z)) (fun t z => Z ρ (t, z))
        p.1 (ρ * p.2)‖ ≤ (|C₁| + |C₂| * (C₃ + C₄) * C₅) * ρ⁻¹ ^ n ∧
      ‖lineSecond κ q α ρ T.rotation T.shear (fun t z => X ρ (t, z)) (fun t z => Z ρ (t, z))
        p.1 (ρ * p.2)‖ ≤ (|C₁| + |C₂| * (C₃ + C₄) * C₅) * ρ⁻¹ ^ n := by
    have hq0 : 0 ≤ ρ⁻¹ ^ n := by positivity
    have hnorm : ‖(ρ * p.2 : ℂ)‖ = ρ * ‖p.2‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    rcases lt_or_ge ‖p.2‖ (T.radius / 3) with hp1 | hp1
    · have h8 (s : ℝ) : ∀ᶠ z in 𝓝 (ρ * p.2 : ℂ), ‖z‖ < ρ * (T.radius / 3) := by
        refine (isOpen_lt continuous_norm continuous_const).mem_nhds ?_
        rw [Set.mem_ofPred_eq, hnorm]
        exact mul_lt_mul_of_pos_left hp1 hρ0
      have h9 := line_congr (κ := κ) (ρ := ρ) (t := p.1) (q := q) (α := α) (ν := T.rotation)
        (μ := T.shear) (x := fun t z => X ρ (t, z)) (y := fun t z => Z ρ (t, z))
        (x' := fun t z => ∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • x k t z)
        (y' := fun t z => ∑ k ∈ Finset.range (n + 1), ρ⁻¹ ^ k • y k t z)
        (fun s => (h8 s).mono fun z hz => (hXZ ρ hρ0 (s, z) hz.le).1)
        (fun s => (h8 s).mono fun z hz => (hXZ ρ hρ0 (s, z) hz.le).2)
      rw [h9.1, h9.2]
      obtain ⟨h10, h11⟩ := hC₁ ρ hρ1 p.1 (ρ * p.2)
      have h12 : C₁ * ρ⁻¹ ^ n ≤ (|C₁| + |C₂| * (C₃ + C₄) * C₅) * ρ⁻¹ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ hq0
        have : 0 ≤ |C₂| * (C₃ + C₄) * C₅ := by positivity
        linarith [le_abs_self C₁]
      exact ⟨h10.trans h12, h11.trans h12⟩
    · obtain ⟨⟨h8, h9⟩, h10, h11⟩ := h3 ρ hρ1 (p.1, ρ * p.2)
      set K := C₃ * (ρ⁻¹ * Real.exp (-c * ‖(ρ * p.2 : ℂ)‖)) with hK
      have hK1 : K ≤ 1 := by
        have h12 : Real.exp (-c * ‖(ρ * p.2 : ℂ)‖) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := norm_nonneg (ρ * p.2 : ℂ)
          nlinarith)
        calc K ≤ C₃ * (ρ⁻¹ * 1) := by rw [hK]; gcongr
          _ = C₃ / ρ := by ring
          _ ≤ 1 := (div_le_one hρ0).2 ((le_max_right _ _).trans hρ)
      obtain ⟨h12, h13⟩ := hC₂ ρ hρ1 (fun t z => X ρ (t, z)) (fun t z => Z ρ (t, z))
        (p.1, ρ * p.2) K hK1 ((hX.1 ρ).differentiable (by simp) _)
        ((hZ.1 ρ).differentiable (by simp) _) h8 h10 h9 h11
      have h14 := h4 (ρ * p.2)
      have h15 := h5 ρ hρ1 ‖(ρ * p.2 : ℂ)‖ (by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left hp1 hρ0.le)
      have hN := norm_nonneg (ρ * p.2 : ℂ)
      have h16 : ρ * K ≤ C₃ * Real.exp (-min c c' * ‖(ρ * p.2 : ℂ)‖) := by
        rw [hK, mul_left_comm, mul_inv_cancel_left₀ hρ0.ne']
        gcongr
        exact min_le_left c c'
      have h17 : ‖translationMode κ q α (ρ * p.2)‖ ≤
          C₄ * Real.exp (-min c c' * ‖(ρ * p.2 : ℂ)‖) := by
        refine h14.trans ?_
        gcongr
        exact min_le_right c c'
      have h18 : (1 + ‖(ρ * p.2 : ℂ)‖) * (ρ * K + ‖translationMode κ q α (ρ * p.2)‖) ≤
          (C₃ + C₄) * (C₅ * ρ⁻¹ ^ n) := by
        calc _ ≤ (1 + ‖(ρ * p.2 : ℂ)‖) * (C₃ * Real.exp (-min c c' * ‖(ρ * p.2 : ℂ)‖) +
              C₄ * Real.exp (-min c c' * ‖(ρ * p.2 : ℂ)‖)) := by gcongr
          _ = (C₃ + C₄) * ((1 + ‖(ρ * p.2 : ℂ)‖) * Real.exp (-min c c' * ‖(ρ * p.2 : ℂ)‖)) := by
            ring
          _ ≤ _ := by gcongr
      have h19 : (1 + ‖(ρ * p.2 : ℂ)‖) * (ρ * K) ≤ (C₃ + C₄) * (C₅ * ρ⁻¹ ^ n) := by
        refine le_trans ?_ h18
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg _)
      have h20 : |C₂| * ((C₃ + C₄) * (C₅ * ρ⁻¹ ^ n)) ≤
          (|C₁| + |C₂| * (C₃ + C₄) * C₅) * ρ⁻¹ ^ n := by
        have : 0 ≤ |C₁| * ρ⁻¹ ^ n := by positivity
        linarith
      have hK0 : 0 ≤ K := (norm_nonneg _).trans h8
      exact ⟨(h12.trans (mul_le_mul (le_abs_self C₂) h18 (by positivity) (abs_nonneg _))).trans h20,
        (h13.trans (mul_le_mul (le_abs_self C₂) h19 (by positivity) (abs_nonneg _))).trans h20⟩
  calc _ ≤ ρ * √(2 * κ) * (2 * ((|C₁| + |C₂| * (C₃ + C₄) * C₅) * ρ⁻¹ ^ n)) := by
        refine mul_le_mul_of_nonneg_left ((norm_pairValue_le_add _ _).trans ?_) (by positivity)
        linarith [key.1, key.2]
    _ = _ := by ring

end SeibergWitten.VortexLine
