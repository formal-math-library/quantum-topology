/-
The zeros of pairs near the monopole of an orbit set.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ModelMonopole

/-!
# Zeros near the orbits of a model

## Main results

* `SeibergWitten.LargeField.IsNearOrbits.of_eq_spinorSMul`: phases that are defined near the orbits
  do not change the turns.
* `SeibergWitten.VortexLine.VortexModel.exists_isNearOrbits`: the zeros of pairs near the monopole
  of a model lie near its orbits, with the same multiplicities.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.PlaneVortex
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

/-- Functions without zeros on a disc do not turn on its boundary. -/
theorem SmoothEulerStructure.hasTurns_zero_of_continuousOn {f : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ContinuousOn f (Metric.closedBall 0 s)) (h0 : ∀ z, ‖z‖ ≤ s → f z ≠ 0) :
    SmoothEulerStructure.HasTurns (fun t : ℝ => f (s * exp (2 * Real.pi * t * I))) 0 := by
  obtain ⟨ℓ, hℓ, h1⟩ := exists_continuousOn_log_of_starConvex
    ((convex_closedBall (0 : ℂ) s).starConvex (Metric.mem_closedBall_self hs))
    (Metric.mem_closedBall_self hs) hf fun z hz => h0 z (mem_closedBall_zero_iff.1 hz)
  have hz (t : ℝ) : (s * exp (2 * Real.pi * t * I) : ℂ) ∈ Metric.closedBall 0 s := by
    have h2 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
    rw [mem_closedBall_zero_iff, norm_mul, h2, mul_one, norm_real, Real.norm_of_nonneg hs]
  refine ⟨fun t => ℓ (s * exp (2 * Real.pi * t * I)), hℓ.comp_continuous (by fun_prop) hz,
    fun t => h1 _ (hz t), fun t => ?_⟩
  have h2 : exp (2 * Real.pi * (t + 1 : ℝ) * I) = exp (2 * Real.pi * t * I) := by
    rw [← exp_periodic (2 * Real.pi * t * I)]
    push_cast
    ring_nf
  simp only [h2, Int.cast_zero, zero_mul, add_zero]

namespace SeibergWitten

open VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}
  {T : ι → LinearTube e} {m : ι → ℕ} {s : ℝ} {a a' : Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Phases that are defined near the orbits do not change the turns. -/
theorem LargeField.IsNearOrbits.of_eq_spinorSMul (h : IsNearOrbits T m s a) (hs : 0 < s)
    (hs' : ∀ i, s < (T i).radius) {c : Y → ℂ} (hc : Continuous c)
    (hc0 : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → c (T i p) ≠ 0) (hn : ∀ y, ‖a' y‖ = ‖a y‖)
    (ha : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
      a' (T i p) = spinorSMul ![-1, 0, 0] (c (T i p)) (a (T i p))) : IsNearOrbits T m s a' where
  le_norm_sq y hy := by
    rw [hn]
    exact h.le_norm_sq y hy
  exists_hasTurns i := by
    obtain ⟨w, hw, h1⟩ := h.exists_hasTurns i
    have hz (z : ℂ) (hz : ‖z‖ ≤ s) : ‖((0 : ℝ), z).2‖ < (T i).radius := hz.trans_lt (hs' i)
    have h2 := SmoothEulerStructure.hasTurns_zero_of_continuousOn (f := fun z => c (T i (0, z)))
      hs.le (fun z hz' => (hc.continuousAt.comp (f := fun z : ℂ => T i (0, z))
        ((LinearTube.contMDiffAt (hz z (mem_closedBall_zero_iff.1 hz'))).continuousAt.comp
          (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop))).continuousWithinAt)
      fun z hz' => hc0 i _ (hz z hz')
    refine ⟨_, by simpa only [zero_add] using h2.mul hw, fun t => ?_⟩
    have h3 : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ ≤ s := by
      have h2 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
      rw [norm_mul, h2, mul_one, norm_real, Real.norm_of_nonneg hs.le]
    rw [ha i _ (hz _ h3), h1, spinorSMul_orbitSpinor]

/-- Unit quaternions that commute with `i` act as phases. -/
theorem mul_star_eq_spinorSMul {k : ℍ[ℝ]} (hk : Quaternion.normSq k = 1)
    (h : imQ ![-1, 0, 0] = star k * imQ ![-1, 0, 0] * k) (φ : ℍ[ℝ]) :
    φ * star k = spinorSMul ![-1, 0, 0] ⟨k.re, -k.imI⟩ φ := by
  have h1 : k * imQ ![-1, 0, 0] = imQ ![-1, 0, 0] * k := by
    conv_lhs => rw [h]
    rw [← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hk, Quaternion.coe_one, one_mul]
  have h2 := congrArg QuaternionAlgebra.imJ h1
  have h3 := congrArg QuaternionAlgebra.imK h1
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2 h3
  have h4 : k.imJ = 0 := by linarith
  have h5 : k.imK = 0 := by linarith
  ext <;> simp [spinorSMul, h4, h5, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ} {g : ℕ → ℂ → ℝ} [Finite ι]

/-- **The zeros of pairs near the monopole of a model** lie near its orbits, with the multiplicities
of the model. -/
theorem VortexLine.VortexModel.exists_isNearOrbits (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (D : VortexModel he u v T κ g m) (hs : 0 < s) (hs' : ∀ i, s < (T i).radius) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w,
      IsNear T κ (fun i => realConnection (g (m i))) (fun i z => z ^ m i * Real.exp (g (m i) z))
        D.vacuum δ ρ (conjugateField he u D.turn w) →
      ∀ γ ∈ gaugeGroup Y, ∀ z, IsSmoothField z →
        (∀ y, ‖z.2 y - (√(2 * κ * ρ ^ 2))⁻¹ • (gaugeField he u γ w).2 y‖ ≤ 1 / 16) →
        IsNearOrbits T m s (alphaPath he u v (fun _ => z) 0) := by
  have hn := contMDiff_direction he u hu hu0
  have hn' := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hTD := D.isAdapted hT
  obtain ⟨δ, ρ₀, hδ, h1⟩ := exists_norm_alphaPath_sub_le hκ hg m D.field_ne_zero
    hv.dotProduct_self hTD D.isVortexSet.isVacuum D.isVortexSet.eq_orbitSpinor hs
    (ε := 1 / 32) (by norm_num)
  refine ⟨δ, ρ₀, hδ, fun ρ hρ w hw γ hγ z hz hzw => ?_⟩
  set r := (√(2 * κ * ρ ^ 2))⁻¹ with hr
  -- the pair in the letters of the model
  set z₁ := gaugeField he u (fun y => (γ y)⁻¹) z with hz₁
  set z₂ := conjugateField he u D.turn z₁ with hz₂
  have hk1 (y : Y) : ‖D.turn y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
      D.normSq_turn, one_pow]
  have h2 (y : Y) : ‖z₂.2 y - r • (conjugateField he u D.turn w).2 y‖ ≤ 1 / 16 := by
    have h3 : w.2 y = spinorSMul (direction he u y) (γ y)⁻¹ ((gaugeField he u γ w).2 y) :=
      (congrFun (congrArg Prod.snd (gaugeField_inv_gaugeField hu0 hγ w)) y).symm
    have h4 : z₂.2 y - r • (conjugateField he u D.turn w).2 y = spinorSMul (direction he u y)
        (γ y)⁻¹ (z.2 y - r • (gaugeField he u γ w).2 y) * D.turn y := by
      change z₁.2 y * D.turn y - r • (w.2 y * D.turn y) = _
      rw [h3, ← smul_mul_assoc, ← sub_mul]
      congr 1
      change spinorSMul (direction he u y) (γ y)⁻¹ (z.2 y) - _ = _
      simp only [spinorSMul, ← smul_mul_assoc, ← sub_mul]
    rw [h4, norm_mul, hk1, mul_one, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      (by rw [norm_inv, hγ.2, inv_one])]
    exact hzw y
  set β := alphaPath he D.field v (fun _ => z₂) 0 with hβ
  have h3 (y : Y) (hy : ∀ i, y ∉ (T i).image s) : ‖β y - D.vacuum.2 y‖ ≤ 3 / 32 := by
    have h4 := h1 ρ hρ _ hw y hy
    have h5 : β y - r • alphaPath he D.field v (fun _ => conjugateField he u D.turn w) 0 y =
        alphaPart (v y) (direction he D.field y)
          (z₂.2 y - r • (conjugateField he u D.turn w).2 y) := by
      simp only [hβ, alphaPath, alphaPart, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      module
    have h6 := norm_alphaPart_sub_le (hv.dotProduct_self y)
      (dotProduct_direction_self he D.field (D.field_ne_zero y)) (ψ := 0)
      (φ := z₂.2 y - r • (conjugateField he u D.turn w).2 y) (by rw [mul_zero, zero_mul])
    rw [sub_zero, sub_zero, ← h5] at h6
    have h7 := norm_add_le (β y - r • alphaPath he D.field v
      (fun _ => conjugateField he u D.turn w) 0 y)
      (r • alphaPath he D.field v (fun _ => conjugateField he u D.turn w) 0 y - D.vacuum.2 y)
    rw [sub_add_sub_cancel] at h7
    have h8 := h2 y
    rw [Pi.smul_apply] at h4
    linarith
  have hz₁s : IsSmoothField z₁ := isSmoothField_gaugeField hn (inv_mem_gaugeGroup hγ) hz
  have hz₂s : IsSmoothField z₂ := hz₁s.conjugateField hn D.contMDiff_turn
  have hz₂f : MonopoleFloer.IsSmoothFamily fun _ : ℝ => z₂ :=
    ⟨hz₂s.1.comp contMDiff_snd, hz₂s.2.comp contMDiff_snd⟩
  have h4 : IsNearOrbits T m s β := by
    refine ⟨fun y hy => ?_, fun i => exists_hasTurns_of_norm_sub_lt (i := i)
      ((isSmoothFunctionFamily_alphaPath hn' hv.smooth hz₂f).contMDiff 0).continuous
      (fun y => imQ_mul_alphaPart (hv.dotProduct_self y)
        (dotProduct_direction_self he D.field (D.field_ne_zero y))) hTD
      D.isVortexSet.eq_orbitSpinor hs (hs' i) fun z hz => (h3 _ fun j => notMem_image hd
        (s := fun _ => s) (hz.trans_lt (hs' i)) (fun j => (hs' j).le) hz.ge j).trans_lt
          (by norm_num)⟩
    have h5 := h3 y hy
    have h6 : ‖D.vacuum.2 y‖ = 1 := D.isVortexSet.isVacuum.norm_eq_one y fun h => by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      refine hy i ⟨p, ?_, rfl⟩
      rwa [mem_ofPred_eq, (hp : p.2 = 0), norm_zero]
    have h7 := norm_sub_norm_le (D.vacuum.2 y) (β y)
    rw [norm_sub_rev, h6] at h7
    nlinarith
  -- back to the letters of the field
  have h5 (y : Y) : β y = alphaPath he u v (fun _ => z₁) 0 y * D.turn y :=
    alphaPath_conjugateField D.normSq_turn D.imQ_direction y
  have hk := D.contMDiff_turn.continuous
  have hcomm (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      imQ ![-1, 0, 0] = star (D.turn (T i p)) * imQ ![-1, 0, 0] * D.turn (T i p) := by
    have h := D.imQ_direction (T i p)
    rwa [(hTD i).direction_eq p hp, (hT i).direction_eq p hp] at h
  have h6 : IsNearOrbits T m s (alphaPath he u v (fun _ => z₁) 0) := by
    refine h4.of_eq_spinorSMul hs hs' (c := fun y => ⟨(D.turn y).re, -(D.turn y).imI⟩)
      (equivRealProdCLM.symm.continuous.comp
        ((Quaternion.continuous_re.comp hk).prodMk (Quaternion.continuous_imI.comp hk).neg))
      (fun i p hp h => ?_) (fun y => by rw [h5, norm_mul, hk1, mul_one]) fun i p hp => ?_
    · have h7 := mul_star_eq_spinorSMul (D.normSq_turn (T i p)) (hcomm i p hp) 1
      rw [one_mul, h] at h7
      have h8 := hk1 (T i p)
      rw [← norm_star, h7] at h8
      simp [spinorSMul] at h8
    · rw [← mul_star_eq_spinorSMul (D.normSq_turn (T i p)) (hcomm i p hp), h5, mul_assoc,
        Quaternion.self_mul_star, D.normSq_turn, Quaternion.coe_one, mul_one]
  have h7 : gaugeField he u γ z₁ = z := by
    have h8 := gaugeField_inv_gaugeField (he := he) hu0 (inv_mem_gaugeGroup hγ) z
    simpa only [inv_inv] using h8
  refine h6.of_eq_spinorSMul hs hs' hγ.1.continuous
    (fun i p _ => norm_ne_zero_iff.1 (by simp [hγ.2])) (fun y => ?_) fun i p hp => ?_
  · rw [← h7, alphaPath_gaugeField, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
      (hγ.2 y)]
  · rw [← h7, alphaPath_gaugeField, (hT i).direction_eq p hp]

end SeibergWitten
