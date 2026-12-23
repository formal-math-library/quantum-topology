import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation

/-!
# Maps of the plane that keep the axes

A continuous injection of a disc that keeps the origin and carries each half axis into itself
preserves the orientation of the plane at the origin.

## Main results

* `Canon.isPlaneOrientationPreservingAt_of_axes`
-/

noncomputable section

open Set Metric Filter Topology
open scoped unitInterval

namespace Canon

/-- A continuous injection of a disc that keeps the half axes keeps, near the origin, the sign of
each coordinate. -/
theorem eventually_sign_of_axes {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hc : ContinuousOn g (ball 0 R))
    (hi : InjOn g (ball 0 R)) (h0 : g 0 = 0) (L M : ℂ →L[ℝ] ℝ) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hMu : M u = 0) (hMv : M v = 1)
    (hsep : ∀ z : ℂ, z = L z • u + M z • v)
    (haxis : ∀ t : ℝ, t ≠ 0 → |t| < R → L (g (t • u)) * t > 0 ∧ M (g (t • u)) = 0)
    (haxis' : ∀ t : ℝ, t ≠ 0 → |t| < R → L (g (t • v)) = 0 ∧ M (g (t • v)) * t > 0) :
    ∃ ε > 0, ε ≤ R ∧ ∀ z ∈ ball (0 : ℂ) ε, M z ≠ 0 → 0 < M z * M (g z) := by
  set a := R / 2 with ha
  have hmem : ∀ t : ℝ, |t| ≤ a → ∀ w : ℂ, ‖w‖ = 1 → t • w ∈ ball (0 : ℂ) R := fun t ht w hw => by
    rw [mem_ball_zero_iff, norm_smul, hw, mul_one, Real.norm_eq_abs]; linarith
  set φ : ℝ → ℝ := fun t => L (g (t • u)) with hφ
  have hφc : ContinuousOn φ (Icc (-a) a) := L.continuous.comp_continuousOn
    (hc.comp (by fun_prop) fun t ht => hmem t (abs_le.2 ht) u hu)
  have ha0 : 0 < a := by positivity
  have hpos : 0 < φ a ∧ φ (-a) < 0 := by
    have h1 := (haxis a ha0.ne' (by rw [abs_of_pos ha0]; linarith)).1
    have h2 := (haxis (-a) (by linarith) (by rw [abs_neg, abs_of_pos ha0]; linarith)).1
    constructor <;> simp only [φ] <;> nlinarith
  obtain ⟨ε, hε, hεa, hεL⟩ : ∃ ε > 0, ε ≤ a ∧
      ∀ z ∈ ball (0 : ℂ) ε, L (g z) ∈ Icc (φ (-a)) (φ a) := by
    have hcont : ContinuousAt (fun z => L (g z)) 0 :=
      L.continuous.continuousAt.comp (hc.continuousAt (ball_mem_nhds _ hR))
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
      (Icc_mem_nhds (show φ (-a) < L (g 0) by rw [h0, map_zero]; exact hpos.2)
        (show L (g 0) < φ a by rw [h0, map_zero]; exact hpos.1)))
    exact ⟨min ε a, lt_min hε ha0, min_le_right _ _,
      fun z hz => hs (ball_subset_ball (min_le_left _ _) hz)⟩
  have hne : ∀ z ∈ ball (0 : ℂ) ε, M z ≠ 0 → M (g z) ≠ 0 := fun z hz hMz hgz => by
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc (by linarith) hφc (hεL z hz)
    have htR : |t| < R := lt_of_le_of_lt (abs_le.2 ht) (by linarith)
    have hMt : M (g (t • u)) = 0 := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [h0]
      · exact (haxis t ht0 htR).2
    have e : g z = g (t • u) := by rw [hsep (g z), hsep (g (t • u)), hgz, hMt, ← htv]
    have := hi (ball_subset_ball (by linarith) hz) (hmem t (abs_le.2 ht) u hu) e
    exact hMz (by rw [this, map_smul, hMu, smul_zero])
  refine ⟨ε, hε, by linarith, fun z hz hMz => ?_⟩
  -- the sign is that on the half axis through the same half disc
  set s : ℝ := if 0 < M z then 1 else -1 with hs
  have hs2 : s * s = 1 := by rw [hs]; split_ifs <;> norm_num
  have hsz : 0 < s * M z := by
    rw [hs]; split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.1 h) hMz]
  set D := ball (0 : ℂ) ε ∩ {w | 0 < s * M w}
  have hD : IsPreconnected D := ((convex_ball _ _).inter
    (convex_halfSpace_gt (IsLinearMap.mk (fun x y => by simp [mul_add])
      fun c x => by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring) 0)).isPreconnected
  have hz₀ : (s * (ε / 2)) • v ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (half_pos hε), show |s| = 1 by rw [hs]; split_ifs <;> simp]
      linarith
    · show 0 < s * M ((s * (ε / 2)) • v)
      rw [map_smul, hMv, smul_eq_mul, mul_one, ← mul_assoc, hs2]
      linarith
  have hp : 0 < s * M (g ((s * (ε / 2)) • v)) := by
    have ht0 : s * (ε / 2) ≠ 0 := mul_ne_zero (fun e => by simp [e] at hs2) (half_pos hε).ne'
    have hlt : |s * (ε / 2)| < R := by
      rw [abs_mul, show |s| = 1 by rw [hs]; split_ifs <;> simp, abs_of_pos (half_pos hε)]
      linarith
    have := (haxis' _ ht0 hlt).2
    nlinarith
  have hall : ∀ w ∈ D, 0 < s * M (g w) := fun w hw => lt_of_not_ge fun hle => by
    obtain ⟨x, hx, hx0⟩ := hD.intermediate_value hw hz₀
      (continuousOn_const.mul (M.continuous.comp_continuousOn
        (hc.mono fun y hy => ball_subset_ball (by linarith) hy.1)))
      ⟨hle, hp.le⟩
    exact hne x hx.1 (fun e => hx.2.out.ne' (by rw [e, mul_zero]))
      ((mul_eq_zero.1 hx0).resolve_left fun (e : s = 0) =>
        absurd hs2 (by rw [e]; norm_num))
  have := hall z ⟨hz, hsz⟩
  nlinarith [mul_pos hsz this]

/-- A continuous injection of a disc that keeps the origin and each half axis preserves the
orientation of the plane at the origin. -/
theorem isPlaneOrientationPreservingAt_of_axes {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (ball 0 R)) (hi : InjOn g (ball 0 R)) (h0 : g 0 = 0)
    (hre : ∀ t : ℝ, t ≠ 0 → |t| < R → 0 < (g t).re * t ∧ (g t).im = 0)
    (him : ∀ t : ℝ, t ≠ 0 → |t| < R → (g (t * Complex.I)).re = 0 ∧
      0 < (g (t * Complex.I)).im * t) :
    IsPlaneOrientationPreservingAt g 0 := by
  have hsep : ∀ z : ℂ, z = z.re • (1 : ℂ) + z.im • Complex.I := fun z => by
    simp [Complex.real_smul, Complex.re_add_im]
  obtain ⟨ε₁, h₁, -, hs₁⟩ := eventually_sign_of_axes hR hc hi h0 Complex.reCLM Complex.imCLM
    1 Complex.I (by simp) (by simp) (by simp) (by simp) hsep
    (fun t h h' => by simpa [Complex.real_smul] using hre t h h')
    (fun t h h' => by simpa [Complex.real_smul] using him t h h')
  obtain ⟨ε₂, h₂, -, hs₂⟩ := eventually_sign_of_axes hR hc hi h0 Complex.imCLM Complex.reCLM
    Complex.I 1 (by simp) (by simp) (by simp) (by simp)
    (fun z => (hsep z).trans (add_comm _ _))
    (fun t h h' => by simpa [Complex.real_smul] using (him t h h').symm)
    (fun t h h' => by simpa [Complex.real_smul] using (hre t h h').symm)
  set c := Complex.orthonormalBasisOneI.repr
  set r := min (min ε₁ ε₂) R / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min (lt_min h₁ h₂) hR)
  have hsub : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ‖x‖ ≤ r →
      c.symm x ∈ ball (0 : ℂ) ε₁ ∧ c.symm x ∈ ball (0 : ℂ) ε₂ ∧ c.symm x ∈ ball (0 : ℂ) R := by
    intro x hx
    simp only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    have h3 := min_le_left (min ε₁ ε₂) R
    have h4 := min_le_right (min ε₁ ε₂) R
    refine ⟨?_, ?_, ?_⟩ <;> linarith [min_le_left ε₁ ε₂, min_le_right ε₁ ε₂]
  have hball : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ closedBall 0 r →
      c.symm x ∈ ball (0 : ℂ) R := fun hx => (hsub (mem_closedBall_zero_iff.1 hx)).2.2
  set f := c ∘ g ∘ c.symm
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hfc : ContinuousOn f (closedBall 0 r) := c.continuous.comp_continuousOn
    (hc.comp c.symm.continuous.continuousOn fun x hx => hball hx)
  have hfi : InjOn f (closedBall 0 r) := fun x hx y hy e =>
    c.symm.injective (hi (hball hx) (hball hy) (c.injective e))
  have hn : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖r • (u : EuclideanSpace ℝ (Fin 2))‖ = r := fun u => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le]
  have hfm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      r • (u : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 r := fun u =>
    mem_closedBall_zero_iff.2 (hn u).le
  let F : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
    ⟨fun u => ⟨f (r • (u : EuclideanSpace ℝ (Fin 2))), fun e => by
      have := hfi (hfm u) (mem_closedBall_self hr0.le) (e.trans hf0.symm)
      simp [hr0.ne', ne_of_mem_sphere u.2 one_ne_zero] at this⟩,
      (hfc.comp_continuous (continuous_subtype_val.const_smul r) hfm).subtype_mk _⟩
  show HasLocalClass f (c 0) (sphereToPunctured 2)
  rw [map_zero]
  refine (hasLocalClass_of_injOn (F := F) hr0 hfc hfi fun u => by simp [F, hf0]).of_homotopic ?_
  refine homotopic_of_family (fun t u =>
    (1 - t) • f (r • (u : EuclideanSpace ℝ (Fin 2))) + t • (u : EuclideanSpace ℝ (Fin 2))) ?_
    (fun t u e => ?_) (fun u => by simp [F]) (fun u => by simp [sphereToPunctured])
  · have := hfc.comp_continuous (continuous_subtype_val.const_smul r) hfm
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (this.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))
  -- the straight family never vanishes as no coordinate changes its sign
  set z := c.symm (r • (u : EuclideanSpace ℝ (Fin 2))) with hz
  obtain ⟨hz1, hz2, -⟩ := hsub (hn u).le
  have he : ((1 - (t : ℝ)) • g z + ((t : ℝ) / r) • z : ℂ) = 0 := by
    have := congrArg c.symm e
    simp only [map_add, map_smul, map_zero, f, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply] at this
    rw [← this, hz, map_smul, smul_smul, div_mul_cancel₀ _ hr0.ne']
  have hzero : ∀ {a b : ℝ}, (a ≠ 0 → 0 < a * b) → (1 - (t : ℝ)) * b + t / r * a = 0 → a = 0 := by
    intro a b hab h
    by_contra ha
    have h1 : ((1 - (t : ℝ)) * b + t / r * a) * a = 0 := by rw [h, zero_mul]
    have ha2 : 0 < a ^ 2 := by positivity
    have ht : 0 ≤ (t : ℝ) / r := div_nonneg t.2.1 hr0.le
    rcases t.2.2.lt_or_eq with h' | h'
    · nlinarith [mul_pos (sub_pos.2 h') (hab ha)]
    · rw [h'] at h1
      have : (1 / r) * a ^ 2 = 0 := by nlinarith
      simp [hr0.ne', ha] at this
  have hre' : (1 - (t : ℝ)) * (g z).re + t / r * z.re = 0 := by
    simpa [Complex.real_smul] using congrArg Complex.re he
  have him' : (1 - (t : ℝ)) * (g z).im + t / r * z.im = 0 := by
    simpa [Complex.real_smul] using congrArg Complex.im he
  have hz0 : z = 0 := Complex.ext (hzero (hs₂ z hz2) hre') (hzero (hs₁ z hz1) him')
  have := congrArg norm hz0
  rw [hz, LinearIsometryEquiv.norm_map, hn u, norm_zero] at this
  exact hr0.ne' this

end Canon

end
