/-
Orientation-preserving diffeomorphisms of a finite-dimensional real normed space that move a
ball by a translation and fix everything away from the path of the ball.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Moving a ball by a diffeomorphism with small support

`PlaneDiffeo.IsOrientedDiffeo F` says that the homeomorphism `F` of a finite-dimensional real
normed space is smooth with smooth inverse and has positive Jacobian determinant everywhere.
Such maps are closed under composition and inversion.

The main result, `PlaneDiffeo.exists_isOrientedDiffeo_translate`, produces such a map which is
the translation by a given vector `v` on a closed ball of radius `r` about `a` and the identity
at every point whose distance to the segment from `a` to `a + v` is at least `R`, for any
`0 < r < R`. It is a composite of finitely many cut-off translations by small vectors, each a
Lipschitz-small perturbation of the identity.

A second result, `PlaneDiffeo.exists_isOrientedDiffeo_eq_near`, straightens near a fixed point:
a map which is smooth near `a`, fixes `a` and has the identity as derivative there agrees on a
small ball about `a` with an orientation-preserving diffeomorphism that is the identity outside
the ball of twice the radius.  The diffeomorphism moves each point along the segment to its image
under the map (`PlaneDiffeo.exists_isOrientedDiffeo_interpolation`).
-/

open scoped NNReal ContDiff Topology
open Set Function Metric

noncomputable section

namespace PlaneDiffeo

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism of a real normed space which is smooth with smooth inverse and whose
derivative has positive determinant at every point. -/
structure IsOrientedDiffeo (F : E ≃ₜ E) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ F
  /-- The inverse map is smooth. -/
  contDiff_symm : ContDiff ℝ ∞ F.symm
  /-- The Jacobian determinant is positive. -/
  det_pos : ∀ z, 0 < (fderiv ℝ F z).det

/-- The identity is an orientation-preserving diffeomorphism. -/
theorem IsOrientedDiffeo.refl : IsOrientedDiffeo (Homeomorph.refl E) where
  contDiff := contDiff_id
  contDiff_symm := contDiff_id
  det_pos z := by
    have h1 : fderiv ℝ (Homeomorph.refl E) z = ContinuousLinearMap.id ℝ E := fderiv_id
    have h2 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [h1, h2]
    exact one_pos

/-- A composite of orientation-preserving diffeomorphisms is one. -/
theorem IsOrientedDiffeo.trans {F G : E ≃ₜ E} (hF : IsOrientedDiffeo F)
    (hG : IsOrientedDiffeo G) : IsOrientedDiffeo (F.trans G) where
  contDiff := hG.contDiff.comp hF.contDiff
  contDiff_symm := hF.contDiff_symm.comp hG.contDiff_symm
  det_pos z := by
    have h : fderiv ℝ (F.trans G) z = (fderiv ℝ G (F z)).comp (fderiv ℝ F z) :=
      fderiv_comp z (hG.contDiff.differentiable (by simp) _)
        (hF.contDiff.differentiable (by simp) _)
    have h2 : ((fderiv ℝ G (F z)).comp (fderiv ℝ F z)).det
        = (fderiv ℝ G (F z)).det * (fderiv ℝ F z).det := LinearMap.det_comp _ _
    rw [h, h2]
    exact mul_pos (hG.det_pos _) (hF.det_pos _)

/-- The inverse of an orientation-preserving diffeomorphism is one. -/
theorem IsOrientedDiffeo.symm {F : E ≃ₜ E} (hF : IsOrientedDiffeo F) :
    IsOrientedDiffeo F.symm where
  contDiff := hF.contDiff_symm
  contDiff_symm := hF.contDiff
  det_pos z := by
    have h : (fderiv ℝ F (F.symm z)).comp (fderiv ℝ F.symm z) = ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp z (hF.contDiff.differentiable (by simp) _)
        (hF.contDiff_symm.differentiable (by simp) _)]
      have h1 : (F ∘ F.symm) = id := funext F.apply_symm_apply
      rw [h1]
      exact fderiv_id
    have hdet : (fderiv ℝ F (F.symm z)).det * (fderiv ℝ F.symm z).det = 1 := by
      have h1 := congrArg ContinuousLinearMap.det h
      rw [show ((fderiv ℝ F (F.symm z)).comp (fderiv ℝ F.symm z)).det
        = (fderiv ℝ F (F.symm z)).det * (fderiv ℝ F.symm z).det from LinearMap.det_comp _ _] at h1
      rw [h1]
      exact LinearMap.det_id
    have hpos := hF.det_pos (F.symm z)
    by_contra hneg
    have h3 : (fderiv ℝ F (F.symm z)).det * (fderiv ℝ F.symm z).det ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.mp hneg)
    rw [hdet] at h3
    exact absurd h3 (by norm_num)

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth perturbation of the identity with Lipschitz constant less than one is an
orientation-preserving diffeomorphism. -/
theorem isOrientedDiffeo_perturbation {g : E → E} {c : ℝ≥0} (hL : LipschitzWith c g)
    (hc : c < 1) (hg : ContDiff ℝ ∞ g) :
    IsOrientedDiffeo
      (@LipschitzPerturbation.homeomorph E _ _ (FiniteDimensional.complete ℝ E) g c hL hc) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact
    { contDiff := LipschitzPerturbation.contDiff_homeomorph hL hc hg
      contDiff_symm := LipschitzPerturbation.contDiff_homeomorph_symm hL hc (by simp) hg
      det_pos := LipschitzPerturbation.det_fderiv_homeomorph_pos hL hc
        (hg.differentiable (by simp)) }

/-- A smooth cut-off function with a Lipschitz constant: equal to `1` on the closed ball of
radius `r` about the origin and to `0` outside the open ball of radius `R`. -/
theorem exists_lipschitz_cutoff {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (χ : E → ℝ) (K : ℝ≥0), ContDiff ℝ ∞ χ ∧ LipschitzWith K χ ∧
      (∀ z, ‖z‖ ≤ r → χ z = 1) ∧ (∀ z, R ≤ ‖z‖ → χ z = 0) ∧ ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := by
  let f : ContDiffBump (0 : E) := ⟨r, R, hr, hrR⟩
  obtain ⟨K, hK⟩ := f.contDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := ∞)
    f.hasCompactSupport (by simp)
  refine ⟨f, K, f.contDiff, hK, fun z hz => ?_, fun z hz => ?_, fun z => ⟨f.nonneg, f.le_one⟩⟩
  · exact f.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hz)
  · exact f.zero_of_le_dist (by simpa [dist_zero_right] using hz)

omit [FiniteDimensional ℝ E] in
/-- A cut-off function times a fixed vector has Lipschitz constant `K ‖w‖`. -/
theorem lipschitzWith_cutoff_smul {χ : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K χ) (b w : E) :
    LipschitzWith (K * ‖w‖₊) fun z => χ (z - b) • w := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h := hK.dist_le_mul (z - b) (z' - b)
  rw [dist_sub_right, Real.dist_eq] at h
  rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg w)

/-- One small step: for a cut-off `χ` with Lipschitz constant `K` and a vector `w` with
`K ‖w‖ < 1`, the map `z ↦ z + χ (z - b) • w` is an orientation-preserving diffeomorphism. It
translates by `w` where `χ (z - b) = 1` and fixes the points where `χ (z - b) = 0`. -/
theorem exists_isOrientedDiffeo_step {χ : E → ℝ} {K : ℝ≥0} (hχ : ContDiff ℝ ∞ χ)
    (hK : LipschitzWith K χ) (b w : E) (hw : K * ‖w‖₊ < 1) :
    ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧ ∀ z, F z = z + χ (z - b) • w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hg : ContDiff ℝ ∞ fun z => χ (z - b) • w :=
    (hχ.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  exact ⟨_, isOrientedDiffeo_perturbation (lipschitzWith_cutoff_smul hK b w) hw hg, fun z => rfl⟩

/-- Finitely many small steps: a translation by `n • w` on the ball of radius `r` about `a`,
the identity away from the balls of radius `R` about `a + k • w`, `k < n`. -/
theorem exists_isOrientedDiffeo_steps {χ : E → ℝ} {K : ℝ≥0} {r R : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hK : LipschitzWith K χ) (h1 : ∀ z, ‖z‖ ≤ r → χ z = 1) (h0 : ∀ z, R ≤ ‖z‖ → χ z = 0)
    (w : E) (hw : K * ‖w‖₊ < 1) (n : ℕ) (a : E) :
    ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧ (∀ z, dist z a ≤ r → F z = z + n • w) ∧
      ∀ z, (∀ k : ℕ, k < n → R ≤ dist z (a + k • w)) → F z = z := by
  induction n generalizing a with
  | zero => exact ⟨Homeomorph.refl E, IsOrientedDiffeo.refl, fun z _ => by simp, fun z _ => rfl⟩
  | succ n ih =>
    obtain ⟨S, hS, hSz⟩ := exists_isOrientedDiffeo_step hχ hK a w hw
    obtain ⟨F, hF, hF1, hF0⟩ := ih (a + w)
    refine ⟨S.trans F, hS.trans hF, fun z hz => ?_, fun z hz => ?_⟩
    · have e1 : S z = z + w := by
        rw [hSz, h1 (z - a) (by rwa [← dist_eq_norm]), one_smul]
      have e2 : dist (z + w) (a + w) ≤ r := by rwa [dist_add_right]
      rw [Homeomorph.trans_apply, e1, hF1 _ e2, succ_nsmul, add_assoc, add_comm w]
    · have e1 : S z = z := by
        have := hz 0 (Nat.succ_pos n)
        rw [zero_smul, add_zero] at this
        rw [hSz, h0 (z - a) (by rwa [← dist_eq_norm]), zero_smul, add_zero]
      rw [Homeomorph.trans_apply, e1]
      refine hF0 z fun k hk => ?_
      have := hz (k + 1) (Nat.succ_lt_succ hk)
      rwa [succ_nsmul, add_comm (k • w) w, ← add_assoc] at this

/-- **Moving a ball.** For `0 < r < R` there is an orientation-preserving diffeomorphism of `E`
which is the translation by `v` on the closed ball of radius `r` about `a` and the identity at
every point at distance at least `R` from the segment from `a` to `a + v`. -/
theorem exists_isOrientedDiffeo_translate (a v : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧ (∀ z, dist z a ≤ r → F z = z + v) ∧
      ∀ z, (∀ t ∈ Icc (0 : ℝ) 1, R ≤ dist z (a + t • v)) → F z = z := by
  obtain ⟨χ, K, hχ, hK, h1, h0, -⟩ := exists_lipschitz_cutoff (E := E) hr hrR
  obtain ⟨n, hn⟩ := exists_nat_gt ((K : ℝ) * ‖v‖)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0' : n ≠ 0 := by rintro rfl; simp at hn0
  set w : E := (n : ℝ)⁻¹ • v with hw
  have hKw : K * ‖w‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one, hw, norm_smul, norm_inv,
      Real.norm_natCast, ← mul_assoc, mul_comm (K : ℝ), mul_assoc, inv_mul_lt_iff₀ hn0, mul_one]
    exact hn
  obtain ⟨F, hF, hF1, hF0⟩ := exists_isOrientedDiffeo_steps hχ hK h1 h0 w hKw n a
  have hnw : n • w = v := by
    rw [hw, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  refine ⟨F, hF, fun z hz => by rw [hF1 z hz, hnw], fun z hz => hF0 z fun k hk => ?_⟩
  have hk1 : ((k : ℝ) / n) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast hk.le)⟩
  have := hz _ hk1
  rwa [hw, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← div_eq_mul_inv]

omit [FiniteDimensional ℝ E] in
/-- A cut-off at scale `δ` about `a` times a map `D` which is `c`-Lipschitz on the closed ball of
radius `2 δ` about `a` and vanishes at `a` is Lipschitz with constant `c (1 + 2 K)`, whatever
`δ`; here `K` is a Lipschitz constant of the cut-off `χ`, which has values in `[0, 1]` and
vanishes outside the ball of radius `2`. -/
theorem lipschitzWith_cutoff_smul_of_lipschitzOnWith {χ : E → ℝ} {K c : ℝ≥0} {δ : ℝ}
    (hδ : 0 < δ) (hK : LipschitzWith K χ) (h0 : ∀ z, 2 ≤ ‖z‖ → χ z = 0)
    (hb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) {D : E → E} {a : E} (hDa : D a = 0)
    (hD : LipschitzOnWith c D (closedBall a (2 * δ))) :
    LipschitzWith (c * (1 + 2 * K)) fun z => χ (δ⁻¹ • (z - a)) • D z := by
  have hχ : ∀ u v : E, |χ (δ⁻¹ • (u - a)) - χ (δ⁻¹ • (v - a))| ≤ K * (δ⁻¹ * ‖u - v‖) := by
    intro u v
    have h := hK.dist_le_mul (δ⁻¹ • (u - a)) (δ⁻¹ • (v - a))
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le,
      sub_sub_sub_cancel_right] at h
    exact h
  have hout : ∀ u : E, 2 * δ < dist u a → χ (δ⁻¹ • (u - a)) = 0 := by
    intro u hu
    refine h0 _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, le_inv_mul_iff₀ hδ]
    linarith
  have hDn : ∀ v : E, dist v a ≤ 2 * δ → ‖D v‖ ≤ c * (2 * δ) := by
    intro v hv
    have h := hD.dist_le_mul v (mem_closedBall.2 hv) a (mem_closedBall_self (by positivity))
    rw [hDa, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv c.2)
  have aux : ∀ (s t : ℝ) (x y : E), s • x - t • y = s • (x - y) + (s - t) • y := by
    intro s t x y
    rw [smul_sub, sub_smul]
    abel
  have key : ∀ u v : E, dist v a ≤ 2 * δ →
      ‖χ (δ⁻¹ • (u - a)) • D u - χ (δ⁻¹ • (v - a)) • D v‖ ≤ c * (1 + 2 * K) * ‖u - v‖ := by
    intro u v hv
    have h2 : ‖(χ (δ⁻¹ • (u - a)) - χ (δ⁻¹ • (v - a))) • D v‖ ≤ c * (2 * K) * ‖u - v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |χ (δ⁻¹ • (u - a)) - χ (δ⁻¹ • (v - a))| * ‖D v‖
          ≤ (K * (δ⁻¹ * ‖u - v‖)) * (c * (2 * δ)) :=
            mul_le_mul (hχ u v) (hDn v hv) (norm_nonneg _) (by positivity)
        _ = c * (2 * K) * ‖u - v‖ := by
            field_simp
    rcases le_or_gt (dist u a) (2 * δ) with hu | hu
    · have e : χ (δ⁻¹ • (u - a)) • D u - χ (δ⁻¹ • (v - a)) • D v =
          χ (δ⁻¹ • (u - a)) • (D u - D v) + (χ (δ⁻¹ • (u - a)) - χ (δ⁻¹ • (v - a))) • D v :=
        aux _ _ _ _
      have h1 : ‖χ (δ⁻¹ • (u - a)) • (D u - D v)‖ ≤ c * ‖u - v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb _).1]
        have h := hD.dist_le_mul u (mem_closedBall.2 hu) v (mem_closedBall.2 hv)
        rw [dist_eq_norm, dist_eq_norm] at h
        calc χ (δ⁻¹ • (u - a)) * ‖D u - D v‖ ≤ 1 * (c * ‖u - v‖) :=
              mul_le_mul (hb _).2 h (norm_nonneg _) zero_le_one
          _ = c * ‖u - v‖ := one_mul _
      rw [e]
      calc _ ≤ ‖χ (δ⁻¹ • (u - a)) • (D u - D v)‖ +
            ‖(χ (δ⁻¹ • (u - a)) - χ (δ⁻¹ • (v - a))) • D v‖ := norm_add_le _ _
        _ ≤ c * ‖u - v‖ + c * (2 * K) * ‖u - v‖ := add_le_add h1 h2
        _ = c * (1 + 2 * K) * ‖u - v‖ := by ring
    · have e : χ (δ⁻¹ • (u - a)) • D u - χ (δ⁻¹ • (v - a)) • D v =
          (χ (δ⁻¹ • (u - a)) - χ (δ⁻¹ • (v - a))) • D v := by
        rw [hout u hu, zero_smul, zero_sub, zero_sub, neg_smul]
      rw [e]
      refine h2.trans ?_
      have : (0 : ℝ) ≤ c * ‖u - v‖ := by positivity
      nlinarith
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  rcases le_or_gt (dist z' a) (2 * δ) with h | h
  · exact key z z' h
  · rcases le_or_gt (dist z a) (2 * δ) with h' | h'
    · have := key z' z h'
      rwa [norm_sub_rev, norm_sub_rev z' z] at this
    · rw [hout z h', hout z' h]
      simp only [zero_smul, sub_self, norm_zero]
      positivity

/-- **Straightening near a fixed point, as an interpolation.** Let `H` be smooth near `a`, with
`H a = a` and derivative the identity at `a`. Then there are arbitrarily small `δ > 0`, a
function `χ` with values in `[0, 1]`, equal to `1` on the closed ball of radius `δ` about `a`
and to `0` outside the ball of radius `2 δ`, and an orientation-preserving diffeomorphism which
is `z ↦ z + χ z • (H z - z)`: each point is moved along the segment to its image under `H`. -/
theorem exists_isOrientedDiffeo_interpolation {H : E → E} {a : E}
    (hH : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ H z) (ha : H a = a)
    (hd : fderiv ℝ H a = ContinuousLinearMap.id ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ (F : E ≃ₜ E) (χ : E → ℝ), IsOrientedDiffeo F ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ (∀ z, dist z a ≤ δ → χ z = 1) ∧
      (∀ z, 2 * δ ≤ dist z a → χ z = 0) ∧ ∀ z, F z = z + χ z • (H z - z) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ := exists_lipschitz_cutoff (E := E) one_pos one_lt_two
  have hDs : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ (fun z => H z - z) z :=
    hH.mono fun z hz => hz.sub contDiffAt_id
  have hDa : (fun z => H z - z) a = 0 := by simp [ha]
  have hfD : fderiv ℝ (fun z => H z - z) a = 0 := by
    have h : HasFDerivAt (fun z => H z - z) (fderiv ℝ H a - ContinuousLinearMap.id ℝ E) a :=
      (hH.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id a)
    rw [h.fderiv, hd, sub_self]
  have hcpos : 0 < (2 + 4 * K)⁻¹ := by positivity
  have hcont : ContinuousAt (fderiv ℝ fun z => H z - z) a :=
    (hDs.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
  have hsmall : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ (fun z => H z - z) z‖₊ ≤ (2 + 4 * K)⁻¹ := by
    have h : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ (fun z => H z - z) z‖₊ < (2 + 4 * K)⁻¹ := by
      refine hcont.nnnorm.eventually_lt continuousAt_const ?_
      rw [hfD, nnnorm_zero]
      exact hcpos
    exact h.mono fun z hz => hz.le
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hDs.and hsmall)
  have hδ : 0 < min ε (r₁ / 3) := lt_min hε (by positivity)
  have hδr : min ε (r₁ / 3) ≤ r₁ / 3 := min_le_right _ _
  have hsub : closedBall a (2 * min ε (r₁ / 3)) ⊆ ball a r₁ := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hLip : LipschitzOnWith (2 + 4 * K)⁻¹ (fun z => H z - z)
      (closedBall a (2 * min ε (r₁ / 3))) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => ((hball z (hsub hz)).1).differentiableAt (by simp))
      (fun z hz => (hball z (hsub hz)).2) (convex_closedBall a _)
  have hL := lipschitzWith_cutoff_smul_of_lipschitzOnWith (D := fun z => H z - z) hδ hK h0 hb
    hDa hLip
  have hc1 : (2 + 4 * K)⁻¹ * (1 + 2 * K) < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hK0 : (0 : ℝ) ≤ K := K.2
    linarith
  have hzero : ∀ z : E, 2 * min ε (r₁ / 3) ≤ dist z a →
      χ ((min ε (r₁ / 3))⁻¹ • (z - a)) = 0 := by
    intro z hz
    refine h0 _ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, le_inv_mul_iff₀ hδ]
    linarith
  have hg : ContDiff ℝ ∞ fun z => χ ((min ε (r₁ / 3))⁻¹ • (z - a)) • (H z - z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    rcases lt_or_ge (dist z a) r₁ with hz | hz
    · exact ((hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)).contDiffAt).smul
        (hball z hz).1
    · have hopen : IsOpen {z' : E | 2 * min ε (r₁ / 3) < dist z' a} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hz' : z ∈ {z' : E | 2 * min ε (r₁ / 3) < dist z' a} := by
        change 2 * min ε (r₁ / 3) < dist z a
        linarith
      have hev : (fun z => χ ((min ε (r₁ / 3))⁻¹ • (z - a)) • (H z - z)) =ᶠ[𝓝 z]
          fun _ => (0 : E) := by
        filter_upwards [hopen.mem_nhds hz'] with z' hz'
        rw [hzero z' (le_of_lt hz'), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨min ε (r₁ / 3), hδ, min_le_left _ _, LipschitzPerturbation.homeomorph _ hL hc1,
    fun z => χ ((min ε (r₁ / 3))⁻¹ • (z - a)), isOrientedDiffeo_perturbation hL hc1 hg,
    fun z => hb _, fun z hz => ?_, hzero, fun z => rfl⟩
  refine h1 _ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, inv_mul_le_iff₀ hδ]
  linarith

/-- **Straightening near a fixed point.** Let `H` be smooth near `a`, with `H a = a` and
derivative the identity at `a`. Then there are arbitrarily small `δ > 0` and an
orientation-preserving diffeomorphism which agrees with `H` on the closed ball of radius `δ`
about `a` and is the identity outside the ball of radius `2 δ`. -/
theorem exists_isOrientedDiffeo_eq_near {H : E → E} {a : E}
    (hH : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ H z) (ha : H a = a)
    (hd : fderiv ℝ H a = ContinuousLinearMap.id ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∃ F : E ≃ₜ E, IsOrientedDiffeo F ∧
      (∀ z, dist z a ≤ δ → F z = H z) ∧ ∀ z, 2 * δ ≤ dist z a → F z = z := by
  obtain ⟨δ, hδ, hδε, F, χ, hF, -, h1, h0, hFz⟩ :=
    exists_isOrientedDiffeo_interpolation hH ha hd hε
  refine ⟨δ, hδ, hδε, F, hF, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hFz, h1 z hz, one_smul, add_sub_cancel]
  · rw [hFz, h0 z hz, zero_smul, add_zero]

end PlaneDiffeo
