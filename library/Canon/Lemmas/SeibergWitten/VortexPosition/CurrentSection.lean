/-
Trajectories near a holomorphic current are nearly holomorphic in flat tubes.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatLine
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallPoints
import Canon.Lemmas.SeibergWitten.VortexPosition.TimeMove
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeSection
import Canon.Lemmas.SeibergWitten.VortexPosition.WeakerSection

/-!
# Trajectories near a current in a flat tube

The zeros of trajectories of the Seiberg-Witten equations converge to a holomorphic current. Where
this current stays near the orbit of a flat tube, the trajectories have no zeros near the boundary
of the tube, so they are nearly holomorphic sections.

## Main results

* `SeibergWitten.VortexPosition.HasThickLimit.eventually_forall_notMem`: rings without zeros.
* `SeibergWitten.VortexPosition.HasThickLimit.exists_isFlatSection`: the sections.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ} {r a : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞) {T : LinearTube e} {ν : ℝ}

include h in
/-- **The spinors are not small** in a ring that the current and the cylinders at its ends do not
meet. -/
theorem HasThickLimit.eventually_forall_notMem (hα : Manifold3.IsContactForm o α) {A : Set ℝ}
    (hA : IsClosed A) {R R' : ℝ} (hR : R < T.radius)
    (h1 : ∀ b x : ℂ, b.re ∈ A → R' ≤ ‖x‖ → ‖x‖ ≤ R → currentWeight 𝒞 (T.flatBox ν (b, x)) = 0)
    (h2 : ∀ q : ℝ × ℂ, R' ≤ ‖q.2‖ → ‖q.2‖ ≤ R →
      cylinderWeight p (0, T q) = 0 ∧ cylinderWeight m (0, T q) = 0) :
    ∀ᶠ n in atTop, ∀ b x : ℂ, b.re ∈ A → R' ≤ ‖x‖ → ‖x‖ ≤ R →
      raise (a n) (T.flatBox ν (b, x)) ∉ smallSet he u v (z n) := by
  by_contra h3
  obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop (not_eventually.1 h3)
  push Not at h4
  choose b x hb hx hxR hZ using h4
  obtain ⟨ψ, hψ, y, hy, h5⟩ := h.exists_tendsto hα hφ hZ
  let Q : Set (ℝ × ℂ) := Icc 0 T.period ×ˢ (closedBall 0 R ∩ {x | R' ≤ ‖x‖})
  have hQ : IsClosed (T '' Q) := by
    refine ((isCompact_Icc.prod ((isCompact_closedBall 0 R).inter_right
      (isClosed_le continuous_const continuous_norm))).image_of_continuousOn
        (T.contMDiffOn.continuousOn.mono fun q hq => ?_)).isClosed
    exact (mem_closedBall_zero_iff.1 hq.2.1).trans_lt hR
  obtain ⟨q, hq, rfl⟩ : y ∈ T '' Q := by
    refine hQ.mem_of_tendsto hy (.of_forall fun n => ?_)
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico T.period_pos (b (ψ n)).im 0
    have h6 := LinearTube.norm_exp_mul_snd ν (b (ψ n), x (ψ n))
    have h7 := h6.trans_le (hxR (ψ n))
    refine ⟨((b (ψ n)).im + k • T.period, _), ⟨⟨hk.1, by simpa using hk.2.le⟩,
      mem_closedBall_zero_iff.2 h7, (hx (ψ n)).trans h6.ge⟩, ?_⟩
    exact (T.eq_iff (_, _) (_, _) (h7.trans_lt hR) (h7.trans_lt hR)).2 ⟨rfl, -k, by simp⟩
  have hq1 : ‖q.2‖ ≤ R := mem_closedBall_zero_iff.1 hq.2.1
  obtain ⟨h6, h7⟩ := h2 q hq.2.2 hq1
  rcases h5 with ⟨t, ht, h8⟩ | ⟨-, h8⟩ | ⟨-, h8⟩
  · obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, θ = exp (ν * q.1 * I) := ⟨_, rfl⟩
    have hθ1 : ‖θ‖ = 1 := by rw [hθ, ← ofReal_mul, norm_exp_ofReal_mul_I]
    have h9 : ‖θ⁻¹ * q.2‖ = ‖q.2‖ := by rw [norm_mul, norm_inv, hθ1, inv_one, one_mul]
    have h10 := h1 ⟨t, q.1⟩ (θ⁻¹ * q.2) (hA.mem_of_tendsto ht (.of_forall fun n => hb (ψ n)))
      (h9.symm ▸ hq.2.2) (h9.symm ▸ hq1)
    rw [LinearTube.flatBox, ← hθ, mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hθ1]))] at h10
    exact h8 h10
  · exact h8 h6
  · exact h8 h7

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ} {r a : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞) {T : LinearTube e} {ν : ℝ}

include h in
/-- **Trajectories near a current** are nearly holomorphic over parts of the tube where the current
stays near the orbit. -/
theorem HasThickLimit.exists_isFlatSection 
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hα : IsReebFrame o he α v)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hT : T.IsAdapted he u v b)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {d ε : ℝ} (hε : 0 < ε) (hεd : 4 * ε ≤ d)
    (hdT : d + ε < T.radius) : ∃ K, 0 < K ∧ ∀ (J A : Set ℝ) (N : ℕ), Convex ℝ J →
      (∀ x ∈ J, ball x ε ⊆ A) → (∀ᶠ n in atTop, ∀ c x : ℂ, c.re ∈ A → d / 2 - ε ≤ ‖x‖ →
        ‖x‖ ≤ d + ε → raise (a n) (T.flatBox ν (c, x)) ∉ smallSet he u v (z n)) →
      (∀ᶠ n in atTop, ∃ c : ℂ, c.re ∈ J ∧ HasWinding (fun t => lineCoordinate he u v (z n)
        (T.flatBox ν) (fun _ => orbitSpinor 1) (c + a n, 3 / 4 * d * exp (2 * Real.pi * t * I))) 1
          N) →
      ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) d N (re ⁻¹' J)
        (lineCoordinate he u v (fun t => z n (t + a n)) (T.flatBox ν) fun _ => orbitSpinor 1)
        (lineConnection he u (fun t => (z n (t + a n)).1) (T.flatBox ν)
          fun _ => orbitSpinor 1) := by
  obtain ⟨K, hK, h1⟩ := VortexPosition.exists_isFlatSection hdir hn hα.contMDiff hα.dotProduct_self
    hb hT hν E hε hdT
  refine ⟨K, hK, fun J A N hJ hJA hA hw => ?_⟩
  filter_upwards [h.eventually_isThickPath, h.tendsto_atTop.eventually_ge_atTop K, hA, hw]
    with n h2 h3 h4 h5
  obtain ⟨c₀, hc₀, h5⟩ := h5
  have hJA' {x : ℝ} (hx : x ∈ J) : x ∈ A := hJA x hx (mem_ball_self hε)
  have h6 (c x : ℂ) (hc : c.re ∈ A) (hx : d / 2 - ε ≤ ‖x‖) (hx' : ‖x‖ ≤ d + ε) :
      3 / 4 ≤ ‖lineCoordinate he u v (z n) (T.flatBox ν) (fun _ => orbitSpinor 1)
        (c + a n, x)‖ ^ 2 := by
    rw [norm_lineCoordinate_flatBox hn hα.dotProduct_self hT (z n) (hx'.trans_lt hdT)]
    have h7 := h4 c x hc hx hx'
    rw [← flatBox_add_ofReal] at h7
    exact not_lt.1 h7
  refine h1 (r n) h3 _ (h2.comp_add_const (a n)) (re ⁻¹' J) N fun c hc =>
    ⟨fun c' hc' x hx hx' => ?_, ?_⟩
  · rw [lineCoordinate_flatBox_comp_add]
    refine h6 c' x (hJA _ hc (mem_ball.2 ?_)) hx hx'
    rw [Real.dist_eq, ← sub_re]
    exact (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hc')
  · have hd : 0 < d := by linarith
    have hx (t : ℝ) : ‖(3 / 4 * d * exp (2 * Real.pi * t * I) : ℂ)‖ = 3 / 4 * d := by
      have h7 : (3 / 4 * d * exp (2 * Real.pi * t * I) : ℂ) =
          (3 / 4 * d : ℝ) * exp ((2 * Real.pi * t : ℝ) * I) := by push_cast; rfl
      rw [h7, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
    let g (s : ℝ × ℝ) : ℂ × ℂ :=
      (c₀ + s.1 * (c - c₀) + a n, 3 / 4 * d * exp (2 * Real.pi * s.2 * I))
    let F (s : ℝ × ℝ) : ℂ :=
      lineCoordinate he u v (z n) (T.flatBox ν) (fun _ => orbitSpinor 1) (g s)
    have hF : Continuous F := by
      refine (contDiffOn_lineCoordinate hdir (T.contMDiffOn_flatBox ν) contDiffOn_const hα.contMDiff
        h2.smooth).continuousOn.comp_continuous (by fun_prop) fun s => ?_
      exact (hx s.2).trans_lt (by linarith)
    have h7 := HasWinding.of_isPreconnected (isPreconnected_Icc (a := 0) (b := 1)) hF.continuousOn
      (k := N) (fun s hs t h0 => ?_) one_pos (fun s hs t => ?_) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) ?_
    · simp only [lineCoordinate_flatBox_comp_add]
      simpa [F, g] using h7
    · have h8 := h6 (c₀ + s * (c - c₀)) (3 / 4 * d * exp (2 * Real.pi * t * I)) (hJA' ?_)
        ((hx t).symm ▸ by linarith) ((hx t).symm ▸ by linarith)
      · change 3 / 4 ≤ ‖F (s, t)‖ ^ 2 at h8
        rw [h0, norm_zero] at h8
        norm_num at h8
      · have h9 := hJ.add_smul_sub_mem hc₀ hc hs
        simpa using h9
    · have h8 : (2 * Real.pi * (t + 1 : ℝ) * I : ℂ) = 2 * Real.pi * t * I + 2 * Real.pi * I := by
        push_cast
        ring
      simp only [F, g, h8, exp_add, exp_two_pi_mul_I, mul_one]
    · simpa [F, g] using h5

end SeibergWitten.VortexPosition
