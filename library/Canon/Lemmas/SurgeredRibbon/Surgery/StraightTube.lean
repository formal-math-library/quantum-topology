/-
Tubes of a link whose bands between core and parallel are swept linearly by given vectors.
-/
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Skein.Fibred.UnivBall

/-!
# Straight tubes

A framed link of space has thin tubes in which the segment from a point of the core to the point of
the parallel is a straight segment along the framing vector, run through with constant speed.

## Main results

* `Knot.Tube.exists_eq_disc`: thin tubes with prescribed discs.
* `Knot.Tube.exists_straightTube`: straight tubes along a field.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Metric

noncomputable section

namespace Knot.Tube

variable {n : ℕ}

/-- **Thin tubes with prescribed discs.**  Let the smooth maps `Φ i : ℝ × ℂ → ℝ³` be periodic in
the first variable, restrict to the components of the link `L` on `ℝ × {0}` and have invertible
differentials there.  In every neighbourhood of `L` there is a tube whose unit discs are the discs
of some small radius of the maps `Φ i`, scaled. -/
theorem exists_eq_disc (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i))
    (hper : ∀ i t z, Φ i (t + 2 * Real.pi, z) = Φ i (t, z)) (hcore : ∀ i t, Φ i (t, 0) = L i t)
    (hinv : ∀ i t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, 0))
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hLO : ∀ i t, L i t ∈ O) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) :
    ∃ (T : Tube L) (δ : ℝ), 0 < δ ∧ δ ≤ δ₀ ∧ (∀ i p, T i p ∈ O) ∧
      ∀ i t (w : ℂ), ‖w‖ ≤ 1 → T i (t, w) = Φ i (t, δ • w) := by
  -- a tube whose discs are reparametrised radially
  have h1 : ∀ i, ∃ ε > 0, ∀ t x, ‖x‖ < ε → Φ i (t, x) ∈ O := fun i =>
    ThinTube.exists_pos_forall_mem (hΦ i).continuous (hper i) hO fun t => by
      rw [hcore]
      exact hLO i t
  choose ε₁ hε₁ H1 using h1
  obtain ⟨δ₁, hδ₁, hle⟩ : ∃ δ₁ > 0, ∀ i : Fin n, δ₁ ≤ ε₁ i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε₁
      exact ⟨_, hε₁ i₀, hi₀⟩
  obtain ⟨ε, hε, hεδ, T, hT⟩ := exists_eq_comp_univBall L Φ hΦ hper hcore hinv (lt_min hδ₀ hδ₁)
  have hT' : ∀ i t w, T i (t, w) = Φ i (t, ε • radialShrink 1 w) := fun i t w => by
    rw [hT, Skein.Fibred.univBall_zero_apply hε, radialShrink, one_mul, Complex.normSq_eq_norm_sq,
      smul_smul]
  have hTO : ∀ i p, T i p ∈ O := fun i p => by
    rw [hT]
    exact H1 i _ _ ((mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε p.2)).trans_le
      (hεδ.trans ((min_le_right _ _).trans (hle i))))
  -- an isotopy in the tube that undoes the reparametrisation
  obtain ⟨Ξ, -, hΞ, hs⟩ := T.exists_diffeomorph_of_isCoreFamily_supported fun _ =>
    isCoreFamily_radialShrink zero_le_one
  have hΞ' : ∀ i t (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T i (t, radialShrink 1 w) :=
    fun i t w hw => by
      have h := hΞ i (t, w) hw
      simpa only [Real.smoothTransition.zero, mul_zero, radialShrink_zero_left,
        Real.smoothTransition.one, mul_one] using h
  let U : Tube L := (T.mapDiffeo Ξ.symm).copy L fun i t => by
    have h := hΞ' i t 0 (by simp)
    rw [radialShrink_zero, T.core] at h
    exact (Ξ.injective ((Ξ.apply_symm_apply _).trans h.symm)).symm
  have hU : ∀ i p, U i p = Ξ.symm (T i p) := fun _ _ => rfl
  have h2 : (√2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 two_pos).ne'
  refine ⟨U.scale (√2)⁻¹ h2, ε * (√2)⁻¹, by positivity, ?_, fun i p => ?_, fun i t w hw => ?_⟩
  · refine (mul_le_of_le_one_right hε.le (inv_le_one_of_one_le₀ ?_)).trans
      (hεδ.trans (min_le_left _ _))
    exact Real.one_le_sqrt.2 (by norm_num)
  · show Ξ.symm (T i (p.1, ((√2)⁻¹ : ℝ) * p.2)) ∈ O
    by_contra hy
    have h := hs (Ξ.symm (T i (p.1, ((√2)⁻¹ : ℝ) * p.2))) fun j q e => hy (e ▸ hTO j q)
    rw [Ξ.apply_symm_apply] at h
    exact hy (h ▸ hTO i _)
  · have hr : 1 ≤ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set r := √(2 - ‖w‖ ^ 2) with hrdef
    have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hr
    have hr2 : r ^ 2 = 2 - ‖w‖ ^ 2 := Real.sq_sqrt (by linarith)
    have hv1 : ‖r⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
      exact mul_le_one₀ (inv_le_one_of_one_le₀ hr1) (norm_nonneg _) hw
    have hv2 : radialShrink 1 (r⁻¹ • w) = (√2)⁻¹ • w := by
      have e : 1 + 1 * Complex.normSq (r⁻¹ • w) = 2 / r ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
        field_simp
        linarith
      rw [radialShrink, e, Real.sqrt_div zero_le_two, Real.sqrt_sq (by linarith), smul_smul]
      congr 1
      field_simp
    have h3 : T i (t, r⁻¹ • w) = Ξ.symm (T i (t, (√2)⁻¹ • w)) := by
      rw [← hv2, ← hΞ' i t _ hv1, Ξ.symm_apply_apply]
    show Ξ.symm (T i (t, ((√2)⁻¹ : ℝ) * w)) = _
    rw [← Complex.real_smul, ← h3, hT', hv2, smul_smul]

/-- **Straight tubes.**  Let `v i` be a smooth periodic field along the component `i` of the link
`L`, nowhere tangent to it.  In every neighbourhood of `L` there is a tube in which the segment
with the disc coordinates `c ∈ [0, 1]` is the segment from the point of the link to its push-off by
a small multiple of the vector of the field. -/
theorem exists_straightTube (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hvp : ∀ i, Function.Periodic (v i) (2 * Real.pi))
    (hvt : ∀ i t (c : ℝ), v i t ≠ c • deriv (L i) t) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hLO : ∀ i t, L i t ∈ O) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (T : Tube L) (δ : ℝ), 0 < δ ∧ δ ≤ δ₀ ∧ (∀ i p, T i p ∈ O) ∧
      ∀ i t, ∀ c ∈ Icc (0 : ℝ) 1, T i (t, (c : ℂ)) = L i t + (c * δ) • v i t := by
  set N : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => cross (deriv (L i) t) (v i t) with hN
  have hd : ∀ i, ContDiff ℝ ∞ (deriv (L i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (L.contDiff i)).2
  have hNs : ∀ i, ContDiff ℝ ∞ (N i) := fun i => contDiff_cross (hd i) (hv i)
  have hdp : ∀ i, Function.Periodic (deriv (L i)) (2 * Real.pi) := fun i t => by
    rw [← deriv_comp_add_const (L i) (2 * Real.pi) t]
    exact congrArg (fun g => deriv g t) (funext fun s => L.periodic i s)
  set Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    L i p.1 + (p.2.re • v i p.1 + p.2.im • N i p.1) with hΦ
  have hΦs : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i =>
    ((L.contDiff i).comp contDiff_fst).add
      (((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hv i).comp contDiff_fst)).add
        ((Complex.imCLM.contDiff.comp contDiff_snd).smul ((hNs i).comp contDiff_fst)))
  have hder : ∀ i t (p : ℝ × ℂ), fderiv ℝ (Φ i) (t, 0) p =
      p.1 • deriv (L i) t + (p.2.re • v i t + p.2.im • N i t) := fun i t p => by
    have h1 := ((hΦs i).differentiable (by simp) (t, 0)).hasFDerivAt.hasLineDerivAt p
    have hl : HasDerivAt (fun r : ℝ => t + r * p.1) p.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p.1).const_add t
    have hG : DifferentiableAt ℝ (fun r : ℝ => p.2.re • v i (t + r * p.1) +
        p.2.im • N i (t + r * p.1)) 0 := by
      have h1 := (hv i).differentiable (by simp)
      have h2 := (hNs i).differentiable (by simp)
      fun_prop
    have h2 := (((L.contDiff i).differentiable (by simp) _).hasDerivAt.scomp 0 hl).add
      ((hasDerivAt_id (0 : ℝ)).smul hG.hasDerivAt)
    have h3 : (fun r : ℝ => Φ i ((t, 0) + r • p)) = (fun r : ℝ => L i (t + r * p.1)) +
        (id : ℝ → ℝ) • fun r : ℝ => p.2.re • v i (t + r * p.1) + p.2.im • N i (t + r * p.1) := by
      funext r
      simp [hΦ, smul_smul]
    rw [HasLineDerivAt, h3] at h1
    have h4 := h1.unique h2
    simpa using h4
  refine (exists_eq_disc L Φ hΦs (fun i t z => ?_) (fun i t => by simp [hΦ]) (fun i t => ?_) hO hLO
    hδ₀).imp fun T hT => ?_
  · simp only [hΦ, hN, L.periodic i t, hvp i t, hdp i t]
  · have hne := inner_cross_self_pos (L.deriv_ne_zero i t) (hvt i t)
    have hinj : Function.Injective (fderiv ℝ (Φ i) (t, 0)).toLinearMap := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨s, w⟩ h => ?_
      rw [ContinuousLinearMap.coe_coe, hder] at h
      have him : w.im = 0 := by
        have := congrArg (fun x => ⟪N i t, x⟫_ℝ) h
        simp only [hN, inner_add_right, inner_smul_right, inner_cross_left, inner_cross_right,
          inner_zero_right, mul_zero, zero_add, mul_eq_zero] at this
        exact this.resolve_right hne.ne'
      have hre : w.re = 0 := by
        by_contra hre
        refine hvt i t (-(w.re⁻¹ * s)) ?_
        rw [him, zero_smul, add_zero] at h
        rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right h, inv_smul_smul₀ hre]
      rw [hre, him, zero_smul, zero_smul, add_zero, add_zero, smul_eq_zero] at h
      exact Prod.ext (h.resolve_right (L.deriv_ne_zero i t)) (Complex.ext hre him)
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
    exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  · refine hT.imp fun δ h => ⟨h.1, h.2.1, h.2.2.1, fun i t c hc => ?_⟩
    rw [h.2.2.2 i t c (by simpa [abs_of_nonneg hc.1] using hc.2)]
    simp [hΦ, mul_comm]

end Knot.Tube
