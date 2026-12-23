/-
The image of a knot under the map along the axis is an infection.
-/
import Canon.Knot.Standard
import Canon.Lemmas.CassonGordon.BranchedCover.DefiningFunction
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.LinkOfKnots
import Canon.Lemmas.Knot.SatelliteLink.Scale
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Knot
import Canon.TopologicalFour.InfiniteRank.Infection

/-!
# The infected knot is an infection

For a knot `R` in the part `|w| < r |z|` of the 3-sphere and a zero-framed tube of `J` that
preserves orientation, the knot `infectLink` is the infection of `R` together with the axis
`z = 0` by `J`: the coordinates of the complement of the axis are a tube of the great circle, in
which `R` is a pattern, and the axis slides to the meridian of that tube off `R`.

## Main results

* `Knot.Tube.isZeroFramed_scale_iff`: a positive scaling of a tube keeps its framing.
* `TopologicalFour.InfiniteRank.Infection.isInfection_infectLink`: the statement above.
-/

open Set Metric Function Filter Topology Knot Knot.SphereTube
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

/-- A positive scaling of a tube keeps whether its parallels are null-homologous. -/
theorem isZeroFramed_scale_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) {c : ℝ}
    (hc : 0 < c) : (T.scale c hc.ne').IsZeroFramed ↔ T.IsZeroFramed := by
  refine forall_congr' fun i => ?_
  obtain ⟨F, hF, hFt⟩ := T.exists_isSmoothFamily_of_isCoreFamily i
    (isCoreFamily_expScale (Real.log c)) (c := fun t => (t, 1))
    (contDiff_id.prodMk contDiff_const) 0 (D := T.parallel i) (fun t => by simp [parallel])
  refine (T.parallelHomology_eq_one_iff_of_isSmoothFamily (T.scale c hc.ne') i F hF
    (fun u t => ?_) (fun t => ?_) fun t => ?_).symm
  · rw [hFt]
    exact T.apply_isCoreFamily_notMem_range i (isCoreFamily_expScale _) u
      (p := (t, 1)) one_ne_zero
  · simp [hFt]
  · simp [hFt, scale_apply, Real.exp_log hc]

end Knot.Tube

namespace TopologicalFour.InfiniteRank.Infection

open CappedTube (Sphere₃ linkPoint)

variable {r : ℝ} {R J : Link (𝓡 3) Sphere₃ 1}

/-- The circles parallel to the axis, as curves in `ℝ⁴` smooth in both parameters. -/
def axisCurve (ρ θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (√(1 + ρ ^ 2))⁻¹ • !₂[ρ, 0, Real.cos θ, Real.sin θ]

/-- The curves are the circles of `linkPoint` at a real disc coordinate. -/
theorem coe_linkPoint_ofReal (ρ θ : ℝ) :
    (linkPoint (Circle.exp θ) ρ : EuclideanSpace ℝ (Fin 4)) = axisCurve ρ θ := by
  simp [linkPoint, axisCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The circles parallel to the axis depend smoothly on both parameters. -/
theorem contDiff_axisCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => axisCurve p.1 p.2 := by
  refine ContDiff.smul (((contDiff_const.add (contDiff_fst.pow 2)).sqrt fun p => ?_).inv
    fun p => ?_) (contDiff_piLp' 2 fun i => ?_)
  · positivity
  · exact (Real.sqrt_pos.2 (by positivity)).ne'
  · fin_cases i
    exacts [contDiff_fst, contDiff_const, Real.contDiff_cos.comp contDiff_snd,
      Real.contDiff_sin.comp contDiff_snd]

/-- The circles parallel to the axis are smooth as maps into the sphere. -/
theorem contMDiff_axisParallel :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : ℝ × ℝ => linkPoint (Circle.exp p.2) p.1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hmem : ∀ p : ℝ × ℝ, axisCurve p.1 p.2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => coe_linkPoint_ofReal p.1 p.2 ▸ (linkPoint (Circle.exp p.2) p.1).2
  convert! Manifold.contMDiff_sphere_prod_of_contDiff contDiff_axisCurve hmem using 1
  exact funext fun p => Subtype.ext (coe_linkPoint_ofReal _ _)

/-- The parameters of one circle parallel to the axis. -/
theorem contMDiff_axisParameter (ρ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun θ : ℝ => (ρ, θ) :=
  contMDiff_const.prodMk contMDiff_id

/-- The circle parallel to the axis at the real disc coordinate `ρ`. -/
def axisParallel (ρ : ℝ) : Link (𝓡 3) Sphere₃ 1 where
  toFun _ θ := linkPoint (Circle.exp θ) ρ
  contMDiff' _ := by
    have h := ContMDiff.comp (g := fun p : ℝ × ℝ => linkPoint (Circle.exp p.2) p.1)
      contMDiff_axisParallel (contMDiff_axisParameter ρ)
    exact h
  periodic' _ θ := by simp only [Circle.exp_add_two_pi]
  mfderiv_ne_zero' _ θ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
      ((contMDiff_axisParallel.comp (contMDiff_axisParameter ρ)).mdifferentiable (by simp) θ)
      fun hd => ?_
    set c := (√(1 + ρ ^ 2))⁻¹
    have hd' : HasDerivAt
        (fun s => ((linkPoint (Circle.exp s) ρ : Sphere₃) : EuclideanSpace ℝ (Fin 4))) 0 θ := by
      have hf : ContDiff ℝ ∞
          fun s => ((linkPoint (Circle.exp s) ρ : Sphere₃) : EuclideanSpace ℝ (Fin 4)) := by
        simp only [coe_linkPoint_ofReal]
        exact contDiff_axisCurve.comp (contDiff_const.prodMk contDiff_id)
      have hf' := (hf.differentiable (by simp) θ).hasDerivAt
      rwa [hd] at hf'
    have h2 : c * -Real.sin θ = 0 := by
      refine ((Real.hasDerivAt_cos θ).const_mul c).unique ?_
      convert! (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt θ hd' using 1
      funext s
      simp [coe_linkPoint_ofReal, axisCurve, c]
    have h3 : c * Real.cos θ = 0 := by
      refine ((Real.hasDerivAt_sin θ).const_mul c).unique ?_
      convert! (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt θ hd' using 1
      funext s
      simp [coe_linkPoint_ofReal, axisCurve, c]
    have hc : c ≠ 0 := by positivity
    nlinarith [Real.sin_sq_add_cos_sq θ, (mul_eq_zero.1 h2).resolve_left hc,
      (mul_eq_zero.1 h3).resolve_left hc]
  injective' _ _ s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (CappedTube.linkPoint_injective h).1
    exact ⟨m, by linarith⟩

/-- A circle parallel to the axis at a disc coordinate of modulus at most `1 / r` misses the part
`|w| < r |z|`. -/
theorem not_lt_of_linkPoint (hr : 0 < r) {φ : Circle} {ζ : ℂ} (h : ‖ζ‖ ≤ r⁻¹) :
    ¬ ‖wCoord (linkPoint φ ζ).1‖ < r * ‖zCoord (linkPoint φ ζ).1‖ := by
  rw [CappedTube.wCoord_linkPoint, CappedTube.zCoord_linkPoint, norm_smul, norm_smul,
    Circle.norm_coe, mul_one, not_lt, mul_left_comm]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  calc r * ‖ζ‖ ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left h hr.le
    _ = 1 := mul_inv_cancel₀ hr.ne'

/-- A knot off the axis has a smooth lift to the coordinates. -/
theorem exists_axisChart_lift (hr : r ≠ 0) (hR : ∀ t, zCoord (R 0 t).1 ≠ 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ (fun t => (θ t,
        r⁻¹ • ‖zCoord (R 0 t).1‖⁻¹ • wCoord (R 0 t).1)) ∧
      ∀ t, axisChart r (θ t, r⁻¹ • ‖zCoord (R 0 t).1‖⁻¹ • wCoord (R 0 t).1) = R 0 t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have he : ContDiff ℝ ∞ fun t => (R 0 t : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (m := ∞)).comp (R.contMDiff 0))
  have hz : ContDiff ℝ ∞ fun t => zCoord (R 0 t).1 := contDiff_zCoord.comp he
  have hn : ContDiff ℝ ∞ fun t => ‖zCoord (R 0 t).1‖ := hz.norm ℝ hR
  have hn' : ContDiff ℝ ∞ fun t => ‖zCoord (R 0 t).1‖⁻¹ :=
    hn.inv fun t => norm_ne_zero_iff.2 (hR t)
  let c : ℝ → Circle := fun t => ⟨‖zCoord (R 0 t).1‖⁻¹ • zCoord (R 0 t).1,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hR t))])⟩
  obtain ⟨θ, hθ, hθc⟩ := Circle.exists_contDiff_lift (c := c) (hn'.smul hz)
  refine ⟨θ, hθ.prodMk ((hn'.smul (contDiff_wCoord.comp he)).const_smul r⁻¹), fun t =>
    axisChart_eq_of_angle hr (hR t) ?_⟩
  have h := congrArg (fun z : Circle => (z : ℂ)) (hθc t)
  simp only [Circle.coe_exp, c] at h
  rw [h, ← Complex.real_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 (hR t))]

/-- **The infected knot is an infection**: for a knot `R` in the part `|w| < r |z|`, the link
`Rη` of `R` and the axis, and a zero-framed tube `T₂` of `J` that preserves orientation, the
image of `R` is the infection of `Rη` by `J`. -/
theorem isInfection_infectLink (hr : 0 < r) (T₂ : Tube J) (hz₂ : T₂.IsZeroFramed)
    (ho₂ : T₂.PreservesOrientation (Manifold.sphereOrientation 3))
    (hR : ∀ t, zCoord (R 0 t).1 ≠ 0)
    (hn : ∀ t, ‖wCoord (R 0 t).1‖ < r * ‖zCoord (R 0 t).1‖)
    (Rη : Link (𝓡 3) Sphere₃ 2) (h0 : ∀ t, Rη 0 t = R 0 t)
    (h1 : ∀ t, Rη 1 t = linkPoint (Circle.exp t) 0) :
    IsInfection (Manifold.sphereOrientation 3) Rη J (infectLink T₂ hr.ne' R hR) := by
  obtain ⟨θ, hP, hθ⟩ := exists_axisChart_lift hr.ne' hR
  set P : Fin 1 → ℝ → ℝ × ℂ := fun _ t =>
    (θ t, r⁻¹ • ‖zCoord (R 0 t).1‖⁻¹ • wCoord (R 0 t).1)
  let ρ : ℝ → ℝ := fun u => r⁻¹ * Real.smoothTransition u
  have hρ : ∀ u, ‖(ρ u : ℂ)‖ ≤ r⁻¹ := fun u => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (inv_pos.2 hr).le (Real.smoothTransition.nonneg u))]
    exact mul_le_of_le_one_right (inv_pos.2 hr).le (Real.smoothTransition.le_one u)
  have hdisj : ∀ u, Pairwise (Function.onFun Disjoint
      fun i => (![R, axisParallel (ρ u)] i).carrier) := fun u => by
    have key : Disjoint R.carrier (axisParallel (ρ u)).carrier := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx'
      rw [Subsingleton.elim i 0] at ht
      have h := hn s
      rw [← ht] at h
      exact not_lt_of_linkPoint hr (hρ u) h
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, key, key.symm, absurd rfl hij]
  have := R.isManifold
  have := R.t2Space
  let F : ℝ → Link (𝓡 3) Sphere₃ 2 := fun u => Link.ofKnots ![R, axisParallel (ρ u)] (hdisj u)
  have hF : Link.IsSmoothFamily F := fun i => by
    fin_cases i
    · exact (R.contMDiff 0).comp contMDiff_snd
    · have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          fun p : ℝ × ℝ => (ρ p.1, p.2) :=
        (((contDiff_const.mul Real.smoothTransition.contDiff).contMDiff).comp contMDiff_fst
          ).prodMk contMDiff_snd
      have h := ContMDiff.comp (g := fun p : ℝ × ℝ => linkPoint (Circle.exp p.2) p.1)
        contMDiff_axisParallel hg
      exact h
  have hRη : Rη.IsotopicB (F 1) := by
    refine Link.isotopic_iff.2 ⟨F, hF, Link.ext fun i t => ?_, rfl⟩
    fin_cases i
    · exact (h0 t).symm
    · show linkPoint (Circle.exp t) ((ρ 0 : ℝ) : ℂ) = Rη 1 t
      rw [h1]
      simp [ρ, Real.smoothTransition.zero]
  refine ⟨P, greatCircle, axisTube hr.ne', F 1, ?_,
    ((tube 0).isZeroFramed_scale_iff hr).2 ((tube_isZeroFramed_iff 0).2 rfl),
    Tube.scale_preservesOrientation (preservesOrientation_tube 0) hr, fun i t => ?_, fun t => ?_,
    hRη, isSatelliteLink_knot_iff.2 ⟨fun _ => hP, fun _ t => ?_, T₂, hz₂, ho₂,
      infectLink T₂ hr.ne' R hR, fun i t => ?_, Link.IsotopicB.refl _⟩⟩
  · rw [greatCircle_eq_unknot_toSphere]
    exact Link.IsotopicB.refl _
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (hθ t).symm.trans (axisTube_apply hr.ne' _).symm
  · show linkPoint (Circle.exp t) ((ρ 1 : ℝ) : ℂ) =
      axisTube hr.ne' 0 (0, Complex.exp (t * Complex.I))
    rw [axisTube_apply, ← linkPoint_eq_axisChart hr 0 t]
    simp [ρ, Real.smoothTransition.one]
  · show ‖r⁻¹ • ‖zCoord (R 0 t).1‖⁻¹ • wCoord (R 0 t).1‖ < 1
    rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_norm, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_lt_iff₀ hr, mul_one, inv_mul_lt_iff₀ (norm_pos_iff.2 (hR t)), mul_comm]
    exact hn t
  · rw [infectLink_apply, ← hθ t, infect_axisChart T₂ hr.ne']

end TopologicalFour.InfiniteRank.Infection

end
