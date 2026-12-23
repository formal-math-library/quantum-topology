import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Tube.Sign
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.StandardTubeOrientation

/-!
# Oriented tubes about knots and their radial reparametrisations

Every knot has a smooth tube in space that preserves orientation. Scaling the discs of such a tube
along each ray by a positive continuous function of the ray gives again an orientation-preserving
tube about the same knot.

## Main results

* `Canon.Knot.exists_orientedTubeMap`
* `Canon.isHomeomorph_radialScale`
* `Canon.isOrientationPreservingTube_radialScale`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A continuous map of space that keeps the first coordinate and scales the other two by a
positive factor preserves orientation at the origin. -/
private theorem isOrientationPreservingAt_zero_of_axisScale {R : E → E} (hR : Continuous R)
    {c : E → ℝ} (hc : ∀ u, 0 < c u) (h0 : ∀ u, R u 0 = u 0) (h1 : ∀ u, R u 1 = c u * u 1)
    (h2 : ∀ u, R u 2 = c u * u 2) : IsOrientationPreservingAt R 0 := by
  have hR0 : R 0 = 0 := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [isOrientationPreservingAt_iff]
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hne : ∀ (s : unitInterval) (u : sphere (0 : E) 1),
      (1 - (s : ℝ)) • R (r • (u : E)) + (s : ℝ) • (u : E) ≠ 0 := fun s u e => by
    have hu := ne_of_mem_sphere u.2 one_ne_zero
    have ha : ∀ a : ℝ, 0 < a → (1 - (s : ℝ)) * a + s ≠ 0 := fun a ha => by
      rcases s.2.1.eq_or_lt with h | h
      · rw [← h]
        linarith
      · have := mul_nonneg (sub_nonneg.2 s.2.2) ha.le
        linarith
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [h0, h1, h2] at e0 e1 e2
    refine hu ?_
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 (show ((1 - (s : ℝ)) * r + s) * (u : E) 0 = 0 by
        linear_combination e0)).resolve_left (ha r hr)
    · exact (mul_eq_zero.1 (show ((1 - (s : ℝ)) * (c (r • (u : E)) * r) + s) * (u : E) 1 = 0 by
        linear_combination e1)).resolve_left (ha _ (mul_pos (hc _) hr))
    · exact (mul_eq_zero.1 (show ((1 - (s : ℝ)) * (c (r • (u : E)) * r) + s) * (u : E) 2 = 0 by
        linear_combination e2)).resolve_left (ha _ (mul_pos (hc _) hr))
  refine ⟨⟨fun u => ⟨R (r • (u : E)), fun e => hne 0 u (by simp [e])⟩,
      (hR.comp (by fun_prop)).subtype_mk _⟩, fun u => by simp [hR0], ?_⟩
  exact homotopic_of_family (fun s u => (1 - s) • R (r • (u : E)) + s • (u : E))
    (by fun_prop) hne
    (fun u => by simp) (fun u => by simp [sphereToPunctured])

/-- An open embedding of `S¹ × ℂ` read in the coordinates is continuous and locally injective, so
it preserves orientation everywhere once it does at the origin. -/
private theorem isOrientationPreservingAt_circlePlane {f : Circle × ℂ → E} (hf : IsOpenEmbedding f)
    (h : IsOrientationPreservingAt (fun u => f (circlePlane u)) 0) (v : E) :
    IsOrientationPreservingAt (fun u => f (circlePlane u)) v := by
  rw [isOrientationPreservingAt_iff] at h ⊢
  exact (hasLocalClass_iff_of_locally_injective (hf.continuous.comp circlePlane.continuous)
    (fun a => ⟨π, pi_pos, fun x hx y hy e => injOn_circlePlane a hx hy (hf.injective e)⟩) v 0).2 h

/-- Following orientation-preserving coordinates of a tube by an axis scaling keeps them so. -/
private theorem IsOrientationPreservingAt.comp_axisScale {F R : E → E} (hFc : Continuous F)
    {U : Set E} (hU : U ∈ 𝓝 0) (hFi : InjOn F U) (hF : IsOrientationPreservingAt F 0)
    (hR : Continuous R)
    {c : E → ℝ} (hc : ∀ u, 0 < c u) (h0 : ∀ u, R u 0 = u 0) (h1 : ∀ u, R u 1 = c u * u 1)
    (h2 : ∀ u, R u 2 = c u * u 2) : IsOrientationPreservingAt (F ∘ R) 0 := by
  have hR0 : R 0 = 0 := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  refine IsOrientationPreservingAt.comp (hR0.symm ▸ hF)
    (isOrientationPreservingAt_zero_of_axisScale hR hc h0 h1 h2) hR.continuousAt
    (Eventually.of_forall fun _ => hFc.continuousAt) ?_
  rw [hR0]
  filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hne e
  exact hne (hFi hy (mem_of_mem_nhds hU) e)

/-- Every knot has a smooth tube in space which preserves orientation and has the knot as core. -/
theorem Knot.exists_orientedTubeMap (K : Knot) :
    ∃ (f : Circle × ℂ → E) (g : ℝ × ℂ → E), IsOpenEmbedding f ∧ ContDiff ℝ ∞ g ∧
      (∀ a : ℝ × ℂ, f (Circle.exp (2 * π * a.1), a.2) = g a) ∧
      (∀ a, Function.Bijective (fderiv ℝ g a)) ∧
      range (fun z => toSphereThree (f (z, 0))) = K.1.sphereImage ∧
      ∀ v : E, IsOrientationPreservingAt (fun u => f (circlePlane u)) v := by
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  choose v hv using fun j => exists_forall_ne_smul_deriv (K.1.smooth j)
  obtain ⟨δ, F, hδ, -, hF, hFv, hcore, hsm⟩ :=
    K.1.exists_tubeMaps_along (v := fun j _ => v j) (fun _ => contDiff_const) (fun _ _ => rfl) hv
      one_pos
  obtain ⟨g, hgs, hgq, hgd⟩ := hsm i
  have hfi : IsOpenEmbedding (F i) := by
    refine hF.comp (f := fun p => (i, p)) (.of_continuous_injective_isOpenMap (by fun_prop)
      (fun _ _ e => (Prod.ext_iff.1 e).2) fun s hs => ?_)
    convert (isOpen_discrete ({i} : Set (Fin K.1.numComponents))).prod hs using 1
    ext ⟨j, z, w⟩
    simp [eq_comm, and_comm]
  refine ⟨F i, g, hfi, hgs, hgq, hgd, ?_, isOrientationPreservingAt_circlePlane hfi ?_⟩
  · rw [show (fun z => toSphereThree (F i (z, 0))) = toSphereThree ∘ fun z => F i (z, 0) from rfl,
      range_comp, hcore i, Link.sphereImage, Link.image]
    exact congrArg _ (Subset.antisymm (subset_iUnion (fun j => range (K.1.curve j)) i)
      (iUnion_subset fun j => (Subsingleton.elim j i) ▸ subset_rfl))
  set γ := K.1.curve i
  set T := deriv γ 0
  set N := normalVector T (v i)
  let p : Fin 3 → E →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  let w : E →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((p 1).prod (p 2))
  -- the unscaled framed coordinates
  let G : E → E := fun u => tubeCoordinates γ (fun _ => v i) (u 0 / (2 * π), w u)
  let A : E →L[ℝ] E :=
    ((2 * π)⁻¹ • p 0).smulRight T + (p 1).smulRight (v i) + (p 2).smulRight N
  have hN : 0 < N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 := by
    by_contra hn
    have hz : N = 0 := by
      ext j
      fin_cases j <;> simp <;> nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
    exact one_ne_zero (frame_independent (K.1.deriv_ne_zero i 0) (hv i 0)
      (a := 0) (b := 0) (c := 1) (by show _ + _ + (1 : ℝ) • N = 0; simp [hz])).2.2
  have hdet : 0 < A.det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [N, normalVector, cross_apply] at hN
    simp [LinearMap.toMatrix_apply, A, p, N, normalVector, cross_apply]
    have := mul_pos (inv_pos.2 two_pi_pos) hN
    rw [mul_inv] at this
    linear_combination this
  have hGd : HasStrictFDerivAt G
      (A.toContinuousLinearEquivOfDetNeZero hdet.ne' : E →L[ℝ] E) 0 := by
    have hlin : HasStrictFDerivAt (fun u : E => (u 0 / (2 * π), w u))
        (((2 * π)⁻¹ • p 0).prod w) 0 := by
      convert (((2 * π)⁻¹ • p 0).prod w).hasStrictFDerivAt using 1
      funext u
      simp [p, div_eq_inv_mul]
    have hd := hasStrictFDerivAt_tubeCoordinates (K.1.smooth i) (contDiff_const (c := v i)) 0
    refine ((show ((0 : E) 0 / (2 * π), w 0) = ((0 : ℝ), (0 : ℂ)) by simp) ▸ hd |>.comp (0 : E)
      hlin).congr_fderiv ?_
    ext1 u
    simp [A, w, p, T, N, γ]
  obtain ⟨U, hU, hUi⟩ : ∃ U ∈ 𝓝 (0 : E), InjOn G U :=
    ⟨_, hGd.toOpenPartialHomeomorph.open_source.mem_nhds hGd.mem_toOpenPartialHomeomorph_source,
      (hGd.toOpenPartialHomeomorph G).injOn⟩
  have hGc : Continuous G := (continuous_tubeCoordinates (K.1.smooth i)
    (contDiff_const (c := v i))).comp (by fun_prop)
  have hG : IsOrientationPreservingAt G 0 :=
    (isOrientationPreservingAt_iff_det_pos hGd.hasFDerivAt
      (Eventually.of_forall fun _ => hGc.continuousAt)).2 hdet
  let b := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  let c : ℂ → ℝ := fun z => δ * (√(1 + ‖z‖ ^ 2))⁻¹
  have hb : ∀ z, b z = c z • z := fun z => by
    simp only [b]
    rw [OpenPartialHomeomorph.univBall, dif_pos hδ]
    simp [c, OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall, mul_smul]
  let R : E → E := fun u => !₂[u 0, c (w u) * u 1, c (w u) * u 2]
  have hc : ∀ z, 0 < c z := fun z => by positivity
  have hcc : Continuous fun u => c (w u) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u => ?_)
    positivity
  have hRc : Continuous R := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact PiLp.continuous_apply 2 _ 0
    · exact hcc.mul (PiLp.continuous_apply 2 _ 1)
    · exact hcc.mul (PiLp.continuous_apply 2 _ 2)
  have hFG : (fun u => F i (circlePlane u)) = G ∘ R := funext fun u => by
    have e : circlePlane u = (Circle.exp (2 * π * (u 0 / (2 * π))), w u) := by
      rw [mul_div_cancel₀ _ two_pi_pos.ne']
      rfl
    rw [e, hFv i (u 0 / (2 * π), w u)]
    show tubeCoordinates γ _ (_, b (w u)) = _
    rw [hb]
    refine congrArg (tubeCoordinates γ _) (Prod.ext (by simp [R]) ?_)
    exact Complex.ext (by simp [R, w, p]) (by simp [R, w, p])
  rw [hFG]
  exact hG.comp_axisScale hGc hU hUi hRc (c := fun u => c (w u)) (fun u => hc _)
    (fun u => by simp [R]) (fun u => by simp [R]) fun u => by simp [R]

/-- The map of `S¹ × ℂ` that scales the disc over `z` by `ρ (z, d)` along the ray of direction
`d`. -/
def radialScale (ρ : Circle × Circle → ℝ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1, ρ (p.1, Circle.exp (Complex.arg p.2)) • p.2)

variable {ρ : Circle × Circle → ℝ}

@[simp] theorem radialScale_zero_right (z : Circle) : radialScale ρ (z, 0) = (z, 0) := by
  simp [radialScale]

theorem radialScale_radialScale (σ : Circle × Circle → ℝ) (hpos : ∀ q, 0 < ρ q) (p : Circle × ℂ) :
    radialScale σ (radialScale ρ p) = radialScale (σ * ρ) p := by
  simp only [radialScale, Complex.real_smul, Complex.arg_real_mul _ (hpos _)]
  simp [mul_assoc]

theorem continuous_radialScale (hρ : Continuous ρ) : Continuous (radialScale ρ) := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p => ?_)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  by_cases h : p.2 = 0
  · have hs : Tendsto (fun q : Circle × ℂ => ρ (q.1, Circle.exp (Complex.arg q.2)) • q.2) (𝓝 p)
        (𝓝 0) := by
      refine squeeze_zero_norm (a := fun q => C * ‖q.2‖) (fun q => ?_) ?_
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hC _ (mem_univ _)) (norm_nonneg _)
      · simpa [h] using (continuous_snd.norm.tendsto p).const_mul C
    simpa [ContinuousAt, h] using hs
  · have he : ∀ w : ℂ, w ≠ 0 → Circle.exp (Complex.arg w) =
        Manifold.CollaredDisc.direction w := fun w hw => Circle.ext <| by
      rw [Manifold.CollaredDisc.coe_direction hw, Circle.coe_exp, Complex.real_smul,
        Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ (by simpa using hw),
        Complex.norm_mul_exp_arg_mul_I]
    have hd : ContinuousAt (fun w : ℂ => Circle.exp (Complex.arg w)) p.2 :=
      (Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds h)).congr
        ((eventually_ne_nhds h).mono fun w hw => (he w hw).symm)
    exact (hρ.continuousAt.comp (continuous_fst.continuousAt.prodMk
      (hd.comp continuous_snd.continuousAt))).smul continuous_snd.continuousAt

/-- Scaling along the rays by a positive continuous function is a homeomorphism. -/
theorem isHomeomorph_radialScale (hρ : Continuous ρ) (hpos : ∀ q, 0 < ρ q) :
    IsHomeomorph (radialScale ρ) := by
  have h1 : radialScale (1 : Circle × Circle → ℝ) = id := funext fun p => by simp [radialScale]
  have hpos' : ∀ q, 0 < ρ⁻¹ q := fun q => inv_pos.2 (hpos q)
  exact Homeomorph.isHomeomorph
    { toFun := radialScale ρ
      invFun := radialScale ρ⁻¹
      left_inv := fun p => by
        rw [radialScale_radialScale _ hpos,
          show ρ⁻¹ * ρ = 1 from funext fun q => inv_mul_cancel₀ (hpos q).ne', h1, id]
      right_inv := fun p => by
        rw [radialScale_radialScale _ hpos',
          show ρ * ρ⁻¹ = 1 from funext fun q => mul_inv_cancel₀ (hpos q).ne', h1, id]
      continuous_toFun := continuous_radialScale hρ
      continuous_invFun := continuous_radialScale (hρ.inv₀ fun q => (hpos q).ne') }

/-- The scaled unit discs are the sets below the radius `ρ`. -/
theorem image_radialScale (hρ : Continuous ρ) (hpos : ∀ q, 0 < ρ q) :
    radialScale ρ '' {p | ‖p.2‖ < 1} =
      {p | ‖p.2‖ < ρ (p.1, Circle.exp (Complex.arg p.2))} := by
  ext p
  obtain ⟨⟨z, w⟩, rfl⟩ := (isHomeomorph_radialScale hρ hpos).surjective p
  rw [(isHomeomorph_radialScale hρ hpos).injective.mem_set_image]
  simp only [radialScale, mem_ofPred_eq, Complex.real_smul, Complex.arg_real_mul _ (hpos _),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos _).le]
  exact (mul_lt_iff_lt_one_right (hpos _)).symm

/-- An orientation-preserving tube in space scaled along the rays is an orientation-preserving tube
of the sphere. -/
theorem isOrientationPreservingTube_radialScale {f : Circle × ℂ → E} (hf : IsOpenEmbedding f)
    (ho : ∀ v, IsOrientationPreservingAt (fun u => f (circlePlane u)) v) (hρ : Continuous ρ)
    (hpos : ∀ q, 0 < ρ q) :
    IsOrientationPreservingTube
      (fun p : SolidTorus => toSphereThree (f (radialScale ρ (p.1, p.2)))) := by
  have hs : IsOpenEmbedding (f ∘ radialScale ρ) :=
    hf.comp (isHomeomorph_radialScale hρ hpos).isOpenEmbedding
  refine ⟨fun p => toSphereThree (f (radialScale ρ p)), isOpenEmbedding_toSphereThree.comp hs,
    fun _ => rfl, fun v _ => ?_⟩
  show IsOrientationPreservingAt
    (fun u => ofSphereThree (toSphereThree ((f ∘ radialScale ρ) (circlePlane u)))) v
  simp only [ofSphereThree_toSphereThree]
  refine isOrientationPreservingAt_circlePlane hs ?_ v
  let c : E → ℝ := fun u =>
    ρ ((circlePlane u).1, Circle.exp (Complex.arg (circlePlane u).2))
  let R : E → E := fun u =>
    !₂[u 0, (radialScale ρ (circlePlane u)).2.re, (radialScale ρ (circlePlane u)).2.im]
  have hp := ((continuous_radialScale hρ).comp circlePlane.continuous).snd
  have hRc : Continuous R := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact PiLp.continuous_apply 2 _ 0
    · exact Complex.continuous_re.comp hp
    · exact Complex.continuous_im.comp hp
  rw [show (fun u => (f ∘ radialScale ρ) (circlePlane u)) = (fun u => f (circlePlane u)) ∘ R from
    funext fun u => congrArg f (Prod.ext (by simp [radialScale, circlePlane, R])
      (Complex.ext (by simp [circlePlane, R]) (by simp [circlePlane, R])))]
  exact IsOrientationPreservingAt.comp_axisScale (hf.continuous.comp circlePlane.continuous)
    (ball_mem_nhds 0 pi_pos) (fun x hx y hy e => injOn_circlePlane 0 hx hy (hf.injective e))
    (ho 0) hRc (c := c)
    (fun u => hpos _) (fun u => by simp [R]) (fun u => by simp [R, c, radialScale, circlePlane])
    (fun u => by simp [R, c, radialScale, circlePlane])

/-- Scaling along the rays does not move the core. -/
theorem tubeCore_radialScale (f : Circle × ℂ → E) :
    tubeCore (fun p : SolidTorus => toSphereThree (f (radialScale ρ (p.1, p.2)))) =
      range fun z => toSphereThree (f (z, 0)) := by
  simp [tubeCore, SolidTorus.core, Function.comp_def]

end Canon

end
