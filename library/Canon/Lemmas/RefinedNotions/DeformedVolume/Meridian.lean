/-
The holonomy of a meridian at a cone axis.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Lemmas.Checks.LinkMeridians
import Canon.Lemmas.Hyperbolic.Branched.AxisCoordinates
import Canon.Lemmas.Hyperbolic.Branched.AxisDev
import Canon.Lemmas.RefinedNotions.DeformedVolume.Development

/-!
# The meridian of a cone metric turns through the cone angle

The developing map of a cone metric turns the meridian of the singular locus into a rotation through
the cone angle about a geodesic, whatever the coordinates that define the meridian.

## Main results

* `RefinedNotions.exists_mul_eq_of_homotopic`: freely homotopic loops have conjugate covering
  transformations.
* `RefinedNotions.IsMeridian.exists_turn`
-/

noncomputable section

open Hyperbolic Hyperbolic.Branched Hyperbolic.ConeModel Set Topology Metric
open scoped MatrixGroups Real

namespace RefinedNotions

/-- If two loops are freely homotopic, then the covering transformations that turn their lifts are
conjugate. -/
theorem exists_mul_eq_of_homotopic {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G) {c c' : C(Circle, X)}
    (h : c.Homotopic c') {F F' : ℝ → E} (hF : Continuous F) (hF' : Continuous F')
    (hc : ∀ θ, p (F θ) = c (Circle.exp θ)) (hc' : ∀ θ, p (F' θ) = c' (Circle.exp θ)) {γ γ' : G}
    (hγ : F (2 * π) = γ • F 0) (hγ' : F' (2 * π) = γ' • F' 0) : ∃ δ : G, δ * γ' = γ * δ := by
  obtain ⟨H⟩ := h
  have hcov := hp.isCoveringMap
  let f : C(ℝ × ℝ, X) := ⟨fun q => H (projIcc 0 1 zero_le_one q.1, Circle.exp q.2), by fun_prop⟩
  have h0 : ∀ θ, f (0, θ) = c (Circle.exp θ) := fun θ => by simp [f]
  have h1 : ∀ θ, f (1, θ) = c' (Circle.exp θ) := fun θ => by simp [f]
  obtain ⟨K, ⟨hK0, hK⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f (0, 0) (F 0)
    ((hc 0).trans (h0 0).symm)
  have hK' : ∀ q, p (K q) = f q := congrFun hK
  have hsmul : ∀ γ : G, Continuous fun e : E => γ • e := hp.continuous_const_smul
  have e0 : (fun θ => K (0, θ)) = F := hcov.eq_of_comp_eq (by fun_prop) hF
    (funext fun θ => (hK' _).trans ((h0 θ).trans (hc θ).symm)) 0 hK0
  have e1 : (fun q : ℝ × ℝ => K (q.1, q.2 + 2 * π)) = fun q => γ • K q :=
    hcov.eq_of_comp_eq (by fun_prop) ((hsmul γ).comp K.continuous) (funext fun q => by
      simp only [Function.comp_apply, hp.map_smul, hK']
      simp [f, Circle.exp_add]) (0, 0) (by
        rw [zero_add]
        exact (congrFun e0 _).trans (hγ.trans (congrArg (γ • ·) hK0.symm)))
  obtain ⟨δ, hδ⟩ := hp.apply_eq_iff_mem_orbit.1
    ((hK' (1, 0)).trans ((h1 0).trans (hc' 0).symm))
  have e2 : (fun θ => K (1, θ)) = fun θ => δ • F' θ := hcov.eq_of_comp_eq (by fun_prop)
    ((hsmul δ).comp hF') (funext fun θ => by
      simp only [Function.comp_apply, hp.map_smul, hK', hc', h1]) 0 hδ.symm
  have := hp.isCancelSMul
  refine ⟨δ, IsCancelSMul.right_cancel _ _ (F' 0) ?_⟩
  have e3 := congrFun e1 (1, 0)
  have e4 := congrFun e2 (2 * π)
  have e5 := congrFun e2 0
  simp only [zero_add] at e3
  rw [mul_smul, mul_smul, ← hγ', ← e4, e3]
  exact congrArg (γ • ·) e5

/-- The rotation about the vertical geodesic in two notations. -/
theorem moebius_axisRotation_apply (θ : ℝ) (p : Hyperbolic.UpperHalfSpace) :
    moebius (axisRotation θ) p = UpperHalfSpace.axial (θ * Complex.I) p := by
  have h : axisRotation θ = affineMatrix (θ * Complex.I) 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisRotation, affineMatrix] <;> ring_nf
  rw [h]
  refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
  · exact (affineMatrix_smul_z _ _ _).trans (add_zero _)
  · exact affineMatrix_smul_t _ _ _

/-- An isometry that is conjugate to a rotation, by an isometry of any orientation, is the same
rotation in Möbius coordinates. -/
theorem exists_turn_of_mul_eq {A : SL(2, ℂ)} {θ θ' : ℝ} (h' : θ' = θ ∨ θ' = -θ)
    {G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (h : moebius A * G = G * moebius (axisRotation θ')) :
    ∃ g : SL(2, ℂ), ∀ p, moebius A (g • p) = g • UpperHalfSpace.axial (θ * Complex.I) p := by
  -- the mirror image and the half turn about a horizontal geodesic reverse rotations
  have h1 : ∀ a, reflection * moebius (axisRotation a) * reflection = moebius (axisRotation (-a)) :=
    fun a => by
      rw [reflection_mul_moebius_mul_reflection]
      refine congrArg moebius (Subtype.ext (Matrix.ext fun i j => ?_))
      show starRingEnd ℂ (axisRotation a i j) = axisRotation (-a) i j
      fin_cases i <;> fin_cases j <;> simp [axisRotation, ← Complex.exp_conj, neg_div, map_ofNat]
  let J : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp⟩
  have h2 : ∀ a, axisRotation (-a) * J = J * axisRotation a := fun a => Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp [axisRotation, J, neg_div]
  -- a conjugating map that preserves the orientation
  obtain ⟨B, a, ha, hB⟩ : ∃ (B : SL(2, ℂ)) (a : ℝ), (a = θ ∨ a = -θ) ∧
      moebius A * moebius B = moebius B * moebius (axisRotation a) := by
    obtain ⟨B, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection G
    · exact ⟨B, θ', h', h⟩
    · refine ⟨B, -θ', h'.symm.imp (fun e => by rw [e, neg_neg]) (congrArg _), ?_⟩
      rw [← h1, ← mul_assoc, ← mul_assoc, ← h, mul_assoc, mul_assoc, reflection_mul_reflection,
        mul_one]
  rcases ha with rfl | rfl
  · exact ⟨B, fun p => (DFunLike.congr_fun hB p).trans
      (congrArg (moebius B) (moebius_axisRotation_apply a p))⟩
  · refine ⟨B * J, fun p => ?_⟩
    rw [← moebius_axisRotation_apply]
    have h3 : moebius A * moebius (B * J) = moebius (B * J) * moebius (axisRotation θ) := by
      rw [map_mul, ← mul_assoc, hB, mul_assoc, mul_assoc, ← map_mul, h2, map_mul]
    exact DFunLike.congr_fun h3 p

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ} {θ : ℝ}

open Checks.LinkMeridians InfiniteCone in
/-- **A meridian turns through the cone angle**: its holonomy is a rotation about a geodesic. -/
theorem IsMeridian.exists_turn (hK : IsClosed K) (hcone : IsConeManifold N K fun _ => θ)
    {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (S.proj q : N) (S.proj q'))
    (hhol : ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ p, dev (γ.1 p) = moebius A (dev p))
    {γ : S.Γ} (hγ : IsMeridian S γ) {A : SL(2, ℂ)} (hA : ∀ p, dev (γ.1 p) = moebius A (dev p)) :
    ∃ g : SL(2, ℂ), ∀ p, moebius A (g • p) = g • UpperHalfSpace.axial (θ * Complex.I) p := by
  obtain ⟨c, f, hct, hcK, hf, hfc, hfγ⟩ := hγ
  have hp := S.proj_isQuotientCoveringMap
  have h := isLiftCover_coverMap S hK hcone
  have hrange := range_coverMap S
  -- coordinates about the point `y` of the locus given by the cone metric
  set y : N := c.symm (0, 0)
  have hyc : y ∈ c.source := c.map_target (hct ▸ mem_univ _)
  have hy : y ∈ K := (hcK y hyc).2 (by rw [c.right_inv (hct ▸ mem_univ _)])
  obtain ⟨C, rfl⟩ := exists_axisChart (hcone.2 y hy).1 hy (hcone.2 y hy).2
  obtain ⟨φ, v, hyφ, hφt, hφK, hvc, hv, hvs, hφv⟩ := C.exists_coordinates C.radius_pos le_rfl
  obtain ⟨e, he⟩ := hp.surjective ⟨C.fold (v (0, 0)), fun hm =>
    (hv (0, 0)).2.ne' ((C.mem_sing_iff (hv (0, 0)).1).1 hm)⟩
  obtain ⟨s, hs, -⟩ := exists_isAxisSheet h hrange (hv (0, 0)) (congrArg Subtype.val he)
  obtain ⟨g, hg⟩ := hs.exists_dev_eq hdev
  -- the covering transformation `τ` that turns the sheet through the cone angle
  have hproj : ∀ q ∈ punctured C.radius, (S.proj (s q) : N) = C.fold q := hs.proj_eq
  obtain ⟨τ, hτ⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext
    (show (S.proj (s (shift C.angle (v (0, 0)))) : N) = S.proj (s (v (0, 0))) by
      rw [hproj _ (C.shift_mem_punctured _ (hv _)), hproj _ (hv _), C.fold_shift]))
  have hτs : ∀ q ∈ punctured C.radius, τ.1 (s q) = s (shift C.angle q) := fun q hq => by
    have := hs.eqOn_shift h hrange τ.1.continuous
      (fun p => congrArg Subtype.val (hp.map_smul τ (e := p))) (k := 1) (hv (0, 0))
      (by rw [Int.cast_one, one_mul]; exact hτ) hq
    rwa [Int.cast_one, one_mul] at this
  have hFc : Continuous fun θ : ℝ => s (v (θ * Complex.I, 0)) :=
    hs.continuousOn.comp_continuous (hvc.comp (by fun_prop)) fun θ => hv _
  have hF : ∀ θ : ℝ, S.proj (s (v (θ * Complex.I, 0))) =
      (ofChart hφt hφK).comp around (Circle.exp θ) := fun θ => Subtype.ext <| by
    rw [hproj _ (hv _), ← hφv]
    rfl
  have hf' : ∀ θ : ℝ, S.proj (f (θ * Complex.I, 0)) =
      (ofChart hct hcK).comp around (Circle.exp θ) := fun θ => Subtype.ext (hfc _ _)
  have hγ' : f ((2 * π : ℝ) * Complex.I, 0) = γ • f ((0 : ℝ) * Complex.I, 0) := by
    have := hfγ 0 0
    rw [zero_add] at this
    show _ = γ.1 _
    simpa using this
  have hτ' : ∀ w, s (v (w + 2 * π * Complex.I, 0)) = τ • s (v (w, 0)) := fun w => by
    rw [hvs]
    exact (hτs _ (hv _)).symm
  -- the two meridians are conjugate up to sense
  obtain ⟨δ, hδ⟩ : ∃ δ : S.Γ, δ * τ = γ * δ ∨ δ = γ * δ * τ := by
    rcases homotopic_or hct hcK hφt hφK hy hyc hyφ with H | H
    · obtain ⟨δ, hδ⟩ := exists_mul_eq_of_homotopic hp H (F := fun θ => f (θ * Complex.I, 0))
        (F' := fun θ => s (v (θ * Complex.I, 0))) (hf.comp (by fun_prop)) hFc hf' hF hγ'
        (γ' := τ) (by
          have := hτ' 0
          rw [zero_add] at this
          simpa using this)
      exact ⟨δ, Or.inl hδ⟩
    · obtain ⟨δ, hδ⟩ := exists_mul_eq_of_homotopic hp H (F := fun θ => f (θ * Complex.I, 0))
        (F' := fun θ => s (v ((-θ : ℝ) * Complex.I, 0))) (hf.comp (by fun_prop))
        (hFc.comp continuous_neg) hf' (fun θ => (hF _).trans (by simp [Circle.exp_neg])) hγ'
        (γ' := τ⁻¹) (by
          have := hτ' (-(2 * π * Complex.I))
          rw [neg_add_cancel] at this
          rw [eq_inv_smul_iff]
          simpa using this.symm)
      exact ⟨δ, Or.inr (by rw [← hδ, inv_mul_cancel_right])⟩
  obtain ⟨D, hD⟩ := hhol δ
  -- equality of isometries may be tested on the sheet
  have key : ∀ {X Y : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace},
      (∀ q ∈ punctured C.radius, X (toHalfSpace q) = Y (toHalfSpace q)) → X = Y := fun h => by
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 (isOpen_punctured C.radius) _ (hv (0, 0))
    refine UpperHalfSpace.isometryEquiv_eq_of_eqOn isOpen_ball
      ⟨_, mem_ball_self hη (x := toHalfSpace (v (0, 0)))⟩ fun u hu => ?_
    obtain ⟨q, hq, rfl⟩ := (image_toHalfSpace_ball (v (0, 0)) η).symm.subset hu
    exact h q (hsub hq)
  have hshift : ∀ q ∈ punctured C.radius, dev (τ.1 (s q)) =
      g (moebius (axisRotation C.angle) (toHalfSpace q)) := fun q hq => by
    rw [hτs q hq, hg _ (C.shift_mem_punctured _ hq), toHalfSpace_shift]
  rcases hδ with hδ | hδ
  · refine exists_turn_of_mul_eq (G := moebius D * g) (Or.inl rfl) (key fun q hq => ?_)
    have e1 := DFunLike.congr_fun (congrArg Subtype.val hδ) (s q)
    have e2 : dev (δ.1 (τ.1 (s q))) = dev (γ.1 (δ.1 (s q))) := congrArg dev e1
    rw [hD, hshift q hq, hA, hD, hg q hq] at e2
    exact e2.symm
  · refine exists_turn_of_mul_eq (G := moebius D * g) (Or.inr rfl) (key fun q hq => ?_)
    have hq' := C.shift_mem_punctured (-C.angle) hq
    have e1 := DFunLike.congr_fun (congrArg Subtype.val hδ) (s (shift (-C.angle) q))
    have e2 : dev (δ.1 (s (shift (-C.angle) q))) =
        dev (γ.1 (δ.1 (τ.1 (s (shift (-C.angle) q))))) := congrArg dev e1
    rw [hτs _ hq', show shift C.angle (shift (-C.angle) q) = q from
      (shift C.angle).apply_symm_apply q, hD, hg _ hq', toHalfSpace_shift, hA, hD, hg q hq] at e2
    exact e2.symm
end RefinedNotions
