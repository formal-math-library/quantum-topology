/-
The limits of the linearised equation of a current, on the way from one structure to another.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.EndParts
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitEnds

/-!
# The limits on the way from `J` to `X`

The linearised equations of the old and of the new curve of a current are joined by regular ones.
At an end the limits of these equations run through a polygon of loops of symmetric maps. Its sides
are short, so that all the loops on them are nondegenerate.

## Main results

* `EmbeddedContact.HasCylinderBound.isNondegeneratePotential`: if the operator of the cylinder is
  bounded below, then the loop is nondegenerate.
* `SeibergWitten.VortexSurface.hasCylinderBound_limitPath`,
  `SeibergWitten.VortexSurface.isNondegeneratePotential_limitPath`: the limits on the way from `J`
  to `X`.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter
open Function Manifold Manifold3 MeasureTheory Set SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace EmbeddedContact

variable {S S' : ℝ → ℂ →L[ℝ] ℂ} {c s : ℝ}

/-- **If the operator of the cylinder is bounded below**, then the loop is nondegenerate. -/
theorem HasCylinderBound.isNondegeneratePotential (h : HasCylinderBound S c) (hc : 0 < c)
    (hS : ContDiff ℝ ∞ S) : IsNondegeneratePotential S := by
  intro ξ hξ hξp h0
  have hs : ContDiff ℝ ∞ ξ := contDiff_of_hasDerivAt_clm (hS.const_smul I) fun t => by
    refine (hξ t).hasDerivAt.congr_deriv ?_
    have h1 := congrArg (I * ·) (h0 t)
    simp only [mul_add, mul_zero, ← mul_assoc, I_mul_I] at h1
    rw [smul_apply, smul_eq_mul]
    linear_combination -h1
  obtain ⟨χ, hχ, hχ0, hχ2⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ χ 0 = 1 ∧ ∀ x, 2 ≤ |x| → χ x = 0 := by
    let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    exact ⟨χ, χ.contDiff, χ.one_of_mem_closedBall (by simp [χ]), fun x hx =>
      χ.zero_of_le_dist (by simpa [Real.dist_eq] using hx)⟩
  have hd (x : ℝ) : HasDerivAt χ (deriv χ x) x := (hχ.differentiable (by simp) x).hasDerivAt
  set K := ∫ t in (0 : ℝ)..1, ‖ξ t‖ ^ 2
  set a := ∫ x, χ x ^ 2
  set b := ∫ x, deriv χ x ^ 2
  have h1 (r : ℝ) (hr : 0 < r) : c ^ 2 * (r * a * K) ≤ r⁻¹ * b * K := by
    let f (x : ℝ × ℝ) : ℂ := χ (x.1 / r) • ξ x.2
    have hf : ContDiff ℝ ∞ f := (hχ.comp (contDiff_fst.div_const r)).smul (hs.comp contDiff_snd)
    have hR (s t : ℝ) (hs : 2 * r ≤ |s|) : f (s, t) = 0 := by
      have h2 : χ (s / r) = 0 := hχ2 _ (by rwa [abs_div, abs_of_pos hr, le_div_iff₀ hr])
      simp [f, h2]
    have hfd (s t : ℝ) : HasFDerivAt f (fderiv ℝ f (s, t)) (s, t) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have h2 (s t : ℝ) : fderiv ℝ f (s, t) (1, 0) = (deriv χ (s / r) / r) • ξ t := by
      have h3 : HasDerivAt (fun s => χ (s / r)) (deriv χ (s / r) * (1 / r)) s :=
        (hd (s / r)).comp s ((hasDerivAt_id s).div_const r)
      rw [mul_one_div] at h3
      have h4 := (hfd s t).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      exact h4.unique (h3.smul_const (ξ t))
    have h3 (s t : ℝ) : fderiv ℝ f (s, t) (0, 1) = χ (s / r) • deriv ξ t :=
      ((hfd s t).comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique
        ((hξ t).hasDerivAt.const_smul (χ (s / r)))
    have h4 := h f hf (fun s t => by simp [f, hξp t]) ⟨2 * r, hR⟩
    have h5 (s t : ℝ) : ‖fderiv ℝ f (s, t) (1, 0) + I * fderiv ℝ f (s, t) (0, 1) +
        S t (f (s, t))‖ ^ 2 = (deriv χ (s / r) / r) ^ 2 * ‖ξ t‖ ^ 2 := by
      have h6 : I * χ (s / r) • deriv ξ t + S t (χ (s / r) • ξ t) = 0 := by
        rw [map_smul, mul_smul_comm, ← smul_add, h0 t, smul_zero]
      rw [h2, h3, add_assoc, h6, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h6 : tsupport f ⊆ {x | |x.1| ≤ 2 * r} :=
      closure_minimal (fun x hx => not_lt.1 fun h7 => hx (hR x.1 x.2 h7.le))
        (isClosed_le (by fun_prop) continuous_const)
    have h7 := cylinder_integral_le_add (G := fun x => ‖f x‖ ^ 2)
      (H₁ := fun x => ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2) (H₂ := 0) (k₁ := 1) (k₂ := 0)
      (R := 2 * r + 1) (hf.continuous.norm.pow 2)
      ((hf.continuous.norm.pow 2).add ((hf.continuous_fderiv (by simp)).norm.pow 2))
      continuous_zero (fun s t hs => ?_) fun s t _ => by simp
    · have h8 (g : ℝ → ℝ) : ∫ s, ∫ t in (0 : ℝ)..1, g (s / r) * ‖ξ t‖ ^ 2 = r * (∫ x, g x) * K := by
        simp only [intervalIntegral.integral_const_mul, integral_mul_const]
        rw [Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul]
      have h9 (s t : ℝ) : ‖f (s, t)‖ ^ 2 = χ (s / r) ^ 2 * ‖ξ t‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [h5, div_pow] at h4
      simp only [h9] at h4 h7
      rw [h8 fun x => χ x ^ 2] at h7
      rw [h8 fun x => deriv χ x ^ 2 / r ^ 2, integral_div] at h4
      have h10 : r * (b / r ^ 2) * K = r⁻¹ * b * K := by field_simp
      rw [h10] at h4
      refine le_trans ?_ h4
      gcongr
      linarith
    · have h8 : fderiv ℝ f (s, t) = 0 := by
        by_contra h8
        have h9 : |s| ≤ 2 * r := h6 (support_fderiv_subset ℝ h8)
        linarith
      simp [hR s t (by linarith), h8]
  by_contra hne
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
  have hK0 : 0 < K := by
    refine intervalIntegral.integral_pos one_pos (hs.continuous.norm.pow 2).continuousOn
      (fun t _ => by positivity)
      ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have h2 : ξ (Int.fract t) = ξ t := by
      rw [← Int.self_sub_floor, ← mul_one (⌊t⌋ : ℝ), hξp.sub_int_mul_eq]
    rw [h2]
    exact pow_pos (norm_pos_iff.2 ht) 2
  have ha0 : 0 < a := by
    refine (hχ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 2)) fun x hx => ?_)
      (fun x => sq_nonneg _) (by simp [hχ0])
    rw [hχ2 x (not_lt.1 fun h2 => hx (abs_le.1 h2.le)), zero_pow two_ne_zero]
  have hb0 : 0 ≤ b := integral_nonneg fun x => sq_nonneg _
  have h2 : 0 < c ^ 2 * a := by positivity
  obtain ⟨r, hr⟩ : ∃ r, r = (b + 1) / (c ^ 2 * a) + 1 := ⟨_, rfl⟩
  have h3 : 1 ≤ r := by rw [hr, le_add_iff_nonneg_left]; positivity
  have h4 : c ^ 2 * a * r = b + 1 + c ^ 2 * a := by rw [hr]; field_simp
  have h5 : 0 < r := by positivity
  have h6 : c ^ 2 * (r * a) ≤ r⁻¹ * b :=
    le_of_mul_le_mul_right (by linarith [h1 r h5]) hK0
  have h7 := mul_le_of_le_one_left hb0 (inv_le_one_of_one_le₀ h3)
  linarith

/-- The operators of the loops on a short segment are bounded below. -/
theorem HasCylinderBound.segment (h : HasCylinderBound S c) (hS : IsSymmetricLoop S)
    (hS' : IsSymmetricLoop S') (hSS' : ∀ t, ‖S t - S' t‖ ≤ c / 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSymmetricLoop (fun t => (1 - s) • S t + s • S' t) ∧
      HasCylinderBound (fun t => (1 - s) • S t + s • S' t) (c / 2) := by
  have h1 : ContDiff ℝ ∞ fun t => (1 - s) • S t + s • S' t :=
    (hS.contDiff.const_smul _).add (hS'.contDiff.const_smul _)
  refine ⟨⟨h1, fun t => by simp only [hS.periodic t, hS'.periodic t], fun t v w => ?_⟩,
    h.of_norm_sub_le hS.contDiff.continuous h1.continuous fun t _ => ?_⟩
  · simp only [add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hS.inner_apply, hS'.inner_apply]
  · have h2 : S t - ((1 - s) • S t + s • S' t) = s • (S t - S' t) := by module
    rw [h2, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hSS' t)

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {p : v.Domain} {η : ℝ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- Two loops that are near the same linear equation at a puncture. -/
theorem norm_sub_le_of_eventually (hS : Periodic S 1) (hS' : Periodic S' 1) (hη : 0 ≤ η)
    (h : ∀ᶠ z in 𝓝[≠] p, ∀ q,
      ‖endTurn v p (σ p) (l p) z * B z q + S (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖)
    (h' : ∀ᶠ z in 𝓝[≠] p, ∀ q,
      ‖endTurn v p (σ p) (l p) z * B z q + S' (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖)
    (t : ℝ) : ‖S t - S' t‖ ≤ 2 * η := by
  obtain ⟨R, hR⟩ := exists_endMap (σ p) (h.and h')
  obtain ⟨h1, -, h2⟩ := hR ⟨(σ p : ℤ) * (R + 1), t⟩ (by
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    exact lt_add_one R)
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h1
  have h3 {A : ℝ → ℂ →L[ℝ] ℂ} (hA : Periodic A 1) :
      A (endCoordinate v p (σ p) (endMap v p (σ p) ⟨(σ p : ℤ) * (R + 1), t⟩)).im = A t := by
    rw [hn]
    simpa using hA.sub_int_mul_eq (x := t) n
  rw [h3 hS, h3 hS'] at h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h4 := norm_sub_le_of_le (h2.1 (w, 0, 0)) (h2.2 (w, 0, 0))
  rw [add_sub_add_left_eq_sub] at h4
  have h5 : ‖(w, (0 : ℂ), (0 : ℂ))‖ = ‖w‖ := by simp
  rw [h5] at h4
  rw [sub_apply]
  linarith

/-- The parameters of a chain of regular equations: their loops are near each other. -/
theorem IsRegularChain.isChain [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
    {hY : IsSurfaceField v σ l Y} {θ : v.Domain → ℂ} {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
    {s : List ℝ} (h : IsRegularChain hY θ S η B s B') (hp : p ∈ v.punctures)
    (hS : ∀ a, Periodic (S p a) 1) (hη : 0 ≤ η) (hB : ∀ᶠ z in 𝓝[≠] p, ∀ q,
      ‖endTurn v p (σ p) (l p) z * B z q + S p 0 (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hB' : ∀ᶠ z in 𝓝[≠] p, ∀ q,
      ‖endTurn v p (σ p) (l p) z * B' z q + S p b (endCoordinate v p (σ p) z).im q.1‖ ≤
        η * ‖q‖) :
    (b :: s ++ [0]).IsChain fun a a' => a ∈ Icc (0 : ℝ) 1 ∧ a' ∈ Icc (0 : ℝ) 1 ∧
      ∀ t, ‖S p a' t - S p a t‖ ≤ 2 * η := by
  induction s generalizing b B' with
  | nil =>
    refine List.isChain_pair.2 ⟨hb, left_mem_Icc.2 zero_le_one,
      norm_sub_le_of_eventually (hS _) (hS _) hη hB ?_⟩
    filter_upwards [hB', eventually_mem_interior p] with z h1 h2
    rwa [h z h2] at h1
  | cons a s ih =>
    obtain ⟨B'', h1, ha, h2⟩ := h
    have h3 := h2.eventually_le p hp
    exact List.isChain_cons_cons.2 ⟨⟨hb, ha, norm_sub_le_of_eventually (hS _) (hS _) hη
      (h3.mono fun z hz q => (hz q).2) hB'⟩, ih h1 ha (h3.mono fun z hz q => (hz q).1)⟩

end EmbeddedContact

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

section Corners

variable {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} {k : Fin R.card}
  {p : (R.current k).curve.Domain}

/-- The limits are a polygon in the space of loops. -/
theorem limitPath_eq (x : ℝ) : let C := R.current k
    limitPath R k p x = polygonPath ((0 :: R.steps.reverse ++ [1]).map fun s =>
      framedLoop (C.cover p * (T (C.orbit p)).period) (C.phase p) (C.twist p)
        fun t => R.flow (C.orbit p) (s, t)) x :=
  funext fun t => by
    have h := map_polygonPath (LinearMap.proj t : (ℝ → ℂ →L[ℝ] ℂ) →ₗ[ℝ] ℂ →L[ℝ] ℂ)
      ((0 :: R.steps.reverse ++ [1]).map fun s => framedLoop ((R.current k).cover p *
        (T ((R.current k).orbit p)).period) ((R.current k).phase p) ((R.current k).twist p)
          fun t => R.flow ((R.current k).orbit p) (s, t)) x
    rw [List.map_map] at h
    exact h.symm

/-- The limits for `J`. -/
theorem limitPath_zero : let C := R.current k
    limitPath R k p 0 = framedLoop (C.cover p * (T (C.orbit p)).period) (C.phase p) (C.twist p)
      fun t => R.flow (C.orbit p) (0, t) :=
  (limitPath_eq 0).trans (polygonPath_of_nonpos _ _ le_rfl)

/-- The limits for `X`. -/
theorem limitPath_last : let C := R.current k
    limitPath R k p (R.steps.length + 1) = framedLoop (C.cover p * (T (C.orbit p)).period)
      (C.phase p) (C.twist p) fun t => R.flow (C.orbit p) (1, t) := by
  refine (limitPath_eq _).trans ((polygonPath_of_le (by simp) (by simp)).trans ?_)
  simp

/-- The limits depend continuously on the position. -/
theorem continuous_limitPath (hp : p ∈ (R.current k).curve.punctures) :
    Continuous fun q : ℝ × ℝ => limitPath R k p q.1 q.2 := by
  obtain ⟨h1, h2, h3⟩ := (R.current k).twist_spec p hp
  simp only [limitPath_eq]
  rw [← continuousOn_univ, ← univ_prod_univ]
  refine continuousOn_polygonPath fun f hf => ?_
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 hf
  exact (isNondegeneratePotential_framedLoop (T _).period_pos (R.isNondegenerateLoop _ s)
    ((R.current k).isEnd p hp).1 _ h1 h2 h3).1.contDiff.continuous.continuousOn

end Corners

section Path

variable (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T} (hJ : IsRegularStructure α J)
  (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v)) (k : Fin R.card)
  {p : (R.current k).curve.Domain} (hp : p ∈ (R.current k).curve.punctures)

include hP hα hn hJ hX hp

/-- **The limits on the way from `J` to `X`**: the operators of the cylinder are bounded below. -/
theorem hasCylinderBound_limitPath (x : ℝ) : IsSymmetricLoop (limitPath R k p x) ∧
    HasCylinderBound (limitPath R k p x) (2 * R.width) := by
  let C := R.current k
  let S (q : C.curve.Domain) (s : ℝ) : ℝ → ℂ →L[ℝ] ℂ :=
    framedLoop (C.cover q * (T (C.orbit q)).period) (C.phase q) (C.twist q)
      fun t => R.flow (C.orbit q) (s, t)
  obtain ⟨h1, h2, h3⟩ := C.twist_spec p hp
  have hS (s : ℝ) : IsSymmetricLoop (S p s) :=
    (isNondegeneratePotential_framedLoop (T _).period_pos (R.isNondegenerateLoop _ s)
      (C.isEnd p hp).1 _ h1 h2 h3).1
  obtain ⟨a, ha⟩ := exists_hasTubeEnd hP hα hn hJ R hX k hp
  have h4 : (0 :: R.steps.reverse ++ [1]).IsChain fun a a' => a' ∈ Icc (0 : ℝ) 1 ∧
      a ∈ Icc (0 : ℝ) 1 ∧ ∀ t, ‖S p a t - S p a' t‖ ≤ 2 * R.width := by
    have h5 : ∀ᶠ z in 𝓝[≠] p, ∀ q, ‖endTurn C.curve p (C.side p) (C.turn p) z *
        (-(C.potential z).comp (.fst ℝ ℂ (ℂ × ℂ))) q +
          S p 0 (endCoordinate C.curve p (C.side p) z).im q.1‖ ≤ R.width * ‖q‖ := by
      have h6 := C.isFramedCurve.isSurfacePotential.tendsto p hp
      rw [C.limit_eq p hp] at h6
      filter_upwards [h6.norm.eventually_le_const (by simpa using R.width_pos)] with z hz q
      refine le_trans (Eq.trans_le ?_ (ContinuousLinearMap.le_of_opNorm_le _ hz q.1))
        (mul_le_mul_of_nonneg_left (norm_fst_le q) R.width_pos.le)
      rw [← norm_neg]
      congr 1
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', sub_apply,
        smul_apply, smul_eq_mul]
      ring
    simpa using List.isChain_reverse.2 (C.isRigidGraph.isRegularChain.isChain hp
      (fun s => (hS s).periodic) R.width_pos.le h5 (right_mem_Icc.2 zero_le_one)
      (ha.eventually_norm_add_le hP hα hn hJ.1 R.width_pos))
  obtain ⟨j, hj, s, hs, h5⟩ := exists_polygonPath_eq
    (l := (0 :: R.steps.reverse ++ [1]).map (S p)) (by simp) x
  obtain ⟨-, h6, h7⟩ := List.isChain_iff_getElem.1 h4 j (by simpa using hj)
  rw [limitPath_eq, h5]
  simp only [List.getElem_map]
  have h8 := (C.hasCylinderBound p _ hp h6).segment (hS _) (hS _)
    (fun t => (h7 t).trans_eq (by ring)) hs
  rwa [show 4 * R.width / 2 = 2 * R.width by ring] at h8

/-- **The limits on the way from `J` to `X`** are nondegenerate. -/
theorem isNondegeneratePotential_limitPath (x : ℝ) :
    IsSymmetricLoop (limitPath R k p x) ∧ IsNondegeneratePotential (limitPath R k p x) := by
  obtain ⟨h1, h2⟩ := hasCylinderBound_limitPath hP hα hn hJ hX k hp x
  exact ⟨h1, h2.isNondegeneratePotential (by linarith [R.width_pos]) h1.contDiff⟩

end Path

end SeibergWitten.VortexSurface
