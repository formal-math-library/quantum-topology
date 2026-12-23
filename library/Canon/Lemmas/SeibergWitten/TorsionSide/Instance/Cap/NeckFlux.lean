/-
Fields of non-zero degree across a seam have no monopoles on long necks.
-/
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.NeckFlux
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamMap
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Identification

/-!
# The flux through a seam

The collar of one seam is a collar inside that of all seams, and the degree of a field against
the map dual to the seam is the flux of the field across it.  So on a closed cut manifold a
field of non-zero degree against one of these maps has no monopoles once the necks are long.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.isCollar_seam`: the collar of one seam.
* `SeibergWitten.TorsionSide.TorusCut.Neck.degree_seamTurn_eq`: the degree as a flux.
* `SeibergWitten.TorsionSide.TorusCut.Neck.eventually_not_isMonopole_of_degree_ne_zero`: the
  vanishing.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

omit N in
/-- The collar of a seam lies in that of all seams. -/
theorem seamCollar_image_subset (k : Fin C.numSeams) :
    C.seamCollar d k '' slab 1 ⊆ C.seamRegion d 1 :=
  subset_iUnion (fun k => C.seamCollar d k '' slab 1) k

/-- **The collar of one seam.** -/
theorem isCollar_seam (h : C.IsMatched d r) (k : Fin C.numSeams) :
    IsCollar N.isFrame N.field (C.seamCollar d k '' slab 1) (C.seamHeight d) where
  toIsRotatedFlatRegion := (N.isAdaptedFrame k).isRotatedFlatRegion
    (IsMatched.isTorusCollar_seamCollar k 1) (N.field_seamCollar k)
  contMDiffOn := h.contMDiffOn_seamHeight.mono (seamCollar_image_subset k)
  frameDeriv_eq _ hx := N.frameDeriv_seamHeight h (seamCollar_image_subset k hx)
  isClosed_core := by
    convert (IsMatched.isTorusCollar_seamCollar (C := C) (d := d) k 1).isClosed_core
      (show (1 / 2 : ℝ) < 1 by norm_num) using 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      rw [mem_preimage, h.seamHeight_seamCollar k hy] at hx
      exact ⟨y, abs_le.2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy1 : y ∈ slab 1 := lt_of_le_of_lt (b := (1 / 2 : ℝ)) hy (by norm_num)
      refine ⟨⟨y, hy1, rfl⟩, ?_⟩
      rw [mem_preimage, h.seamHeight_seamCollar k hy1]
      exact abs_le.1 hy

/-- The one turn across a seam. -/
private def turn (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t + 1 / 2)

private theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private theorem deriv_turn_eq_zero {t : ℝ} (ht : 1 / 8 < |t|) : deriv turn t = 0 := by
  rcases lt_abs.1 ht with h | h
  · rw [EventuallyEq.deriv_eq (f₁ := turn) (f := fun _ => (1 : ℝ))
      (eventually_of_mem (Ioi_mem_nhds h) fun s (hs : 1 / 8 < s) =>
        Real.smoothTransition.one_of_one_le (by linarith)), deriv_const]
  · rw [EventuallyEq.deriv_eq (f₁ := turn) (f := fun _ => (0 : ℝ))
      (eventually_of_mem (Iio_mem_nhds (show t < -(1 / 8) by linarith))
        fun s (hs : s < -(1 / 8)) =>
          Real.smoothTransition.zero_of_nonpos (by linarith)), deriv_const]

private theorem deriv_turn_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    deriv turn t = 0 := by
  refine deriv_turn_eq_zero (lt_of_lt_of_le (show (1 / 8 : ℝ) < 1 / 2 by norm_num) ?_)
  by_contra hc
  exact ht (abs_le.1 (not_le.1 hc).le)

private theorem integral_deriv_turn : ∫ t in (-(1 / 2) : ℝ)..(1 / 2), deriv turn t = 1 := by
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (contDiff_turn.differentiable (by simp)) t)
    ((contDiff_turn.continuous_deriv (by simp)).intervalIntegrable _ _)]
  rw [turn, turn, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]

/-- The angular form of the map dual to a seam. -/
private theorem angularForm_seamTurn (h : C.IsMatched d r) (k : Fin C.numSeams) (x : M.carrier)
    (l : Fin 3) :
    angularForm (𝓡 3) (C.seamTurn d k) x (fun _ => N.frame l x) =
      (Pi.single 2 1 : Fin 3 → ℝ) l *
        (C.seamCollar d k '' slab 1).indicator (fun y => deriv turn (C.seamHeight d y)) x := by
  have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 :=
    IsMatched.isTorusCollar_seamCollar k 1
  have hcongr : ∀ {F : M.carrier → ℂ}, C.seamTurn d k =ᶠ[𝓝 x] F →
      angularForm (𝓡 3) (C.seamTurn d k) x (fun _ => N.frame l x) =
        angularForm (𝓡 3) F x (fun _ => N.frame l x) := fun {F} hF => by
    simp only [angularForm_apply_frame, frameDeriv, hF.eq_of_nhds, hF.mfderiv_eq]
    rfl
  by_cases hx : x ∈ C.seamCollar d k '' slab 1
  · have hW := hΦ.isOpen_image.mem_nhds hx
    have hloc : C.seamTurn d k =ᶠ[𝓝 x]
        fun y => Complex.exp (2 * π * (turn (C.seamHeight d y) : ℂ) * Complex.I) := by
      filter_upwards [hW] with y hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [C.seamTurn_seamCollar d k hz, h.seamHeight_seamCollar k hz]
      simp [turn]
    have hτ : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (C.seamHeight d) x :=
      (h.contMDiffOn_seamHeight.contMDiffAt
        ((IsMatched.isOpen_seamRegion 1).mem_nhds (seamCollar_image_subset k hx))).mdifferentiableAt
          (by simp)
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => turn (C.seamHeight d y)) x :=
      ((contDiff_turn.differentiable (by simp)) _).comp_mdifferentiableAt hτ
    have hd := (contDiff_turn.differentiable (by simp)) (C.seamHeight d x)
    rw [hcongr hloc, angularForm_exp_apply (𝓡 3) hg, indicator_of_mem hx,
      ← N.frameDeriv_seamHeight h (seamCollar_image_subset k hx) l]
    unfold frameDeriv
    rw [show (fun y => turn (C.seamHeight d y)) = turn ∘ C.seamHeight d from rfl,
      mfderiv_comp x hd.mdifferentiableAt hτ, mfderiv_eq_fderiv,
      hd.hasDerivAt.hasFDerivAt.fderiv]
    exact ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) _ _
  · have hK := hΦ.isClosed_core (show (1 / 4 : ℝ) < 1 by norm_num)
    have hxK : x ∈ (C.seamCollar d k '' {y | |y 2| ≤ 1 / 4})ᶜ :=
      fun ⟨y, hy, e⟩ => hx ⟨y, lt_of_le_of_lt (b := (1 / 4 : ℝ)) hy (by norm_num), e⟩
    have hloc : C.seamTurn d k =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyW : y ∈ C.seamCollar d k '' slab 1
      · obtain ⟨z, hz, rfl⟩ := hyW
        have hz4 : 1 / 4 < |z 2| := not_le.1 fun hle => hy ⟨z, hle, rfl⟩
        rw [C.seamTurn_seamCollar d k hz]
        rcases lt_abs.1 hz4 with hp | hp
        · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
          push_cast
          exact Complex.exp_two_pi_mul_I
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
          simp
      · exact collarExtend_of_notMem _ _ hyW
    rw [hcongr hloc, angularForm_apply_frame, frameDeriv_fun_const, indicator_of_notMem hx]
    simp

/-- **The degree against the map dual to a seam is the flux across it.** -/
theorem degree_seamTurn_eq [CompactSpace M.carrier] (h : C.IsMatched d r) (k : Fin C.numSeams)
    {u : M.Field} (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))) (hu0 : ∀ x, u x ≠ 0) :
    IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u =
      (4 * π * ∫ t in (-(1 / 2) : ℝ)..(1 / 2), neckBump t)⁻¹ *
        ∫ x, areaComponent N.frame (direction N.isFrame u) 0 1 x *
          (C.seamCollar d k '' slab 1).indicator (fun y => neckBump (C.seamHeight d y)) x
          ∂frameVolume N.frame := by
  rw [degree_eq_integral_of_horizontal M.orientation N.isFrame N.orientation_eq N.isFrame
    (C.contMDiff_seamTurn d k) hu hu0 isCompact_univ (fun x hx => absurd (mem_univ x) hx)]
  have hsum : ∀ x, ∑ l : Fin 3, angularForm (𝓡 3) (C.seamTurn d k) x (fun _ => N.frame l x) *
      areaComponent N.frame (direction N.isFrame u) (l + 1) (l + 2) x =
      areaComponent N.frame (direction N.isFrame u) 0 1 x *
        (C.seamCollar d k '' slab 1).indicator (fun y => deriv turn (C.seamHeight d y)) x :=
    fun x => by
      simp [N.angularForm_seamTurn h k, Fin.sum_univ_three]
      ring
  simp only [hsum]
  rw [(N.isCollar_seam h k).integral_areaComponent_mul_indicator
      (SeibergWitten.contMDiff_direction N.isFrame u hu hu0)
      (fun x => dotProduct_direction_self N.isFrame u (hu0 x))
      (contDiff_turn.deriv' (n := ∞)) fun _ => deriv_turn_eq_zero_of_notMem,
    integral_deriv_turn]
  ring

/-- **No monopoles on long necks**: a field of non-zero degree against the map dual to a seam has
none for the perturbations which are `r` times the direction on the collar and bounded off it. -/
theorem eventually_not_isMonopole_of_degree_ne_zero [CompactSpace M.carrier]
    (h : C.IsMatched d r) {θ : M.carrier → Fin 3 → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ i x, frameCurl N.isFrame (fun l y => θ y l) i x = 0)
    (hθU : ∀ x ∈ C.seamRegion d 1, θ x = direction N.isFrame N.field x)
    {u : M.Field} (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier))) (hu0 : ∀ x, u x ≠ 0)
    {k : Fin C.numSeams}
    (hk : IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0) (B : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ (η : M.TwoForm)
        (c : Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame
          (isNeckProfile_cappedProfile m))),
      (∀ x ∈ C.seamRegion d 1, ∀ i : Fin 3,
        η x ![stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame (i + 1) x,
          stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame (i + 2) x] =
          r * direction N.isFrame N.field x i) →
      (∀ i : Fin 3, MemLp (fun x =>
        η x ![stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame (i + 1) x,
          stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m) N.frame (i + 2) x]) 2
        (frameVolume (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile m)
          N.frame))) →
      (∫ x in (C.seamRegion d 1)ᶜ, ∑ i, η x ![N.frame (i + 1) x, N.frame (i + 2) x] ^ 2
          ∂frameVolume N.frame) ≤ B →
      ¬ IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile m))
        u η c :=
  IsCollar.eventually_not_isMonopole_of_flux (N.isCollar h) (N.isCollar_seam h k)
    (seamCollar_image_subset k) finrank_euclideanSpace_fin N.contMDiff_direction
    (fun x => by
      rw [← Fin.sum_univ_three fun i => direction N.isFrame N.field x i ^ 2]
      exact N.sum_direction_sq x)
    hθ hθc hθU hu hu0
    (fun h0 => hk (by rw [N.degree_seamTurn_eq h k hu hu0, h0, mul_zero])) r B

end SeibergWitten.TorsionSide.TorusCut.Neck

end
