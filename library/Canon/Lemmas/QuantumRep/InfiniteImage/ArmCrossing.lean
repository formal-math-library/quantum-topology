/-
The twist of a twist arm on a framed link crossing the arm once: the framing factor.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.SlideStrip
import Canon.Lemmas.QuantumRep.InfiniteImage.TwistArm
import Canon.Lemmas.Skein.ChartMovingPiece
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.StraightWindowOpens
import Canon.Lemmas.Skein.WindowOpens

/-!
# A framed link crossing a twist arm once

Let `D` be a twist arm of the open subset `U` of `ℝ³` (`Surface.IsTwistArm`), with chart `χ` of
positive Jacobian determinant, and let `L` be a framed link of `U` one of whose bands crosses the
arm once: its core enters the core `C` of the arm along one window of its parameter, where the
first chart coordinate is strictly monotone and changes sign, and neither this core elsewhere nor
the other cores meet `C`.  Then the twist of the arm multiplies the class of `L` in the Kauffman
bracket skein module of `U` by `-A³`: the image of `L` is isotopic to `L` with one full turn put
into the band, by sliding the twisted piece of the band back to its place, and a full turn of a
band is the framing relation (`Skein.SkeinModule.mk_eq_zpow_smul_of_tube_turn_opens`).

## Main statements

* `Surface.IsTwistArm.armTwist_symm`, `Surface.IsTwistArm.injOn_symm`,
  `Surface.IsTwistArm.det_fderiv_symm_pos`: the twist in the inverse chart; the inverse chart is
  injective, with positive Jacobian determinant.
* `Surface.IsTwistArm.map_diffeomorph_mk_of_straight`: the framing factor for a band which is a
  straight strip in the chart.
* `Surface.IsTwistArm.map_diffeomorph_mk_of_crossing`: the framing factor for a band crossing the
  arm once.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

namespace IsTwistArm

variable {U D C : Set (EuclideanSpace ℝ (Fin 3))}
  {χ χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {δ a r : ℝ}
  (h : IsTwistArm U D C χ χ' δ a r)

include h

/-- The inverse chart of a twist arm is injective. -/
theorem injOn_symm : InjOn χ' (twistBall δ r) :=
  LeftInvOn.injOn h.rightInvOn

/-- The twist of an arm, on the image of the inverse chart, is the model twist. -/
theorem armTwist_symm {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall δ r) :
    armTwist D χ χ' a (χ' p) = χ' (axisTwist (twistAngle a) p) := by
  have hq : χ' p ∈ D := h.mapsTo_symm hp
  have h1 := h.apply_armTwist hq
  rw [h.rightInvOn hp] at h1
  rw [← h1]
  exact (h.leftInvOn (h.armTwist_mem_iff.2 hq)).symm

/-- The inverse chart sends the points of first coordinate less than the half width, in
absolute value, into the core. -/
theorem symm_mem_of_abs_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall δ r)
    (h0 : |p 0| < a) : χ' p ∈ C := by
  by_contra hC
  have h1 := h.le_abs _ (h.mapsTo_symm hp) hC
  rw [h.rightInvOn hp] at h1
  linarith

/-- The chart is differentiable on the arm. -/
theorem differentiableAt {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ D) :
    DifferentiableAt ℝ χ q :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)

/-- The inverse chart is differentiable on the slab of the ball. -/
theorem differentiableAt_symm {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall δ r) :
    DifferentiableAt ℝ χ' p :=
  (h.contDiffOn_symm.contDiffAt ((isOpen_twistBall δ r).mem_nhds hp)).differentiableAt (by simp)

/-- Near a point of the slab of the ball, the chart undoes the inverse chart. -/
theorem eventually_apply_symm {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall δ r) :
    ∀ᶠ y in 𝓝 p, χ (χ' y) = y := by
  filter_upwards [(isOpen_twistBall δ r).mem_nhds hp] with y hy using h.rightInvOn hy

/-- The inverse chart is an immersion. -/
theorem injective_fderiv_symm {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall δ r) :
    Injective (fderiv ℝ χ' p) :=
  Skein.injective_fderiv_of_eventually_leftInverse (h.differentiableAt_symm hp)
    (h.differentiableAt (h.mapsTo_symm hp)) (h.eventually_apply_symm hp)

/-- If the chart of a twist arm has positive Jacobian determinant, so has the inverse chart. -/
theorem det_fderiv_symm_pos
    (hdet : ∀ q ∈ D, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ q (EuclideanSpace.single j (1 : ℝ)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ twistBall δ r) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ' p (EuclideanSpace.single j (1 : ℝ)) := by
  have h1 : HasFDerivAt (fun y => χ (χ' y)) ((fderiv ℝ χ (χ' p)).comp (fderiv ℝ χ' p)) p :=
    (h.differentiableAt (h.mapsTo_symm hp)).hasFDerivAt.comp p
      (h.differentiableAt_symm hp).hasFDerivAt
  have h2 : HasFDerivAt (fun y => χ (χ' y))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq (h.eventually_apply_symm hp)
  have h3 := h1.unique h2
  have hcomp : ∀ f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun j => f (EuclideanSpace.single j (1 : ℝ))) =
        LinearMap.det (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    intro f
    have h4 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp
      (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [Module.Basis.det_self, mul_one] at h4
    rw [← h4]
    congr 1
    funext j
    simp
  have h4 := hdet _ (h.mapsTo_symm hp)
  rw [hcomp] at h4 ⊢
  have h5 : LinearMap.det ((fderiv ℝ χ (χ' p) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) *
      LinearMap.det ((fderiv ℝ χ' p :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [← LinearMap.det_comp]
    have h6 : ((fderiv ℝ χ (χ' p) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
        ((fderiv ℝ χ' p : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id :=
      LinearMap.ext fun v => DFunLike.congr_fun h3 v
    rw [h6, LinearMap.det_id]
  by_contra hneg
  have h6 := mul_nonpos_of_nonneg_of_nonpos h4.le (not_lt.1 hneg)
  linarith

section Opens

variable (hU : IsOpen U)

open Skein Skein.StripTurn in
/-- **The twist of an arm on a band which is a straight strip in the chart.**  Let a band of the
framed link `L` cross a twist arm as a straight strip in the inverse chart `χ'`: in the parameter
`t` (an affine function of the parameter of the band), for `|t| ≤ T`, its cross-section is the
segment `χ' (Y t, P t + s • (w, 0))`, `|s| ≤ 1`, where `Y` is increasing, `Y t ≤ -a` for
`t ≤ -3` and `a ≤ Y t` for `3 ≤ t`, so that the band crosses the twisted slab for `|t| < 3`.  Let
the rest of the link avoid the core of the arm and lie in a set `O₂` disjoint from a set `O₁`
containing the image of the tube of squares of half side `12 w` about the strip, `|t| ≤ 3`.
Then the twist of the arm multiplies the class of `L` by `-A³`. -/
theorem map_diffeomorph_mk_of_straight
    (hdet : ∀ q ∈ D, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ q (EuclideanSpace.single j (1 : ℝ)))
    (R : Type*) [CommRing R] (A : Rˣ)
    {L : FramedLink (𝓡 3) (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))} {n : ℕ}
    {b : Fin n → ℝ × ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))}
    (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set _) = bandSet b) (i₀ : Fin n)
    {T T' : ℝ} (hT : 3 < T) (hT' : T < T') {Y : ℝ → ℝ} {P : ℝ → ℝ × ℝ}
    (hY : ContDiffOn ℝ ∞ Y (Ioo (-T') T')) (hP : ContDiffOn ℝ ∞ P (Ioo (-T') T'))
    (hY' : ∀ t ∈ Ioo (-T') T', 0 < deriv Y t)
    (hneg : ∀ t ∈ Ioo (-T') T', t ≤ -3 → Y t ≤ -a) (hpos : ∀ t ∈ Ioo (-T') T', 3 ≤ t → a ≤ Y t)
    {w : ℝ} (hw : 0 < w)
    (hsq : ∀ t ∈ Ioo (-T') T', ∀ z₁ z₂ : ℝ, |z₁| ≤ 12 * w → |z₂| ≤ 12 * w →
      !₂[Y t, (P t).1 + z₁, (P t).2 + z₂] ∈ twistBall δ r)
    {t₀ c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hwin : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₀ (t₀ + c₀ * t, s) : EuclideanSpace ℝ (Fin 3)) = χ' !₂[Y t, (P t).1 + s * w, (P t).2])
    {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 3))} (hO : Disjoint O₁ O₂)
    (htube : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ z₁ z₂ : ℝ, |z₁| ≤ 12 * w → |z₂| ≤ 12 * w →
      χ' !₂[Y t, (P t).1 + z₁, (P t).2 + z₂] ∈ O₁)
    (hfar : ∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 →
      (i ≠ i₀ ∨ ∀ k : ℤ, ∀ t ∈ Ioo (-T) T, τ + k ≠ t₀ + c₀ * t) →
        (b i (τ, s) : EuclideanSpace ℝ (Fin 3)) ∈ O₂ \ C) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens _)
        ((Manifold.Orientation.euclidean 3).restrictOpens _) R A (h.diffeomorph hU)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens _) R A L) =
      (-(A : R) ^ 3) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens _) R A L := by
  classical
  set o := (Manifold.Orientation.euclidean 3).restrictOpens
    (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) with ho
  set F := h.diffeomorph hU with hFdef
  have hZ : IsOpen (twistBall δ r) := isOpen_twistBall δ r
  have hTpos : 0 < T := by linarith
  have hTJ : Icc (-T) T ⊆ Ioo (-T') T' := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3J : Icc (-3 : ℝ) 3 ⊆ Ioo (-T') T' := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hYmono : StrictMonoOn Y (Ioo (-T') T') :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hY.continuousOn
      (fun t ht => hY' t (interior_subset ht))
  have hYinj : InjOn Y (Ioo (-T') T') := hYmono.injOn
  -- the two angle functions
  set θ : ℝ → ℝ := fun t => twistAngle a (Y t) with hθdef
  set Yc : ℝ := (Y (-2) + Y 2) / 2 with hYc
  set a' : ℝ := (Y 2 - Y (-2)) / 2 with ha'
  have hm2 : (-2 : ℝ) ∈ Ioo (-T') T' := ⟨by linarith, by linarith⟩
  have h2J : (2 : ℝ) ∈ Ioo (-T') T' := ⟨by linarith, by linarith⟩
  have ha'pos : 0 < a' := by
    have h1 := hYmono hm2 h2J (by norm_num)
    rw [ha']
    linarith
  set θ' : ℝ → ℝ := fun t => twistAngle a' (Y t - Yc) with hθ'def
  have hθ : ContDiffOn ℝ ∞ θ (Ioo (-T') T') := (contDiff_twistAngle a).comp_contDiffOn hY
  have hθ' : ContDiffOn ℝ ∞ θ' (Ioo (-T') T') :=
    (contDiff_twistAngle a').comp_contDiffOn (hY.sub contDiffOn_const)
  have hθ'low : ∀ t ∈ Ioo (-T') T', t ≤ -2 → θ' t = 0 := by
    intro t ht h2
    have h1 := hYmono.monotoneOn ht hm2 h2
    refine twistAngle_of_le ha'pos ?_
    rw [hYc, ha']
    linarith
  have hθ'high : ∀ t ∈ Ioo (-T') T', 2 ≤ t → θ' t = 2 * Real.pi := by
    intro t ht h2
    have h1 := hYmono.monotoneOn h2J ht h2
    refine twistAngle_of_ge ha'pos ?_
    rw [hYc, ha']
    linarith
  have hext : ∀ t ∈ Ioo (-T') T', 3 ≤ |t| → θ t = θ' t ∧ (θ t = 0 ∨ θ t = 2 * Real.pi) := by
    intro t ht h3
    rcases _root_.le_abs.1 h3 with h4 | h4
    · have h5 : θ t = 2 * Real.pi := twistAngle_of_ge h.pos (hpos t ht h4)
      exact ⟨h5.trans (hθ'high t ht (by linarith)).symm, Or.inr h5⟩
    · have h5 : θ t = 0 := twistAngle_of_le h.pos (hneg t ht (by linarith))
      exact ⟨h5.trans (hθ'low t ht (by linarith)).symm, Or.inl h5⟩
  -- the sliding strips
  set S : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := slideStrip Y P θ θ' w with hSdef
  have hS0 : ∀ t s, S (0, t, s) = axisTwist (twistAngle a) !₂[Y t, (P t).1 + s * w, (P t).2] :=
    fun t s => slideStrip_zero Y P (twistAngle a) θ' w t s
  have hS1 : ∀ t s, S (1, t, s) = graphStrip Y P (fun t => planeRot (θ' t) (w, 0)) (t, s) :=
    fun t s => slideStrip_one Y P θ θ' w t s
  have hS00 : ∀ u t s, S (u, t, s) 0 = Y t := fun u t s => by simp [hSdef, slideStrip]
  have hSext : ∀ t ∈ Ioo (-T') T', 3 ≤ |t| → ∀ u s,
      S (u, t, s) = !₂[Y t, (P t).1 + s * w, (P t).2] := fun t ht h3 u s =>
    slideStrip_of_eq (hext t ht h3).1 (hext t ht h3).2 u s
  have hsw : ∀ s : ℝ, |s| ≤ 2 → |s * w| ≤ 12 * w := fun s hs => by
    rw [abs_mul, abs_of_pos hw]
    nlinarith
  have h0w : |(0 : ℝ)| ≤ 12 * w := by
    rw [abs_zero]
    positivity
  have hSZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-T') T', ∀ s : ℝ, |s| ≤ 2 →
      S (u, t, s) ∈ twistBall δ r := fun u hu t ht s hs =>
    slideStrip_mem_twistBall (fun z₁ z₂ hz₁ hz₂ =>
      hsq t ht z₁ z₂ (hz₁.trans (hsw s hs)) (hz₂.trans (hsw s hs))) hu
  have hstrZ : ∀ t ∈ Ioo (-T') T', ∀ s : ℝ, |s| ≤ 1 →
      !₂[Y t, (P t).1 + s * w, (P t).2] ∈ twistBall δ r := by
    intro t ht s hs
    have h1 := hsq t ht (s * w) 0 (hsw s (by linarith)) h0w
    rwa [add_zero] at h1
  have hSsm : ContDiffOn ℝ ∞ S {q | q.2.1 ∈ Ioo (-T') T'} := contDiffOn_slideStrip hY hP hθ hθ'
  -- the twist
  have hFfix : ∀ y : (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))),
      (y : EuclideanSpace ℝ (Fin 3)) ∉ C → F y = y := fun y hy =>
    Subtype.ext (h.armTwist_of_notMem hy)
  have hFwin : ∀ p ∈ twistBall δ r,
      ∀ y : (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))),
        (y : EuclideanSpace ℝ (Fin 3)) = χ' p →
          (F y : EuclideanSpace ℝ (Fin 3)) = χ' (axisTwist (twistAngle a) p) := by
    intro p hp y hy
    rw [hFdef, h.diffeomorph_coe, hy]
    exact h.armTwist_symm hp
  have hFo : o.Preserves o F := h.preserves_diffeomorph hU o
  set bF : Fin n → ℝ × ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :=
    fun i p => F (b i p) with hbFdef
  have hbF : IsBandFamily (𝓡 3) bF := hb.comp_of_preserves F.contMDiff F.injective hFo
  set LF : FramedLink (𝓡 3) (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) :=
    ⟨bandSet bF, n, bF, hbF, rfl⟩ with hLFdef
  have hmapF : SkeinModule.map o o R A F (SkeinModule.mk o R A L) = SkeinModule.mk o R A LF :=
    SkeinModule.map_mk_of_coe_eq F.contMDiff F.injective hFo
      (show bandSet bF = F '' (L : Set _) by rw [hL]; exact bandSet_comp F b)
  -- the window of the band in the two links, and the far points
  have hwinL : ∀ (τ : ℝ) (k : ℤ) (t : ℝ), t ∈ Icc (-T) T → τ + k = t₀ + c₀ * t → ∀ s : ℝ,
      |s| ≤ 1 → (b i₀ (τ, s) : EuclideanSpace ℝ (Fin 3)) =
        χ' !₂[Y t, (P t).1 + s * w, (P t).2] := by
    intro τ k t ht hk s hs
    rw [← hb.apply_add_int i₀ τ s k, hk]
    exact hwin t ht s (abs_le.1 hs)
  have hwinF : ∀ (τ : ℝ) (k : ℤ) (t : ℝ), t ∈ Icc (-T) T → τ + k = t₀ + c₀ * t → ∀ s : ℝ,
      |s| ≤ 1 → (bF i₀ (τ, s) : EuclideanSpace ℝ (Fin 3)) = χ' (S (0, t, s)) := by
    intro τ k t ht hk s hs
    rw [hS0]
    exact hFwin _ (hstrZ t (hTJ ht) s hs) _ (hwinL τ k t ht hk s hs)
  have hfarpt : ∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 →
      ¬ (i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Ioo (-T) T, τ + k = t₀ + c₀ * t) →
        (b i (τ, s) : EuclideanSpace ℝ (Fin 3)) ∈ O₂ ∧
          (b i (τ, s) : EuclideanSpace ℝ (Fin 3)) ∉ C ∧ bF i (τ, s) = b i (τ, s) := by
    intro i τ s hs hI
    have h1 : i ≠ i₀ ∨ ∀ k : ℤ, ∀ t ∈ Ioo (-T) T, τ + k ≠ t₀ + c₀ * t := by
      by_cases hi : i = i₀
      · exact Or.inr fun k t ht hk => hI ⟨hi, k, t, ht, hk⟩
      · exact Or.inl hi
    obtain ⟨h2, h3⟩ := hfar i τ s hs h1
    exact ⟨h2, h3, hFfix _ h3⟩
  -- the moving rectangle: the clamps and the parametrisation over `[0, 1] × [-1, 1]`
  set δc : ℝ := (T' - T) / T with hδc
  have hδcpos : 0 < δc := div_pos (by linarith) hTpos
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    (Real.smoothTransition q.1, T * widthClamp δc (-1 + 2 * q.2.1), widthClamp 1 q.2.2) with hΦdef
  have hΦsm : ContDiff ℝ ∞ Φ :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((contDiff_const.mul ((contDiff_widthClamp δc).comp
        (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))).prodMk
        ((contDiff_widthClamp 1).comp (contDiff_snd.comp contDiff_snd)))
  have hΦJ : ∀ q, (Φ q).2.1 ∈ Ioo (-T') T' := by
    intro q
    have h1 := abs_widthClamp_lt hδcpos (-1 + 2 * q.2.1)
    have h2 : T * (1 + δc) = T' := by
      rw [hδc]
      field_simp
      ring
    have h3 : |T * widthClamp δc (-1 + 2 * q.2.1)| < T' := by
      rw [abs_mul, abs_of_pos hTpos, ← h2]
      exact mul_lt_mul_of_pos_left h1 hTpos
    exact ⟨by linarith [(abs_lt.1 h3).1], (abs_lt.1 h3).2⟩
  have hst : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hΦs : ∀ q, |(Φ q).2.2| ≤ 2 := fun q => by
    have h1 := abs_widthClamp_lt one_pos q.2.2
    exact le_of_lt (by linarith)
  have hΦR : ∀ u x s : ℝ, 0 ≤ x → x ≤ 1 → |s| ≤ 1 →
      Φ (u, x, s) = (Real.smoothTransition u, -T + 2 * T * x, s) := by
    intro u x s hx0 hx1 hs
    have h1 : widthClamp δc (-1 + 2 * x) = -1 + 2 * x :=
      widthClamp_of_abs_le hδcpos (by rw [abs_le]; constructor <;> linarith)
    have h2 : widthClamp 1 s = s := widthClamp_of_abs_le one_pos (by linarith)
    show (Real.smoothTransition u, T * widthClamp δc (-1 + 2 * x), widthClamp 1 s) = _
    rw [h1, h2]
    congr 2
    ring
  set Afun : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => χ' (S (Φ q)) with hAdef
  have hSΦZ : ∀ q, S (Φ q) ∈ twistBall δ r := fun q => hSZ _ (hst _) _ (hΦJ q) _ (hΦs q)
  have hAsm : ContDiff ℝ ∞ Afun :=
    h.contDiffOn_symm.comp_contDiff (hSsm.comp_contDiff hΦsm hΦJ) hSΦZ
  have hAR : ∀ u x s : ℝ, 0 ≤ x → x ≤ 1 → |s| ≤ 1 →
      Afun (u, x, s) = χ' (S (Real.smoothTransition u, -T + 2 * T * x, s)) :=
    fun u x s hx0 hx1 hs => by
      show χ' (S (Φ (u, x, s))) = _
      rw [hΦR u x s hx0 hx1 hs]
  have htx : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → -T + 2 * T * x ∈ Icc (-T) T := fun x hx0 hx1 =>
    ⟨by nlinarith, by nlinarith⟩
  have hxt : ∀ t ∈ Icc (-T) T, 0 ≤ (t + T) / (2 * T) ∧ (t + T) / (2 * T) ≤ 1 ∧
      -T + 2 * T * ((t + T) / (2 * T)) = t := by
    intro t ht
    refine ⟨div_nonneg (by linarith [ht.1]) (by linarith), ?_, by field_simp; ring⟩
    rw [div_le_one (by linarith)]
    linarith [ht.2]
  have hAt : ∀ u : ℝ, ∀ t ∈ Icc (-T) T, ∀ s : ℝ, |s| ≤ 1 →
      Afun (u, (t + T) / (2 * T), s) = χ' (S (Real.smoothTransition u, t, s)) := by
    intro u t ht s hs
    obtain ⟨h1, h2, h3⟩ := hxt t ht
    rw [hAR u _ s h1 h2 hs, h3]
  have hmemW : ∀ (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ (fun q : ℝ × ℝ => Afun (u, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ↔
        ∃ t ∈ Icc (-T) T, ∃ s ∈ Icc (-1 : ℝ) 1, x = χ' (S (Real.smoothTransition u, t, s)) := by
    intro u x
    constructor
    · rintro ⟨⟨x', s⟩, ⟨⟨hx0, hx1⟩, hs⟩, rfl⟩
      exact ⟨_, htx x' hx0 hx1, s, hs, hAR u x' s hx0 hx1 (abs_le.2 hs)⟩
    · rintro ⟨t, ht, s, hs, rfl⟩
      obtain ⟨h1, h2, -⟩ := hxt t ht
      exact ⟨((t + T) / (2 * T), s), ⟨⟨h1, h2⟩, hs⟩, hAt u t ht s (abs_le.2 hs)⟩
  -- the hypotheses of the replacement of the window
  have hwinA : ∀ x s : ℝ, 0 ≤ x → x ≤ 1 → |s| ≤ 1 →
      (bF i₀ (t₀ + c₀ * (-T) + c₀ * (2 * T) * x, 1 * s) : EuclideanSpace ℝ (Fin 3)) =
        Afun (0, x, s) := by
    intro x s hx0 hx1 hs
    rw [hAR 0 x s hx0 hx1 hs, Real.smoothTransition.zero, one_mul]
    exact hwinF _ 0 _ (htx x hx0 hx1) (by push_cast; ring) s hs
  have hε2 : 2 * T * ((T - 3) / (2 * T)) = T - 3 := by
    field_simp
  have hendA : ∀ u x s : ℝ, 0 ≤ x → x ≤ 1 →
      x ≤ (T - 3) / (2 * T) ∨ 1 - (T - 3) / (2 * T) ≤ x → |s| ≤ 1 →
        Afun (u, x, s) = Afun (0, x, s) := by
    intro u x s hx0 hx1 hx hs
    have h3 : 3 ≤ |-T + 2 * T * x| := by
      rcases hx with hx | hx
      · have h4 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * T)
        exact _root_.le_abs.2 (Or.inr (by linarith))
      · have h4 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ 2 * T)
        exact _root_.le_abs.2 (Or.inl (by linarith))
    rw [hAR u x s hx0 hx1 hs, hAR 0 x s hx0 hx1 hs, hSext _ (hTJ (htx x hx0 hx1)) h3,
      hSext _ (hTJ (htx x hx0 hx1)) h3]
  have hinjA : ∀ u ∈ Icc (0 : ℝ) 1,
      InjOn (fun q : ℝ × ℝ => Afun (u, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro u - ⟨x, s⟩ ⟨⟨hx0, hx1⟩, hs⟩ ⟨x', s'⟩ ⟨⟨hx0', hx1'⟩, hs'⟩ heq
    have heq' : Afun (u, x, s) = Afun (u, x', s') := heq
    rw [hAR u x s hx0 hx1 (abs_le.2 hs), hAR u x' s' hx0' hx1' (abs_le.2 hs')] at heq'
    have h1 := h.injOn_symm
      (hSZ _ (hst u) _ (hTJ (htx x hx0 hx1)) s (by linarith [abs_le.2 hs]))
      (hSZ _ (hst u) _ (hTJ (htx x' hx0' hx1')) s' (by linarith [abs_le.2 hs'])) heq'
    have h2 := injOn_slideStrip (P := P) (θ := θ) (θ' := θ') hYinj hw.ne'
      (Real.smoothTransition u)
      (show ((-T + 2 * T * x, s) : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.1 ∈ Ioo (-T') T'} from
        hTJ (htx x hx0 hx1))
      (show ((-T + 2 * T * x', s') : ℝ × ℝ) ∈ {q : ℝ × ℝ | q.1 ∈ Ioo (-T') T'} from
        hTJ (htx x' hx0' hx1')) h1
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h5 : x = x' := by
      have h6 : 2 * T * (x - x') = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h7 | h7
      · linarith
      · linarith
    rw [h5, h4]
  have hrestA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 →
        (bF i (τ, s) : EuclideanSpace ℝ (Fin 3)) = Afun (u, p) →
          ∃ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
            (bF i (τ, s) : EuclideanSpace ℝ (Fin 3)) = Afun (0, p') := by
    rintro u - ⟨x, s'⟩ ⟨⟨hx0, hx1⟩, hs'⟩ i τ s hs heq
    by_cases hI : i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Ioo (-T) T, τ + k = t₀ + c₀ * t
    · obtain ⟨rfl, k, t, ht, hk⟩ := hI
      have ht' := Ioo_subset_Icc_self ht
      obtain ⟨h1, h2, -⟩ := hxt t ht'
      refine ⟨((t + T) / (2 * T), s), ⟨⟨h1, h2⟩, abs_le.1 hs⟩, ?_⟩
      rw [hAt 0 t ht' s hs, Real.smoothTransition.zero]
      exact hwinF τ k t ht' hk s hs
    · obtain ⟨hyO, hyC, hFy⟩ := hfarpt i τ s hs hI
      have hs'1 : |s'| ≤ 1 := abs_le.2 hs'
      have htT := htx x hx0 hx1
      have heq' : (bF i (τ, s) : EuclideanSpace ℝ (Fin 3)) = Afun (u, x, s') := heq
      rw [hAR u x s' hx0 hx1 hs'1] at heq'
      by_cases h3 : 3 ≤ |-T + 2 * T * x|
      · refine ⟨(x, s'), ⟨⟨hx0, hx1⟩, hs'⟩, ?_⟩
        rw [heq', hAR 0 x s' hx0 hx1 hs'1, hSext _ (hTJ htT) h3, hSext _ (hTJ htT) h3]
      · exfalso
        rw [not_le, abs_lt] at h3
        have hqZ := hSZ _ (hst u) _ (hTJ htT) s' (by linarith)
        rw [hFy] at heq'
        have habs : a ≤ |Y (-T + 2 * T * x)| := by
          by_contra hlt
          rw [not_le] at hlt
          refine hyC ?_
          rw [heq']
          refine h.symm_mem_of_abs_lt hqZ ?_
          rwa [hS00]
        have hθt : θ (-T + 2 * T * x) = 0 ∨ θ (-T + 2 * T * x) = 2 * Real.pi := by
          rcases _root_.le_abs.1 habs with h4 | h4
          · exact Or.inr (twistAngle_of_ge h.pos h4)
          · exact Or.inl (twistAngle_of_le h.pos (by linarith))
        have hq := slideStrip_of_eq_zero_or (Y := Y) (P := P) (θ' := θ') (w := w) hθt
          (Real.smoothTransition u) s'
        have hle : ∀ c : ℝ, |c| ≤ 1 → |s' * (w * c)| ≤ 12 * w := by
          intro c hc
          rw [abs_mul, abs_mul, abs_of_pos hw]
          have h5 : |s'| * (w * |c|) ≤ 1 * (w * 1) :=
            mul_le_mul hs'1 (mul_le_mul_of_nonneg_left hc hw.le) (by positivity) zero_le_one
          linarith
        have hO1 : χ' (S (Real.smoothTransition u, -T + 2 * T * x, s')) ∈ O₁ := by
          rw [hSdef, hq]
          exact htube _ ⟨h3.1.le, h3.2.le⟩ _ _ (hle _ (Real.abs_cos_le_one _))
            (hle _ (Real.abs_sin_le_one _))
        rw [← heq'] at hO1
        exact Set.disjoint_left.1 hO hO1 hyO
  have himmA : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Injective (fderiv ℝ (fun q : ℝ × ℝ => Afun (u, q)) p) := by
    rintro u - ⟨x, s⟩ ⟨⟨hx0, hx1⟩, hs⟩
    have htT := htx x hx0 hx1
    have htJ := hTJ htT
    -- the strip at the time `u`
    set Su : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => S (Real.smoothTransition u, q)
      with hSu
    have hSud : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (-T') T' → DifferentiableAt ℝ Su q := by
      intro q hq
      have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.2.1 ∈ Ioo (-T') T'} :=
        isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
      have h1 : ContDiffAt ℝ ∞ S (Real.smoothTransition u, q) :=
        hSsm.contDiffAt (hopen.mem_nhds hq)
      have h2 : ContDiffAt ℝ ∞ Su q := h1.comp q (contDiffAt_const.prodMk contDiffAt_id)
      exact h2.differentiableAt (by simp)
    have hYd : HasDerivAt Y (deriv Y (-T + 2 * T * x)) (-T + 2 * T * x) :=
      ((hY.contDiffAt (isOpen_Ioo.mem_nhds htJ)).differentiableAt (by simp)).hasDerivAt
    have hSuinj : Injective (fderiv ℝ Su (-T + 2 * T * x, s)) :=
      injective_fderiv_slideStrip hYd (hY' _ htJ).ne' hw.ne' (hSud (-T + 2 * T * x, s) htJ)
    -- the affine change of the parameter
    set g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => Su (-T + 2 * T * q.1, 1 * q.2) with hg
    have hgd : DifferentiableAt ℝ g (x, s) := by
      have h1 : DifferentiableAt ℝ Su (-T + 2 * T * x, 1 * s) := by
        rw [one_mul]
        exact hSud (-T + 2 * T * x, s) htJ
      have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ((-T + 2 * T * q.1, 1 * q.2) : ℝ × ℝ))
          (x, s) := by fun_prop
      exact DifferentiableAt.comp (x, s) (g := Su)
        (f := fun q : ℝ × ℝ => ((-T + 2 * T * q.1, 1 * q.2) : ℝ × ℝ)) h1 h2
    have hginj : Injective (fderiv ℝ g (x, s)) :=
      WindowReplacement.injective_fderiv_comp_affine (S := Su) (a := -T) (c := 2 * T) (e := 1)
        (q := (x, s)) (by positivity) one_ne_zero
        (by rw [one_mul]; exact hSud (-T + 2 * T * x, s) htJ) (by rw [one_mul]; exact hSuinj)
    -- the inverse chart
    have hgZ : g (x, s) ∈ twistBall δ r := by
      show S (Real.smoothTransition u, -T + 2 * T * x, 1 * s) ∈ _
      rw [one_mul]
      exact hSZ _ (hst u) _ htJ s (by linarith [abs_le.2 hs])
    have hcomp : HasFDerivAt (fun q => χ' (g q))
        ((fderiv ℝ χ' (g (x, s))).comp (fderiv ℝ g (x, s))) (x, s) :=
      (h.differentiableAt_symm hgZ).hasFDerivAt.comp (x, s) hgd.hasFDerivAt
    have hev : (fun q : ℝ × ℝ => Afun (u, q)) =ᶠ[𝓝 (x, s)] fun q => χ' (g q) := by
      have hnx : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, s), |-1 + 2 * q.1| < 1 + δc / 2 := by
        have hc : Continuous fun q : ℝ × ℝ => |-1 + 2 * q.1| := by fun_prop
        refine hc.continuousAt.eventually (gt_mem_nhds ?_)
        show |-1 + 2 * x| < 1 + δc / 2
        rw [abs_lt]
        constructor <;> linarith
      have hns : ∀ᶠ q : ℝ × ℝ in 𝓝 (x, s), |q.2| < 1 + 1 / 2 := by
        have hc : Continuous fun q : ℝ × ℝ => |q.2| := by fun_prop
        refine hc.continuousAt.eventually (gt_mem_nhds ?_)
        show |s| < 1 + 1 / 2
        linarith [abs_le.2 hs]
      filter_upwards [hnx, hns] with q hq1 hq2
      have h1 : widthClamp δc (-1 + 2 * q.1) = -1 + 2 * q.1 :=
        widthClamp_of_abs_le hδcpos hq1.le
      have h2 : widthClamp 1 q.2 = q.2 := widthClamp_of_abs_le one_pos hq2.le
      show χ' (S (Real.smoothTransition u, T * widthClamp δc (-1 + 2 * q.1), widthClamp 1 q.2)) =
        χ' (S (Real.smoothTransition u, -T + 2 * T * q.1, 1 * q.2))
      have e : T * (-1 + 2 * q.1) = -T + 2 * T * q.1 := by ring
      rw [h1, h2, one_mul, e]
    rw [hev.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.coe_comp]
    exact (h.injective_fderiv_symm hgZ).comp hginj
  -- the isotopy
  obtain ⟨K₁, hiso, hK₁⟩ := FramedLink.exists_bandIsotopic_of_window (U := ⟨U, hU⟩) hbF (K := LF)
    rfl
    i₀ Afun hAsm (ε := (T - 3) / (2 * T)) (div_pos (by linarith) (by linarith))
    (α := t₀ + c₀ * (-T)) (w := c₀ * (2 * T)) (e := 1) (mul_ne_zero hc₀ (by positivity))
    (by simp) (fun u _ p _ => h.subset (h.mapsTo_symm (hSΦZ _))) hwinA hendA himmA hinjA hrestA
  -- the tube about the straight strip
  have hball : ∀ p ∈ standardBall, |4 * (p 1 * w - p 2 * 0)| ≤ 12 * w ∧
      |4 * (p 1 * 0 + p 2 * w)| ≤ 12 * w := by
    intro p hp
    have h1 := hp 1
    have h2 := hp 2
    have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    constructor
    · rw [mul_zero, sub_zero, abs_mul, abs_mul, abs_of_pos hw, h4]
      nlinarith
    · rw [mul_zero, zero_add, abs_mul, abs_mul, abs_of_pos hw, h4]
      nlinarith
  have htubeZ : tubeChart Y P (fun _ => (w, 0)) '' standardBall ⊆ twistBall δ r := by
    rintro _ ⟨p, hp, rfl⟩
    exact hsq (p 0) (h3J (abs_le.1 (hp 0))) _ _ (hball p hp).1 (hball p hp).2
  set Tset : Set (EuclideanSpace ℝ (Fin 3)) :=
    χ' '' (tubeChart Y P (fun _ => (w, 0)) '' standardBall) with hTset
  have hTmem : ∀ x, x ∈ Tset ↔ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ z₁ z₂ : ℝ, |z₁| ≤ 12 * w ∧
      |z₂| ≤ 12 * w ∧ x = χ' !₂[Y t, (P t).1 + z₁, (P t).2 + z₂] := by
    intro x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p 0, abs_le.1 (hp 0), _, _, (hball p hp).1, (hball p hp).2, rfl⟩
    · rintro ⟨t, ht, z₁, z₂, hz₁, hz₂, rfl⟩
      have h4w : (0 : ℝ) < 4 * w := by positivity
      refine ⟨_, ⟨!₂[t, z₁ / (4 * w), z₂ / (4 * w)], ?_, rfl⟩, ?_⟩
      · intro k
        fin_cases k
        · simpa using abs_le.2 ht
        · show |z₁ / (4 * w)| ≤ 3
          rw [abs_div, abs_of_pos h4w, div_le_iff₀ h4w]
          linarith
        · show |z₂ / (4 * w)| ≤ 3
          rw [abs_div, abs_of_pos h4w, div_le_iff₀ h4w]
          linarith
      · congr 1
        ext k
        fin_cases k
        · simp [StripTurn.tubeChart]
        · simp [StripTurn.tubeChart]
          field_simp
        · simp [StripTurn.tubeChart]
          field_simp
  have hTO : Tset ⊆ O₁ := by
    intro x hx
    obtain ⟨t, ht, z₁, z₂, hz₁, hz₂, rfl⟩ := (hTmem x).1 hx
    exact htube t ht z₁ z₂ hz₁ hz₂
  have hTt : ∀ q ∈ twistBall δ r, ∀ t ∈ Ioo (-T') T', q 0 = Y t → χ' q ∈ Tset →
      t ∈ Icc (-3 : ℝ) 3 := by
    intro q hq t ht hq0 hx
    obtain ⟨t', ht', z₁, z₂, hz₁, hz₂, heq⟩ := (hTmem _).1 hx
    have h1 := h.injOn_symm hq (hsq t' (h3J ht') z₁ z₂ hz₁ hz₂) heq
    have h2 : Y t = Y t' := by
      rw [← hq0, h1]
      simp
    rw [hYinj ht (h3J ht') h2]
    exact ht'
  have hgs : ∀ t s : ℝ, graphStrip Y P (fun _ => (w, 0)) (t, s) =
      !₂[Y t, (P t).1 + s * w, (P t).2] := by
    intro t s
    simp [graphStrip]
  have hstrT : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s : ℝ, |s| ≤ 1 →
      χ' !₂[Y t, (P t).1 + s * w, (P t).2] ∈ Tset := by
    intro t ht s hs
    exact (hTmem _).2 ⟨t, ht, s * w, 0, hsw s (by linarith), h0w, by rw [add_zero]⟩
  have hS1T : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s : ℝ, |s| ≤ 1 → χ' (S (1, t, s)) ∈ Tset := by
    intro t ht s hs
    refine (hTmem _).2 ⟨t, ht, s * (Real.cos (θ' t) * w - Real.sin (θ' t) * 0),
      s * (Real.sin (θ' t) * w + Real.cos (θ' t) * 0), ?_, ?_, ?_⟩
    · rw [mul_zero, sub_zero, abs_mul, abs_mul, abs_of_pos hw]
      have h5 : |s| * (|Real.cos (θ' t)| * w) ≤ 1 * (1 * w) :=
        mul_le_mul hs (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hw.le) (by positivity)
          zero_le_one
      linarith
    · rw [mul_zero, add_zero, abs_mul, abs_mul, abs_of_pos hw]
      have h5 : |s| * (|Real.sin (θ' t)| * w) ≤ 1 * (1 * w) :=
        mul_le_mul hs (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) hw.le) (by positivity)
          zero_le_one
      linarith
    · rw [hS1]
      rfl
  -- the points of the three links
  have hmemL : ∀ x, x ∈ Subtype.val '' SetLike.coe L ↔
      ∃ i τ s, |s| ≤ 1 ∧ (b i (τ, s) : EuclideanSpace ℝ (Fin 3)) = x := by
    intro x
    rw [hL]
    constructor
    · rintro ⟨_, ⟨i, τ, s, hs, rfl⟩, rfl⟩
      exact ⟨i, τ, s, hs, rfl⟩
    · rintro ⟨i, τ, s, hs, rfl⟩
      exact ⟨_, ⟨i, τ, s, hs, rfl⟩, rfl⟩
  have hmemLF : ∀ x, x ∈ Subtype.val '' SetLike.coe LF ↔
      ∃ i τ s, |s| ≤ 1 ∧ (bF i (τ, s) : EuclideanSpace ℝ (Fin 3)) = x := by
    intro x
    show x ∈ Subtype.val '' bandSet bF ↔ _
    constructor
    · rintro ⟨_, ⟨i, τ, s, hs, rfl⟩, rfl⟩
      exact ⟨i, τ, s, hs, rfl⟩
    · rintro ⟨i, τ, s, hs, rfl⟩
      exact ⟨_, ⟨i, τ, s, hs, rfl⟩, rfl⟩
  have hmemK : ∀ x, x ∈ Subtype.val '' SetLike.coe K₁ ↔
      ((∃ i τ s, |s| ≤ 1 ∧ (bF i (τ, s) : EuclideanSpace ℝ (Fin 3)) = x) ∧
        ¬ ∃ t ∈ Icc (-T) T, ∃ s ∈ Icc (-1 : ℝ) 1, x = χ' (S (0, t, s))) ∨
        ∃ t ∈ Icc (-T) T, ∃ s ∈ Icc (-1 : ℝ) 1, x = χ' (S (1, t, s)) := by
    intro x
    rw [hK₁, mem_union, mem_sdiff, hmemLF, hmemW 0, hmemW 1, Real.smoothTransition.zero,
      Real.smoothTransition.one]
  -- the three set conditions of the one-strand lemma
  have hin : Subtype.val '' SetLike.coe L ∩ Tset =
      χ' '' (graphStrip Y P (fun _ => (w, 0)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    ext x
    constructor
    · rintro ⟨hxL, hxT⟩
      obtain ⟨i, τ, s, hs, rfl⟩ := (hmemL x).1 hxL
      by_cases hI : i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Ioo (-T) T, τ + k = t₀ + c₀ * t
      · obtain ⟨rfl, k, t, ht, hk⟩ := hI
        have ht' := Ioo_subset_Icc_self ht
        have hx := hwinL τ k t ht' hk s hs
        rw [hx] at hxT ⊢
        have ht3 := hTt _ (hstrZ t (hTJ ht') s hs) t (hTJ ht') (by simp) hxT
        exact ⟨_, ⟨(t, s), ⟨ht3, abs_le.1 hs⟩, rfl⟩, by rw [hgs]⟩
      · exact absurd (hfarpt i τ s hs hI).1 fun h2 => Set.disjoint_left.1 hO (hTO hxT) h2
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      rw [hgs]
      have ht' : t ∈ Icc (-T) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨(hmemL _).2 ⟨i₀, t₀ + c₀ * t, s, abs_le.2 hs, hwin t ht' s hs⟩,
        hstrT t ht s (abs_le.2 hs)⟩
  have hin' : Subtype.val '' SetLike.coe K₁ ∩ Tset =
      χ' '' (graphStrip Y P (fun t => planeRot (θ' t) (w, 0)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    ext x
    constructor
    · rintro ⟨hxK, hxT⟩
      rcases (hmemK x).1 hxK with ⟨⟨i, τ, s, hs, rfl⟩, hnW⟩ | ⟨t, ht, s, hs, rfl⟩
      · exfalso
        by_cases hI : i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Ioo (-T) T, τ + k = t₀ + c₀ * t
        · obtain ⟨rfl, k, t, ht, hk⟩ := hI
          exact hnW ⟨t, Ioo_subset_Icc_self ht, s, abs_le.1 hs,
            hwinF τ k t (Ioo_subset_Icc_self ht) hk s hs⟩
        · obtain ⟨h1, -, h3⟩ := hfarpt i τ s hs hI
          rw [h3] at hxT
          exact Set.disjoint_left.1 hO (hTO hxT) h1
      · have ht3 := hTt _ (hSZ 1 ⟨zero_le_one, le_rfl⟩ t (hTJ ht) s (by linarith [abs_le.2 hs]))
          t (hTJ ht) (hS00 1 t s) hxT
        exact ⟨_, ⟨(t, s), ⟨ht3, hs⟩, rfl⟩, by rw [hS1]⟩
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      have ht' : t ∈ Icc (-T) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← hS1]
      exact ⟨(hmemK _).2 (Or.inr ⟨t, ht', s, hs, rfl⟩), hS1T t ht s (abs_le.2 hs)⟩
  have hout : Subtype.val '' SetLike.coe L \ Tset = Subtype.val '' SetLike.coe K₁ \ Tset := by
    ext x
    constructor
    · rintro ⟨hxL, hxT⟩
      refine ⟨(hmemK x).2 ?_, hxT⟩
      obtain ⟨i, τ, s, hs, rfl⟩ := (hmemL x).1 hxL
      by_cases hW : i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Icc (-T) T, τ + k = t₀ + c₀ * t
      · obtain ⟨rfl, k, t, ht, hk⟩ := hW
        have hx := hwinL τ k t ht hk s hs
        rw [hx] at hxT ⊢
        have h3 : 3 ≤ |t| := by
          by_contra h3
          rw [not_le, abs_lt] at h3
          exact hxT (hstrT t ⟨h3.1.le, h3.2.le⟩ s hs)
        exact Or.inr ⟨t, ht, s, abs_le.1 hs, by rw [hSext t (hTJ ht) h3]⟩
      · have hI : ¬ (i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Ioo (-T) T, τ + k = t₀ + c₀ * t) :=
          fun ⟨hi, k, t, ht, hk⟩ => hW ⟨hi, k, t, Ioo_subset_Icc_self ht, hk⟩
        obtain ⟨-, -, h3⟩ := hfarpt i τ s hs hI
        refine Or.inl ⟨⟨i, τ, s, hs, by rw [h3]⟩, ?_⟩
        rintro ⟨t, ht, s₀, hs₀, heq⟩
        have h4 := hwinF (t₀ + c₀ * t) 0 t ht (by simp) s₀ (abs_le.2 hs₀)
        have h5 : bF i (τ, s) = bF i₀ (t₀ + c₀ * t, s₀) :=
          Subtype.ext (by rw [h3, heq, h4])
        obtain ⟨hi, -, k, hk⟩ := hbF.2.2.2.1 i i₀ τ s (t₀ + c₀ * t) s₀ hs (abs_le.2 hs₀) h5
        exact hW ⟨hi, k, t, ht, hk.symm⟩
    · rintro ⟨hxK, hxT⟩
      refine ⟨(hmemL x).2 ?_, hxT⟩
      rcases (hmemK x).1 hxK with ⟨⟨i, τ, s, hs, rfl⟩, hnW⟩ | ⟨t, ht, s, hs, rfl⟩
      · by_cases hW : i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Icc (-T) T, τ + k = t₀ + c₀ * t
        · obtain ⟨rfl, k, t, ht, hk⟩ := hW
          exact absurd ⟨t, ht, s, abs_le.1 hs, hwinF τ k t ht hk s hs⟩ hnW
        · have hI : ¬ (i = i₀ ∧ ∃ k : ℤ, ∃ t ∈ Ioo (-T) T, τ + k = t₀ + c₀ * t) :=
            fun ⟨hi, k, t, ht, hk⟩ => hW ⟨hi, k, t, Ioo_subset_Icc_self ht, hk⟩
          obtain ⟨-, -, h3⟩ := hfarpt i τ s hs hI
          exact ⟨i, τ, s, hs, by rw [h3]⟩
      · have h3 : 3 ≤ |t| := by
          by_contra h3
          rw [not_le, abs_lt] at h3
          exact hxT (hS1T t ⟨h3.1.le, h3.2.le⟩ s (abs_le.2 hs))
        rw [hSext t (hTJ ht) h3]
        exact ⟨i₀, t₀ + c₀ * t, s, abs_le.2 hs, hwin t ht s hs⟩
  -- the one-strand lemma
  have hturn := SkeinModule.mk_eq_zpow_smul_of_tube_turn_opens ⟨U, hU⟩ R A hZ h.contDiffOn_symm
    (fun p hp => h.subset (h.mapsTo_symm hp)) (fun p hp => h.det_fderiv_symm_pos hdet hp)
    h.injOn_symm isOpen_Ioo h3J hY hP contDiffOn_const hY'
    (fun t _ h0 => hw.ne' (congrArg Prod.fst h0)) htubeZ hb hL (i₀ := i₀) (t₀ := t₀) (c₀ := c₀)
    (e := 1) hc₀ (by simp)
    (fun t ht s hs => by
      rw [one_mul, hgs]
      exact hwin t ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hs)
    hin hθ' (k := 1) (fun t ht => hθ'low t (h3J ⟨ht.1, by linarith [ht.2]⟩) ht.2)
    (fun t ht => by
      rw [hθ'high t (h3J ⟨by linarith [ht.1], ht.2⟩) ht.1]
      simp)
    hin' hout
  rw [hmapF, SkeinModule.mk_eq_of_isotopic o R A hiso.isotopic, hturn, zpow_one, Units.val_neg,
    Units.val_pow_eq_pow_val]

open Skein in
/-- **The twist of an arm on a framed link crossing the arm once.**  Let the chart of the twist
arm have positive Jacobian determinant, and let the framed link `L` of `U` be swept out by the
bands `b`.  Suppose that the core of the band `b i₀` lies in the arm along the window
`τ₁ ≤ τ ≤ τ₂`, shorter than a period, that its first chart coordinate has there a derivative of
constant sign `e` and changes sign between `σ₁` and `σ₂`, and that the cores of the bands meet
the core of the arm only at parameters of `b i₀` between `σ₁` and `σ₂` (modulo the period).
Then the twist of the arm multiplies the class of `L` in the Kauffman bracket skein module by
`-A³`. -/
theorem map_diffeomorph_mk_of_crossing
    (hdet : ∀ q ∈ D, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ q (EuclideanSpace.single j (1 : ℝ)))
    (R : Type*) [CommRing R] (A : Rˣ)
    {L : FramedLink (𝓡 3) (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))} {n : ℕ}
    {b : Fin n → ℝ × ℝ → (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))}
    (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set _) = bandSet b) (i₀ : Fin n)
    {τ₁ σ₁ σ₂ τ₂ : ℝ} (h1 : τ₁ < σ₁) (h2 : σ₁ < σ₂) (h3 : σ₂ < τ₂) (hlt : τ₂ - τ₁ < 1)
    (hD : ∀ τ ∈ Icc τ₁ τ₂, (b i₀ (τ, 0) : EuclideanSpace ℝ (Fin 3)) ∈ D) {e : ℝ} (he : |e| = 1)
    (hy' : ∀ τ ∈ Icc τ₁ τ₂, 0 < e * deriv (fun τ => χ (b i₀ (τ, 0)) 0) τ)
    (hσ₁ : e * χ (b i₀ (σ₁, 0)) 0 < 0) (hσ₂ : 0 < e * χ (b i₀ (σ₂, 0)) 0)
    (hoff : ∀ (i : Fin n) (τ : ℝ), (b i (τ, 0) : EuclideanSpace ℝ (Fin 3)) ∈ C →
      i = i₀ ∧ ∃ k : ℤ, τ + (k : ℝ) ∈ Ioo σ₁ σ₂) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens _)
        ((Manifold.Orientation.euclidean 3).restrictOpens _) R A (h.diffeomorph hU)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens _) R A L) =
      (-(A : R) ^ 3) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens _) R A L := by
  classical
  -- the core of the band, in `ℝ³` and in the chart
  set B : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p => (b i p : EuclideanSpace ℝ (Fin 3))
    with hBdef
  have hB : IsBandFamily (𝓡 3) B := hb.subtype_val
  obtain ⟨hBsm, -, -, -⟩ := isBandFamily_iff_fderiv.1 hB
  set κ : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => B i₀ (τ, 0) with hκ
  have hκsm : ContDiff ℝ ∞ κ := (hBsm i₀).comp (contDiff_id.prodMk contDiff_const)
  set J : Set ℝ := κ ⁻¹' D with hJdef
  have hJ : IsOpen J := h.isOpen.preimage hκsm.continuous
  have hJτ : Icc τ₁ τ₂ ⊆ J := fun τ hτ => hD τ hτ
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ => χ (κ τ) with hγdef
  have hγsm : ContDiffOn ℝ ∞ γ J := h.contDiffOn.comp hκsm.contDiffOn fun τ hτ => hτ
  set Y : ℝ → ℝ := fun τ => γ τ 0 with hYdef
  set P : ℝ → ℝ × ℝ := fun τ => (γ τ 1, γ τ 2) with hPdef
  have hproj : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun τ => γ τ k) J := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hγsm
  have hYsm : ContDiffOn ℝ ∞ Y J := hproj 0
  have hPsm : ContDiffOn ℝ ∞ P J := (hproj 1).prodMk (hproj 2)
  have hγeq : ∀ τ, !₂[Y τ, (P τ).1, (P τ).2] = γ τ := by
    intro τ
    ext k
    fin_cases k <;> rfl
  -- the windows
  set m : ℝ := (σ₁ + σ₂) / 2 with hm
  set ρ : ℝ := (σ₂ - σ₁) / 2 with hρ
  set μ : ℝ := min (σ₁ - τ₁) (τ₂ - σ₂) / 2 with hμ
  have hμpos : 0 < μ := by
    rw [hμ]
    have := lt_min (sub_pos.2 h1) (sub_pos.2 h3)
    linarith
  have hμ1 : 2 * μ ≤ σ₁ - τ₁ := by
    rw [hμ]
    linarith [min_le_left (σ₁ - τ₁) (τ₂ - σ₂)]
  have hμ2 : 2 * μ ≤ τ₂ - σ₂ := by
    rw [hμ]
    linarith [min_le_right (σ₁ - τ₁) (τ₂ - σ₂)]
  -- separation of the crossing piece of the core from the rest of the link
  obtain ⟨O₁, O₂, hO₁, hO₂, hO, hO₁core, δ₀, hδ₀, hO₂far⟩ :=
    hB.isBandGerm.exists_separation i₀ m (r := ρ) (r' := ρ + μ) (by linarith)
  -- the straight window
  obtain ⟨Ls, bs, w, hw, -, hbs, hLs, hiso, -, hwins, hfars, hsqs, htubes⟩ :=
    exists_straight_window_opens ⟨U, hU⟩ hb hL i₀ (isOpen_twistBall δ r) h.contDiffOn_symm
      (fun p hp => h.subset (h.mapsTo_symm hp)) (fun p hp => h.det_fderiv_symm_pos hdet hp)
      h.injOn_symm hJ (τ₁ := τ₁) (σ₁ := σ₁ - μ) (σ₂ := σ₂ + μ) (τ₂ := τ₂) (by linarith)
      (by linarith) (by linarith) hlt hJτ hYsm hPsm he hy'
      (fun τ hτ => by rw [hγeq]; exact h.mapsTo (hJτ hτ))
      (fun τ hτ => by rw [hγeq]; exact (h.leftInvOn (hJτ hτ)).symm)
      hO₁ (hO₂.inter h.isClosed.isOpen_compl) (ς₁ := σ₁) (ς₂ := σ₂)
      (Icc_subset_Icc (by linarith) (by linarith))
      (fun τ hτ => by
        have h4 := hO₁core (τ - m) (by
          rw [abs_le, hm, hρ]
          constructor <;> linarith [hτ.1, hτ.2])
        rwa [add_sub_cancel] at h4)
      (fun i τ hf => by
        refine ⟨hO₂far i τ 0 (by simpa using hδ₀.le) ?_, fun hC => ?_⟩
        · rcases hf with hi | hk
          · exact Or.inl hi
          · refine Or.inr fun k => ?_
            have h4 := hk (-k)
            rw [mem_Ioo, not_and_or, not_lt, not_lt] at h4
            push_cast at h4
            rcases h4 with h4 | h4
            · exact _root_.le_abs.2 (Or.inr (by rw [hm, hρ]; linarith))
            · exact _root_.le_abs.2 (Or.inl (by rw [hm, hρ]; linarith))
        · obtain ⟨hi, k, hk⟩ := hoff i τ hC
          rcases hf with hi' | hk'
          · exact hi' hi
          · exact hk' k ⟨by linarith [hk.1], by linarith [hk.2]⟩)
      one_pos
  -- the parameter `t` of the crossing: the band parameter is `m + c₀ * t`
  set l : ℝ := (σ₂ - σ₁) / 6 with hl
  have hlpos : 0 < l := by
    rw [hl]
    linarith
  have hρl : ρ = 3 * l := by
    rw [hρ, hl]
    ring
  set c₀ : ℝ := e * l with hc₀def
  have hee : e * e = 1 := by rw [← abs_mul_abs_self e, he, one_mul]
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have h4 : e * c₀ = l := by rw [hc₀def, ← mul_assoc, hee, one_mul]
    rw [h0, mul_zero] at h4
    exact hlpos.ne h4
  have habsc : |c₀| = l := by rw [hc₀def, abs_mul, he, one_mul, abs_of_pos hlpos]
  set T : ℝ := 3 + μ / l with hTdef
  set T' : ℝ := 3 + 2 * μ / l with hT'def
  have hμl : 0 < μ / l := div_pos hμpos hlpos
  have hT : 3 < T := by
    rw [hTdef]
    linarith
  have hT' : T < T' := by
    rw [hTdef, hT'def, mul_div_assoc]
    linarith
  have hlT : l * T = ρ + μ := by
    rw [hTdef, hρl]
    field_simp
  have hlT' : l * T' = ρ + 2 * μ := by
    rw [hT'def, hρl]
    field_simp
  have httabs : ∀ t : ℝ, |m + c₀ * t - m| = l * |t| := fun t => by
    rw [add_sub_cancel_left, abs_mul, habsc]
  have httJ : ∀ t ∈ Ioo (-T') T', m + c₀ * t ∈ Ioo τ₁ τ₂ := by
    intro t ht
    have h5 : |m + c₀ * t - m| < ρ + 2 * μ := by
      rw [httabs, ← hlT']
      exact mul_lt_mul_of_pos_left (abs_lt.2 ht) hlpos
    rw [abs_lt] at h5
    rw [hm, hρ] at h5
    constructor <;> linarith
  have httT : ∀ t ∈ Icc (-T) T, m + c₀ * t ∈ Icc (σ₁ - μ) (σ₂ + μ) := by
    intro t ht
    have h5 : |m + c₀ * t - m| ≤ ρ + μ := by
      rw [httabs, ← hlT]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ht) hlpos.le
    rw [abs_le] at h5
    rw [hm, hρ] at h5
    constructor <;> linarith
  have htt3 : ∀ t ∈ Icc (-3 : ℝ) 3, m + c₀ * t ∈ Icc σ₁ σ₂ := by
    intro t ht
    have h5 : |m + c₀ * t - m| ≤ ρ := by
      rw [httabs, hρl, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hlpos.le
    rw [abs_le] at h5
    rw [hm, hρ] at h5
    constructor <;> linarith
  have httinv : ∀ τ ∈ Ioo (σ₁ - μ) (σ₂ + μ), ∃ t ∈ Ioo (-T) T, τ = m + c₀ * t := by
    intro τ hτ
    refine ⟨e * (τ - m) / l, abs_lt.1 ?_, ?_⟩
    · rw [abs_div, abs_mul, he, one_mul, abs_of_pos hlpos, div_lt_iff₀ hlpos, mul_comm, hlT, abs_lt,
        hm, hρ]
      constructor <;> linarith [hτ.1, hτ.2]
    · rw [hc₀def]
      have h4 : e * l * (e * (τ - m) / l) = e * e * (τ - m) := by
        field_simp
      rw [h4, hee]
      ring
  -- the core in the parameter `t`
  have hYtsm : ContDiffOn ℝ ∞ (fun t => Y (m + c₀ * t)) (Ioo (-T') T') :=
    hYsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
      fun t ht => hJτ (Ioo_subset_Icc_self (httJ t ht))
  have hPtsm : ContDiffOn ℝ ∞ (fun t => P (m + c₀ * t)) (Ioo (-T') T') :=
    hPsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
      fun t ht => hJτ (Ioo_subset_Icc_self (httJ t ht))
  have hYt' : ∀ t ∈ Ioo (-T') T', 0 < deriv (fun t => Y (m + c₀ * t)) t := by
    intro t ht
    have hτ := Ioo_subset_Icc_self (httJ t ht)
    have hYd : HasDerivAt Y (deriv Y (m + c₀ * t)) (m + c₀ * t) :=
      ((hYsm.contDiffAt (hJ.mem_nhds (hJτ hτ))).differentiableAt (by simp)).hasDerivAt
    have httd : HasDerivAt (fun t : ℝ => m + c₀ * t) c₀ t := by
      simpa using ((hasDerivAt_id t).const_mul c₀).const_add m
    have hcomp : HasDerivAt (fun t => Y (m + c₀ * t)) (deriv Y (m + c₀ * t) * c₀) t :=
      HasDerivAt.comp t (h₂ := Y) (h := fun t : ℝ => m + c₀ * t) hYd httd
    rw [hcomp.deriv]
    have h5 : 0 < e * deriv Y (m + c₀ * t) := hy' _ hτ
    have h6 : deriv Y (m + c₀ * t) * c₀ = l * (e * deriv Y (m + c₀ * t)) := by
      rw [hc₀def]
      ring
    rw [h6]
    positivity
  have hYtmono : StrictMonoOn (fun t => Y (m + c₀ * t)) (Ioo (-T') T') :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hYtsm.continuousOn
      fun t ht => hYt' t (interior_subset ht)
  have hm3 : (-3 : ℝ) ∈ Ioo (-T') T' := ⟨by linarith, by linarith⟩
  have h3m : (3 : ℝ) ∈ Ioo (-T') T' := ⟨by linarith, by linarith⟩
  have hYσ₁ : e * Y σ₁ < 0 := hσ₁
  have hYσ₂ : 0 < e * Y σ₂ := hσ₂
  have hYends : Y (m + c₀ * (-3)) < 0 ∧ 0 < Y (m + c₀ * 3) := by
    rcases (abs_eq zero_le_one).1 he with he1 | he1
    · have e1 : m + c₀ * (-3) = σ₁ := by
        rw [hc₀def, he1, hm, hl]
        ring
      have e2 : m + c₀ * 3 = σ₂ := by
        rw [hc₀def, he1, hm, hl]
        ring
      rw [e1, e2]
      rw [he1, one_mul] at hYσ₁ hYσ₂
      exact ⟨hYσ₁, hYσ₂⟩
    · have e1 : m + c₀ * (-3) = σ₂ := by
        rw [hc₀def, he1, hm, hl]
        ring
      have e2 : m + c₀ * 3 = σ₁ := by
        rw [hc₀def, he1, hm, hl]
        ring
      rw [e1, e2]
      rw [he1] at hYσ₁ hYσ₂
      constructor <;> linarith
  have hcoreC : ∀ t ∈ Ioo (-T') T', 3 ≤ |t| → κ (m + c₀ * t) ∉ C := by
    intro t ht h3 hC
    obtain ⟨-, k, hk⟩ := hoff i₀ (m + c₀ * t) hC
    have hτ := httJ t ht
    have h5 : ρ ≤ |m + c₀ * t - m| := by
      rw [httabs, hρl, mul_comm]
      exact mul_le_mul_of_nonneg_left h3 hlpos.le
    have hk0 : k = 0 := by
      by_contra hk0
      have h6 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h7 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hk.1, hk.2, hτ.1, hτ.2]
      linarith
    rw [hk0, Int.cast_zero, add_zero] at hk
    have h8 : |m + c₀ * t - m| < ρ := by
      rw [abs_lt, hm, hρ]
      constructor <;> linarith [hk.1, hk.2]
    linarith
  have habsY : ∀ t ∈ Ioo (-T') T', 3 ≤ |t| → a ≤ |Y (m + c₀ * t)| := fun t ht h3 =>
    h.le_abs _ (hJτ (Ioo_subset_Icc_self (httJ t ht))) (hcoreC t ht h3)
  have hneg : ∀ t ∈ Ioo (-T') T', t ≤ -3 → Y (m + c₀ * t) ≤ -a := by
    intro t ht h3
    have h4 := habsY t ht (by rw [abs_of_nonpos (by linarith)]; linarith)
    have h5 : Y (m + c₀ * t) ≤ Y (m + c₀ * (-3)) := hYtmono.monotoneOn ht hm3 h3
    rcases _root_.le_abs.1 h4 with h7 | h7
    · linarith [h.pos, hYends.1]
    · linarith
  have hpos : ∀ t ∈ Ioo (-T') T', 3 ≤ t → a ≤ Y (m + c₀ * t) := by
    intro t ht h3
    have h4 := habsY t ht (by rw [abs_of_nonneg (by linarith)]; exact h3)
    have h5 : Y (m + c₀ * 3) ≤ Y (m + c₀ * t) := hYtmono.monotoneOn h3m ht h3
    rcases _root_.le_abs.1 h4 with h7 | h7
    · exact h7
    · linarith [h.pos, hYends.2]
  -- conclusion
  rw [SkeinModule.mk_eq_of_isotopic _ R A hiso]
  exact h.map_diffeomorph_mk_of_straight hU hdet R A hbs hLs i₀ hT hT' hYtsm hPtsm hYt' hneg hpos
    hw (fun t ht => hsqs _ (Ioo_subset_Icc_self (httJ t ht))) hc₀
    (fun t ht s hs => hwins _ (httT t ht) s hs) hO (fun t ht => htubes _ (htt3 t ht))
    (fun i τ s hs hf => by
      have h4 := hfars i τ s hs (by
        rcases hf with hi | hk
        · exact Or.inl hi
        · refine Or.inr fun k hmem => ?_
          obtain ⟨t, ht, hτ⟩ := httinv _ hmem
          exact hk k t ht hτ)
      exact ⟨h4.1, h4.2⟩)

end Opens

end IsTwistArm

end Surface
