import Canon.Lemmas.Skein.Fibred.ChartShrink
import Canon.Lemmas.Skein.SLnCut.LiftsBallMove
import Canon.Lemmas.Skein.SLnCut.TurnCases
import Canon.Lemmas.Skein.SLnCut.TwistStrand

/-!
# Balls around pieces of a strand

A piece of a strand through a crossing is the axis of an oriented coordinate ball, in which the
web turned by an angle with no contraction is the picture of a straight segment whose framing is
the turned one.

## Main definitions

* `Skein.SLnCut.tubeMap Γ σ p h b`: the coordinates of the ball.
* `Skein.SLnCut.axisPicture w₁ w₂`: the first axis with the framing `(0, w₁, w₂)`.

## Main results

* `Skein.SLnCut.isOrientedBall_tubeMap`: the ball.
* `Skein.SLnCut.IsStrand.hasPicture_tubeMap`: the turned web in the ball.
* `Skein.SLnCut.IsStrand.finsum_lifts_eq_smul`: a twist on a piece of the strand off the wall.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- The tube around the graph `Γ` over the interval about `p`, run through with the sign `σ`. -/
def tubeMap (Γ : ℝ → Coords) (σ p h b : ℝ) (q : Coords) : Coords :=
  Γ (p + σ * h * q 0) + (σ * b * q 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (b * q 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The differential of a tube. -/
def tubeLin (u : Coords) (σ h b : ℝ) : Coords →L[ℝ] Coords :=
  ((σ * h) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight u +
    ((σ * b) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (b • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

variable {Γ : ℝ → Coords} {σ p h b : ℝ}

/-- The first coordinate in the ball runs linearly along the piece. -/
theorem tubeMap_apply_zero (hΓ : ∀ x, Γ x 0 = x) (q : Coords) :
    tubeMap Γ σ p h b q 0 = p + σ * h * q 0 := by
  simp [tubeMap, hΓ]

/-- The coordinates of the ball are smooth. -/
theorem contDiff_tubeMap (hΓ : ContDiff ℝ ∞ Γ) : ContDiff ℝ ∞ (tubeMap Γ σ p h b) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Coords => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((hΓ.comp (contDiff_const.add (contDiff_const.mul (hc 0)))).add
    ((contDiff_const.mul (hc 1)).smul contDiff_const)).add
    ((contDiff_const.mul (hc 2)).smul contDiff_const)

/-- The differential of the coordinates of the ball is the linear map of the velocity of the
strand. -/
theorem hasFDerivAt_tubeMap (hΓ : ContDiff ℝ ∞ Γ) (q : Coords) :
    HasFDerivAt (tubeMap Γ σ p h b) (tubeLin (deriv Γ (p + σ * h * q 0)) σ h b) q := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun q : Coords => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) q :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h0 := (hΓ.differentiable (by simp) (p + σ * h * q 0)).hasDerivAt.hasFDerivAt.comp q
    (((hc 0).const_mul (σ * h)).const_add p)
  have h1 := ((hc 1).const_mul (σ * b)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := ((hc 2).const_mul b).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine ((h0.add h1).add h2).congr_fderiv ?_
  ext v i
  simp [tubeLin]
  ring

/-- The linear map of the ball in coordinates. -/
theorem tubeLin_apply (u w : Coords) :
    tubeLin u σ h b w = (σ * h * w 0) • u + (σ * b * w 1) • EuclideanSpace.single (1 : Fin 3) 1 +
      (b * w 2) • EuclideanSpace.single (2 : Fin 3) 1 := by
  simp [tubeLin]

/-- The differential of the ball has positive determinant. -/
theorem det_tubeLin_pos {u : Coords} (hu : u 0 = 1) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h)
    (hb : 0 < b) : 0 < (tubeLin u σ h b).det := by
  have hd : (tubeLin u σ h b).det = σ * σ * (h * b * b) := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, tubeLin_apply, hu]
    ring
  rw [hd]
  rcases hσ with rfl | rfl <;> simp only [one_mul, mul_one, neg_mul_neg] <;> positivity

/-- The coordinates of the ball are injective. -/
theorem injective_tubeMap (hΓ : ∀ x, Γ x 0 = x) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h) (hb : 0 < b) :
    Function.Injective (tubeMap Γ σ p h b) := by
  intro q q' he
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : q 0 = q' 0 := by
    have := congrArg (fun v : Coords => v 0) he
    simp only [tubeMap_apply_zero hΓ, add_right_inj, mul_eq_mul_left_iff, mul_eq_zero, hσ0, hh.ne',
      or_self, or_false] at this
    exact this
  have h1 := congrArg (fun v : Coords => v 1) he
  have h2 := congrArg (fun v : Coords => v 2) he
  simp [tubeMap, h0, hσ0, hb.ne'] at h1 h2
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The point at the time `t` of the first axis of `ℝ³`. -/
def axisPoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, 0, 0]

/-- The first axis with the framing `(0, w₁, w₂)`. -/
def axisPicture (w₁ w₂ : ℝ → ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  framedPoints (fun t => ⟨axisPoint t, (!₂[0, w₁ t, w₂ t] : EuclideanSpace ℝ (Fin 3))⟩) univ

/-- The members of the picture of the axis with a given framing, up to positive scaling and the
velocity. -/
theorem mem_axisPicture_iff {w₁ w₂ : ℝ → ℝ}
    {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    x ∈ axisPicture w₁ w₂ ↔ ∃ t a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨axisPoint t, a • axisPoint 1,
      b • (!₂[0, w₁ t, w₂ t] : EuclideanSpace ℝ (Fin 3)) + c • axisPoint 1⟩ := by
  have hd : ∀ t, HasDerivAt axisPoint (axisPoint 1) t := fun t => by
    have e : axisPoint = fun s : ℝ => s • axisPoint 1 := by
      funext s
      ext i
      fin_cases i <;> simp [axisPoint]
    rw [e]
    simpa using (hasDerivAt_id t).smul_const (axisPoint 1)
  have hv : ∀ t, @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity (J := 𝓡 3)
      (fun t => (⟨axisPoint t, (!₂[0, w₁ t, w₂ t] : EuclideanSpace ℝ (Fin 3))⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) univ t) (axisPoint 1) := fun t => by
    unfold curveVelocity
    rw [mfderivWithin_univ]
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hd t).hasFDerivAt.hasMFDerivAt.mfderiv).trans ?_
    simp
  constructor
  · rintro ⟨t, -, a, b, c, ha, hb, rfl⟩
    exact ⟨t, a, b, c, ha, hb, tangentPair_ext rfl (congrArg (a • ·) (hv t))
      (congrArg (fun v => b • (!₂[0, w₁ t, w₂ t] : EuclideanSpace ℝ (Fin 3)) + c • v) (hv t))⟩
  · rintro ⟨t, a, b, c, ha, hb, rfl⟩
    exact ⟨t, trivial, a, b, c, ha, hb, (tangentPair_ext rfl (congrArg (a • ·) (hv t))
      (congrArg (fun v => b • (!₂[0, w₁ t, w₂ t] : EuclideanSpace ℝ (Fin 3)) + c • v)
        (hv t))).symm⟩

/-- The straight picture is the axis with constant framing. -/
theorem straight_eq : WebPicture.straight = axisPicture (fun _ => 0) fun _ => 1 := by
  have e : ∀ t, WebPicture.spaceCurve (fun t => !₂[t,
      (0 : ℝ) + (0 - 0) * Real.smoothTransition ((t + 1) / 2), 0 * hill t]) t =
      ⟨axisPoint t, (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))⟩ := fun t => by
    refine tangentBundle_ext ?_ ?_
    · show (!₂[t, (0 : ℝ) + (0 - 0) * Real.smoothTransition ((t + 1) / 2), 0 * hill t] :
        EuclideanSpace ℝ (Fin 3)) = !₂[t, 0, 0]
      simp
    · ext i
      fin_cases i <;> simp [WebPicture.spaceCurve]
  exact congrArg (fun F => framedPoints F univ) (funext e)

/-- The twist is the axis with the framing making one full turn. -/
theorem twist_eq : WebPicture.twist =
    axisPicture (fun t => -Real.sin (2 * Real.pi * Real.smoothTransition ((t + 1) / 2)))
      fun t => Real.cos (2 * Real.pi * Real.smoothTransition ((t + 1) / 2)) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}

/-- **The ball around a piece of a graph.** -/
theorem isOrientedBall_tubeMap (hψ : IsWallChart o A ch ψ) (hΓ : ContDiff ℝ ∞ Γ)
    (hΓ0 : ∀ x, Γ x 0 = x) (hσ : σ = 1 ∨ σ = -1) (hh : 0 < h) (hb : 0 < b) :
    IsOrientedBall (thickenedOrientation o) (ψ ∘ tubeMap Γ σ p h b) := by
  have hF := hψ.isFibreChart
  have hG := contDiff_tubeMap (σ := σ) (p := p) (h := h) (b := b) hΓ
  refine ⟨hF.contMDiff.comp hG.contMDiff, fun x => ?_,
    (hF.injective.comp (injective_tubeMap hΓ0 hσ hh hb)).injOn⟩
  have hu : deriv Γ (p + σ * h * x 0) 0 = 1 := by
    have h1 : HasDerivAt (fun y => Γ y 0) (deriv Γ (p + σ * h * x 0) 0) (p + σ * h * x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt _
        (hΓ.differentiable (by simp) _).hasDerivAt
    exact h1.unique ((hasDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall hΓ0))
  have hdet : 0 < (fderiv ℝ (tubeMap Γ σ p h b) x).det := by
    rw [(hasFDerivAt_tubeMap hΓ x).fderiv]
    exact det_tubeLin_pos hu hσ hh hb
  have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
  exact Manifold.Orientation.PreservesAt.comp (f := tubeMap Γ σ p h b) (g := ψ) (x := x)
    (hF.preserves _) h1 (hF.contMDiff.mdifferentiableAt (by simp))
    (hG.contMDiff.mdifferentiableAt (by simp))

/-- The coordinates of the image of a vector under the ball. -/
theorem fibreCoord_mfderiv_tubeMap (hψ : IsWallChart o A ch ψ) (hΓ : ContDiff ℝ ∞ Γ)
    (q : Coords) (w : Coords) :
    fibreCoord ψ (ψ (tubeMap Γ σ p h b q))
        (mfderiv 𝓘(ℝ, Coords) (I.prod 𝓘(ℝ, ℝ)) (ψ ∘ tubeMap Γ σ p h b) q w) =
      tubeLin (deriv Γ (p + σ * h * q 0)) σ h b w := by
  have hF := hψ.isFibreChart
  rw [mfderiv_comp q (hF.contMDiff.mdifferentiableAt (by simp))
    ((contDiff_tubeMap hΓ).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
    (hasFDerivAt_tubeMap hΓ q).fderiv]
  exact fibreCoord_mfderiv hF _ _

variable {W W' : FramedWeb I S n} {q₀ : Coords} {N : Set Coords} {z : ℝ → ℝ × ℝ} {l : ℝ}

/-- **The turned web in a ball around a piece of the strand.** -/
theorem IsStrand.hasPicture_tubeMap [T2Space S] (hψ : IsWallChart o A ch ψ)
    (hS : IsStrand ψ W q₀ N Γ z σ l) (hvert : ∀ q ∈ N, ψ q ∉ W.vertices) {β θ : Coords → ℝ}
    (hW' : IsTurned ψ β θ W W') (hh : 0 < h) (hb : 0 < b)
    (hN : ∀ q ∈ standardBall, tubeMap Γ σ p h b q ∈ N)
    (hl : ∀ t ∈ Icc (-3 : ℝ) 3, p + σ * h * t ∈ Icc (-l) l) {w₁ w₂ : ℝ → ℝ}
    (hw : ∀ t ∈ Icc (-3 : ℝ) 3, β (Γ (p + σ * h * t)) = 0 ∧ ∃ μ : ℝ, 0 < μ ∧
      turnLin 0 (θ (Γ (p + σ * h * t))) (z (p + σ * h * t)) = μ • (σ * w₁ t, w₂ t)) :
    W'.HasPicture (ψ ∘ tubeMap Γ σ p h b) standardBall (axisPicture w₁ w₂) ∅ fun _ => ∅ := by
  have hF := hψ.isFibreChart
  set G := tubeMap Γ σ p h b with hG
  set φ := ψ ∘ G with hφ
  have hσ2 : σ * σ = 1 := by rcases hS.sign with h | h <;> rw [h] <;> norm_num
  have haxis : ∀ t, axisPoint t ∈ standardBall → t ∈ Icc (-3 : ℝ) 3 := fun t ht => by
    have := ht 0
    simpa [axisPoint, abs_le] using this
  have hGa : ∀ t, G (axisPoint t) = Γ (p + σ * h * t) := fun t => by
    simp [hG, tubeMap, axisPoint]
  -- the points of the web in the ball
  have hon : ∀ q ∈ standardBall, φ q ∈ W.carrier → q = axisPoint (q 0) := fun q hq hqW => by
    refine injective_tubeMap (p := p) hS.apply_zero hS.sign hh hb ?_
    show G q = G (axisPoint (q 0))
    rw [hGa]
    have h1 := hS.eq (G q) (hN q hq) hqW
    rw [show G q 0 = p + σ * h * q 0 from tubeMap_apply_zero hS.apply_zero q] at h1
    exact h1.symm
  -- the framed points there
  have key : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ y ∈ W'.frames, y.1 = φ (axisPoint t) → ∃ a c d : ℝ,
      0 < a ∧ 0 < c ∧ y = tangentPairMap (J := 𝓡 3) φ ⟨axisPoint t, a • axisPoint 1,
        c • (!₂[0, w₁ t, w₂ t] : EuclideanSpace ℝ (Fin 3)) + d • axisPoint 1⟩ := by
    intro t ht y hy hyt
    rw [hW'.1] at hy
    obtain ⟨⟨x, v, f⟩, hx, rfl⟩ := hy
    obtain rfl : x = φ (axisPoint t) := hyt
    set X := p + σ * h * t with hX
    have hxX : φ (axisPoint t) = ψ (Γ X) := by rw [hX, ← hGa]; rfl
    obtain ⟨α, β', hα, hβ', hv, hz⟩ := hS.frames X (hl t ht) _ hx hxX
    obtain ⟨hβ0, μ, hμ, hθ⟩ := hw t ht
    set vc := fibreCoord ψ (φ (axisPoint t)) v
    set fc := fibreCoord ψ (φ (axisPoint t)) f
    have hfc : fibreCoord ψ (φ (axisPoint t)) (turnFraming ψ β θ (φ (axisPoint t)) v f) =
        turnCoord 0 (θ (Γ X)) vc fc := by
      have h1 := fibreCoord_turnFraming (β := β) (θ := θ) hF (G (axisPoint t)) v f
      rw [show β (G (axisPoint t)) = 0 by rw [hGa]; exact hβ0,
        show θ (G (axisPoint t)) = θ (Γ X) by rw [hGa]] at h1
      exact h1
    set u := deriv Γ X
    have hu : u 0 = 1 := by
      have h1 : HasDerivAt (fun y => Γ y 0) (u 0) X :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt _
          (hS.contDiff.differentiable (by simp) _).hasDerivAt
      exact h1.unique ((hasDerivAt_id _).congr_of_eventuallyEq
        (Eventually.of_forall hS.apply_zero))
    have hασ : α * σ ≠ 0 := mul_ne_zero hα.ne' (fun h0 => by rw [h0] at hσ2; norm_num at hσ2)
    set g := turnCoord 0 (θ (Γ X)) vc fc with hg
    have hpl : planePart vc g = (β' * μ) • (σ * w₁ t, w₂ t) := by
      rw [hg, planePart_turnCoord, hz, turnLin_smul, hθ, smul_smul]
    refine ⟨α / h, β' * μ / b, g 0 * σ / h, div_pos hα hh, div_pos (mul_pos hβ' hμ) hb,
      tangentPair_ext rfl ?_ ?_⟩
    · refine injective_fibreCoord hF (mem_range_self (G (axisPoint t))) ?_
      refine Eq.trans ?_ (fibreCoord_mfderiv_tubeMap hψ hS.contDiff (axisPoint t) _).symm
      show vc = _
      rw [hv, tubeLin_apply]
      simp [axisPoint, u, X]
      congr 1
      field_simp
    · refine injective_fibreCoord hF (mem_range_self (G (axisPoint t))) ?_
      refine Eq.trans hfc (Eq.trans ?_
        (fibreCoord_mfderiv_tubeMap hψ hS.contDiff (axisPoint t) _).symm)
      rw [tubeLin_apply, show p + σ * h * axisPoint t 0 = X by simp [axisPoint, X]]
      rw [hv, planePart] at hpl
      simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, PiLp.smul_apply, hu, mul_one] at hpl
      obtain ⟨h1, h2⟩ := hpl
      have hσ0 : σ ≠ 0 := (mul_ne_zero_iff.1 hασ).2
      have e1 : g 0 * (α * σ * u 1) / (α * σ) = g 0 * u 1 := by field_simp
      have e2 : g 0 * (α * σ * u 2) / (α * σ) = g 0 * u 2 := by field_simp
      rw [e1] at h1
      rw [e2] at h2
      have e3 : σ * h * (g 0 * σ / h) = g 0 := by
        field_simp
        linear_combination g 0 * hσ2
      show g = _
      ext i
      fin_cases i
      · simp [axisPoint, e3, show (deriv Γ X) 0 = 1 from hu]
      · simp [axisPoint, e3]
        rw [show σ * b * (β' * μ / b * w₁ t) = β' * μ * (σ * w₁ t) by field_simp]
        linarith
      · simp [axisPoint, e3]
        rw [show b * (β' * μ / b * w₂ t) = β' * μ * w₂ t by field_simp]
        linarith
  refine ⟨?_, ?_, fun k => ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, q, hq, hqy⟩
      have hq' := hon q hq (by
        rw [hW'.1] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [hqy]
        exact ⟨x, hx, rfl⟩)
      obtain ⟨a, c, d, ha, hc, rfl⟩ := key (q 0) (haxis _ (hq' ▸ hq)) y hy (by rw [← hq', hqy])
      exact ⟨_, ⟨mem_axisPicture_iff.2 ⟨_, a, c, d, ha, hc, rfl⟩, hq' ▸ hq⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
      obtain ⟨t, a, c, d, ha, hc, rfl⟩ := mem_axisPicture_iff.1 hx
      refine ⟨?_, mem_image_of_mem φ hxB⟩
      have ht := haxis t hxB
      obtain ⟨x₀, hx₀, hx₀t⟩ := (hS.mem _ (hl t ht)).2
      have hy₀ : turnPair ψ β θ x₀ ∈ W'.frames := by
        rw [hW'.1]
        exact mem_image_of_mem _ hx₀
      obtain ⟨a₀, c₀, d₀, ha₀, hc₀, he⟩ := key t ht _ hy₀
        (hx₀t.trans (congrArg ψ (hGa t)).symm)
      have h1 := smul_add_mem_frames hy₀ (div_pos ha ha₀) (div_pos hc hc₀)
        ((d - c / c₀ * d₀) / a₀)
      rw [he] at h1
      convert h1 using 1
      have e : ∀ (L : Coords →L[ℝ] E × ℝ) (u g : Coords),
          L (a • u) = (a / a₀) • L (a₀ • u) ∧
            L (c • g + d • u) =
              (c / c₀) • L (c₀ • g + d₀ • u) + ((d - c / c₀ * d₀) / a₀) • L (a₀ • u) := by
        intro L u g
        constructor <;> simp only [map_add, map_smul, smul_add, smul_smul] <;>
          rw [div_mul_cancel₀ _ ha₀.ne']
        rw [div_mul_cancel₀ _ hc₀.ne', add_assoc, ← add_smul, add_sub_cancel]
      exact tangentPair_ext rfl (e _ _ (!₂[0, w₁ t, w₂ t])).1 (e _ _ _).2
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem, hW'.2.1]
    rintro _ ⟨hp, q, hq, rfl⟩
    exact hvert _ (hN q hq) hp
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem, hW'.2.2]
    rintro _ ⟨hk, q, hq, rfl⟩
    exact Set.disjoint_left.1 I.disjoint_interior_boundary (fst_mem_interior hψ (G q))
      (W.states_subset hk).2

universe u

/-- **A twist on a piece of the strand off the wall.**  Let two turned webs have lifts, be the
picture of a twist and of a straight segment on the piece, and agree elsewhere.  Then the sums
over lifts differ by the factor of the twist relation. -/
theorem IsStrand.finsum_lifts_eq_smul {S₀ S : Type u} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ}
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S}
    {A : Set S} {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
    (hj : IsCutMap pr A) (hjo : o₀.Preserves o pr) (hψ : IsWallChart o A ch ψ)
    {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f : FramedWeb (𝓡∂ 2) S₀ n → M} {C : R}
    (hrel : ∀ V : Fin 2 → FramedWeb (𝓡∂ 2) S₀ n, FramedWeb.IsBallMove o₀ V
      ![WebPicture.twist, WebPicture.straight] (fun _ => ∅) → f (V 0) = C • f (V 1))
    {W W₁ W₂ : FramedWeb (𝓡∂ 2) S n} {q₀ : Coords} {N : Set Coords} {z : ℝ → ℝ × ℝ} {l : ℝ}
    (hS : IsStrand ψ W q₀ N Γ z σ l) (hvert : ∀ q ∈ N, ψ q ∉ W.vertices)
    {β θ₁ θ₂ : Coords → ℝ} (hW₁ : IsTurned ψ β θ₁ W W₁) (hW₂ : IsTurned ψ β θ₂ W W₂)
    (hW₁n : (W₁.lifts pr).Nonempty) (hW₂n : (W₂.lifts pr).Nonempty) (hh : 0 < h)
    (hzone : ∀ x ∈ Icc (p - 3 * h) (p + 3 * h), x ∈ Icc (-l) l ∧ x ≠ 0)
    (hw : ∀ t ∈ Icc (-3 : ℝ) 3, β (Γ (p + σ * h * t)) = 0 ∧ ∃ m : ℝ, 0 < m ∧
      turnLin 0 (θ₁ (Γ (p + σ * h * t))) (z (p + σ * h * t)) =
        m • (σ * -Real.sin (2 * Real.pi * Real.smoothTransition ((t + 1) / 2)),
          Real.cos (2 * Real.pi * Real.smoothTransition ((t + 1) / 2))) ∧
      turnLin 0 (θ₂ (Γ (p + σ * h * t))) (z (p + σ * h * t)) = m • (σ * 0, 1))
    (hagree : ∀ q, ψ q ∈ W.carrier → (q = Γ (q 0) ∧ q 0 ∈ Icc (p - 3 * h) (p + 3 * h)) ∨
      (Real.cos (θ₁ q) = Real.cos (θ₂ q) ∧ Real.sin (θ₁ q) = Real.sin (θ₂ q))) :
    ∑ᶠ V ∈ W₁.lifts pr, f V = C • ∑ᶠ V ∈ W₂.lifts pr, f V := by
  have hF := hψ.isFibreChart
  have hσ2 : σ * σ = 1 := by rcases hS.sign with h | h <;> rw [h] <;> norm_num
  have hσ : |σ| = 1 := by rcases hS.sign with h | h <;> simp [h]
  have hx3 : ∀ t ∈ Icc (-3 : ℝ) 3, p + σ * h * t ∈ Icc (p - 3 * h) (p + 3 * h) := fun t ht => by
    have h1 : |σ * h * t| ≤ 3 * h := by
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hh, mul_comm (3 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ht) hh.le
    constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  obtain ⟨ε, hε, hεN⟩ :=
    (isCompact_Icc.image hS.contDiff.continuous).exists_thickening_subset_open hS.isOpen
      (image_subset_iff.2 fun x (hx : x ∈ Icc (-l) l) => (hS.mem x hx).1)
  set b : ℝ := ε / 7
  have hb : 0 < b := div_pos hε (by norm_num)
  have hN : ∀ q ∈ standardBall, tubeMap Γ σ p h b q ∈ N := fun q hq => by
    have hx := hzone _ (hx3 (q 0) (abs_le.1 (hq 0)))
    refine hεN (Metric.mem_thickening_iff.2 ⟨_, ⟨_, hx.1, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have e : tubeMap Γ σ p h b q - Γ (p + σ * h * q 0) =
        (σ * b * q 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (b * q 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      rw [tubeMap]
      module
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_mul, hσ, one_mul, abs_of_pos hb]
    have h1 := mul_le_mul_of_nonneg_left (hq 1) hb.le
    have h2 := mul_le_mul_of_nonneg_left (hq 2) hb.le
    have h3 : b * 7 = ε := div_mul_cancel₀ ε (by norm_num)
    linarith
  have hA : Disjoint ((ψ ∘ tubeMap Γ σ p h b) '' standardBall) (Prod.fst ⁻¹' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ hqA
    have h0 := (hψ.mem_wall_iff _ (hF.proj_mem_source _)).1 hqA
    rw [hF.chart_proj] at h0
    refine (hzone _ (hx3 (q 0) (abs_le.1 (hq 0)))).2 ?_
    rw [← tubeMap_apply_zero (Γ := Γ) (b := b) hS.apply_zero q]
    simpa using h0
  have hl : ∀ t ∈ Icc (-3 : ℝ) 3, p + σ * h * t ∈ Icc (-l) l := fun t ht =>
    (hzone _ (hx3 t ht)).1
  have h₁ : W₁.HasPicture (ψ ∘ tubeMap Γ σ p h b) standardBall WebPicture.twist ∅ fun _ => ∅ := by
    rw [twist_eq]
    exact hS.hasPicture_tubeMap hψ hvert hW₁ hh hb hN hl fun t ht =>
      ⟨(hw t ht).1, (hw t ht).2.imp fun m hm => ⟨hm.1, hm.2.1⟩⟩
  have h₂ : W₂.HasPicture (ψ ∘ tubeMap Γ σ p h b) standardBall WebPicture.straight ∅
      fun _ => ∅ := by
    rw [straight_eq]
    exact hS.hasPicture_tubeMap hψ hvert hW₂ hh hb hN hl fun t ht =>
      ⟨(hw t ht).1, (hw t ht).2.imp fun m hm => ⟨hm.1, hm.2.2⟩⟩
  have himage : ∀ x ∈ W.frames, x.1 ∉ (ψ ∘ tubeMap Γ σ p h b) '' standardBall →
      turnPair ψ β θ₁ x = turnPair ψ β θ₂ x := fun x hx hn' => by
    refine tangentPair_ext rfl rfl (turnFraming_congr hF.injective fun q hq => ?_)
    rcases hagree q (hq ▸ ⟨x, hx, rfl⟩) with ⟨hqΓ, hq0⟩ | he
    · refine absurd ?_ hn'
      set t := σ * ((q 0 - p) / h) with ht
      have ht3 : |t| ≤ 3 := by
        rw [ht, abs_mul, hσ, one_mul, abs_div, abs_of_pos hh, div_le_iff₀ hh, abs_le]
        constructor <;> linarith [hq0.1, hq0.2]
      refine ⟨axisPoint t, fun k => ?_, ?_⟩
      · fin_cases k <;> simp [axisPoint, ht3]
      · show ψ (tubeMap Γ σ p h b (axisPoint t)) = x.1
        rw [← hq]
        congr 1
        have hX : p + σ * h * t = q 0 := by
          rw [ht, show p + σ * h * (σ * ((q 0 - p) / h)) = p + σ * σ * (h * ((q 0 - p) / h))
            by ring, hσ2, mul_div_cancel₀ _ hh.ne']
          ring
        simp [tubeMap, axisPoint, hX, ← hqΓ]
    · exact ⟨rfl, he⟩
  refine hj.finsum_webLifts_eq_smul (P := ![WebPicture.twist, WebPicture.straight])
    (V := fun _ => ∅) hjo hrel (isOrientedBall_tubeMap hψ hS.contDiff hS.apply_zero hS.sign hh hb)
    hA hW₁n hW₂n h₁ h₂ ⟨?_, by rw [hW₁.2.1, hW₂.2.1], fun k => by rw [hW₁.2.2, hW₂.2.2]⟩
  rw [hW₁.1, hW₂.1]
  ext y
  constructor <;> rintro ⟨⟨x, hx, rfl⟩, hn'⟩ <;> refine ⟨⟨x, hx, ?_⟩, hn'⟩
  exacts [(himage x hx hn').symm, himage x hx hn']

end Skein.SLnCut
