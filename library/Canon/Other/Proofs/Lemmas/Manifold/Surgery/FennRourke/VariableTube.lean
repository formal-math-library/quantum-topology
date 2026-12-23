import Canon.Other.Proofs.Lemmas.Knot.Framing
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking

/-!
# Coordinates scaled by a factor that varies along the axis

Coordinates about a closed curve may be squeezed in the plane by a positive periodic factor of at
most one: they stay a frame map, embedded on the same tube, with the same framing up to
deformation.

## Main definitions

* `Canon.variableTube`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Coordinates scaled in the plane over the point `x` of the axis by `μ x`. -/
def variableTube (G : ℝ → ℂ → E) (μ : ℝ → ℝ) (x : ℝ) (w : ℂ) : E := G x (μ x • w)

variable {G : ℝ → ℂ → E} {μ : ℝ → ℝ}

/-- The differential of variably scaled coordinates. -/
lemma fderiv_variableTube (hG : ContDiff ℝ ∞ (uncurry G)) (hμ : ContDiff ℝ ∞ μ) (p v : ℝ × ℂ) :
    fderiv ℝ (uncurry (variableTube G μ)) p v = fderiv ℝ (uncurry G) (p.1, μ p.1 • p.2)
      (v.1, μ p.1 • v.2 + (deriv μ p.1 * v.1) • p.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => μ q.1)
      ((deriv μ p.1) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (hμ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have h := (hG.differentiable (by simp) _).hasFDerivAt.comp p
    (hasFDerivAt_fst.prodMk (h1.smul hasFDerivAt_snd))
  rw [show uncurry (variableTube G μ) = uncurry G ∘ fun q : ℝ × ℂ => (q.1, μ q.1 • q.2) from rfl]
  exact DFunLike.congr_fun h.fderiv v

/-- The normal of variably scaled coordinates. -/
lemma fderiv_variableTube_snd (hG : ContDiff ℝ ∞ (uncurry G)) (hμ : ContDiff ℝ ∞ μ) (p : ℝ × ℂ)
    (b : ℂ) : fderiv ℝ (uncurry (variableTube G μ)) p (0, b) =
      μ p.1 • fderiv ℝ (uncurry G) (p.1, μ p.1 • p.2) (0, b) := by
  rw [fderiv_variableTube hG hμ, ← map_smul]
  simp

/-- Variably scaled coordinates are a frame map. -/
lemma IsFrameMap.variableTube (hG : IsFrameMap G) (hμ : ContDiff ℝ ∞ μ) (hμp : Periodic μ 1)
    (hμ0 : ∀ x, 0 < μ x) : IsFrameMap (variableTube G μ) := by
  refine ⟨hG.contDiff.comp (contDiff_fst.prodMk ((hμ.comp contDiff_fst).smul contDiff_snd)),
    fun x w => ?_, fun x x' h => hG.injective_axis x x' ?_, fun x => ?_⟩
  · show G (x + 1) (μ (x + 1) • w) = G x (μ x • w)
    rw [hμp x, hG.periodic]
  · simpa [Canon.variableTube] using h
  · simp only [fderiv_variableTube hG.contDiff hμ, smul_zero, add_zero]
    rw [show ((0 : ℝ), μ x • (1 : ℂ)) = μ x • ((0 : ℝ), (1 : ℂ)) by simp,
      show ((0 : ℝ), μ x • Complex.I) = μ x • ((0 : ℝ), Complex.I) by simp, map_smul, map_smul]
    have := hG.triple_pos x
    simp only [GaussIntegral.triple_def, PiLp.smul_apply, smul_eq_mul] at this ⊢
    nlinarith [mul_pos (mul_pos (hμ0 x) (hμ0 x)) this]

/-- Coordinates squeezed by a factor of at most one are embedded on the same tube. -/
lemma IsEmbeddedNear.variableTube (hG : ContDiff ℝ ∞ (uncurry G)) (hμ : ContDiff ℝ ∞ μ)
    (hμp : Periodic μ 1) (hμ0 : ∀ x, 0 < μ x) (hμ1 : ∀ x, μ x ≤ 1) {r : ℝ}
    (h : IsEmbeddedNear G {p | ‖p.2‖ < r}) :
    IsEmbeddedNear (variableTube G μ) {p | ‖p.2‖ < r} := by
  have hm : ∀ p : ℝ × ℂ, ‖p.2‖ < r → ‖μ p.1 • p.2‖ < r := fun p hp => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hμ0 _)]
    nlinarith [hμ1 p.1, norm_nonneg p.2]
  refine ⟨fun p hp q hq e => ?_, fun p hp v v' e => ?_⟩
  · obtain ⟨k, hk⟩ := h.1 (p.1, μ p.1 • p.2) (hm p hp) (q.1, μ q.1 • q.2) (hm q hq) e
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at hk
    have hμq : μ q.1 = μ p.1 := by rw [hk.1]; simpa using hμp.int_mul k p.1
    rw [hμq] at hk
    exact ⟨k, Prod.ext hk.1 (by simpa using smul_right_injective ℂ (hμ0 _).ne' hk.2)⟩
  · rw [fderiv_variableTube hG hμ, fderiv_variableTube hG hμ] at e
    have := h.2 (p.1, μ p.1 • p.2) (hm p hp) e
    simp only [Prod.ext_iff] at this
    obtain ⟨h1, h2⟩ := this
    rw [h1, add_left_inj] at h2
    exact Prod.ext h1 (smul_right_injective ℂ (hμ0 _).ne' h2)

/-- The framing by variably scaled coordinates is the same up to deformation. -/
lemma AreFramingsHomotopic.variableTube {γ v : ℝ → E} (hG : ContDiff ℝ ∞ (uncurry G))
    (hμ : ContDiff ℝ ∞ μ) (hμp : Periodic μ 1) (hμ0 : ∀ x, 0 < μ x)
    (h : AreFramingsHomotopic γ v (frameField G)) :
    AreFramingsHomotopic γ v (frameField (variableTube G μ)) := by
  refine h.trans ?_
  obtain ⟨F, -, hF, -, hF1⟩ := h
  have hf : IsFraming γ (frameField G) := hF1 ▸ hF 1
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  refine ⟨fun a x => (1 - σ a + σ a * μ x) • frameField G x,
    ((contDiff_const.sub (hσ.comp contDiff_fst)).add
      ((hσ.comp contDiff_fst).mul (hμ.comp contDiff_snd))).smul (hf.smooth.comp contDiff_snd),
    fun a => hf.smul_pos (contDiff_const.add (contDiff_const.mul hμ))
      (fun x => by simp [hμp x]) fun x => ?_, funext fun x => by simp [σ], funext fun x => ?_⟩
  · rcases (Real.smoothTransition.le_one a).eq_or_lt with e | e
    · simp [σ, e, hμ0 x]
    · nlinarith [mul_nonneg (Real.smoothTransition.nonneg a) (hμ0 x).le]
  · simp [σ, frameField, fderiv_variableTube_snd hG hμ]

end Canon
