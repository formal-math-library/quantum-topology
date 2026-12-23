/-
The gradient of the Chern-Simons-Dirac functional at conjugate pairs.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateField
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation.Basic

/-!
# Conjugate pairs and the gradient

Let a map `g` to the unit quaternions conjugate the direction of `u` into that of `v`.  The pair
`(a, Φ)` for `u` goes to `(a + θ, Φ g)` for `v`.  This carries curvature, Dirac operator, gradient
and gauge transformations to each other.

## Main definition

* `MonopoleFloer.conjugateVariation`: the map of variations.

## Main results

* `MonopoleFloer.conjugateField_gaugeField`: gauge transformations.
* `MonopoleFloer.starCurvature_conjugateField`, `MonopoleFloer.dirac_conjugateField`,
  `MonopoleFloer.gradient_conjugateField`: curvature, Dirac operator and gradient.
-/

open scoped ContDiff Manifold Quaternion Matrix RealInnerProductSpace
open Set Quaternion Manifold SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The variation of the conjugate pair: the spinor is multiplied by `g` on the right. -/
def conjugateVariation {Y : Type*} (g : Y → ℍ[ℝ]) (h : Field Y) : Field Y :=
  (h.1, fun y => h.2 y * g y)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u v : (y : Y) → TangentSpace (𝓡 3) y} {g : Y → ℍ[ℝ]} {x : Field Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The variation of a conjugate pair is smooth. -/
theorem isSmoothField_conjugateVariation (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {h : Field Y}
    (hh : IsSmoothField h) : IsSmoothField (conjugateVariation g h) :=
  ⟨hh.1, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hh.2 hg⟩

/-- The conjugate of a moved pair. -/
theorem conjugateField_add_smul (x h : Field Y) (s : ℝ) :
    conjugateField he u g (x + s • h) = conjugateField he u g x + s • conjugateVariation g h := by
  refine Prod.ext ?_ (funext fun y => ?_)
  · simp only [conjugateField, conjugateVariation, Prod.fst_add, Prod.smul_fst]
    abel
  · simp only [conjugateField, conjugateVariation, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, add_mul, smul_mul_assoc]

/-- Right multiplication by a unit quaternion preserves the scalar product. -/
theorem inner_mul_right_of_normSq_eq_one {G : ℍ[ℝ]} (hG : normSq G = 1) (ψ φ : ℍ[ℝ]) :
    ⟪ψ * G, φ * G⟫ = ⟪ψ, φ⟫ := by
  have h : ‖G‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self, hG,
      one_pow]
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, norm_mul, h, mul_one]

section

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu : ∀ y, u y ≠ 0)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, normSq (g y) = 1)
  (h : ∀ y, imQ (direction he v y) = star (g y) * imQ (direction he u y) * g y)

include h hg1 in
/-- The direction of `u` is the conjugate of that of `v`. -/
theorem imQ_direction_eq_star (y : Y) :
    imQ (direction he u y) = star (star (g y)) * imQ (direction he v y) * star (g y) := by
  rw [h, star_star, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hg1, Quaternion.coe_one,
    one_mul, mul_assoc, Quaternion.self_mul_star, hg1, Quaternion.coe_one, mul_one]

include h hg1 in
/-- **Conjugation commutes with gauge transformations.** -/
theorem conjugateField_gaugeField (θ : Y → ℂ) :
    conjugateField he u g (gaugeField he u θ x) = gaugeField he v θ (conjugateField he u g x) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · simp only [conjugateField, gaugeField, Pi.add_apply]
    exact sub_add_eq_add_sub _ _ _
  · simp only [conjugateField, gaugeField, direction_eq_conjVec h, spinorSMul_conjVec_mul (hg1 y)]

include hn hu hg hg1 h in
/-- The Dirac operator at the conjugate pair, where the spinor is differentiable. -/
theorem dirac_conjugateField {y : Y} (hx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) x.2 y) :
    dirac he v y ((conjugateField he u g x).1 y) ((conjugateField he u g x).2 y)
        (fun i => frameDeriv e i (conjugateField he u g x).2 y) =
      dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) * g y := by
  have h1 := congrArg Prod.fst (seibergWittenAt_conjugationJet hn
    (fun y => dotProduct_direction_self he u (hu y)) hg hg1 h 0 y
      ((x.2 y, x.1 y), fun i => (frameDeriv e i x.2 y, 0)))
  refine Eq.trans ?_ h1
  have h2 (i : Fin 3) : frameDeriv e i (conjugateField he u g x).2 y =
      frameDeriv e i x.2 y * g y + x.2 y * frameDeriv e i g y :=
    (frameDeriv_fun_mul e i hx (hg.mdifferentiableAt (by simp))).trans (add_comm _ _)
  simp only [h2]
  rfl

include hn hu hg hg1 h in
/-- **Conjugate connections have the same curvature**, where they are differentiable. -/
theorem starCurvature_conjugateField {y : Y}
    (hx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) x.1 y) :
    starCurvature he v (conjugateField he u g x).1 y = starCurvature he u x.1 y := by
  funext k
  refine Eq.trans ?_ (curvature_conjugationForm hn
    (fun y => dotProduct_direction_self he u (hu y)) hg hg1 h y (x.1 y)
      (fun i j => frameDeriv e i (fun y => x.1 y j) y) k)
  have h1 {f : Y → Fin 3 → ℝ} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) f y) (i : Fin 3) :
      (fun j => frameDeriv e i (fun y => f y j) y) = frameDeriv e i f y := funext fun j =>
    frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) hf
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (conjugationForm he u g) y :=
    (contMDiff_conjugationForm hn hg).mdifferentiableAt (by simp)
  simp only [starCurvature, h1 hx]
  have h3 : (fun i => frameDeriv e i x.1 y + frameDeriv e i (conjugationForm he u g) y) =
      fun i j => frameDeriv e i (fun y => (conjugateField he u g x).1 y j) y := funext fun i => by
    rw [h1 (f := (conjugateField he u g x).1) (hx.add h2)]
    exact (frameDeriv_fun_add e i hx h2).symm
  rw [h3]
  rfl

include hn hu hg hg1 h in
/-- **The gradient at the conjugate pair.** -/
theorem gradient_conjugateField (hx : IsSmoothField x) {q q' : Field Y → Field Y}
    (hq : q' (conjugateField he u g x) = conjugateVariation g (q x)) :
    gradient he v q' (conjugateField he u g x) = conjugateVariation g (gradient he u q x) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
  · have h2 := quadratic_conjVec (g y) (x.2 y) (direction he u y) (Pi.single k 1)
    rw [hg1, one_pow, one_mul, ← direction_eq_conjVec h] at h2
    simp only [gradient, hq, conjugateVariation,
      starCurvature_conjugateField hn hu hg hg1 h (hx.1.mdifferentiableAt (by simp))]
    simp only [conjugateField, h2]
  · simp only [gradient, hq, conjugateVariation, diracOperator, add_mul, neg_mul,
      dirac_conjugateField hn hu hg hg1 h (hx.2.mdifferentiableAt (by simp))]

end

end MonopoleFloer
