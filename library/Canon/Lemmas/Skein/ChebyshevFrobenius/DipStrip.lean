/-
Strips of the standard ball of `ℝ³` over the flat strip.
-/
import Canon.Lemmas.Skein.Curl.Slide

/-!
# The flat strip with a height

`Skein.KCF.dipStrip D` is the strip `(t, s) ↦ (t, s / 4, D t)` of `ℝ³`: the flat strip
`(t, s / 4, 0)` with its cross-section at `t` moved to the height `D t`.  For a smooth height
which vanishes for `2 ≤ |t|` and stays in the standard cube it is an embedded band of the
standard ball in the sense of `Skein.StripSurgery.IsStripOn`, and two such strips are joined by
the straight-line family of their heights (`Skein.StripSurgery.StripIsotopic`), so that the strip
surgeries along them are isotopic.

## Main definitions and statements

* `Skein.KCF.dipStrip`: the strip of a height.
* `Skein.KCF.isStripOn_dipStrip`: it is an embedded band of the standard ball.
* `Skein.KCF.stripIsotopic_dipStrip`: the strips of two heights are joined by a family of germs
  of bands.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery Skein.StripSlide

/-- The flat strip with the height of its cross-section at `t` changed to `D t`. -/
def dipStrip (D : ℝ → ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, q.2 / 4, D q.1]

variable {D : ℝ → ℝ}

@[simp]
theorem dipStrip_apply_zero (D : ℝ → ℝ) (q : ℝ × ℝ) : dipStrip D q 0 = q.1 := rfl

@[simp]
theorem dipStrip_apply_one (D : ℝ → ℝ) (q : ℝ × ℝ) : dipStrip D q 1 = q.2 / 4 := rfl

@[simp]
theorem dipStrip_apply_two (D : ℝ → ℝ) (q : ℝ × ℝ) : dipStrip D q 2 = D q.1 := rfl

/-- The strip of a smooth height is smooth. -/
theorem contDiff_dipStrip (hD : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (dipStrip D) :=
  contDiff_vec contDiff_fst (contDiff_snd.div_const 4) (hD.comp contDiff_fst)

/-- The strip of a height is injective. -/
theorem dipStrip_injective (D : ℝ → ℝ) : Function.Injective (dipStrip D) := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [dipStrip_apply_zero, dipStrip_apply_one] at h0 h1
  exact Prod.ext h0 (by linarith)

/-- The strip of a smooth height is an immersion. -/
theorem injective_fderiv_dipStrip (hD : ContDiff ℝ ∞ D) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (dipStrip D) q) := by
  have hd : DifferentiableAt ℝ (dipStrip D) q := (contDiff_dipStrip hD).differentiable (by simp) q
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have key : ∀ k : Fin 3, fderiv ℝ (fun x => dipStrip D x k) q p = 0 := by
    intro k
    have h1 := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q
      hd.hasFDerivAt).fderiv
    have h2 : (fun x => dipStrip D x k) =
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∘ dipStrip D := rfl
    rw [h2, h1, ContinuousLinearMap.comp_apply, hp]
    simp
  have e0 := key 0
  have e1 := key 1
  have f0 : (fun x : ℝ × ℝ => dipStrip D x 0) = fun x => x.1 := rfl
  have f1 : (fun x : ℝ × ℝ => dipStrip D x 1) = fun x => x.2 / 4 := rfl
  rw [f0, (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).fderiv] at e0
  have g1 : HasFDerivAt (fun x : ℝ × ℝ => x.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa [div_eq_inv_mul] using
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul (4 : ℝ)⁻¹
  rw [f1, g1.fderiv] at e1
  simp at e0 e1
  exact Prod.ext e0 e1

/-- The strip of a smooth height which vanishes near the two ends and stays in the cube is an
embedded band of the standard ball. -/
theorem isStripOn_dipStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hD : ContDiff ℝ ∞ D) (hflat : ∀ t, 2 ≤ |t| → D t = 0)
    (hbd : ∀ t ∈ Icc (-3 : ℝ) 3, |D t| ≤ 3) : IsStripOn 1 (dipStrip D) ℓ where
  contDiff := contDiff_dipStrip hD
  flat t s ht := by simp [dipStrip, hflat t ht]
  contDiff_loop j := j.elim0
  loop_add_one j := j.elim0
  mem t ht s hs := vec_mem_standardBall (abs_le.2 ht)
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith) (hbd t ht)
  inj t _ t' _ s s' _ _ h := by
    have := dipStrip_injective D h
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  injective_fderiv t _ s _ := injective_fderiv_dipStrip hD (t, s)
  loop_mem j := j.elim0
  loop_inj j := j.elim0
  loop_injective_fderiv j := j.elim0
  loop_ne j := j.elim0

/-- The strips of two smooth heights which vanish near the two ends and stay in the cube are
joined by the straight-line family of the strips of the heights `(1 - r) D₀ + r D₁`. -/
theorem stripIsotopic_dipStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {D₀ D₁ : ℝ → ℝ}
    (hD₀ : ContDiff ℝ ∞ D₀) (hD₁ : ContDiff ℝ ∞ D₁) (hflat₀ : ∀ t, 2 ≤ |t| → D₀ t = 0)
    (hflat₁ : ∀ t, 2 ≤ |t| → D₁ t = 0) (hbd₀ : ∀ t ∈ Icc (-3 : ℝ) 3, |D₀ t| ≤ 3)
    (hbd₁ : ∀ t ∈ Icc (-3 : ℝ) 3, |D₁ t| ≤ 3) :
    StripIsotopic (dipStrip D₀) ℓ (dipStrip D₁) ℓ := by
  have key := stripIsotopic_of_family
    (F := fun r => dipStrip fun t => (1 - r) * D₀ t + r * D₁ t) ℓ ?_ ?_ ?_ ?_ ?_
  · simpa using key
  · exact contDiff_vec (contDiff_fst.comp contDiff_snd)
      ((contDiff_snd.comp contDiff_snd).div_const 4)
      (((contDiff_const.sub contDiff_fst).mul (hD₀.comp (contDiff_fst.comp contDiff_snd))).add
        (contDiff_fst.mul (hD₁.comp (contDiff_fst.comp contDiff_snd))))
  · intro r t s ht
    simp [dipStrip, hflat₀ t ht, hflat₁ t ht]
  · intro r hr t ht
    refine vec_mem_standardBall (abs_le.2 ht) (by simp) ?_
    have h0 := abs_le.1 (hbd₀ t ht)
    have h1 := abs_le.1 (hbd₁ t ht)
    rw [abs_le]
    constructor <;> nlinarith [hr.1, hr.2, h0.1, h0.2, h1.1, h1.2]
  · intro r _ t _ t' _ h
    exact congrArg Prod.fst (dipStrip_injective _ h)
  · intro r _ t _
    exact injective_fderiv_dipStrip (((contDiff_const (c := 1 - r)).mul hD₀).add
      ((contDiff_const (c := r)).mul hD₁)) (t, 0)

end Skein.KCF
