/-
The spinor `B` of a holomorphic curve is bounded by the linearised equation in coordinates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearModes
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# The spinor of a curve in coordinates

The spinor `B` of a normal section gives the part of the linearised equation of the holomorphic
curve that is not complex linear. In coordinates on the curve, in which the derivatives enter
complex linearly, this is the part of the coefficient of order zero that is not complex linear.
So a bound for the latter is a bound for `B`.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.norm_spinor_le_of_isCurveChart`
-/

open Complex Manifold SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The length of the part of the linearised equation that is not complex linear, on the normal
field `η`. -/
private theorem IsNormalSection.norm_sub_mul_imQ_eq (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : IsRetraction e σ d foot R) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2) {p : ℝ × Y}
    (hηv : imQ (v p.1 p.2) * η p.1 p.2 = η p.1 p.2 * imQ (direction he u p.2))
    (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) :
    ‖curveOperator he u P B σ (normalField he u v σ d foot fun s z =>
      η s z * imQ (direction he u z)) p.1 p.2 -
        curveOperator he u P B σ (normalField he u v σ d foot η) p.1 p.2 *
          imQ (direction he u p.2)‖ = 2 * ‖η p.1 p.2‖ * ‖B p.1 p.2‖ := by
  have h1 := curveOperator_normalField_mul (P := P) (B := 0) hn hn1 hv hσ.contMDiff hd hη hηv h0 rfl
  have hN (η : ℝ → Y → ℍ[ℝ])
      (hηv : imQ (v p.1 p.2) * η p.1 p.2 = η p.1 p.2 * imQ (direction he u p.2)) :
      normalField he u v σ d foot η p.1 p.2 = η p.1 p.2 := by
    rw [normalField, spread_of_eq_zero hd h0]
    exact (isProj_alphaMap (hv1 _ _) (hn1 _)).map_id _ hηv
  have h2 := hσ.normalVector_mul_imQ hn hn1 hv hv1 h0 hp hηv
  simp only [curveOperator, Pi.zero_apply, mul_zero, sub_zero] at h1
  rw [curveOperator, curveOperator, h1, hN η hηv, hN _ (by rw [← mul_assoc, hηv]), h2, sub_mul,
    sub_sub_sub_cancel_left, star_neg, star_mul, star_imQ, mul_neg, neg_neg, mul_assoc, mul_assoc,
    hσ.imQ_mul_spinor, mul_neg, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_mul, norm_mul,
    norm_star, norm_imQ (hn1 _), hσ.norm_normalVector h0 hp hηv, mul_one, Real.norm_ofNat,
    mul_assoc]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The spinor `B`** is bounded by the part of the linearised equation of the curve that is not
complex linear. In the coordinates `F` on the curve this is a part of the coefficient `C`. -/
theorem IsCurveSetting.norm_spinor_le_of_isCurveChart (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsCurveChart he u v σ P B d foot K U F k k' (A := A) (A' := A') (C := C)) {z : ℂ}
    (hz : U ∈ nhds z) (hz0 : F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)
    (hk : ∀ x ∈ U, ∀ b, k x (I * b) = k x b * imQ (direction he u (F x).2))
    (hk' : ∀ b, k' z (I * b) = k' z b * imQ (direction he u (F z).2))
    (hA : ∀ b, A z (I * b) = I * A z b ∧ A' z (I * b) = I * A' z b)
    {c : ℝ} (hk0 : k z 1 ≠ 0) (hc : ‖k' z (C z I - I * C z 1)‖ ≤ 2 * c * ‖k z 1‖) :
    ‖B (F z).1 (F z).2‖ ≤ c := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨f, hf, hfc, hfs, -, hfz⟩ := exists_contDiff_tsupport_subset (n := ⊤) hz
  have hg : IsPlaneTest U fun x => (f x : ℂ) :=
    ⟨ofRealCLM.contDiff.comp hfs, hfc.comp_left (g := ofReal) ofReal_zero,
      (closure_mono fun x (hx : (f x : ℂ) ≠ 0) => ofReal_ne_zero.1 hx).trans hf⟩
  obtain ⟨η, w, hη, -, hηv, -, hηU, -, hηs⟩ := hF.exists_field _ hg
  have hηs := hηs univ fun _ _ _ => mem_univ _
  have hη' : IsTestField univ fun t y => η t y * imQ (direction he u y) :=
    hη.of_eq_zero (contMDiff_bilin (.mul ℝ ℍ[ℝ]) hη.1 ((imQCLM.contMDiff.comp hn).comp
      contMDiff_snd)) fun t y h => by rw [h, zero_mul]
  have hηs' : IsTestField univ (spread σ d foot fun t y => η t y * imQ (direction he u y)) :=
    hηs.of_eq_zero (contMDiff_spread hS.isNormalSection.contMDiff hS.isRetraction hη'.1)
      fun t y h => by
        rw [spread, ← smul_mul_assoc, show _ • η _ _ = 0 from h, zero_mul]
  have hzU := mem_of_mem_nhds hz
  have h1 := hF.curveOperator_eq η hη hηs hηv _ z hzU hg.contDiff.contDiffAt
    (Filter.eventually_of_mem hz fun x hx => (hηU x hx).1)
  have h2 := hF.curveOperator_eq _ hη' hηs' (fun t y => by rw [← mul_assoc, hηv])
    (fun x => I * f x) z hzU (contDiffAt_const.mul hg.contDiff.contDiffAt)
    (Filter.eventually_of_mem hz fun x hx => by rw [(hηU x hx).1, hk x hx])
  have h3 := hS.isNormalSection.norm_sub_mul_imQ_eq hn hn1 hS.contMDiff hS.dotProduct_self
    hS.isRetraction hη.1 (hηv _ _) hz0.2 (interior_subset hz0.1)
  have h4 : fderiv ℝ (fun x => I * (f x : ℂ)) z = I • fderiv ℝ (fun x => (f x : ℂ)) z := by
    rw [fderiv_const_mul (hg.contDiff.contDiffAt.differentiableAt (by simp))]
  have h5 : planeOperator A A' C (fun x => I * (f x : ℂ)) z -
      I * planeOperator A A' C (fun x => (f x : ℂ)) z = C z I - I * C z 1 := by
    simp only [planeOperator, h4, smul_apply, smul_eq_mul, (hA _).1, (hA _).2, hfz, ofReal_one,
      mul_one]
    ring
  rw [h2, h1, ← hk', ← map_sub, h5, (hηU z hzU).1, hfz, ofReal_one] at h3
  rw [h3] at hc
  have h6 := norm_pos_iff.2 hk0
  nlinarith

end SeibergWitten.VortexSurface
