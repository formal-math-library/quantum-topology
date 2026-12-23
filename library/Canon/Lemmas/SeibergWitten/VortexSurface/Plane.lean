/-
The planes along which the vortex along a holomorphic curve changes slowly.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# The planes along a holomorphic curve

The kernel of the differential of a section along its zeros is the tangent plane of a holomorphic
curve. We extend these planes to a neighbourhood of the curve, such that the section is nearly
constant along them.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_normalVector_add_le`: the differential of
  the section is nearly complex linear.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_plane`: the planes along the curve.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

/-- Twice the unit quaternion that stands for the kernel of the linear map with the values `D` on
the basis, if this map is a complex linear isometry on the complement of its kernel. -/
def planeValue (v n : Fin 3 → ℝ) (D : Fin 4 → ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ k, star (unit k) * imQ v * ∑ j, ⟪D j, alphaPart v n (D k)⟫ • unit j

variable {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {D : Fin 4 → ℍ[ℝ]} {w : ℍ[ℝ]}
  (hw : imQ v * w = w * imQ n) (hw1 : ‖w‖ = 1)

include hv hn hw hw1

/-- The quaternion of the kernel in terms of a basis of the line of the values. -/
theorem planeValue_eq {a b : ℍ[ℝ]} (ha : a = ∑ k, ⟪D k, w⟫ • unit k)
    (hb : b = ∑ k, ⟪D k, w * imQ n⟫ • unit k) :
    planeValue v n D = star a * imQ v * a + star b * imQ v * b := by
  have h1 (k : Fin 4) : alphaPart v n (D k) =
      ⟪D k, w⟫ • w + ⟪D k, w * imQ n⟫ • (w * imQ n) := by
    rw [inner_smul_add_inner_smul hv hn hw, hw1, one_pow, one_smul, eq_sub_iff_add_eq,
      alphaPart_add_betaPart]
  have h2 (k : Fin 4) : ∑ j, ⟪D j, alphaPart v n (D k)⟫ • unit j =
      ⟪D k, w⟫ • a + ⟪D k, w * imQ n⟫ • b := by
    simp only [h1, inner_add_right, real_inner_smul_right, add_smul, Finset.sum_add_distrib, ha, hb,
      Finset.smul_sum, smul_smul]
  have h3 : star a = ∑ k, ⟪D k, w⟫ • star (unit k) := by
    rw [ha, star_sum]
    simp only [Quaternion.star_smul]
  have h4 : star b = ∑ k, ⟪D k, w * imQ n⟫ • star (unit k) := by
    rw [hb, star_sum]
    simp only [Quaternion.star_smul]
  simp only [planeValue, h2, h3, h4, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

omit hn hw hw1

private theorem norm_sub_two_smul_le {a b M : ℍ[ℝ]}
    (hM : M = star a * imQ v * a + star b * imQ v * b) :
    ‖M - (2 : ℝ) • (star a * imQ v * a)‖ ≤
      (2 * ‖a‖ + ‖b + imQ v * a‖) * ‖b + imQ v * a‖ := by
  have hV : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hv
  obtain ⟨E, hE⟩ : ∃ E, E = b + imQ v * a := ⟨_, rfl⟩
  have hb : b = E - imQ v * a := by rw [hE, add_sub_cancel_right]
  have h2 : M - (2 : ℝ) • (star a * imQ v * a) =
      star E * imQ v * E + star E * a - star a * E := by
    have h3 : star b * imQ v * b = star E * imQ v * E - star E * (imQ v * imQ v) * a +
        star a * (imQ v * imQ v) * E - star a * (imQ v * imQ v) * (imQ v * a) := by
      rw [hb, star_sub, star_mul, star_imQ]
      noncomm_ring
    rw [hM, h3, hV, two_smul]
    noncomm_ring
  rw [← hE, h2]
  refine (norm_sub_le_of_le (norm_add_le _ _) (le_refl ‖star a * E‖)).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hv, norm_star, norm_star]
  ring

private theorem norm_two_smul (a : ℍ[ℝ]) :
    ‖(2 : ℝ) • (star a * imQ v * a)‖ = 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, norm_mul, norm_mul, norm_imQ hv, norm_star, Real.norm_of_nonneg zero_le_two]
  ring

private theorem norm_mul_sub_le (a : ℍ[ℝ]) {M : ℍ[ℝ]} (h1 : 1 ≤ ‖M‖) :
    ‖a * (‖M‖⁻¹ • M) - imQ v * a‖ ≤ 2 * ‖a‖ * ‖M - (2 : ℝ) • (star a * imQ v * a)‖ := by
  obtain ⟨F, hF⟩ : ∃ F, F = M - (2 : ℝ) • (star a * imQ v * a) := ⟨_, rfl⟩
  have h3 : a * M = (2 * ‖a‖ ^ 2) • (imQ v * a) + a * F := by
    rw [hF, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, ← sq, Quaternion.coe_mul_eq_smul, smul_mul_assoc,
      smul_smul, add_sub_cancel]
  have h4 : |2 * ‖a‖ ^ 2 - ‖M‖| ≤ ‖F‖ := by
    rw [← norm_two_smul hv, abs_sub_comm, hF]
    exact abs_norm_sub_norm_le _ _
  have h5 : a * (‖M‖⁻¹ • M) - imQ v * a =
      ‖M‖⁻¹ • ((2 * ‖a‖ ^ 2 - ‖M‖) • (imQ v * a) + a * F) := by
    have h6 : ‖M‖ ≠ 0 := by linarith
    rw [mul_smul_comm, h3, sub_smul, smul_add, smul_add, smul_sub, smul_smul ‖M‖⁻¹ ‖M‖,
      inv_mul_cancel₀ h6, one_smul]
    abel
  rw [h5, norm_smul, norm_inv, norm_norm, ← hF]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
    ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_mul, norm_mul, norm_imQ hv, one_mul, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg a)]

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

/-- The differential of the section is nearly complex linear near the curve. -/
theorem IsNormalSection.exists_norm_normalVector_add_le (hσ : IsNormalSection he u v Ω σ P B)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    {K : ℝ} (hK : HasFieldBounds he u v σ P B K) :
    ∃ C, 0 ≤ C ∧ ∀ t y, (t, y) ∈ Ω → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y (w * imQ (direction he u y)) +
          imQ (v t y) * normalVector e σ t y w‖ ≤ C * ‖σ t y‖ * ‖w‖ := by
  obtain ⟨C, hC⟩ := hσ.exists_pathDirac_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨|C| * K + 4 * K ^ 2 + 7 * K, by positivity, fun t y hp w hw => ?_⟩
  obtain rfl | hw0 := eq_or_ne w 0
  · simp [normalVector]
  set s := ‖σ t y‖
  have hs0 : 0 ≤ s := norm_nonneg (σ t y)
  have hn (q : ℍ[ℝ]) : ‖q * imQ (direction he u y)‖ = ‖q‖ := by
    rw [norm_mul, norm_imQ (hn1 y), mul_one]
  have h1 : ‖∑ k, star (unit k) * pathDeriv e σ t y (unit k)‖ ≤
      |C| * K * s + 4 * K ^ 2 * s + K * s + 2 * K * s := by
    have h2 : ∑ k, star (unit k) * pathDeriv e σ t y (unit k) = (pathDirac he u P σ t y -
        (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)) +
          (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y) +
            dirac he u y 0 (σ t y) 0 + ∑ k, star (unit k) *
              ((1 / 2 * ⟪P t y, unit k⟫) • (σ t y * imQ (direction he u y))) := by
      rw [pathDirac_eq_sum]
      simp only [spinorDeriv, mul_sub, Finset.sum_sub_distrib]
      abel
    have h3 : ‖pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y‖ ≤ 8 * (K * s) := by
      refine (norm_sum_le_of_le _ (n := fun _ => 2 * (K * s)) fun k _ => ?_).trans_eq
        (by simp; ring)
      rw [pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (by simp)), norm_smul, norm_unit,
        mul_one, norm_mul, Real.norm_of_nonneg zero_le_two]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ?_ hs0)) zero_le_two
      exact (hK.norm_deriv_le t y _).trans_eq (by rw [norm_unit, mul_one])
    rw [h2]
    refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ?_ ?_)
      (hK.norm_dirac_le y _)) ?_
    · refine (hC t y hp).trans ?_
      have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg s)
      have h5 := mul_le_mul_of_nonneg_left (hK.norm_le t y) (mul_nonneg (abs_nonneg C) hs0)
      linarith
    · rw [norm_smul, norm_mul, norm_star, Real.norm_of_nonneg (by norm_num)]
      have h4 := mul_le_mul h3 (hK.norm_spinor_le t y) (norm_nonneg _) (by positivity)
      linarith
    · refine (norm_sum_le_of_le _ (n := fun _ => 1 / 2 * K * s) fun k _ => ?_).trans_eq
        (by simp; ring)
      rw [norm_mul, norm_star, norm_unit, one_mul, norm_smul, hn, norm_mul,
        Real.norm_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        ?_) (by norm_num)) hs0
      rw [norm_unit, mul_one]
      exact hK.norm_form_le t y
  set a := normalVector e σ t y w with ha
  set b := normalVector e σ t y (w * imQ (direction he u y)) with hb
  have h2 : (star a + star b * imQ (v t y)) * w =
      ‖w‖ ^ 2 • (∑ k, star (unit k) * pathDeriv e σ t y (unit k) - ∑ k, star (unit k) *
        betaPart (v t y) (direction he u y) (pathDeriv e σ t y (unit k))) := by
    have h3 (k : Fin 4) := inner_smul_add_inner_smul (hv1 t y) (hn1 y) hw
      (pathDeriv e σ t y (unit k))
    rw [← Finset.sum_sub_distrib, Finset.smul_sum, add_mul, mul_assoc, hw]
    simp only [← mul_sub, ← mul_smul_comm, ← h3, mul_add, Finset.sum_add_distrib]
    rw [ha, hb, normalVector, normalVector, star_sum, star_sum, Finset.sum_mul, Finset.sum_mul]
    simp only [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm]
  have h3 : ‖∑ k, star (unit k) * betaPart (v t y) (direction he u y)
      (pathDeriv e σ t y (unit k))‖ ≤ 4 * K * s := by
    refine (norm_sum_le_of_le _ (n := fun _ => K * s) fun k _ => ?_).trans_eq (by simp; ring)
    rw [norm_mul, norm_star, norm_unit, one_mul]
    exact (hK.norm_betaPart_le t y _).trans_eq (by rw [norm_unit, mul_one])
  have h4 : ‖b + imQ (v t y) * a‖ = ‖star a + star b * imQ (v t y)‖ := by
    have h5 : b + imQ (v t y) * a = imQ (v t y) * star (star a + star b * imQ (v t y)) := by
      rw [star_add, star_mul, star_star, star_star, star_imQ, mul_add, neg_mul, mul_neg,
        ← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 t y)]
      noncomm_ring
    rw [h5, norm_mul, norm_imQ (hv1 t y), one_mul, norm_star]
  have h5 := congrArg norm h2
  rw [norm_mul, norm_smul, norm_pow, norm_norm] at h5
  rw [h4]
  have h6 := norm_sub_le_of_le h1 h3
  have hw1 : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine le_of_mul_le_mul_right (h5.trans_le ((mul_le_mul_of_nonneg_left h6
    (sq_nonneg ‖w‖)).trans_eq ?_)) hw1
  ring

/-- The imaginary part of a quaternion, divided by the norm where this is at least one. -/
def unitPart (q : ℍ[ℝ]) : Fin 3 → ℝ :=
  (√(‖q‖ ^ 2 + Real.smoothTransition (1 - ‖q‖ ^ 2)))⁻¹ • imPart q

private theorem add_smoothTransition_pos (q : ℍ[ℝ]) :
    0 < ‖q‖ ^ 2 + Real.smoothTransition (1 - ‖q‖ ^ 2) := by
  obtain rfl | hq := eq_or_ne q 0
  · simp
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hq) 2) (Real.smoothTransition.nonneg _)

/-- The normalised imaginary part is smooth. -/
theorem contDiff_unitPart : ContDiff ℝ ∞ unitPart := by
  have h1 : ContDiff ℝ ∞ fun q : ℍ[ℝ] => ‖q‖ ^ 2 := contDiff_norm_sq ℝ
  exact (((h1.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub h1))).sqrt
    fun q => (add_smoothTransition_pos q).ne').inv
      fun q => (Real.sqrt_pos.2 (add_smoothTransition_pos q)).ne').smul imVecCLM.contDiff

/-- The imaginary part as a quaternion. -/
theorem imQ_imPart (q : ℍ[ℝ]) : imQ (imPart q) = q.im := by
  ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- The normalised imaginary part is not longer than one. -/
theorem unitPart_dotProduct_self_le (q : ℍ[ℝ]) : unitPart q ⬝ᵥ unitPart q ≤ 1 := by
  have h0 := add_smoothTransition_pos q
  have h1 : imPart q ⬝ᵥ imPart q ≤ ‖q‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', dotProduct,
      Fin.sum_univ_three]
    simp only [imPart, Matrix.cons_val]
    linarith [sq_nonneg q.re]
  rw [unitPart, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h0.le, inv_mul_le_one₀ h0]
  exact h1.trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))

/-- The normalised imaginary part of an imaginary quaternion that is not small. -/
theorem imQ_unitPart {q : ℍ[ℝ]} (hq : q.re = 0) (h1 : 1 ≤ ‖q‖) :
    imQ (unitPart q) = ‖q‖⁻¹ • q := by
  have h2 : imQ (unitPart q) = (√(‖q‖ ^ 2 + Real.smoothTransition (1 - ‖q‖ ^ 2)))⁻¹ •
      imQ (imPart q) := map_smul imQCLM _ _
  have h3 : q.im = q := by ext <;> simp [hq]
  rw [h2, imQ_imPart, h3, Real.smoothTransition.zero_of_nonpos (by nlinarith), add_zero,
    Real.sqrt_sq (norm_nonneg q)]

/-- The quaternion of the kernel depends smoothly on the linear map. -/
theorem contDiff_planeValue : ContDiff ℝ ∞
    fun x : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) => planeValue x.1.1 x.1.2 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) => imQ x.1.1 :=
    imQCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun x : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) => imQ x.1.2 :=
    imQCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have h3 (k : Fin 4) : ContDiff ℝ ∞
      fun x : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (Fin 4 → ℍ[ℝ]) => x.2 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp contDiff_snd
  exact ContDiff.sum fun k _ => (contDiff_const.mul h1).mul (ContDiff.sum fun j _ =>
    ((h3 j).inner ℝ (((h3 k).sub ((h1.mul (h3 k)).mul h2)).const_smul (1 / 2 : ℝ))).smul
      contDiff_const)

variable [CompactSpace Y] {d : ℝ}

/-- The unit vectors of the planes along a holomorphic curve, in terms of the derivatives of the
section. -/
theorem IsNormalSection.exists_unitPart_planeValue (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : 0 < d) : ∃ d' > 0, d' ≤ d ∧
      let m t y := unitPart (planeValue (v t y) (direction he u y)
        fun k => pathDeriv e σ t y (unit k))
      (∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' → m t y ⬝ᵥ m t y = 1) ∧
      ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' → ∀ w : ℍ[ℝ],
        imQ (v t y) * w = w * imQ (direction he u y) →
          ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
            C * ‖σ t y‖ * ‖w‖ := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨C₁, hC₁, h1⟩ := hσ.exists_norm_normalVector_add_le hn1 hv1 hK
  obtain ⟨C₂, h2⟩ := hσ.exists_normalVector_le
  obtain ⟨C, hC1, hC2, hC3⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C :=
    ⟨max 1 (max C₁ C₂), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have h3 (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) (hs : ‖σ t y‖ < min d (1 / (16 * C))) (w : ℍ[ℝ])
      (hw : imQ (v t y) * w = w * imQ (direction he u y)) (hw1 : ‖w‖ = 1) :
      (planeValue (v t y) (direction he u y) fun k => pathDeriv e σ t y (unit k)).re = 0 ∧
      1 ≤ ‖planeValue (v t y) (direction he u y) fun k => pathDeriv e σ t y (unit k)‖ ∧
      ‖normalVector e σ t y w * imQ (unitPart (planeValue (v t y) (direction he u y)
        fun k => pathDeriv e σ t y (unit k))) - imQ (v t y) * normalVector e σ t y w‖ ≤
          20 * C * ‖σ t y‖ := by
    set M := planeValue (v t y) (direction he u y) fun k => pathDeriv e σ t y (unit k)
    set s := ‖σ t y‖
    set a := normalVector e σ t y w
    have hs0 : 0 ≤ s := norm_nonneg (σ t y)
    have hsC : C * s ≤ 1 / 16 := by
      have h4 := (hs.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    have hs1 : s ≤ 1 / 16 := by linarith [mul_le_mul_of_nonneg_right hC1 hs0]
    set b := normalVector e σ t y (w * imQ (direction he u y))
    have hM : M = star a * imQ (v t y) * a + star b * imQ (v t y) * b :=
      planeValue_eq (hv1 t y) (hn1 y) hw hw1 rfl rfl
    have hM1 := norm_sub_two_smul_le (hv1 t y) hM
    have hE := h1 t y hp w hw
    have ha := h2 t y hp w hw
    rw [hw1, mul_one] at hE
    rw [hw1, one_pow, mul_one] at ha
    have hE1 : ‖b + imQ (v t y) * a‖ ≤ C * s :=
      hE.trans (mul_le_mul_of_nonneg_right hC2 hs0)
    have ha1 : |‖a‖ ^ 2 - 1| ≤ 1 / 4 := by
      refine ha.trans ((mul_le_mul_of_nonneg_right hC3 (sq_nonneg s)).trans ?_)
      nlinarith
    rw [abs_le] at ha1
    have ha2 : ‖a‖ ≤ 2 := by nlinarith [norm_nonneg a]
    have hF : ‖M - (2 : ℝ) • (star a * imQ (v t y) * a)‖ ≤ 5 * (C * s) := by
      refine hM1.trans (mul_le_mul ?_ hE1 (norm_nonneg _) (by norm_num))
      linarith
    have hM2 : 1 ≤ ‖M‖ := by
      have h4 := norm_sub_norm_le ((2 : ℝ) • (star a * imQ (v t y) * a)) M
      rw [norm_two_smul (hv1 t y), norm_sub_rev] at h4
      linarith
    have hM3 : M.re = 0 := by
      have h4 (q : ℍ[ℝ]) : (star q * imQ (v t y) * q).re = 0 := by
        have h5 := congrArg (fun q : ℍ[ℝ] => q.re)
          (show star (star q * imQ (v t y) * q) = -(star q * imQ (v t y) * q) by
            rw [star_mul, star_mul, star_star, star_imQ]; noncomm_ring)
        rw [Quaternion.re_star, Quaternion.re_neg] at h5
        linarith
      rw [hM, Quaternion.re_add, h4, h4, add_zero]
    refine ⟨hM3, hM2, ?_⟩
    rw [imQ_unitPart hM3 hM2]
    refine (norm_mul_sub_le (hv1 t y) a hM2).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left ha2 zero_le_two) hF (norm_nonneg _)
        (by norm_num)).trans_eq (by ring))
  refine ⟨min d (1 / (16 * C)), lt_min hd (by positivity), min_le_left _ _, fun t y hp hs => ?_,
    20 * C, fun t y hp hs w hw => ?_⟩
  · obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v t y) (direction he u y)
    have h4 := norm_ne_zero_iff.2 hq
    obtain ⟨h5, h6, -⟩ := h3 t y hp hs (‖alphaPart (v t y) (direction he u y) q‖⁻¹ •
      alphaPart (v t y) (direction he u y) q)
      (by rw [mul_smul_comm, imQ_mul_alphaPart (hv1 t y) (hn1 y), smul_mul_assoc])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4])
    have h7 := congrArg (fun q : ℍ[ℝ] => ‖q‖ ^ 2) (imQ_unitPart h5 h6)
    simp only [norm_smul, norm_inv, norm_norm] at h7
    rw [inv_mul_cancel₀ (by linarith), one_pow, sq, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def'] at h7
    rw [dotProduct, Fin.sum_univ_three, ← h7]
    simp only [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  · obtain rfl | hw0 := eq_or_ne w 0
    · simp [normalVector]
    have h4 := norm_ne_zero_iff.2 hw0
    obtain ⟨-, -, h5⟩ := h3 t y hp hs (‖w‖⁻¹ • w) (by rw [mul_smul_comm, hw, smul_mul_assoc])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4])
    have h6 : normalVector e σ t y (‖w‖⁻¹ • w) = ‖w‖⁻¹ • normalVector e σ t y w := by
      simp only [normalVector, real_inner_smul_right, Finset.smul_sum, smul_smul]
    rw [h6, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, norm_inv, norm_norm,
      inv_mul_le_iff₀ (norm_pos_iff.2 hw0)] at h5
    exact h5.trans_eq (by ring)

/-- **The planes along a holomorphic curve.** They are given by unit vectors `m` that nearly satisfy
`N m = v N`, for the normal vectors `N` of the curve. -/
theorem IsNormalSection.exists_plane (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hd : 0 < d) : ∃ (m : ℝ → Y → Fin 3 → ℝ) (d' : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => m p.1 p.2) ∧
      (∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C) ∧
      (∀ t y, m t y ⬝ᵥ m t y ≤ 1) ∧ 0 < d' ∧ d' ≤ d ∧
      (∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' → m t y ⬝ᵥ m t y = 1) ∧
      ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d' → ∀ w : ℍ[ℝ],
        imQ (v t y) * w = w * imQ (direction he u y) →
          ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
            C * ‖σ t y‖ * ‖w‖ := by
  obtain ⟨d', hd', h1, h2⟩ := hσ.exists_unitPart_planeValue hn hn1 ⟨hv, hvl⟩ hv1 hd
  have h3 : HasBoundedDerivs e σ :=
    ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  have h4 := ((HasBoundedDerivs.prodMk he ⟨hv, hvl⟩ (hasBoundedDerivs_const he hn)).prodMk he
    (HasBoundedDerivs.pi he fun k => h3.pathDeriv he k)).comp he
      (contDiff_unitPart.comp contDiff_planeValue)
  exact ⟨_, d', h4.contMDiff, h4.exists_norm_le, fun t y => unitPart_dotProduct_self_le _, hd', h1,
    h2⟩

end SeibergWitten.VortexSurface
