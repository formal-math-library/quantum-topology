/-
The standard ideal triangle of the upper half-plane: its symmetries, the uniqueness of the
normal form of a face, and the reduction of shear parameters to one lift of each face.
-/
import Canon.Lemmas.Teichmuller.IdealSquare
import Canon.Teichmuller.IdealTriangle
import Canon.Teichmuller.Uniformization

/-!
# The standard ideal triangle and the normal form of a developed face

The shear parameters of a developed hyperbolic structure are read after a lifted face has been
moved onto the standard ideal triangle, with vertices `-1`, `0`, `∞`, by a Möbius
transformation.  This file collects what is needed to handle this normal form.

* The two triangles: `Teichmuller.mem_shearedTriangle_iff` describes the image of the standard
  triangle under `z ↦ -t z̄` as the ideal triangle with vertices `0`, `t`, `∞`.
* Limits: how a Möbius transformation moves a limit at a real point or at `∞`
  (`Teichmuller.tendsto_sl2_smul`, `Teichmuller.tendsto_sl2_smul_of_im_atTop`).
* The rotation `z ↦ -1 / (z + 1)` of the standard triangle, which turns a parametrisation with
  the corner `k` at `0` into one with the corner `k + 1` at `0`
  (`Teichmuller.IsStandardFace.rotate`).
* The normal form is unique: a Möbius transformation that carries a parametrisation of the
  standard triangle to another one with the same corner at `0` acts as the identity
  (`Teichmuller.IsStandardFace.smul_eq`, `Teichmuller.IsStandardFace.smul_eq_smul`).
* The transformations `z ↦ z / t - 1` and `z ↦ -t / z`, which carry the ideal triangle with
  vertices `0`, `t`, `∞` onto the standard one (`Teichmuller.shearAffine`,
  `Teichmuller.shearInversion`).
* The mirror image of a face in normal form cannot be put in normal form
  (`Teichmuller.mirrorConj`, `Teichmuller.IsStandardFace.not_mirror`).
* `Teichmuller.developedFaces_of_lifts`: for a development, the two conditions that define the
  shear parameters, on all the lifted faces and on all the pairs of lifted faces that meet along
  an edge, follow from the same conditions on one lift of each face and, for each pair of glued
  sides, one lift of the second face.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

namespace Teichmuller

/-- The filter of the points of the ideal triangle that approach its missing vertex `k`. -/
abbrev cornerFilter (k : Fin 3) : Filter Surface.idealTriangle :=
  comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1))

/-! ### The two triangles -/

/-- The points of the standard ideal triangle. -/
theorem mem_standardTriangle_iff {z : ℍ} :
    z ∈ standardTriangle ↔ -1 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ Complex.normSq (z : ℂ) + z.re :=
  Iff.rfl

/-- For `t > 0` the image of the standard ideal triangle under `z ↦ -t z̄` is the ideal triangle
with vertices `0`, `t`, `∞`: the points between the vertical half-lines above `0` and `t` that
are not inside the half-circle from `0` to `t`. -/
theorem mem_shearedTriangle_iff {t : ℝ} (ht : 0 < t) {w : ℍ} :
    w ∈ shearedTriangle t ↔ 0 ≤ w.re ∧ w.re ≤ t ∧ t * w.re ≤ Complex.normSq (w : ℂ) := by
  constructor
  · rintro ⟨z, ⟨h1, h2, h3⟩, hw⟩
    have hre : w.re = -(t * z.re) := by
      have := congrArg Complex.re hw
      simpa using this
    have him : w.im = t * z.im := by
      have := congrArg Complex.im hw
      simpa using this
    have hn : Complex.normSq (w : ℂ) = t ^ 2 * Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply, Complex.normSq_apply, coe_re, coe_im, coe_re, coe_im, hre, him]
      ring
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [hn, hre]
    nlinarith [mul_nonneg (sq_nonneg t) h3]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨⟨-w.re / t, w.im / t⟩, div_pos w.im_pos ht⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · change -1 ≤ -w.re / t
      rw [le_div_iff₀ ht]
      linarith
    · change -w.re / t ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    · change 0 ≤ Complex.normSq (⟨-w.re / t, w.im / t⟩ : ℂ) + -w.re / t
      rw [Complex.normSq_apply] at h3 ⊢
      rw [coe_re, coe_im] at h3
      have e : -w.re / t * (-w.re / t) + w.im / t * (w.im / t) + -w.re / t =
          (w.re * w.re + w.im * w.im - t * w.re) / t ^ 2 := by
        field_simp
        ring
      change 0 ≤ -w.re / t * (-w.re / t) + w.im / t * (w.im / t) + -w.re / t
      rw [e]
      exact div_nonneg (by linarith) (sq_nonneg t)
    · apply Complex.ext
      · simp
        field_simp
      · simp
        field_simp

/-! ### Möbius transformations and limits -/

section Limits

variable {α : Type*} {l : Filter α}

/-- If points of the upper half-plane tend to a real number `a` that is not the pole of the
Möbius transformation `g`, then their images under `g` tend to the image of `a`. -/
theorem tendsto_sl2_smul (g : SL(2, ℝ)) {c : α → ℍ} {a : ℝ}
    (h : Tendsto (fun y => (c y : ℂ)) l (𝓝 (a : ℂ))) (hd : g 1 0 * a + g 1 1 ≠ 0) :
    Tendsto (fun y => ((g • c y : ℍ) : ℂ)) l
      (𝓝 (((g 0 0 * a + g 0 1) / (g 1 0 * a + g 1 1) : ℝ) : ℂ)) := by
  have hd' : ((g 1 0 : ℝ) : ℂ) * (a : ℂ) + ((g 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have e : (((g 0 0 * a + g 0 1) / (g 1 0 * a + g 1 1) : ℝ) : ℂ) =
      (((g 0 0 : ℝ) : ℂ) * (a : ℂ) + ((g 0 1 : ℝ) : ℂ)) /
        (((g 1 0 : ℝ) : ℂ) * (a : ℂ) + ((g 1 1 : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [e]
  simp only [sl2_smul_coe]
  exact ((tendsto_const_nhds.mul h).add tendsto_const_nhds).div
    ((tendsto_const_nhds.mul h).add tendsto_const_nhds) hd'

/-- If the imaginary parts of points of the upper half-plane tend to infinity, and the Möbius
transformation `g` does not fix `∞`, then their images under `g` tend to the image of `∞`. -/
theorem tendsto_sl2_smul_of_im_atTop (g : SL(2, ℝ)) {c : α → ℍ}
    (h : Tendsto (fun y => (c y).im) l atTop) (hc : g 1 0 ≠ 0) :
    Tendsto (fun y => ((g • c y : ℍ) : ℂ)) l (𝓝 ((g 0 0 / g 1 0 : ℝ) : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ y, ‖((g • c y : ℍ) : ℂ) - ((g 0 0 / g 1 0 : ℝ) : ℂ)‖ ≤
      ((g 1 0) ^ 2 * (c y).im)⁻¹ := by
    intro y
    have hD := sl2_denom_ne_zero g (c y)
    have hc' : ((g 1 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    have hdet :
        ((g 0 0 : ℝ) : ℂ) * ((g 1 1 : ℝ) : ℂ) - ((g 0 1 : ℝ) : ℂ) * ((g 1 0 : ℝ) : ℂ) = 1 := by
      exact_mod_cast sl2_det g
    have e : ((g • c y : ℍ) : ℂ) - ((g 0 0 / g 1 0 : ℝ) : ℂ) =
        -1 / (((g 1 0 : ℝ) : ℂ) * (((g 1 0 : ℝ) : ℂ) * (c y : ℂ) + ((g 1 1 : ℝ) : ℂ))) := by
      rw [sl2_smul_coe]
      push_cast
      rw [div_sub_div _ _ hD hc', div_eq_div_iff (mul_ne_zero hD hc') (mul_ne_zero hc' hD)]
      linear_combination
        (-((g 1 0 : ℝ) : ℂ) * (((g 1 0 : ℝ) : ℂ) * (c y : ℂ) + ((g 1 1 : ℝ) : ℂ))) * hdet
    have him : |g 1 0| * (c y).im ≤ ‖((g 1 0 : ℝ) : ℂ) * (c y : ℂ) + ((g 1 1 : ℝ) : ℂ)‖ := by
      have h1 := Complex.abs_im_le_norm (((g 1 0 : ℝ) : ℂ) * (c y : ℂ) + ((g 1 1 : ℝ) : ℂ))
      have h2 : (((g 1 0 : ℝ) : ℂ) * (c y : ℂ) + ((g 1 1 : ℝ) : ℂ)).im = g 1 0 * (c y).im := by
        simp
      rwa [h2, abs_mul, abs_of_pos (c y).im_pos] at h1
    have hpos : 0 < (g 1 0) ^ 2 * (c y).im := mul_pos (by positivity) (c y).im_pos
    rw [e, norm_div, norm_neg, norm_one, norm_mul, one_div, Complex.norm_real, Real.norm_eq_abs]
    refine inv_anti₀ hpos ?_
    calc (g 1 0) ^ 2 * (c y).im = |g 1 0| * (|g 1 0| * (c y).im) := by
          rw [← sq_abs]
          ring
      _ ≤ |g 1 0| * ‖((g 1 0 : ℝ) : ℂ) * (c y : ℂ) + ((g 1 1 : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left him (abs_nonneg _)
  refine squeeze_zero (fun y => norm_nonneg _) hb ?_
  exact tendsto_inv_atTop_zero.comp (h.const_mul_atTop (by positivity))

end Limits

/-! ### The rotation of the standard triangle -/

/-- The Möbius transformation `z ↦ -1 / (z + 1)`: the rotation of order three of the standard
ideal triangle that carries its vertices `0`, `∞`, `-1` to `-1`, `0`, `∞`. -/
def standardRotation : SL(2, ℝ) :=
  ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- The rotation of the standard triangle, in coordinates. -/
theorem standardRotation_smul_coe (z : ℍ) :
    ((standardRotation • z : ℍ) : ℂ) = -1 / ((z : ℂ) + 1) := by
  rw [sl2_smul_coe]
  simp [standardRotation]

/-- The rotation `z ↦ -1 / (z + 1)` preserves the standard ideal triangle. -/
theorem standardRotation_smul_mem_iff (z : ℍ) :
    standardRotation • z ∈ standardTriangle ↔ z ∈ standardTriangle := by
  have hN : 0 < (z.re + 1) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z.im_pos 2)
  have hns : Complex.normSq ((z : ℂ) + 1) = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hre : (standardRotation • z).re = -(z.re + 1) / ((z.re + 1) ^ 2 + z.im ^ 2) := by
    have h := congrArg Complex.re (standardRotation_smul_coe z)
    rw [coe_re, Complex.div_re, hns] at h
    rw [h]
    simp
  have hnorm : Complex.normSq ((standardRotation • z : ℍ) : ℂ) =
      1 / ((z.re + 1) ^ 2 + z.im ^ 2) := by
    rw [standardRotation_smul_coe, map_div₀, Complex.normSq_neg, map_one, hns]
  rw [mem_standardTriangle_iff, mem_standardTriangle_iff, hre, hnorm, Complex.normSq_apply,
    coe_re, coe_im]
  rw [le_div_iff₀ hN, div_le_iff₀ hN, ← add_div, le_div_iff₀ hN]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · rintro ⟨a, b, c⟩
    exact ⟨by nlinarith, by linarith, by linarith⟩

/-- The image of the standard ideal triangle under the rotation is the standard triangle. -/
theorem range_standardRotation_smul {c : Surface.idealTriangle → ℍ}
    (hc : Set.range c = standardTriangle) :
    Set.range (fun y => standardRotation • c y) = standardTriangle := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    exact (standardRotation_smul_mem_iff _).2 (hc ▸ Set.mem_range_self y)
  · intro hw
    have h : standardRotation⁻¹ • w ∈ standardTriangle :=
      (standardRotation_smul_mem_iff _).1 (by rwa [smul_inv_smul])
    rw [← hc] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by simp [hy]⟩

/-- Rotating a parametrisation of the standard triangle: if the corner `k` is at `0`, then
after the rotation `z ↦ -1 / (z + 1)` the corner `k + 1` is at `0`. -/
theorem IsStandardFace.rotate {c : Surface.idealTriangle → ℍ} {k : Fin 3}
    (h : IsStandardFace c k) : IsStandardFace (fun y => standardRotation • c y) (k + 1) := by
  obtain ⟨hinj, hrange, h0, h1, h2⟩ := h
  have key : ∀ j : Fin 3, j + 1 + 2 = j ∧ j + 1 + 1 = j + 2 := by decide
  have hk : k + 1 + 2 = k := (key k).1
  have hk1 : k + 1 + 1 = k + 2 := (key k).2
  have hmem : ∀ y, c y ∈ standardTriangle := fun y => hrange ▸ Set.mem_range_self y
  refine ⟨fun a b hab => hinj (MulAction.injective standardRotation hab),
    range_standardRotation_smul hrange, ?_, ?_, ?_⟩
  · have h := tendsto_sl2_smul_of_im_atTop standardRotation h1 (by simp [standardRotation])
    simpa [standardRotation] using h
  · rw [hk1]
    have hu : Tendsto (fun y => (c y).re + 1) (cornerFilter (k + 2)) (𝓝 0) := by
      have h := ((Complex.continuous_re.tendsto _).comp h2).add_const 1
      simpa using h
    have hv : Tendsto (fun y => (c y).im) (cornerFilter (k + 2)) (𝓝 0) := by
      have h := (Complex.continuous_im.tendsto _).comp h2
      simp only [Complex.neg_im, Complex.one_im, neg_zero] at h
      exact h
    have hv' : Tendsto (fun y => 5 * (c y).im) (cornerFilter (k + 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun y =>
        mul_pos (by norm_num) (c y).im_pos⟩
      simpa using hv.const_mul 5
    have hinv := tendsto_inv_nhdsGT_zero.comp hv'
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [hu.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hv.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy1 hy2
    obtain ⟨m1, m2, m3⟩ := hmem y
    rw [Complex.normSq_apply, coe_re, coe_im] at m3
    have hpos := (c y).im_pos
    have hu0 : 0 ≤ (c y).re + 1 := by linarith
    have hu2 : (c y).re + 1 ≤ 2 * (c y).im ^ 2 := by nlinarith
    have hN : 0 < ((c y).re + 1) ^ 2 + (c y).im ^ 2 := by positivity
    have e : (standardRotation • c y).im = (c y).im / (((c y).re + 1) ^ 2 + (c y).im ^ 2) := by
      rw [sl2_smul_im]
      simp [standardRotation]
    change (5 * (c y).im)⁻¹ ≤ (standardRotation • c y).im
    rw [e, inv_eq_one_div, div_le_div_iff₀ (by positivity) hN]
    nlinarith [mul_nonneg hu0 hu0, mul_nonneg hpos.le hpos.le]
  · rw [hk]
    have h0' : Tendsto (fun y => (c y : ℂ)) (cornerFilter k) (𝓝 ((0 : ℝ) : ℂ)) := by
      simpa using h0
    have h := tendsto_sl2_smul standardRotation h0' (by simp [standardRotation])
    simpa [standardRotation] using h

/-! ### Uniqueness of the normal form -/

/-- A Möbius transformation that carries a parametrisation of the standard ideal triangle to
another one with the same corner at `0` acts as the identity: it fixes the three vertices. -/
theorem IsStandardFace.smul_eq {c : Surface.idealTriangle → ℍ} {k : Fin 3} {h : SL(2, ℝ)}
    (hc : IsStandardFace c k) (hh : IsStandardFace (fun y => h • c y) k) (z : ℍ) : h • z = z := by
  obtain ⟨-, -, c0, c1, c2⟩ := hc
  obtain ⟨-, -, d0, d1, d2⟩ := hh
  have hdet := sl2_det h
  have h10 : h 1 0 = 0 := by
    by_contra hne
    have := idealVertex_neBot (k + 1)
    have t1 := tendsto_sl2_smul_of_im_atTop h c1 hne
    have t2 := (Complex.continuous_im.tendsto _).comp t1
    exact not_tendsto_nhds_of_tendsto_atTop d1 _ t2
  rw [h10, mul_zero, sub_zero] at hdet
  have h11 : h 1 1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have h01 : h 0 1 = 0 := by
    have := idealVertex_neBot k
    have c0' : Tendsto (fun y => (c y : ℂ)) (cornerFilter k) (𝓝 ((0 : ℝ) : ℂ)) := by
      simpa using c0
    have t := tendsto_sl2_smul h c0' (by simpa [h10] using h11)
    have e := tendsto_nhds_unique t d0
    have e' : (h 0 0 * 0 + h 0 1) / (h 1 0 * 0 + h 1 1) = 0 := by exact_mod_cast e
    rw [h10] at e'
    simpa [h11] using e'
  have h00 : h 0 0 = h 1 1 := by
    have := idealVertex_neBot (k + 2)
    have c2' : Tendsto (fun y => (c y : ℂ)) (cornerFilter (k + 2)) (𝓝 ((-1 : ℝ) : ℂ)) := by
      simpa using c2
    have t := tendsto_sl2_smul h c2' (by simpa [h10] using h11)
    have e := tendsto_nhds_unique t d2
    have e' : (h 0 0 * -1 + h 0 1) / (h 1 0 * -1 + h 1 1) = -1 := by exact_mod_cast e
    rw [div_eq_iff (by simpa [h10] using h11), h10, h01] at e'
    linarith
  have h11' : ((h 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h11
  apply UpperHalfPlane.ext
  rw [sl2_smul_coe, h10, h01, h00]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ h11']

/-- Two Möbius transformations that put the same map in normal form, with the same corner at
`0`, act in the same way on the hyperbolic plane. -/
theorem IsStandardFace.smul_eq_smul {d : Surface.idealTriangle → ℍ} {k : Fin 3} {g₁ g₂ : SL(2, ℝ)}
    (h₁ : IsStandardFace (fun y => g₁ • d y) k) (h₂ : IsStandardFace (fun y => g₂ • d y) k)
    (z : ℍ) : g₁ • z = g₂ • z := by
  have key := IsStandardFace.smul_eq (h := g₂ * g₁⁻¹) h₁ (by simpa [mul_smul] using h₂) (g₁ • z)
  rw [mul_smul, inv_smul_smul] at key
  exact key.symm

/-! ### The triangle with vertices `0`, `t`, `∞` -/

/-- The Möbius transformation `z ↦ z / t - 1`, for `t > 0`: it carries the ideal triangle with
vertices `0`, `t`, `∞` onto the standard one, the vertices going to `-1`, `0`, `∞`. -/
noncomputable def shearAffine (t : ℝ) : SL(2, ℝ) :=
  dil (-(Real.log t / 2)) * trans (-t)

/-- The transformation `z ↦ z / t - 1`, in coordinates. -/
theorem shearAffine_smul_coe {t : ℝ} (ht : 0 < t) (z : ℍ) :
    ((shearAffine t • z : ℍ) : ℂ) = (z : ℂ) / t - 1 := by
  have e : Real.exp (2 * -(Real.log t / 2)) = t⁻¹ := by
    rw [show 2 * -(Real.log t / 2) = -Real.log t by ring, Real.exp_neg, Real.exp_log ht]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [shearAffine, mul_smul, dil_smul_coe, trans_smul_coe, e]
  push_cast
  field_simp
  ring

/-- The transformation `z ↦ z / t - 1` carries the ideal triangle with vertices `0`, `t`, `∞`,
and no other point, into the standard ideal triangle. -/
theorem shearAffine_smul_mem_iff {t : ℝ} (ht : 0 < t) (z : ℍ) :
    shearAffine t • z ∈ standardTriangle ↔ z ∈ shearedTriangle t := by
  have hre : (shearAffine t • z).re = z.re / t - 1 := by
    have h := congrArg Complex.re (shearAffine_smul_coe ht z)
    rw [coe_re] at h
    rw [h]
    simp [Complex.div_ofReal_re]
  have him : (shearAffine t • z).im = z.im / t := by
    have h := congrArg Complex.im (shearAffine_smul_coe ht z)
    rw [coe_im] at h
    rw [h]
    simp [Complex.div_ofReal_im]
  have e : (z.re / t - 1) * (z.re / t - 1) + z.im / t * (z.im / t) + (z.re / t - 1) =
      (z.re * z.re + z.im * z.im - t * z.re) / t ^ 2 := by
    field_simp
    ring
  have h1 : -1 ≤ z.re / t - 1 ↔ 0 ≤ z.re := by
    rw [le_sub_iff_add_le, neg_add_cancel, le_div_iff₀ ht, zero_mul]
  have h2 : z.re / t - 1 ≤ 0 ↔ z.re ≤ t := by
    rw [sub_nonpos, div_le_one ht]
  have h3 : 0 ≤ (z.re * z.re + z.im * z.im - t * z.re) / t ^ 2 ↔
      t * z.re ≤ z.re * z.re + z.im * z.im := by
    rw [le_div_iff₀ (by positivity), zero_mul, sub_nonneg]
  rw [mem_standardTriangle_iff, mem_shearedTriangle_iff ht, Complex.normSq_apply, coe_re, coe_im,
    hre, him, Complex.normSq_apply, coe_re, coe_im, e, h1, h2, h3]

/-- The Möbius transformation `z ↦ -t / z`, for `t > 0`: the rotation of the standard triangle
after `z ↦ z / t - 1`.  It exchanges the standard ideal triangle and the ideal triangle with
vertices `0`, `t`, `∞`, and it exchanges the two ends of their common side. -/
noncomputable def shearInversion (t : ℝ) : SL(2, ℝ) :=
  standardRotation * shearAffine t

/-- The transformation `z ↦ -t / z`, in coordinates. -/
theorem shearInversion_smul_coe {t : ℝ} (ht : 0 < t) (z : ℍ) :
    ((shearInversion t • z : ℍ) : ℂ) = -(t : ℂ) / (z : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz := UpperHalfPlane.ne_zero z
  rw [shearInversion, mul_smul, standardRotation_smul_coe, shearAffine_smul_coe ht,
    sub_add_cancel]
  field_simp

/-- The transformation `z ↦ -t / z` carries the ideal triangle with vertices `0`, `t`, `∞`, and
no other point, into the standard ideal triangle. -/
theorem shearInversion_smul_mem_iff {t : ℝ} (ht : 0 < t) (z : ℍ) :
    shearInversion t • z ∈ standardTriangle ↔ z ∈ shearedTriangle t := by
  rw [shearInversion, mul_smul, standardRotation_smul_mem_iff, shearAffine_smul_mem_iff ht]

/-- The transformation `z ↦ -t / z` is an involution of the hyperbolic plane. -/
theorem shearInversion_smul_smul {t : ℝ} (ht : 0 < t) (z : ℍ) :
    shearInversion t • shearInversion t • z = z := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz := UpperHalfPlane.ne_zero z
  apply UpperHalfPlane.ext
  rw [shearInversion_smul_coe ht, shearInversion_smul_coe ht]
  field_simp

/-- The transformation `z ↦ -t / z` carries a map onto the standard ideal triangle to a map onto
the ideal triangle with vertices `0`, `t`, `∞`. -/
theorem range_shearInversion_smul {t : ℝ} (ht : 0 < t) {c : Surface.idealTriangle → ℍ}
    (hc : Set.range c = standardTriangle) :
    Set.range (fun y => shearInversion t • c y) = shearedTriangle t := by
  ext w
  constructor
  · rintro ⟨y, rfl⟩
    rw [← shearInversion_smul_mem_iff ht, shearInversion_smul_smul ht]
    exact hc ▸ Set.mem_range_self y
  · intro hw
    have h := (shearInversion_smul_mem_iff ht w).2 hw
    rw [← hc] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by simp only [hy, shearInversion_smul_smul ht]⟩

/-! ### Mirror images -/

/-- The conjugate of the Möbius transformation `g` by the reflection `z ↦ -z̄`. -/
def mirrorConj (g : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    rw [Matrix.det_fin_two_of]
    linarith [sl2_det g]⟩

/-- The reflection `z ↦ -z̄` carries the action of `g` to the action of its conjugate. -/
theorem mirrorConj_smul_coe (g : SL(2, ℝ)) {z z' : ℍ}
    (h : (z' : ℂ) = -(starRingEnd ℂ) (z : ℂ)) :
    ((mirrorConj g • z' : ℍ) : ℂ) = -(starRingEnd ℂ) ((g • z : ℍ) : ℂ) := by
  rw [sl2_smul_coe, sl2_smul_coe, h, map_div₀, ← neg_div]
  congr 1
  · simp [mirrorConj]
    ring
  · simp [mirrorConj]

/-- The mirror image of a face in normal form cannot be put in normal form with the same corner
at `0`: a Möbius transformation preserves the orientation, and cannot fix `0` and `∞` and carry
`1` to `-1`. -/
theorem IsStandardFace.not_mirror {c c' : Surface.idealTriangle → ℍ} {k : Fin 3}
    (hc : IsStandardFace c k) (hmir : ∀ y, (c' y : ℂ) = -(starRingEnd ℂ) (c y : ℂ))
    (h : SL(2, ℝ)) : ¬ IsStandardFace (fun y => h • c' y) k := by
  intro hh
  have hcont : Continuous fun w : ℂ => -(starRingEnd ℂ) w := Complex.continuous_conj.neg
  have L0 : Tendsto (fun y => (c' y : ℂ)) (cornerFilter k) (𝓝 ((0 : ℝ) : ℂ)) := by
    have := (hcont.tendsto 0).comp hc.2.2.1
    simpa [Function.comp_def, hmir] using this
  have L1 : Tendsto (fun y => (c' y).im) (cornerFilter (k + 1)) atTop := by
    refine hc.2.2.2.1.congr fun y => ?_
    have := congrArg Complex.im (hmir y)
    simpa using this.symm
  have L2 : Tendsto (fun y => (c' y : ℂ)) (cornerFilter (k + 2)) (𝓝 ((1 : ℝ) : ℂ)) := by
    have := (hcont.tendsto (-1)).comp hc.2.2.2.2
    simpa [Function.comp_def, hmir] using this
  have hdet := sl2_det h
  have h10 : h 1 0 = 0 := by
    by_contra hne
    have T := (Complex.continuous_im.tendsto _).comp (tendsto_sl2_smul_of_im_atTop h L1 hne)
    have := idealVertex_neBot (k + 1)
    exact not_tendsto_nhds_of_tendsto_atTop hh.2.2.2.1 _ T
  rw [h10, mul_zero, sub_zero] at hdet
  have h11 : h 1 1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have h01 : h 0 1 = 0 := by
    have := idealVertex_neBot k
    have e := tendsto_nhds_unique (tendsto_sl2_smul h L0 (by rwa [h10, zero_mul, zero_add]))
      hh.2.2.1
    have e' : (h 0 0 * 0 + h 0 1) / (h 1 0 * 0 + h 1 1) = 0 := by exact_mod_cast e
    simp only [h10, mul_zero, zero_add, div_eq_zero_iff] at e'
    exact e'.resolve_right h11
  have h00 : h 0 0 = -h 1 1 := by
    have := idealVertex_neBot (k + 2)
    have e := tendsto_nhds_unique
      (tendsto_sl2_smul h L2 (by rwa [h10, zero_mul, zero_add])) hh.2.2.2.2
    have e' : (h 0 0 * 1 + h 0 1) / (h 1 0 * 1 + h 1 1) = -1 := by exact_mod_cast e
    simp only [h10, h01, mul_one, add_zero, zero_add] at e'
    rw [div_eq_iff h11] at e'
    linarith
  rw [h00] at hdet
  nlinarith [sq_nonneg (h 1 1)]

/-! ### One lift of each face is enough -/

section Reduction

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- **Developed faces from one lift of each face.**  Let `dev` be a developing map on the
covering space `X` of `S`, with projection `π` onto `S`.  Suppose given one lift `J₀ f` of each
face that is developed onto an ideal triangle and, for every pair of glued sides `(f, k)`,
`(f', k')`, one lift `J'` of the face `f'` that agrees with `J₀ f` at one pair of glued points
of the two sides and is developed onto the image of the standard ideal triangle under
`z ↦ -(x e) z̄` when `J₀ f` is developed onto the standard ideal triangle.  Then every lift of a
face is developed onto an ideal triangle, and so is every pair of lifts that agree along a pair
of glued sides: these are the two conditions that define the shear parameters `x e` of the
development.  Every other lift of a face is the image of the chosen one under a covering
transformation, along which the developing map changes by a Möbius transformation. -/
theorem developedFaces_of_lifts {T : Surface.IdealTriangulation S F E} {π : X → S}
    {dev : X → ℍ} {x : E → ℝ} (hdev : IsDevelopment π dev)
    (J₀ : F → Surface.idealTriangle → X) (hJ₀ : ∀ f, IsFaceLift T π f (J₀ f))
    (h1 : ∀ f, ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J₀ f y)) 0)
    (h2 : ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∃ (J' : Surface.idealTriangle → X) (y y' : Surface.idealTriangle),
        IsFaceLift T π f' J' ∧ (y : Fin 3 → ℝ) (k + 2) = 0 ∧ (y' : Fin 3 → ℝ) (k' + 2) = 0 ∧
        T.faceMap f y = T.faceMap f' y' ∧ J₀ f y = J' y' ∧
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J₀ f y)) k ∧
          Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k))) :
    (∀ (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) 0) ∧
    ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : Surface.idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : Surface.idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
          (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
          Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k)) := by
  refine ⟨fun f J hJ => ?_, fun f f' k k' hne hs J J' hJ hJ' hagree => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := Surface.isConnected_idealTriangle.nonempty
    obtain ⟨φ, g₁, hφa, hφπ, hφdev⟩ :=
      hdev.2.2.2 (J₀ f ⟨y₀, hy₀⟩) (J ⟨y₀, hy₀⟩) (by rw [(hJ₀ f).2, hJ.2])
    have e1 : (fun u => φ (J₀ f u)) = J :=
      hdev.1.eq_of_comp_eq (φ.continuous.comp (hJ₀ f).1) hJ.1
        (funext fun u => by simp [hφπ, (hJ₀ f).2, hJ.2]) ⟨y₀, hy₀⟩ hφa
    obtain ⟨g, hg⟩ := h1 f
    refine ⟨g * g₁⁻¹, ?_⟩
    have e : (fun y => (g * g₁⁻¹) • dev (J y)) = fun y => g • dev (J₀ f y) := by
      funext u
      rw [← e1, hφdev, mul_smul, inv_smul_smul]
    rw [e]
    exact hg
  · obtain ⟨J₀', y, y', hJ₀', hy, hy', hyy, hJJ, g, hg1, hg2⟩ := h2 f f' k k' hne hs
    obtain ⟨φ, g₁, hφa, hφπ, hφdev⟩ :=
      hdev.2.2.2 (J₀ f y) (J y) (by rw [(hJ₀ f).2, hJ.2])
    have e1 : (fun u => φ (J₀ f u)) = J :=
      hdev.1.eq_of_comp_eq (φ.continuous.comp (hJ₀ f).1) hJ.1
        (funext fun u => by simp [hφπ, (hJ₀ f).2, hJ.2]) y hφa
    have e2 : (fun u => φ (J₀' u)) = J' :=
      hdev.1.eq_of_comp_eq (φ.continuous.comp hJ₀'.1) hJ'.1
        (funext fun u => by simp [hφπ, hJ₀'.2, hJ'.2]) y'
        (by rw [← hJJ, hφa, hagree y y' hy hy' hyy])
    refine ⟨g * g₁⁻¹, ?_, ?_⟩
    · have e : (fun y => (g * g₁⁻¹) • dev (J y)) = fun y => g • dev (J₀ f y) := by
        funext u
        rw [← e1, hφdev, mul_smul, inv_smul_smul]
      rw [e]
      exact hg1
    · have e : (fun y => (g * g₁⁻¹) • dev (J' y)) = fun y => g • dev (J₀' y) := by
        funext u
        rw [← e2, hφdev, mul_smul, inv_smul_smul]
      rw [e]
      exact hg2

end Reduction

end Teichmuller
