/-
The ideal triangle with vertices `∞, a, b` as a developed face, in normal form.
-/
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# Faces developed onto the ideal triangles with a vertex at `∞`

The parametrisation `Teichmuller.idealPoint a b` sends the ideal triangle of barycentric
coordinates onto the ideal triangle of the upper half-plane with vertices `∞, a, b`: the region
between the vertical half-lines above `a` and `b` and outside the half-circle from `a` to `b`.
At the three missing vertices it tends to `∞`, to `a` and to `b`.

For the vertices `∞, -1, 0` this is a parametrisation of the standard ideal triangle with the
corner `2` at `0`.  For the vertices `∞, 0, t` it becomes one after the transformation
`z ↦ z / t - 1`, and its image is the image of the standard triangle under `z ↦ -t z̄`.  These
are the two faces of the square cut by a diagonal.

## Main statements

* `Teichmuller.range_idealPoint`: the image of the parametrisation.
* `Teichmuller.tendsto_im_idealPoint`, `Teichmuller.tendsto_idealPoint_one`,
  `Teichmuller.tendsto_idealPoint_two`: its limits at the three missing vertices.
* `Teichmuller.isStandardFace_idealPoint`: the triangle `∞, -1, 0` is in normal form.
* `Teichmuller.isStandardFace_shearAffine_idealPoint`,
  `Teichmuller.isStandardFace_shearInversion_idealPoint`, `Teichmuller.range_idealPoint_pos`:
  the triangle `∞, 0, t`.
* `Teichmuller.shearedTriangle_injective`: the triangles with vertices `0, t, ∞` are different
  for different `t > 0`.
-/

open UpperHalfPlane Topology Filter
open scoped MatrixGroups

namespace Teichmuller

/-! ### The image of the parametrisation -/

/-- The point of the ideal triangle with vertices `∞, a, b` at the abscissa `a + (b - a) μ` and
at the height `ν` above the half-circle from `a` to `b`. -/
theorem idealPoint_of_coords (a b : ℝ) {μ ν : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν : 0 ≤ ν) :
    idealPoint a b ![ν / (1 + ν), (1 - μ) / (1 + ν), μ / (1 + ν)] =
      ((a + (b - a) * μ : ℝ) : ℂ) +
        ((ν + (b - a) * Real.sqrt (μ * (1 - μ)) : ℝ) : ℂ) * Complex.I := by
  have h1 : (0 : ℝ) < 1 + ν := by linarith
  have hs : Real.sqrt ((1 - μ) / (1 + ν) * (μ / (1 + ν))) = Real.sqrt (μ * (1 - μ)) / (1 + ν) := by
    rw [show (1 - μ) / (1 + ν) * (μ / (1 + ν)) = μ * (1 - μ) / (1 + ν) ^ 2 by
      field_simp, Real.sqrt_div (mul_nonneg hμ0 (by linarith)), Real.sqrt_sq h1.le]
  apply Complex.ext
  · rw [idealPoint_re]
    simp
    field_simp
    ring
  · rw [idealPoint_im]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hs]
    simp
    field_simp
    ring

/-- The image of the parametrisation of the ideal triangle with vertices `∞, a, b`, for
`a < b`: the points of the upper half-plane between the vertical half-lines above `a` and `b`
that are not inside the half-circle from `a` to `b`. -/
theorem range_idealPoint {a b : ℝ} (hab : a < b) {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint a b y) :
    Set.range c = {z : ℍ | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ (z.re - a) * (z.re - b) + z.im ^ 2} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    have hs := idealTriangle_add_pos y.2
    have n0 := Surface.idealTriangle_nonneg y.2 0
    have n1 := Surface.idealTriangle_nonneg y.2 1
    have n2 := Surface.idealTriangle_nonneg y.2 2
    have hre : (c y).re = (a * y.1 1 + b * y.1 2) / (y.1 1 + y.1 2) := by
      rw [← coe_re, hc, idealPoint_re]
    have him : (c y).im = (y.1 0 + (b - a) * Real.sqrt (y.1 1 * y.1 2)) / (y.1 1 + y.1 2) := by
      rw [← coe_im, hc, idealPoint_im]
    have hsq : Real.sqrt (y.1 1 * y.1 2) ^ 2 = y.1 1 * y.1 2 := Real.sq_sqrt (mul_nonneg n1 n2)
    have hsn := Real.sqrt_nonneg (y.1 1 * y.1 2)
    refine ⟨?_, ?_, ?_⟩
    · rw [hre, le_div_iff₀ hs]
      nlinarith
    · rw [hre, div_le_iff₀ hs]
      nlinarith
    · have e : ((a * y.1 1 + b * y.1 2) / (y.1 1 + y.1 2) - a) *
            ((a * y.1 1 + b * y.1 2) / (y.1 1 + y.1 2) - b) +
            ((y.1 0 + (b - a) * Real.sqrt (y.1 1 * y.1 2)) / (y.1 1 + y.1 2)) ^ 2 =
          (y.1 0 ^ 2 + 2 * y.1 0 * (b - a) * Real.sqrt (y.1 1 * y.1 2)) / (y.1 1 + y.1 2) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hs.ne')]
        field_simp
        linear_combination (b - a) ^ 2 * hsq
      rw [hre, him, e]
      have : 0 ≤ 2 * y.1 0 * (b - a) * Real.sqrt (y.1 1 * y.1 2) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hsn
      positivity
  · rintro ⟨h1, h2, h3⟩
    have hba : 0 < b - a := by linarith
    have hμ0 : 0 ≤ (z.re - a) / (b - a) := div_nonneg (by linarith) hba.le
    have hμ1 : (z.re - a) / (b - a) ≤ 1 := by
      rw [div_le_one hba]
      linarith
    have hprod : (b - a) ^ 2 * ((z.re - a) / (b - a) * (1 - (z.re - a) / (b - a))) =
        (z.re - a) * (b - z.re) := by
      field_simp
      ring
    have hle : (b - a) * Real.sqrt ((z.re - a) / (b - a) * (1 - (z.re - a) / (b - a))) ≤ z.im := by
      have e : (b - a) * Real.sqrt ((z.re - a) / (b - a) * (1 - (z.re - a) / (b - a))) =
          Real.sqrt ((b - a) ^ 2 * ((z.re - a) / (b - a) * (1 - (z.re - a) / (b - a)))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hba.le]
      rw [e, hprod]
      refine Real.sqrt_le_iff.2 ⟨z.im_pos.le, ?_⟩
      nlinarith
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = (z.re - a) / (b - a) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν, ν = z.im - (b - a) * Real.sqrt (μ * (1 - μ)) := ⟨_, rfl⟩
    rw [← hμ] at hμ0 hμ1 hle
    have hν0 : 0 ≤ ν := by
      rw [hν]
      linarith
    have h1ν : (0 : ℝ) < 1 + ν := by linarith
    have hmem : (![ν / (1 + ν), (1 - μ) / (1 + ν), μ / (1 + ν)] : Fin 3 → ℝ) ∈
        Surface.idealTriangle := by
      rw [Surface.mem_idealTriangle_iff]
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · fin_cases i
        · exact div_nonneg hν0 h1ν.le
        · exact div_nonneg (by linarith) h1ν.le
        · exact div_nonneg hμ0 h1ν.le
      · simp
        field_simp
        ring
      · fin_cases i
        · change ν / (1 + ν) ≠ 1
          rw [Ne, div_eq_one_iff_eq h1ν.ne']
          linarith
        · change (1 - μ) / (1 + ν) ≠ 1
          rw [Ne, div_eq_one_iff_eq h1ν.ne']
          intro h
          have hμz : μ = 0 := by linarith
          have hνz : ν = 0 := by linarith
          rw [hμz] at hν
          simp at hν
          linarith [z.im_pos]
        · change μ / (1 + ν) ≠ 1
          rw [Ne, div_eq_one_iff_eq h1ν.ne']
          intro h
          have hμz : μ = 1 := by linarith
          have hνz : ν = 0 := by linarith
          rw [hμz] at hν
          simp at hν
          linarith [z.im_pos]
    refine ⟨⟨_, hmem⟩, ?_⟩
    apply UpperHalfPlane.ext
    rw [hc, idealPoint_of_coords a b hμ0 hμ1 hν0]
    apply Complex.ext
    · simp
      rw [hμ]
      field_simp
      ring
    · simp
      rw [hν]
      ring

/-! ### Limits at the missing vertices -/

/-- The barycentric coordinates of the points of the ideal triangle that approach the missing
vertex `k` tend to the coordinates of this vertex. -/
theorem tendsto_coord_cornerFilter (k i : Fin 3) :
    Tendsto (fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) i) (cornerFilter k)
      (𝓝 ((Pi.single k 1 : Fin 3 → ℝ) i)) :=
  ((continuous_apply i).tendsto _).comp tendsto_comap

/-- At the missing vertex `0` the points of the ideal triangle with vertices `∞, a, b` go to
`∞`: their imaginary parts tend to infinity. -/
theorem tendsto_im_idealPoint {a b : ℝ} (hab : a ≤ b) {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint a b y) :
    Tendsto (fun y => (c y).im) (cornerFilter 0) atTop := by
  have h0 : Tendsto (fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) 0) (cornerFilter 0)
      (𝓝 1) := by
    simpa using tendsto_coord_cornerFilter 0 0
  have hs : Tendsto (fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2)
      (cornerFilter 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun y => idealTriangle_add_pos y.2⟩
    simpa using (tendsto_coord_cornerFilter 0 1).add (tendsto_coord_cornerFilter 0 2)
  have hprod := h0.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hs)
  refine tendsto_atTop_mono (fun y => ?_) hprod
  have him : (c y).im = (y.1 0 + (b - a) * Real.sqrt (y.1 1 * y.1 2)) / (y.1 1 + y.1 2) := by
    rw [← coe_im, hc, idealPoint_im]
  have hd := idealTriangle_add_pos y.2
  have hsq : 0 ≤ (b - a) * Real.sqrt (y.1 1 * y.1 2) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [him, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hd.le)

/-- The parametrisation of the ideal triangle with vertices `∞, a, b` is continuous at the
vertices `1` and `2` of the triangle of barycentric coordinates. -/
theorem continuousAt_idealPoint (a b : ℝ) {k : Fin 3} (hk : k ≠ 0) :
    ContinuousAt (idealPoint a b) (Pi.single k 1) := by
  have hN : Continuous fun y : Fin 3 → ℝ => ((a * y 1 + b * y 2 : ℝ) : ℂ) +
      ((y 0 + (b - a) * Real.sqrt (y 1 * y 2) : ℝ) : ℂ) * Complex.I := by
    refine (Complex.continuous_ofReal.comp ?_).add
      ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
    · fun_prop
    · exact (continuous_apply 0).add (continuous_const.mul
        (Real.continuous_sqrt.comp ((continuous_apply 1).mul (continuous_apply 2))))
  have hD : Continuous fun y : Fin 3 → ℝ => ((y 1 + y 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  refine hN.continuousAt.div hD.continuousAt ?_
  fin_cases k
  · exact absurd rfl hk
  · simp
  · simp

/-- At the missing vertex `1` the points of the ideal triangle with vertices `∞, a, b` tend to
`a`. -/
theorem tendsto_idealPoint_one (a b : ℝ) {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint a b y) :
    Tendsto (fun y => (c y : ℂ)) (cornerFilter 1) (𝓝 (a : ℂ)) := by
  have h := (continuousAt_idealPoint a b (k := 1) (by decide)).tendsto.comp
    (tendsto_comap (f := (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ))
      (x := 𝓝 (Pi.single 1 1)))
  have e : idealPoint a b (Pi.single 1 1) = (a : ℂ) := by simp [idealPoint]
  rw [e] at h
  exact h.congr fun y => (hc y).symm

/-- At the missing vertex `2` the points of the ideal triangle with vertices `∞, a, b` tend to
`b`. -/
theorem tendsto_idealPoint_two (a b : ℝ) {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint a b y) :
    Tendsto (fun y => (c y : ℂ)) (cornerFilter 2) (𝓝 (b : ℂ)) := by
  have h := (continuousAt_idealPoint a b (k := 2) (by decide)).tendsto.comp
    (tendsto_comap (f := (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ))
      (x := 𝓝 (Pi.single 2 1)))
  have e : idealPoint a b (Pi.single 2 1) = (b : ℂ) := by simp [idealPoint]
  rw [e] at h
  exact h.congr fun y => (hc y).symm

/-! ### The two faces of the square in normal form -/

/-- The parametrisation of the ideal triangle with vertices `∞, -1, 0` is a parametrisation of
the standard ideal triangle with the corner `2` at `0`. -/
theorem isStandardFace_idealPoint {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint (-1) 0 y) : IsStandardFace c 2 := by
  refine ⟨fun y y' h => ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (idealPoint_injOn (a := -1) (b := 0) (by norm_num) y.2 y'.2
      (by rw [← hc, ← hc, h]))
  · rw [range_idealPoint (by norm_num) hc]
    ext z
    simp only [Set.mem_ofPred_eq, mem_standardTriangle_iff, Complex.normSq_apply, coe_re, coe_im]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by nlinarith⟩
  · simpa using tendsto_idealPoint_two (-1) 0 hc
  · exact tendsto_im_idealPoint (by norm_num) hc
  · simpa using tendsto_idealPoint_one (-1) 0 hc

/-- For `t > 0` the image of the parametrisation of the ideal triangle with vertices `∞, 0, t`
is the image of the standard ideal triangle under `z ↦ -t z̄`. -/
theorem range_idealPoint_pos {t : ℝ} (ht : 0 < t) {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint 0 t y) : Set.range c = shearedTriangle t := by
  rw [range_idealPoint ht hc]
  ext z
  rw [mem_shearedTriangle_iff ht]
  simp only [Set.mem_ofPred_eq, Complex.normSq_apply, coe_re, coe_im, sub_zero]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by nlinarith⟩

/-- For `t > 0` the parametrisation of the ideal triangle with vertices `∞, 0, t`, followed by
`z ↦ z / t - 1`, is a parametrisation of the standard ideal triangle with the corner `2` at
`0`. -/
theorem isStandardFace_shearAffine_idealPoint {t : ℝ} (ht : 0 < t)
    {c : Surface.idealTriangle → ℍ} (hc : ∀ y, (c y : ℂ) = idealPoint 0 t y) :
    IsStandardFace (fun y => shearAffine t • c y) 2 := by
  have hr := range_idealPoint_pos ht hc
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨fun y y' h => ?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (idealPoint_injOn ht y.2 y'.2
      (by rw [← hc, ← hc, MulAction.injective _ h]))
  · ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact (shearAffine_smul_mem_iff ht _).2 (hr ▸ Set.mem_range_self y)
    · intro hw
      have h : (shearAffine t)⁻¹ • w ∈ shearedTriangle t :=
        (shearAffine_smul_mem_iff ht _).1 (by rwa [smul_inv_smul])
      rw [← hr] at h
      obtain ⟨y, hy⟩ := h
      exact ⟨y, by simp [hy]⟩
  · have h := ((tendsto_idealPoint_two 0 t hc).div_const (t : ℂ)).sub_const 1
    simp only [shearAffine_smul_coe ht]
    simpa [ht'] using h
  · have him : ∀ y, (shearAffine t • c y).im = (c y).im / t := fun y => by
      have h := congrArg Complex.im (shearAffine_smul_coe ht (c y))
      rw [coe_im] at h
      rw [h]
      simp [Complex.div_ofReal_im]
    simp only [him]
    exact (tendsto_im_idealPoint ht.le hc).atTop_div_const ht
  · have h := ((tendsto_idealPoint_one 0 t hc).div_const (t : ℂ)).sub_const 1
    simp only [shearAffine_smul_coe ht]
    simpa using h

/-- The parametrisation of the ideal triangle with vertices `∞, -1, 0`, followed by the
rotation `z ↦ -1 / (z + 1)`, is a parametrisation of the standard ideal triangle with the
corner `0` at `0`. -/
theorem isStandardFace_standardRotation_idealPoint {c : Surface.idealTriangle → ℍ}
    (hc : ∀ y, (c y : ℂ) = idealPoint (-1) 0 y) :
    IsStandardFace (fun y => standardRotation • c y) 0 :=
  (isStandardFace_idealPoint hc).rotate

/-- For `t > 0` the parametrisation of the ideal triangle with vertices `∞, 0, t`, followed by
`z ↦ -t / z`, is a parametrisation of the standard ideal triangle with the corner `0` at `0`. -/
theorem isStandardFace_shearInversion_idealPoint {t : ℝ} (ht : 0 < t)
    {c : Surface.idealTriangle → ℍ} (hc : ∀ y, (c y : ℂ) = idealPoint 0 t y) :
    IsStandardFace (fun y => shearInversion t • c y) 0 := by
  have e : (fun y => shearInversion t • c y) =
      fun y => standardRotation • shearAffine t • c y := by
    funext y
    rw [shearInversion, mul_smul]
  rw [e]
  exact (isStandardFace_shearAffine_idealPoint ht hc).rotate

/-! ### Different shears give different triangles -/

/-- The ideal triangles with vertices `0`, `t`, `∞` are different for different `t > 0`. -/
theorem shearedTriangle_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : shearedTriangle s = shearedTriangle t) : s = t := by
  have key : ∀ {s t : ℝ}, 0 < s → 0 < t → shearedTriangle s = shearedTriangle t → t ≤ s := by
    intro s t hs ht h
    have hw : (⟨⟨t, 1⟩, by simp⟩ : ℍ) ∈ shearedTriangle t := by
      rw [mem_shearedTriangle_iff ht]
      refine ⟨ht.le, le_rfl, ?_⟩
      rw [Complex.normSq_apply]
      simp
    rw [← h, mem_shearedTriangle_iff hs] at hw
    exact hw.2.1
  exact le_antisymm (key ht hs h.symm) (key hs ht h)

/-! ### The square cut by a diagonal -/

section Square

variable {S : Type*} [TopologicalSpace S] {T : Surface.IdealTriangulation S (Fin 2) (Fin 5)}

/-- In the square cut by a diagonal, two different sides that lie on one edge are the side `2`
of the face `0` and the side `0` of the face `1`, in one order or the other: the edge is the
diagonal. -/
theorem square_side_cases (hT : T.side = ![![1, 2, 0], ![0, 3, 4]]) {f f' : Fin 2}
    {k k' : Fin 3} (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') :
    (f = 0 ∧ k = 2 ∧ f' = 1 ∧ k' = 0) ∨ (f = 1 ∧ k = 0 ∧ f' = 0 ∧ k' = 2) := by
  rw [hT] at hs
  revert f f' k k'
  decide

/-- In the square cut by a diagonal, the boundary edges are the four edges other than the
diagonal, which is the edge `0`. -/
theorem square_isBoundaryEdge_iff (hT : T.side = ![![1, 2, 0], ![0, 3, 4]]) (e : Fin 5) :
    T.IsBoundaryEdge e ↔ e ≠ 0 := by
  unfold Surface.IdealTriangulation.IsBoundaryEdge ExistsUnique
  rw [hT]
  revert e
  decide

variable (dev : S → ℍ) {t : ℝ}

/-- Each of the two faces of the square developed as the ideal triangles with vertices
`∞, -1, 0` and `∞, 0, t` is carried by a Möbius transformation to a parametrisation of the
standard ideal triangle with the corner `0` at `0`. -/
theorem square_exists_isStandardFace (ht : 0 < t)
    (h0 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealPoint (-1) 0 y)
    (h1 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealPoint 0 t y)
    (f : Fin 2) : ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (T.faceMap f y)) 0 := by
  fin_cases f
  · exact ⟨standardRotation, isStandardFace_standardRotation_idealPoint h0⟩
  · exact ⟨shearInversion t, isStandardFace_shearInversion_idealPoint ht h1⟩

/-- The two faces of the square developed as the ideal triangles with vertices `∞, -1, 0` and
`∞, 0, t`, seen from either of them along the diagonal: a Möbius transformation puts the first
face on the standard ideal triangle, its side on the diagonal going to the half-line from `0` to
`∞`, and the second face on the image of the standard ideal triangle under `z ↦ -t z̄`. -/
theorem square_exists_sheared (hT : T.side = ![![1, 2, 0], ![0, 3, 4]]) (ht : 0 < t)
    (h0 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealPoint (-1) 0 y)
    (h1 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealPoint 0 t y)
    {f f' : Fin 2} {k k' : Fin 3} (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') :
    T.side f k = 0 ∧ ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (T.faceMap f y)) k ∧
      Set.range (fun y => g • dev (T.faceMap f' y)) = shearedTriangle t := by
  rcases square_side_cases hT hne hs with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨by rw [hT]; rfl, 1, ?_, ?_⟩
    · simpa only [one_smul] using isStandardFace_idealPoint h0
    · simpa only [one_smul] using range_idealPoint_pos ht h1
  · exact ⟨by rw [hT]; rfl, shearInversion t, isStandardFace_shearInversion_idealPoint ht h1,
      range_shearInversion_smul ht (isStandardFace_idealPoint h0).2.1⟩

/-- The shear of the square developed as the ideal triangles with vertices `∞, -1, 0` and
`∞, 0, t` is `t`: if a Möbius transformation puts the first face in normal form, the diagonal
going to the half-line from `0` to `∞`, and the second face on the image of the standard ideal
triangle under `z ↦ -s z̄`, then `s = t`. -/
theorem square_shear_eq (ht : 0 < t)
    (h0 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 0 y) : ℂ) = idealPoint (-1) 0 y)
    (h1 : ∀ y : Surface.idealTriangle, (dev (T.faceMap 1 y) : ℂ) = idealPoint 0 t y)
    {s : ℝ} (hs : 0 < s) {g : SL(2, ℝ)}
    (hg : IsStandardFace (fun y => g • dev (T.faceMap 0 y)) 2)
    (hr : Set.range (fun y => g • dev (T.faceMap 1 y)) = shearedTriangle s) : s = t := by
  have hgg : ∀ z : ℍ, g • z = (1 : SL(2, ℝ)) • z :=
    IsStandardFace.smul_eq_smul hg (by simpa only [one_smul] using isStandardFace_idealPoint h0)
  simp only [hgg, one_smul] at hr
  exact shearedTriangle_injective hs ht (hr.symm.trans (range_idealPoint_pos ht h1))

end Square

end Teichmuller
