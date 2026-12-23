/-
The two waves as a Heegaard diagram of the three-sphere with signed crossings.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.Lemmas.Manifold3.ShearedChart
import Canon.Lemmas.Manifold3.TrefoilDiagram.Heegaard
import Canon.Models.FurtherTheory.TrefoilDiagram.Waves

/-!
# The waves on the Clifford torus

Through the standard embedding `(u, v) ↦ (u, v) / √2` the waves of
`FurtherTheory.TrefoilDiagram` are circles on the Clifford torus of the three-sphere.  The lower
one is the image of a standard circle under a shear of the sphere that keeps both solid tori and
turns the second complex coordinate by a linear function of `Im z₁`; likewise the upper one with
the coordinates exchanged.  So they form a Heegaard diagram, and at each crossing they cross
transversally with a sign.

## Main definitions

* `FurtherTheory.TrefoilDiagram.embedding`: the standard embedding.
* `FurtherTheory.TrefoilDiagram.lowerCircle`, `FurtherTheory.TrefoilDiagram.upperCircle`: the
  circles in the sphere.

## Main results

* `FurtherTheory.TrefoilDiagram.isHeegaardDiagram`: they form a Heegaard diagram.
* `FurtherTheory.TrefoilDiagram.isHeegaardCrossing`: the crossings have the signs `1, -1, 1`.
-/

noncomputable section

namespace FurtherTheory.TrefoilDiagram

open Metric Set Filter Topology Module HeegaardFloer
open scoped Manifold ContDiff Real

/-- The standard embedding `(u, v) ↦ (u, v) / √2` of the torus of two angles into the sphere. -/
def embedding (p : AngleTorus) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold3.cliffordLower p.2 p.1

/-- The embedding in coordinates. -/
theorem isCliffordEmbedding : IsCliffordEmbedding embedding :=
  fun u v => Manifold3.coe_cliffordLower v u

/-- The embedding is a complex structure on the Clifford torus. -/
theorem isSurfaceComplexStructure :
    IsSurfaceComplexStructure (Manifold.sphereOrientation 3) 1 solidTorusLe solidTorusGe
      embedding :=
  isSurfaceComplexStructure_clifford isCliffordEmbedding

/-- The embedding is injective. -/
theorem embedding_injective : Function.Injective embedding :=
  isSurfaceComplexStructure.isEmbedding.injective

/-- The lower circle in the sphere. -/
def lowerCircle (i : Fin 1) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  embedding (lowerCurve i u)

/-- The upper circle in the sphere. -/
def upperCircle (i : Fin 1) (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  embedding (upperCurve i u)

/-- The embedded point of two angles. -/
theorem coe_embedding_pt (x y : ℝ) : (embedding (pt x y) : EuclideanSpace ℝ (Fin 4)) =
    !₂[Real.cos (π + x) / √2, Real.sin (π + x) / √2, Real.cos (π + y) / √2,
      Real.sin (π + y) / √2] := by
  rw [pt, isCliffordEmbedding, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-! ### The shears -/

/-- The shear of `ℝ⁴ = ℂ²` that turns the second complex coordinate by `s √2 Im z₁`. -/
def shearMap (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x 0, x 1, x 2 * Real.cos (s * (√2 * x 1)) - x 3 * Real.sin (s * (√2 * x 1)),
    x 2 * Real.sin (s * (√2 * x 1)) + x 3 * Real.cos (s * (√2 * x 1))]

/-- The shear is continuous. -/
theorem continuous_shearMap (s : ℝ) : Continuous (shearMap s) := by
  unfold shearMap
  fun_prop

/-- The shear keeps the squared norms of both complex coordinates. -/
theorem shearMap_sq (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    shearMap s x 0 ^ 2 + shearMap s x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 ∧
      shearMap s x 2 ^ 2 + shearMap s x 3 ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (s * (√2 * x 1))
  constructor <;> simp [shearMap]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * h

/-- Opposite shears undo each other. -/
theorem shearMap_neg_shearMap (s : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    shearMap (-s) (shearMap s x) = x := by
  have h := Real.sin_sq_add_cos_sq (s * (√2 * x 1))
  ext i
  fin_cases i <;> simp [shearMap]
  · linear_combination x 2 * h
  · linear_combination x 3 * h

/-- The shear maps the unit sphere into itself. -/
theorem shearMap_mem_sphere (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    shearMap s x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  obtain ⟨h1, h2⟩ := shearMap_sq s (x : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h ⊢
  linarith

/-- The shear as a homeomorphism of the sphere. -/
def shear (s : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun x := ⟨shearMap s x, shearMap_mem_sphere s x⟩
  invFun x := ⟨shearMap (-s) x, shearMap_mem_sphere (-s) x⟩
  left_inv x := Subtype.ext (shearMap_neg_shearMap s x)
  right_inv x := Subtype.ext (by simpa using shearMap_neg_shearMap (-s) x.1)
  continuous_toFun := ((continuous_shearMap s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_shearMap (-s)).comp continuous_subtype_val).subtype_mk _

/-- The shear with the two complex coordinates exchanged. -/
def swappedShear (s : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Kirby.swapSphere.trans ((shear s).trans Kirby.swapSphere)

/-- A homeomorphism that keeps the squared norms of both coordinates keeps the solid tori. -/
theorem image_solidTorus
    (e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (e x).1 0 ^ 2 + (e x).1 1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 ∧
        (e x).1 2 ^ 2 + (e x).1 3 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2) :
    e '' solidTorusLe = solidTorusLe ∧ e '' solidTorusGe = solidTorusGe := by
  constructor <;> rw [← e.preimage_symm] <;> ext x <;>
    obtain ⟨h1, h2⟩ := h (e.symm x) <;>
    rw [e.apply_symm_apply] at h1 h2 <;>
    simp only [solidTorusLe, solidTorusGe, mem_preimage, mem_ofPred_eq, h1, h2]

/-- The exchanged shear keeps the squared norms. -/
theorem swappedShear_sq (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (swappedShear s x).1 0 ^ 2 + (swappedShear s x).1 1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 ∧
      (swappedShear s x).1 2 ^ 2 + (swappedShear s x).1 3 ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := by
  have h := shearMap_sq s (Kirby.swapSphere x : EuclideanSpace ℝ (Fin 4))
  have e : (swappedShear s x).1 = !₂[shearMap s (Kirby.swapSphere x) 2,
      shearMap s (Kirby.swapSphere x) 3, shearMap s (Kirby.swapSphere x) 0,
      shearMap s (Kirby.swapSphere x) 1] := Kirby.coe_swapSphere _
  rw [Kirby.coe_swapSphere] at h e
  rw [e]
  exact ⟨h.2, h.1⟩

/-- **The waves form a Heegaard diagram** of genus one on the Clifford splitting. -/
theorem isHeegaardDiagram :
    Manifold3.IsHeegaardDiagram 1 solidTorusLe solidTorusGe lowerCircle upperCircle := by
  obtain ⟨α, β, hα, hβ⟩ := Manifold3.exists_clifford_circles (Circle.exp π) (Circle.exp π)
  have hd : Manifold3.IsHeegaardDiagram 1 solidTorusLe solidTorusGe α β :=
    Manifold3.isHeegaardDiagram_clifford_sphere (Circle.exp π) (Circle.exp π) hα hβ
  have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  obtain ⟨e1, e2⟩ := image_solidTorus (shear (4 / 3)) fun x => shearMap_sq _ x.1
  obtain ⟨f1, f2⟩ := image_solidTorus (swappedShear (4 / 3)) (swappedShear_sq _)
  have d := ((hd.map_lower (shear (4 / 3)) e1 e2).symm.map_lower (swappedShear (4 / 3)) f2 f1).symm
  convert d using 3 with i u j u
  · apply Subtype.ext
    change _ = shearMap (4 / 3) (α i u)
    rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im]
    change (embedding (AngleTorus.mk u (Circle.exp (π + 4 / 3 * (u : ℂ).im)))).1 = _
    rw [isCliffordEmbedding, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, add_comm π, Real.cos_add_pi, Real.sin_add_pi]
    ext k
    fin_cases k <;> simp [shearMap, mul_div_cancel₀ _ hs2] <;> ring
  · apply Subtype.ext
    have h : (swappedShear (4 / 3) (β j u)).1 =
        !₂[shearMap (4 / 3) (Kirby.swapSphere (β j u)) 2,
          shearMap (4 / 3) (Kirby.swapSphere (β j u)) 3,
          shearMap (4 / 3) (Kirby.swapSphere (β j u)) 0,
          shearMap (4 / 3) (Kirby.swapSphere (β j u)) 1] := Kirby.coe_swapSphere _
    rw [Kirby.coe_swapSphere, hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im] at h
    rw [h]
    change (embedding (AngleTorus.mk (Circle.exp (π + 4 / 3 * (u : ℂ).im)) u)).1 = _
    rw [isCliffordEmbedding, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, add_comm π, Real.cos_add_pi, Real.sin_add_pi]
    ext k
    fin_cases k <;> simp [shearMap, mul_div_cancel₀ _ hs2] <;> ring

/-! ### The crossings -/

/-- The first coordinate of the straightened square about the point `(x₀, y₀)`. -/
def firstCoord (x₀ y₀ a b : ℝ) : ℝ :=
  x₀ + a - 4 / 3 * (Real.sin (y₀ + b) - Real.sin y₀)

/-- The second coordinate of the straightened square about the point `(x₀, y₀)`. -/
def secondCoord (x₀ y₀ a b : ℝ) : ℝ :=
  y₀ + b - 4 / 3 * (Real.sin (x₀ + a) - Real.sin x₀)

/-- Near a point with coordinates below `π / 2` the straightened coordinates stay in
`(-π, π)`. -/
theorem abs_firstCoord_lt {x₀ y₀ a b : ℝ} (hx : |x₀| < π / 2) (ha : |a| ≤ 1 / 8)
    (hb : |b| ≤ 1 / 8) : |firstCoord x₀ y₀ a b| < π := by
  have h := Real.abs_sin_sub_sin_le (y₀ + b) y₀
  rw [add_sub_cancel_left] at h
  unfold firstCoord
  calc |x₀ + a - 4 / 3 * (Real.sin (y₀ + b) - Real.sin y₀)|
      ≤ |x₀| + |a| + |4 / 3 * (Real.sin (y₀ + b) - Real.sin y₀)| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < π := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
        linarith [Real.pi_gt_three]

/-- Near a point with coordinates below `π / 2` the straightened coordinates stay in
`(-π, π)`. -/
theorem abs_secondCoord_lt {x₀ y₀ a b : ℝ} (hy : |y₀| < π / 2) (ha : |a| ≤ 1 / 8)
    (hb : |b| ≤ 1 / 8) : |secondCoord x₀ y₀ a b| < π :=
  abs_firstCoord_lt (y₀ := x₀) hy hb ha

/-- A point of the sphere chart with its angles in the window. -/
def chartPoint (x₀ y₀ δ e : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.tan (firstCoord x₀ y₀ (δ * Manifold3.shrink (v 0))
      (e * δ * Manifold3.shrink (v 1)) / 2),
    Real.tan (secondCoord x₀ y₀ (δ * Manifold3.shrink (v 0))
      (e * δ * Manifold3.shrink (v 1)) / 2), v 2]

/-- The parameters of the window are small. -/
theorem abs_mul_shrink_le {δ e : ℝ} (hδ : 0 < δ) (he : e * e = 1) (t : ℝ) :
    |δ * Manifold3.shrink t| ≤ δ ∧ |e * δ * Manifold3.shrink t| ≤ δ := by
  have h := (Manifold3.abs_shrink_lt_one t).le
  have he' : |e| = 1 := by
    rcases mul_self_eq_one_iff.1 he with h | h <;> simp [h]
  rw [abs_mul, abs_mul, abs_mul, he', one_mul, abs_of_pos hδ]
  exact ⟨mul_le_of_le_one_right hδ.le h, mul_le_of_le_one_right hδ.le h⟩

/-- The sine between two angles near `x₀` is linear with a slope taken at an angle near `x₀`. -/
theorem exists_sin_sub_eq {x₀ δ u v : ℝ} (hu : |u| ≤ δ) (hv : |v| ≤ δ) :
    ∃ r, |r| ≤ δ ∧ Real.sin (x₀ + u) - Real.sin (x₀ + v) = Real.cos (x₀ + r) * (u - v) := by
  wlog hle : v ≤ u generalizing u v
  · obtain ⟨r, hr, h⟩ := this hv hu (le_of_not_ge hle)
    exact ⟨r, hr, by linarith⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨v, hv, by simp⟩
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
    (show x₀ + v < x₀ + u by linarith) Real.continuous_sin.continuousOn
    fun t _ => Real.hasDerivAt_sin t
  refine ⟨c - x₀, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [hc.1, (abs_le.1 hv).1]
  · linarith [hc.2, (abs_le.1 hu).2]
  · rw [add_sub_cancel, h, show x₀ + u - (x₀ + v) = u - v by ring,
      div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]

/-- The window of a crossing is injective. -/
theorem eq_of_coords_eq {x₀ y₀ δ e a b a' b' : ℝ}
    (hdet : ∀ r r', |r| ≤ δ → |r'| ≤ δ →
      0 < e * (1 - 16 / 9 * (Real.cos (x₀ + r) * Real.cos (y₀ + r'))))
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) (ha' : |a'| ≤ δ) (hb' : |b'| ≤ δ)
    (h1 : firstCoord x₀ y₀ a b = firstCoord x₀ y₀ a' b')
    (h2 : secondCoord x₀ y₀ a b = secondCoord x₀ y₀ a' b') : a = a' ∧ b = b' := by
  obtain ⟨r, hr, hs⟩ := exists_sin_sub_eq (x₀ := x₀) ha ha'
  obtain ⟨r', hr', hs'⟩ := exists_sin_sub_eq (x₀ := y₀) hb hb'
  unfold firstCoord at h1
  unfold secondCoord at h2
  have hd : 1 - 16 / 9 * (Real.cos (x₀ + r) * Real.cos (y₀ + r')) ≠ 0 := fun h => by
    have := hdet r r' hr hr'
    rw [h, mul_zero] at this
    exact lt_irrefl 0 this
  have e1 : a - a' = 4 / 3 * (Real.cos (y₀ + r') * (b - b')) := by linarith
  have e2 : b - b' = 4 / 3 * (Real.cos (x₀ + r) * (a - a')) := by linarith
  have h3 : (1 - 16 / 9 * (Real.cos (x₀ + r) * Real.cos (y₀ + r'))) * (a - a') = 0 := by
    linear_combination e1 + 4 / 3 * Real.cos (y₀ + r') * e2
  have h4 : a = a' := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hd)
  refine ⟨h4, ?_⟩
  rw [h4, sub_self, mul_zero, mul_zero, sub_eq_zero] at e2
  exact e2

/-- **The chart of a crossing.**  Around a point with coordinates below `π / 2` where the
determinant of the frame of the waves has the sign `e` there is an orientation preserving map of
`ℝ³` that straightens the two solid tori and sends the axes along the waves. -/
theorem exists_chart {x₀ y₀ δ e : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (he : e * e = 1)
    (hx : |x₀| < π / 2) (hy : |y₀| < π / 2)
    (hdet : ∀ r r', |r| ≤ δ → |r'| ≤ δ →
      0 < e * (1 - 16 / 9 * (Real.cos (x₀ + r) * Real.cos (y₀ + r')))) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) ψ ∧
      (∀ v, ψ v ∈ solidTorusLe ↔ v 2 ≤ 0) ∧ (∀ v, ψ v ∈ solidTorusGe ↔ 0 ≤ v 2) ∧
      ∀ s t : ℝ, ψ !₂[s, t, 0] = embedding
        (pt (firstCoord x₀ y₀ (δ * Manifold3.shrink s) (e * δ * Manifold3.shrink t))
          (secondCoord x₀ y₀ (δ * Manifold3.shrink s) (e * δ * Manifold3.shrink t))) := by
  have hm : (-1 : ℝ) * -1 = 1 := by norm_num
  set F := chartPoint x₀ y₀ δ e with hF
  have hb := fun t : ℝ => abs_mul_shrink_le hδ he t
  have hA : ∀ s t : ℝ, |firstCoord x₀ y₀ (δ * Manifold3.shrink s)
      (e * δ * Manifold3.shrink t)| < π := fun s t =>
    abs_firstCoord_lt hx ((hb s).1.trans hδ') ((hb t).2.trans hδ')
  have hB : ∀ s t : ℝ, |secondCoord x₀ y₀ (δ * Manifold3.shrink s)
      (e * δ * Manifold3.shrink t)| < π := fun s t =>
    abs_secondCoord_lt hy ((hb s).1.trans hδ') ((hb t).2.trans hδ')
  have hcos : ∀ {u : ℝ}, |u| < π → Real.cos (u / 2) ≠ 0 := fun {u} hu =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hu).1], by linarith [(abs_lt.1 hu).2]⟩).ne'
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hsh : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      Manifold3.shrink (v i) := fun i => Manifold3.contDiff_shrink.comp (hproj i)
  have hsm : ContDiff ℝ ∞ F := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · refine contDiff_iff_contDiffAt.2 fun v => ContDiffAt.comp (g := Real.tan)
        (f := fun v : EuclideanSpace ℝ (Fin 3) => firstCoord x₀ y₀ (δ * Manifold3.shrink (v 0))
          (e * δ * Manifold3.shrink (v 1)) / 2) v (Real.contDiffAt_tan.2 (hcos (hA _ _))) ?_
      unfold firstCoord
      exact (((contDiff_const.add (contDiff_const.mul (hsh 0))).sub (contDiff_const.mul
        ((Real.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul (hsh 1)))).sub
          contDiff_const))).div_const 2).contDiffAt
    · refine contDiff_iff_contDiffAt.2 fun v => ContDiffAt.comp (g := Real.tan)
        (f := fun v : EuclideanSpace ℝ (Fin 3) => secondCoord x₀ y₀ (δ * Manifold3.shrink (v 0))
          (e * δ * Manifold3.shrink (v 1)) / 2) v (Real.contDiffAt_tan.2 (hcos (hB _ _))) ?_
      unfold secondCoord
      exact (((contDiff_const.add (contDiff_const.mul (hsh 1))).sub (contDiff_const.mul
        ((Real.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul (hsh 0)))).sub
          contDiff_const))).div_const 2).contDiffAt
    · exact hproj 2
  have hsm' : ContMDiff (𝓡 3) (𝓡 3) ∞ F := contMDiff_iff_contDiff.2 hsm
  have hat : ∀ {u : ℝ}, |u| < π → 2 * Real.arctan (Real.tan (u / 2)) = u := fun {u} hu => by
    rw [Real.arctan_tan (by linarith [(abs_lt.1 hu).1]) (by linarith [(abs_lt.1 hu).2])]
    ring
  have hinj : Function.Injective F := by
    intro v w h
    have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => 2 * Real.arctan (u 0)) h
    have e1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => 2 * Real.arctan (u 1)) h
    have e2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    simp only [hF, chartPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at e0 e1 e2
    rw [hat (hA _ _), hat (hA _ _)] at e0
    rw [hat (hB _ _), hat (hB _ _)] at e1
    obtain ⟨ha, hb'⟩ := eq_of_coords_eq hdet (hb _).1 (hb _).2 (hb _).1 (hb _).2 e0 e1
    have he0 : e ≠ 0 := fun h => by simp [h] at he
    ext i
    fin_cases i
    · exact Manifold3.shrink_injective (mul_left_cancel₀ hδ.ne' ha)
    · exact Manifold3.shrink_injective (mul_left_cancel₀ (mul_ne_zero he0 hδ.ne') hb')
    · exact e2
  have hpres : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      F := by
    intro v
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hdiff : DifferentiableAt ℝ F v := (hsm.differentiable (by simp)) v
    set a := δ * Manifold3.shrink (v 0) with ha
    set b := e * δ * Manifold3.shrink (v 1) with hb'
    set s₀ := 1 / ((1 + v 0 ^ 2) * √(1 + v 0 ^ 2)) with hs₀
    set s₁ := 1 / ((1 + v 1 ^ 2) * √(1 + v 1 ^ 2)) with hs₁
    set K₁ := 1 / Real.cos (firstCoord x₀ y₀ a b / 2) ^ 2 with hK₁
    set K₂ := 1 / Real.cos (secondCoord x₀ y₀ a b / 2) ^ 2 with hK₂
    have hda : HasDerivAt (fun t : ℝ => δ * Manifold3.shrink (v 0 + t)) (δ * s₀) 0 :=
      (Manifold3.hasDerivAt_shrink_add (v 0)).const_mul δ
    have hdb : HasDerivAt (fun t : ℝ => e * δ * Manifold3.shrink (v 1 + t)) (e * δ * s₁) 0 :=
      (Manifold3.hasDerivAt_shrink_add (v 1)).const_mul (e * δ)
    have tan' : ∀ {g : ℝ → ℝ} {g' : ℝ}, |g 0| < π → HasDerivAt g g' 0 →
        HasDerivAt (fun t => Real.tan (g t / 2)) (1 / Real.cos (g 0 / 2) ^ 2 * (g' / 2)) 0 :=
      fun {g} {g'} hg hd => HasDerivAt.comp (h₂ := Real.tan) (h := fun t => g t / 2) 0
        (Real.hasDerivAt_tan (hcos hg)) (hd.div_const 2)
    have e0 : fderiv ℝ F v (EuclideanSpace.single 0 1) =
        !₂[K₁ * (δ * s₀ / 2), K₂ * (-(4 / 3 * (Real.cos (x₀ + a) * (δ * s₀))) / 2), 0] := by
      ext i
      fin_cases i
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 0 0 ?_
        have h := tan' (g := fun t => firstCoord x₀ y₀ (δ * Manifold3.shrink (v 0 + t)) b)
          (by simpa [hb'] using hA (v 0) (v 1))
          ((hda.const_add x₀).sub_const (4 / 3 * (Real.sin (y₀ + b) - Real.sin y₀)))
        simpa [hF, chartPoint, hK₁, ha, hb'] using h
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 0 1 ?_
        have h := tan' (g := fun t => secondCoord x₀ y₀ (δ * Manifold3.shrink (v 0 + t)) b)
          (by simpa [hb'] using hB (v 0) (v 1))
          ((((hda.const_add x₀).sin.sub_const (Real.sin x₀)).const_mul (4 / 3 : ℝ)).const_sub
            (y₀ + b))
        simpa [hF, chartPoint, hK₂, ha, hb'] using h
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 0 2 ?_
        simpa [hF, chartPoint] using hasDerivAt_const (0 : ℝ) (v 2)
    have e1 : fderiv ℝ F v (EuclideanSpace.single 1 1) =
        !₂[K₁ * (-(4 / 3 * (Real.cos (y₀ + b) * (e * δ * s₁))) / 2), K₂ * (e * δ * s₁ / 2),
          0] := by
      ext i
      fin_cases i
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 1 0 ?_
        have h := tan' (g := fun t => firstCoord x₀ y₀ a (e * δ * Manifold3.shrink (v 1 + t)))
          (by simpa [ha] using hA (v 0) (v 1))
          ((((hdb.const_add y₀).sin.sub_const (Real.sin y₀)).const_mul (4 / 3 : ℝ)).const_sub
            (x₀ + a))
        simpa [hF, chartPoint, hK₁, ha, hb'] using h
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 1 1 ?_
        have h := tan' (g := fun t => secondCoord x₀ y₀ a (e * δ * Manifold3.shrink (v 1 + t)))
          (by simpa [ha] using hB (v 0) (v 1))
          ((hdb.const_add y₀).sub_const (4 / 3 * (Real.sin (x₀ + a) - Real.sin x₀)))
        simpa [hF, chartPoint, hK₂, ha, hb'] using h
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 1 2 ?_
        simpa [hF, chartPoint] using hasDerivAt_const (0 : ℝ) (v 2)
    have e2 : fderiv ℝ F v (EuclideanSpace.single 2 1) = !₂[0, 0, 1] := by
      ext i
      fin_cases i
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 2 0 ?_
        simpa [hF, chartPoint] using
          hasDerivAt_const (0 : ℝ) (Real.tan (firstCoord x₀ y₀ a b / 2))
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 2 1 ?_
        simpa [hF, chartPoint] using
          hasDerivAt_const (0 : ℝ) (Real.tan (secondCoord x₀ y₀ a b / 2))
      · refine Manifold3.fderiv_single_apply_eq_self hdiff 2 2 ?_
        simpa [hF, chartPoint] using (hasDerivAt_id (0 : ℝ)).const_add (v 2)
    have hfun : (fun j : Fin 3 => fderiv ℝ F v (EuclideanSpace.single j (1 : ℝ))) =
        ![!₂[K₁ * (δ * s₀ / 2), K₂ * (-(4 / 3 * (Real.cos (x₀ + a) * (δ * s₀))) / 2), 0],
          !₂[K₁ * (-(4 / 3 * (Real.cos (y₀ + b) * (e * δ * s₁))) / 2), K₂ * (e * δ * s₁ / 2),
            0],
          !₂[0, 0, 1]] := by
      funext j
      fin_cases j
      exacts [e0, e1, e2]
    rw [hfun, Basis.det_apply, Matrix.det_fin_three]
    have hK₁' : 0 < K₁ := one_div_pos.2 (sq_pos_iff.2 (hcos (hA _ _)))
    have hK₂' : 0 < K₂ := one_div_pos.2 (sq_pos_iff.2 (hcos (hB _ _)))
    have hs₀' : 0 < s₀ := by positivity
    have hs₁' : 0 < s₁ := by positivity
    simp [Basis.toMatrix_apply]
    nlinarith [mul_pos (mul_pos (mul_pos hK₁' hK₂') (mul_pos hs₀' hs₁'))
      (mul_pos (mul_pos hδ hδ) (hdet a b (hb _).1 (hb _).2))]
  refine ⟨Manifold3.cliffordChart hm hm ∘ F,
    (Manifold3.contMDiff_cliffordChart hm hm).comp hsm',
    fun v w h => hinj (Manifold3.cliffordMap_injective hm hm (congrArg Subtype.val h)),
    fun v => (Manifold3.cliffordChart_preserves hm hm (F v)).comp (hpres v)
      ((Manifold3.contMDiff_cliffordChart hm hm).mdifferentiableAt (by simp))
      (hsm'.mdifferentiableAt (by simp)),
    fun v => Manifold3.cliffordMap_mem_lower_iff hm hm (F v),
    fun v => Manifold3.cliffordMap_mem_upper_iff hm hm (F v), fun s t => Subtype.ext ?_⟩
  rw [coe_embedding_pt]
  change Manifold3.cliffordMap (-1) (-1) (F !₂[s, t, 0]) = _
  ext i
  fin_cases i <;>
    simp [hF, chartPoint, Manifold3.cliffordMap, Manifold3.cliffordAngle_zero,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Manifold3.sqrt_two_div_two, hat (hA _ _),
      hat (hB _ _), Real.cos_add, Real.sin_add] <;> ring

/-- **The crossings of the waves in the sphere**, with their signs `1, -1, 1`. -/
theorem isHeegaardCrossing (i j : Fin 1) (k : Fin 3) :
    Manifold3.IsHeegaardCrossing (Manifold.sphereOrientation 3) solidTorusLe solidTorusGe
      (lowerCircle i) (upperCircle j) (Circle.exp (π + cornerCoord k))
      (Circle.exp (π + -cornerCoord k)) (![1, -1, 1] k : ℤˣ) := by
  set x₀ := cornerCoord k
  set ε : ℤˣ := ![1, -1, 1] k
  set e : ℝ := ((ε : ℤ) : ℝ) with he'
  have hee : e = (![1, -1, 1] k : ℝ) := by
    simp only [he', ε]
    fin_cases k <;> simp
  have he : e * e = 1 := by
    rw [hee]
    fin_cases k <;> simp
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      0 < e * (1 - 16 / 9 * (Real.cos (x₀ + p.1) * Real.cos (-x₀ + p.2))) :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℝ × ℝ =>
        e * (1 - 16 / 9 * (Real.cos (x₀ + p.1) * Real.cos (-x₀ + p.2))))).mem_nhds
      (by simpa [hee, Real.cos_neg] using frame_crossing k)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set δ := min (δ₁ / 2) (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (by norm_num)
  have hdet : ∀ r r', |r| ≤ δ → |r'| ≤ δ →
      0 < e * (1 - 16 / 9 * (Real.cos (x₀ + r) * Real.cos (-x₀ + r'))) := fun r r' hr hr' => by
    refine hball (r, r') ?_
    rw [mem_ball, Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
    have := min_le_left (δ₁ / 2) (1 / 8 : ℝ)
    exact max_lt (by linarith) (by linarith)
  have hx : |x₀| < π / 2 := abs_cornerCoord_lt k
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ :=
    exists_chart hδ (min_le_right _ _) he hx (by rwa [abs_neg]) hdet
  have hfix : 4 / 3 * Real.sin x₀ = x₀ := four_thirds_sin_cornerCoord k
  have hA : ∀ b, firstCoord x₀ (-x₀) 0 b = -(4 / 3 * Real.sin (-x₀ + b)) := fun b => by
    rw [firstCoord, Real.sin_neg]
    linarith
  have hB : ∀ a, secondCoord x₀ (-x₀) a 0 = -(4 / 3 * Real.sin (x₀ + a)) := fun a => by
    rw [secondCoord]
    linarith
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by
    ext l
    fin_cases l <;> simp
  refine isHeegaardDiagram.isHeegaardCrossing i j ⟨ψ, h1, h2, h3, ?_, ?_, h4, h5,
    fun s => ⟨δ * Manifold3.shrink s, ?_, ?_, ?_⟩,
    fun t => ⟨e * δ * Manifold3.shrink t, ?_, ?_, ?_⟩⟩
  · rw [h0, h6, lowerCircle, lowerCurve_exp, Manifold3.shrink_zero, mul_zero, mul_zero, hB,
      add_zero, firstCoord]
    simp
  · rw [h0, h6, upperCircle, upperCurve_exp, Manifold3.shrink_zero, mul_zero, mul_zero, hA,
      add_zero, secondCoord]
    simp
  · exact ((abs_mul_shrink_le hδ he s).1.trans (min_le_right _ _)).trans_lt
      (by linarith [Real.pi_gt_three])
  · have h : 0 ≤ s * Manifold3.shrink s := Manifold3.mul_nonneg_of_shrink_mul_nonneg
      (mul_self_nonneg (Manifold3.shrink s))
    nlinarith
  · rw [h6, lowerCircle, ← Circle.exp_add, add_assoc, lowerCurve_exp, Manifold3.shrink_zero,
      mul_zero, hB, firstCoord]
    simp
  · exact ((abs_mul_shrink_le hδ he t).2.trans (min_le_right _ _)).trans_lt
      (by linarith [Real.pi_gt_three])
  · have h : 0 ≤ t * Manifold3.shrink t := Manifold3.mul_nonneg_of_shrink_mul_nonneg
      (mul_self_nonneg (Manifold3.shrink t))
    rw [← he', show e * t * (e * δ * Manifold3.shrink t) =
      e * e * δ * (t * Manifold3.shrink t) by ring, he, one_mul]
    exact mul_nonneg hδ.le h
  · rw [h6, upperCircle, ← Circle.exp_add, add_assoc, upperCurve_exp, Manifold3.shrink_zero,
      mul_zero, hA, secondCoord]
    simp

/-- The lower circle is smoothly embedded. -/
theorem isSmoothEmbedding_lowerCircle (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (lowerCircle i) :=
  SmoothEmbedding.isSmoothEmbedding_comp_circle isSurfaceComplexStructure.contMDiff
    isSurfaceComplexStructure.injective_mfderiv (fun _ => rfl)
    (embedding_injective.comp fun _ _ h => congrArg Prod.fst h) (contMDiff_lowerCurve i)
    (velocity_lowerCurve_ne_zero i)

/-- The upper circle is smoothly embedded. -/
theorem isSmoothEmbedding_upperCircle (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (upperCircle i) :=
  SmoothEmbedding.isSmoothEmbedding_comp_circle isSurfaceComplexStructure.contMDiff
    isSurfaceComplexStructure.injective_mfderiv (fun _ => rfl)
    (embedding_injective.comp fun _ _ h => congrArg Prod.snd h) (contMDiff_upperCurve i)
    (velocity_upperCurve_ne_zero i)

/-- At every common point the circles cross with a sign. -/
theorem exists_isHeegaardCrossing (i j : Fin 1) (s t : Circle)
    (h : lowerCircle i s = upperCircle j t) :
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing (Manifold.sphereOrientation 3) solidTorusLe
      solidTorusGe (lowerCircle i) (upperCircle j) s t ε := by
  have h' : lowerCurve i s = upperCurve j t := embedding_injective h
  obtain ⟨k, hk⟩ := exists_eq_crossing (q := lowerCurve i s) ⟨s, rfl⟩ ⟨t, h'.symm⟩
  rw [show s = Circle.exp (π + cornerCoord k) from congrArg Prod.fst hk,
    show t = Circle.exp (π + -cornerCoord k) from congrArg Prod.snd (h'.symm.trans hk)]
  exact ⟨_, isHeegaardCrossing i j k⟩

end FurtherTheory.TrefoilDiagram
