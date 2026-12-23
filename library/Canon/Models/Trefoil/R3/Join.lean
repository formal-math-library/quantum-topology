import Canon.Models.Trefoil.R3.Statement
import Canon.Models.Trefoil.R3.Extension
import Canon.Models.Trefoil.R3.BiLipschitz
import Canon.Models.Trefoil.R3.UniformC1
import Canon.Models.Trefoil.R3.Ambient
import Canon.Models.Trefoil.R3.SphereExtend
import Canon.Models.Trefoil.R3.Curve
import Canon.Models.Trefoil.R3.SphereMaps

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.Join

open TrefoilR3
open Set

/-- (A3) A map with Lipschitz constant below `1/√3` on a set of `ℝ³` is the displacement of a
homeomorphism of `ℝ³` on that set. -/
theorem extension : TrefoilR3.owed_extension :=
  fun _ _ _ hc hh => Extension.exists_homeomorph_add_of_lipschitzOnWith hc hh

/-- (A) Isotopic knots of `ℝ³` are carried to one another by a homeomorphism of `ℝ³`. -/
theorem ambient : TrefoilR3.owed_ambient :=
  Ambient.ambient_of_pieces BiLipschitz.biLipschitz UniformC1.uniformC1 extension

/-- The first complex coordinate of the curve file is that of the file of sphere maps. -/
theorem cA_eq : Curve.cA = SphereMaps.cA := rfl

/-- The second complex coordinate of the curve file is that of the file of sphere maps. -/
theorem cB_eq : Curve.cB = SphereMaps.cB := rfl

/-- The involution `v ↦ i v̄` of the curve file is that of the file of sphere maps. -/
theorem kap_eq : Curve.kap = SphereMaps.kap := rfl

/-- Two points of `S³` with the same two complex coordinates are equal. -/
theorem ext_cA_cB {x y : 𝕊³} (hA : SphereMaps.cA x = SphereMaps.cA y)
    (hB : SphereMaps.cB x = SphereMaps.cB y) : x = y := by
  have h0 := congrArg Complex.re hA
  have h1 := congrArg Complex.im hA
  have h2 := congrArg Complex.re hB
  have h3 := congrArg Complex.im hB
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The first complex coordinate of the trefoil of the Clifford torus is `ζ² / √2`. -/
theorem cA_tube (z : Circle) :
    SphereMaps.cA (TrefoilKnotTube.trefoil z) = (TrefoilKnotTube.k : ℂ) * (z : ℂ) ^ 2 :=
  Complex.ext rfl rfl

/-- The second complex coordinate of the trefoil of the Clifford torus is `ζ³ / √2`. -/
theorem cB_tube (z : Circle) :
    SphereMaps.cB (TrefoilKnotTube.trefoil z) = (TrefoilKnotTube.k : ℂ) * (z : ℂ) ^ 3 :=
  Complex.ext rfl rfl

/-- The scale of the stretch on the first coordinate, times `√3/2`, is `1/√2`. -/
theorem const_A : √(2 / 3) * (√3 / 2) = TrefoilKnotTube.k := by
  have e2 : √(2 / 3) * √3 = √2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < √2 := by positivity
  rw [TrefoilKnotTube.k, ← mul_div_assoc, e2]
  field_simp
  linarith

/-- The scale of the stretch on the second coordinate, times `1/2`, is `1/√2`. -/
theorem const_B : √2 * (1 / 2) = TrefoilKnotTube.k := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < √2 := by positivity
  rw [TrefoilKnotTube.k]
  field_simp
  linarith

/-- The point `i ū` of the circle, for `u` the normalized Möbius ratio at `z`. -/
def kapU (z : Circle) : Circle :=
  ⟨SphereMaps.kap (Curve.u z), mem_sphere_zero_iff_norm.2 (by
    rw [SphereMaps.kap, norm_mul, Complex.norm_I, Complex.norm_conj, Curve.norm_u, one_mul])⟩

/-- (C2) The image in `S³` of the smooth trefoil is carried onto the `(2, 3)`-curve of the
Clifford torus by a homeomorphism of `S³`, point by point. -/
theorem sig_trefoil : ∃ h : 𝕊³ ≃ₜ 𝕊³,
    h '' Set.range (fun z => sig (trefoilR3 z)) = Set.range TrefoilKnotTube.trefoil := by
  have h3 : (√3)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
  obtain ⟨Ψ, hΨ⟩ := SphereExtend.extend_sphere (Homeomorph.smulOfNeZero ((√3)⁻¹ : ℝ) h3)
  obtain ⟨φ, hφ⟩ := SphereMaps.exists_blaschke_kap
  obtain ⟨Θ, hΘ⟩ := SphereMaps.exists_twist φ
  obtain ⟨N, hN⟩ := SphereMaps.exists_stretch
  refine ⟨Ψ.trans (Θ.trans N), ?_⟩
  rw [← range_comp]
  congr 1
  funext z
  simp only [Function.comp_apply, Homeomorph.trans_apply]
  have hs : Ψ (sig (trefoilR3 z))
      = sig ((√3)⁻¹ • trefoilR3 z) := hΨ _
  rw [hs]
  set y := sig ((√3)⁻¹ • trefoilR3 z) with hy
  have hA : SphereMaps.cA y = ((√3 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 2 := Curve.cA_curve z
  have hB : SphereMaps.cB y = ((1 / 2 : ℝ) : ℂ) * (kapU z : ℂ) := Curve.cB_curve z
  obtain ⟨hΘA, hΘB⟩ := hΘ y
  have hB' : SphereMaps.cB (Θ y) = ((1 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 3 := by
    rw [hΘB (1 / 2) (kapU z) (by norm_num) hB, hφ]
    congr 1
    show (SphereMaps.kap (SphereMaps.kap (Curve.u z)) - m0)
        / (1 - m0 * SphereMaps.kap (SphereMaps.kap (Curve.u z))) = _
    rw [SphereMaps.kap_kap]
    exact Curve.blaschke_u z
  have hA' : SphereMaps.cA (Θ y) = ((√3 / 2 : ℝ) : ℂ) * (z : ℂ) ^ 2 := hΘA.trans hA
  have hnorm : ‖SphereMaps.cA (Θ y)‖ ^ 2 = 3 / 4 := by
    rw [hA', norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨hNA, hNB⟩ := hN (Θ y) hnorm
  apply ext_cA_cB
  · rw [hNA, hA', cA_tube, ← mul_assoc, ← Complex.ofReal_mul, const_A]
  · rw [hNB, hB', cB_tube, ← mul_assoc, ← Complex.ofReal_mul, const_B]

/-- Isotopic knots of `ℝ³` are carried to one another, point by point, by a homeomorphism of
`ℝ³`. -/
theorem exists_homeomorph_of_rawIsotopic {f g : Circle → ℝ³} (h : RawIsotopic f g) :
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ z, ψ (f z) = g z :=
  ambient f g h

/-- If no homeomorphism of `S³` carries the trefoil of the Clifford torus onto the great circle,
the smooth trefoil of `ℝ³` is not isotopic to the plane circle. -/
theorem not_rawIsotopic_of_sphere (hS : ¬ ∃ h : 𝕊³ ≃ₜ 𝕊³,
    h '' Set.range TrefoilKnotTube.trefoil = Set.range TrefoilKnotTube.greatCircle) :
    ¬ RawIsotopic trefoilR3 circleR3 :=
  trefoilNotUnknot_of_pieces ambient SphereExtend.extend_sphere TrefoilR3.sig_circle sig_trefoil
    hS

end TrefoilR3.Join
