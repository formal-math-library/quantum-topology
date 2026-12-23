/-
The relative Kauffman skein module of the cylinder: reparametrising the levels of the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Ambient
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Defs
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Homothety
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend.Convex
import Canon.Lemmas.Skein.TorusChart
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reparametrising the levels of the cylinder

Seen along the first coordinate axis, the cylinder `D² × I` is a square whose levels are the
planes `y = const`.  An increasing diffeomorphism `β` of the real line acts on space by
`(x, y, z) ↦ (x β'(y), β(y), z)`: it moves the level `y` to the level `β(y)` and stretches it
by the factor `β'(y)`, so that where `β` is affine the map is a homothety of the first two
coordinates followed by a translation, as the affine maps `stackUp` and `stackDown` are.  The
map keeps the plane `x = 0`, and on the line `x = 0`, `z = const` it is `β`.  If `β` fixes `-1`
and `1`, it fixes the two lines `x = 0`, `y = ±1`, and a relative link whose points on the
boundary lie on these lines is moved through an isotopy, along the straight path from the
identity, provided the map keeps its interior points in the interior of the cylinder.

## Main definitions and results

* `Skein.RelKauffmanCylinder.pos_of_mem_interior_cyl`: interior points lie between the lids.
* `Skein.RelKauffmanCylinder.levelMap β`: the reparametrisation of the levels.
* `Skein.RelKauffmanCylinder.relBandIsotopic_levelMap`: the isotopy.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The cylinder -/

/-- An interior point of the cylinder lies strictly between the two lids. -/
theorem pos_of_mem_interior_cyl {p : E3} (hp : p ∈ interior cyl) : 0 < p 2 ∧ p 2 < 1 := by
  have hc : Continuous fun δ : ℝ => p + δ • (EuclideanSpace.single 2 1 : E3) := by fun_prop
  have hmem : (fun δ : ℝ => p + δ • (EuclideanSpace.single 2 1 : E3)) ⁻¹' cyl ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have h1 : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h2 : -(ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h3 := (hball h1).2.2
  have h4 := (hball h2).2.1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
    smul_eq_mul, mul_one] at h3 h4
  constructor <;> linarith

/-! ## The reparametrisation of the levels -/

/-- The reparametrisation of the levels `y = const` by the function `β`: the point `(x, y, z)`
goes to `(x β'(y), β(y), z)`. -/
def levelMap (β : ℝ → ℝ) (p : E3) : E3 := !₂[p 0 * deriv β (p 1), β (p 1), p 2]

/-- The coordinates of a reparametrised point. -/
theorem levelMap_apply (β : ℝ → ℝ) (p : E3) :
    levelMap β p 0 = p 0 * deriv β (p 1) ∧ levelMap β p 1 = β (p 1) ∧ levelMap β p 2 = p 2 := by
  simp [levelMap]

/-- The reparametrisation of the levels is smooth. -/
theorem contDiff_levelMap {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (levelMap β) := by
  have h0 : ContDiff ℝ ∞ fun p : E3 => p 0 := contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun p : E3 => p 1 := contDiff_euclidean.1 contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : E3 => p 2 := contDiff_euclidean.1 contDiff_id 2
  have hd : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.1 hβ).2
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · have h : ContDiff ℝ ∞ fun p : E3 => p 0 * deriv β (p 1) := h0.mul (hd.comp h1)
    simpa [levelMap] using h
  · have h : ContDiff ℝ ∞ fun p : E3 => β (p 1) := hβ.comp h1
    simpa [levelMap] using h
  · simpa [levelMap] using h2

/-- The derivative of a function on the straight path from the identity to `β`. -/
theorem deriv_path {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (u : ℝ) :
    deriv (fun w => (1 - u) * w + u * β w) = fun w => (1 - u) + u * deriv β w := by
  funext w
  have hd : HasDerivAt (fun w => (1 - u) * w + u * β w) ((1 - u) * 1 + u * deriv β w) w :=
    ((hasDerivAt_id w).const_mul (1 - u)).add
      ((hβ.differentiable (by simp) w).hasDerivAt.const_mul u)
  rw [hd.deriv, mul_one]

/-- The straight path from the identity to the reparametrisation by `β` consists of the
reparametrisations by the functions on the straight path from the identity to `β`. -/
theorem add_smul_levelMap_sub {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (u : ℝ) (p : E3) :
    p + u • (levelMap β p - p) = levelMap (fun w => (1 - u) * w + u * β w) p := by
  ext i
  fin_cases i
  · simp only [levelMap, deriv_path hβ u]
    simp
    ring
  · simp only [levelMap]
    simp
    ring
  · simp [levelMap]

/-- The reparametrisation of the levels by a function with positive derivative is injective. -/
theorem levelMap_injective {β : ℝ → ℝ} (hβ' : ∀ w, 0 < deriv β w) :
    Function.Injective (levelMap β) := by
  intro p q h
  have h1 : p 1 = q 1 := by
    have := congrArg (fun r : E3 => r 1) h
    exact (strictMono_of_deriv_pos hβ').injective (by simpa [levelMap] using this)
  have h2 : p 2 = q 2 := by
    have := congrArg (fun r : E3 => r 2) h
    simpa [levelMap] using this
  have h0 : p 0 = q 0 := by
    have := congrArg (fun r : E3 => r 0) h
    simp only [levelMap] at this
    rw [h1] at this
    exact mul_right_cancel₀ (hβ' _).ne' (by simpa using this)
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The differential of the reparametrisation of the levels by a function with positive
derivative is injective at every point. -/
theorem injective_fderiv_levelMap {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ w, 0 < deriv β w)
    (p : E3) : Function.Injective (fderiv ℝ (levelMap β) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ (levelMap β) p :=
    (contDiff_levelMap hβ).differentiable (by simp) p
  have e0 := TorusChart.hasDerivAt_line_apply hd v 0
  have e1 := TorusChart.hasDerivAt_line_apply hd v 1
  have e2 := TorusChart.hasDerivAt_line_apply hd v 2
  rw [hv] at e0 e1 e2
  -- the third coordinate
  have d2 : HasDerivAt (fun t : ℝ => levelMap β (p + t • v) 2) (v 2) 0 := by
    have : HasDerivAt (fun t : ℝ => p 2 + t * v 2) (v 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)
    simpa [levelMap] using this
  have v2 : v 2 = 0 := by simpa using d2.unique e2
  -- the second coordinate
  have hin : HasDerivAt (fun t : ℝ => p 1 + t * v 1) (v 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)
  have d1 : HasDerivAt (fun t : ℝ => levelMap β (p + t • v) 1) (deriv β (p 1) * v 1) 0 := by
    have hβd : HasDerivAt β (deriv β (p 1)) (p 1 + (0 : ℝ) * v 1) := by
      simpa using (hβ.differentiable (by simp) (p 1)).hasDerivAt
    have := hβd.comp 0 hin
    simpa [levelMap, Function.comp_def] using this
  have v1 : v 1 = 0 := by
    have h := d1.unique e1
    simpa [(hβ' _).ne'] using h
  -- the first coordinate
  have d0 : HasDerivAt (fun t : ℝ => levelMap β (p + t • v) 0) (v 0 * deriv β (p 1)) 0 := by
    have : HasDerivAt (fun t : ℝ => (p 0 + t * v 0) * deriv β (p 1)) (v 0 * deriv β (p 1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).mul_const
        (deriv β (p 1))
    simpa [levelMap, v1] using this
  have v0 : v 0 = 0 := by
    have h := d0.unique e0
    simpa [(hβ' _).ne'] using h
  ext i
  fin_cases i
  · exact v0
  · exact v1
  · exact v2

/-! ## The isotopy -/

/-- **Reparametrising the levels moves a relative link by an isotopy.**  Let `L` be a relative
link of the cylinder whose points on the boundary lie on the two lines `x = 0`, `y = ±1`, and
`β` a smooth function with everywhere positive derivative, `β (-1) = -1` and `β 1 = 1`, whose
reparametrisation of the levels keeps the interior points of `L` in the interior of the cylinder.
Then `L` is isotopic to its image under the reparametrisation. -/
theorem relBandIsotopic_levelMap {k : ℕ} {ξ : Fin k → ℝ → E3} {L : Set E3}
    (hL : Directed.IsRelLink 𝓘(ℝ, E3) cyl ξ L)
    (hline : ∀ p ∈ L, p ∈ frontier cyl → p 0 = 0 ∧ (p 1 = 1 ∨ p 1 = -1)) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ w, 0 < deriv β w) (hm : β (-1) = -1) (hp : β 1 = 1)
    (hint : ∀ p ∈ L, p ∈ interior cyl → levelMap β p ∈ interior cyl) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L (levelMap β '' L) := by
  -- the functions on the straight path from the identity to `β`
  have hs : ∀ u : ℝ, ContDiff ℝ ∞ (fun w => (1 - u) * w + u * β w) := fun u =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul hβ)
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w, 0 < deriv (fun w => (1 - u) * w + u * β w) w := by
    intro u hu w
    rw [deriv_path hβ u]
    have h1 := hβ' w
    rcases hu.1.eq_or_lt with rfl | h0
    · simp
    · show 0 < 1 - u + u * deriv β w
      nlinarith [hu.2]
  have hF : ∀ u, (fun p => p + u • (levelMap β p - p)) =
      levelMap (fun w => (1 - u) * w + u * β w) := fun u =>
    funext fun p => add_smul_levelMap_sub hβ u p
  have key := hL.relBandIsotopic_of_family (fun u p => p + u • (levelMap β p - p))
    (contDiff_snd.add (contDiff_fst.smul
      (((contDiff_levelMap hβ).comp contDiff_snd).sub contDiff_snd)))
    (fun u hu => by
      rw [hF u]
      exact (levelMap_injective (hpos u hu)).injOn)
    (fun u hu x _ => by
      rw [hF u]
      exact injective_fderiv_levelMap (hs u) (hpos u hu) x)
    (fun u hu x hx hxi => ?_) (fun u hu x hx hxf => ?_)
  · have h0 : (fun p : E3 => p + (0 : ℝ) • (levelMap β p - p)) '' L = L := by
      simp
    have h1 : (fun p : E3 => p + (1 : ℝ) • (levelMap β p - p)) '' L = levelMap β '' L := by
      simp
    rw [h0, h1] at key
    exact key
  · -- interior points stay in the interior, which is convex
    have hcv : Convex ℝ (interior cyl) := convex_cyl.interior
    have h := hcv hxi (hint x hx hxi) (sub_nonneg.2 hu.2) hu.1 (by ring)
    have e : x + u • (levelMap β x - x) = (1 - u) • x + u • levelMap β x := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    show x + u • (levelMap β x - x) ∈ interior cyl
    rw [e]
    exact h
  · -- the points on the two lines are fixed
    show x + u • (levelMap β x - x) = x
    obtain ⟨h0, h1⟩ := hline x hx hxf
    have hfix : levelMap β x = x := by
      ext i
      fin_cases i
      · simp [levelMap, h0]
      · rcases h1 with h1 | h1
        · simp [levelMap, h1, hp]
        · simp [levelMap, h1, hm]
      · simp [levelMap]
    rw [hfix, sub_self, smul_zero, add_zero]

end RelKauffmanCylinder

end Skein
