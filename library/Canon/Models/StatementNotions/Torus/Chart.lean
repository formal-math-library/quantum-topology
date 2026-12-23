/-
Thick tori in the tubes of a link.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Models.StatementNotions.Shapes.Moves
import Canon.Models.StatementNotions.Torus.Value

/-!
# Thick tori in tubes

Small round circles high up in the disc sweep the round torus of a thick torus along a component of
a link.  Whether the thick torus is oriented as `ℝ⁴` depends on the sign of its last coordinate.

## Main definitions and results

* `StatementNotions.tubeMap`: the thick torus in a tube.
* `StatementNotions.exists_isThickTorus`: it is one for one sign.
-/

open scoped Manifold ContDiff Topology
open Lasagna Lasagna.Shape Lasagna.TubeNeck Metric Set Function Filter

noncomputable section

namespace StatementNotions

open FoldModel (fieldLength fieldLength_pos)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : Space) 1) m} (T : Knot.Tube L) (i : Fin m)

/-- The linear part of the coordinates of the thick torus, with the sign `ε` of the last one. -/
def tubeLinear (ε : ℝ) : Space →L[ℝ] ℝ × ℝ × ℂ :=
  ((20 : ℝ)⁻¹ • EuclideanSpace.proj 2).prod ((EuclideanSpace.proj 0).prod
    (((20 : ℝ)⁻¹ • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ)).smulRight (1 : ℂ) +
      ((ε / fieldLength) • (EuclideanSpace.proj 3 : Space →L[ℝ] ℝ)).smulRight Complex.I))

theorem tubeLinear_apply (ε : ℝ) (x : Space) :
    tubeLinear ε x = (x 2 / 20, x 0, ⟨x 1 / 20, ε / fieldLength * x 3⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [tubeLinear] <;> ring

/-- The coordinates of the thick torus in the shell. -/
def tubeCoords (ε : ℝ) (x : Space) : ℝ × ℝ × ℂ := (8 / 11, 0, 20 * Complex.I) + tubeLinear ε x

/-- **The thick torus in a tube.** -/
def tubeMap (ε : ℝ) (x : Space) : Space := shellMap T i (tubeCoords ε x)

variable {T i} {ε : ℝ}

theorem fderiv_tubeMap (x w : Space) :
    fderiv ℝ (tubeMap T i ε) x w =
      fderiv ℝ (shellMap T i) (tubeCoords ε x) (tubeLinear ε w) := by
  have h : HasFDerivAt (tubeMap T i ε)
      ((fderiv ℝ (shellMap T i) (tubeCoords ε x)).comp (tubeLinear ε)) x :=
    (((contDiff_shellMap T i).differentiable (by simp)) _).hasFDerivAt.comp x
      ((tubeLinear ε).hasFDerivAt.const_add _)
  rw [h.fderiv]
  rfl

theorem injective_tubeLinear (hε : ε ≠ 0) : Injective (tubeLinear ε) := by
  intro x y h
  rw [tubeLinear_apply, tubeLinear_apply] at h
  simp only [Prod.mk.injEq, Complex.mk.injEq] at h
  obtain ⟨h2, h0, h1, h3⟩ := h
  ext j
  fin_cases j
  · exact h0
  · simpa using h1
  · simpa using h2
  · exact mul_left_cancel₀ (div_ne_zero hε fieldLength_pos.ne') h3

theorem tubeCoords_fst {x : Space} (hx : x ∈ thick) :
    (tubeCoords ε x).1 ∈ Ioo (1 / 2 : ℝ) 1 := by
  have h : |x 2| < 3 := abs_lt_of_sq_lt_sq (by
    have : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9 := hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]) (by norm_num)
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [tubeCoords, tubeLinear_apply]
  show 8 / 11 + x 2 / 20 ∈ _
  constructor <;> linarith

theorem convex_thick : Convex ℝ thick := by
  have h : ConvexOn ℝ univ fun x : Space => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    have h1 : ∀ j : Fin 4, ConvexOn ℝ univ fun x : Space => x j ^ 2 := fun j => by
      simpa [Function.comp_def] using (even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ).toLinearMap
    exact ((h1 1).add (h1 2)).add (h1 3)
  have e : thick = {x ∈ univ | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9} := by simp [thick]
  rw [e]
  exact h.convex_lt 9

/-- **The thick torus in a tube is one** for one sign of the last coordinate. -/
theorem exists_isThickTorus : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ IsThickTorus (tubeMap T i ε) := by
  have hsm : ∀ ε, ContDiff ℝ ∞ (tubeMap T i ε) := fun ε =>
    (contDiff_shellMap T i).comp (contDiff_const.add (tubeLinear ε).contDiff)
  have hbij : ∀ ε, ε ≠ 0 → ∀ x ∈ thick, Bijective (mfderiv (𝓡 4) (𝓡 4) (tubeMap T i ε) x) := by
    intro ε hε x hx
    rw [mfderiv_eq_fderiv]
    have h : Injective (fderiv ℝ (tubeMap T i ε) x) := fun u v h => by
      rw [fderiv_tubeMap, fderiv_tubeMap] at h
      exact injective_tubeLinear hε (injective_fderiv_shellMap T i
        (ne_of_gt (lt_trans (by norm_num) (tubeCoords_fst hx).1)) h)
    exact ⟨h, LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (tubeMap T i ε) x : Space →ₗ[ℝ] Space)).1 h⟩
  have h0 : (0 : Space) ∈ thick := by simp [thick]
  have key : ∀ ε, ε ≠ 0 → (Manifold.Orientation.euclidean 4).PreservesAt
      (Manifold.Orientation.euclidean 4) (tubeMap T i ε) 0 → IsThickTorus (tubeMap T i ε) := by
    intro ε hε h
    refine ⟨hsm ε, fun x => ?_, fun x hx y hy e => ?_, fun x hx =>
      h.of_isPreconnected convex_thick.isPreconnected
        (fun x _ => ((hsm ε).contMDiff x).of_le (by simp)) (hbij ε hε) h0 hx⟩
    · have e := shellMap_periodic T i (tubeCoords ε x).1 (tubeCoords ε x).2.1 (tubeCoords ε x).2.2 1
      refine (congrArg (shellMap T i) ?_).trans e
      obtain ⟨t0, t1, t2, t3⟩ := turn_apply
      rw [tubeCoords, map_add, tubeLinear_apply ε turn, t0, t1, t2, t3]
      refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [tubeCoords]
    · obtain ⟨-, h1, h2, n, hn⟩ := eq_of_shellMap_eq T
        (lt_trans (by norm_num) (tubeCoords_fst hx).1)
        (lt_trans (by norm_num) (tubeCoords_fst hy).1) e
      refine ⟨n, injective_tubeLinear hε ?_⟩
      obtain ⟨t0, t1, t2, t3⟩ := turn_apply
      rw [map_add, map_zsmul, tubeLinear_apply ε turn, t0, t1, t2, t3]
      simp only [tubeCoords] at h1 h2 hn
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa using h1
      · simpa using hn
      · simpa [Complex.ext_iff] using h2
  have hbij₁ := hbij 1 one_ne_zero 0 h0
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
    (Manifold.Orientation.euclidean 4) hbij₁ with h | h
  · exact ⟨1, .inl rfl, key 1 one_ne_zero h⟩
  let R : Space ≃L[ℝ] Space := (Submodule.span ℝ
    {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection.toContinuousLinearEquiv
  have hR : ∀ X : Space, R X = !₂[X 0, X 1, X 2, -X 3] := fun X => by
    show (Submodule.span ℝ {EuclideanSpace.single (3 : Fin 4) (1 : ℝ)})ᗮ.reflection X = _
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    ext i
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
    ring
  have e : tubeMap T i (-1) = tubeMap T i 1 ∘ R := funext fun X => by
    refine congrArg (shellMap T i) (congrArg (_ + ·) ?_)
    rw [tubeLinear_apply, tubeLinear_apply, hR]
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp
    ring
  have hRr : (Manifold.Orientation.euclidean 4).PreservesAt (-Manifold.Orientation.euclidean 4)
      R 0 :=
    Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
      (by simp) 0
  refine ⟨-1, .inr rfl, key (-1) (by norm_num) ?_⟩
  rw [e]
  refine Manifold.Orientation.PreservesAt.comp ?_ hRr
    (((hsm 1).contMDiff.mdifferentiable (by simp)) _) R.differentiableAt.mdifferentiableAt
  rw [map_zero]
  exact h.of_neg_right

end StatementNotions

end
