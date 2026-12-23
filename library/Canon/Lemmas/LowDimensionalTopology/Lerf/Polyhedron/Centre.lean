/-
Centres of finite sets of points of hyperbolic space.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Klein
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Polyhedral
import Canon.Lemmas.Hyperbolic.VisualSphere.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Centres of finite sets of points of hyperbolic space

The centre of finitely many points of hyperbolic space is their normalised sum in the hyperboloid
model. It commutes with isometries, and in Klein coordinates it is a positive combination of the
points.

## Main results

* `LowDimensionalTopology.Polyhedron.map_centre`
* `LowDimensionalTopology.Polyhedron.active_klein_centre`
-/

open Set Metric Topology Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {A : Set E3}

/-- The normalised sum of finitely many points in the hyperboloid model. -/
def centre (s : Finset UpperHalfSpace) : UpperHalfSpace :=
  haveI : Nonempty UpperHalfSpace := ⟨basePoint⟩
  Function.invFun klein (s.centerMass (fun x => toHyperboloid x 0) klein)

/-- The Klein coordinate of a centre. -/
theorem klein_centre {s : Finset UpperHalfSpace} (hs : s.Nonempty) :
    klein (centre s) = s.centerMass (fun x => toHyperboloid x 0) klein := by
  have h : s.centerMass (fun x => toHyperboloid x 0) klein ∈ ball (0 : E3) 1 :=
    (convex_ball 0 1).centerMass_mem (fun x _ => (toHyperboloid_zero_pos x).le)
      (Finset.sum_pos (fun x _ => toHyperboloid_zero_pos x) hs)
      fun x _ => by simpa using norm_klein_lt_one x
  have : Nonempty UpperHalfSpace := ⟨basePoint⟩
  exact Function.invFun_eq (exists_klein_eq (by simpa using h))

/-- The hyperboloid vector of a centre is a multiple of the sum. -/
theorem toHyperboloid_centre {s : Finset UpperHalfSpace} (hs : s.Nonempty) :
    ∃ r : ℝ, 0 < r ∧ toHyperboloid (centre s) = r • ∑ x ∈ s, toHyperboloid x := by
  have hS : 0 < ∑ x ∈ s, toHyperboloid x 0 :=
    Finset.sum_pos (fun x _ => toHyperboloid_zero_pos x) hs
  have hc := toHyperboloid_zero_pos (centre s)
  refine ⟨toHyperboloid (centre s) 0 / ∑ x ∈ s, toHyperboloid x 0, div_pos hc hS,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have key : ∀ j : Fin 3, klein (centre s) j = (∑ x ∈ s, toHyperboloid x 0)⁻¹ *
      ∑ x ∈ s, toHyperboloid x 0 * klein x j := fun j => by
    rw [klein_centre hs, Finset.centerMass, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp only [klein, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k0 k1 k2
  simp only [mul_div_cancel₀ _ (toHyperboloid_zero_pos _).ne'] at k0 k1 k2
  rw [div_eq_iff hc.ne'] at k0 k1 k2
  fin_cases i
  · exact (div_mul_cancel₀ _ hS.ne').symm
  · rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, k0]; ring
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, k1]; ring
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, k2]; ring

/-- Points with proportional hyperboloid vectors are equal. -/
theorem eq_of_toHyperboloid_eq_smul {a b : UpperHalfSpace} {r : ℝ} (hr : r ≠ 0)
    (h : toHyperboloid a = r • toHyperboloid b) : a = b := by
  refine klein_injective (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [klein, h, mul_div_mul_left _ _ hr]

/-- Isometries commute with centres. -/
theorem map_centre [DecidableEq UpperHalfSpace] (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {s : Finset UpperHalfSpace} (hs : s.Nonempty) :
    g (centre s) = centre (s.image g) := by
  obtain ⟨r, hr, h⟩ := toHyperboloid_centre hs
  obtain ⟨r', hr', h'⟩ := toHyperboloid_centre (hs.image g)
  refine eq_of_toHyperboloid_eq_smul (div_ne_zero hr.ne' hr'.ne') ?_
  rw [← lorentzMap_toHyperboloid, h, map_smul, map_sum, h', smul_smul, div_mul_cancel₀ _ hr'.ne',
    Finset.sum_image g.injective.injOn]
  simp [lorentzMap_toHyperboloid]

/-- The covectors tight at a centre of points of the body are those tight at all of them. -/
theorem active_klein_centre {s : Finset UpperHalfSpace} (hs : s.Nonempty)
    (hsA : ∀ x ∈ s, klein x ∈ body A) :
    active A (klein (centre s)) = {a ∈ A | ∀ x ∈ s, ⟪a, klein x⟫ = 1} := by
  have hS : 0 < ∑ x ∈ s, toHyperboloid x 0 :=
    Finset.sum_pos (fun x _ => toHyperboloid_zero_pos x) hs
  refine Set.ext fun a => and_congr_right fun ha => ?_
  rw [klein_centre hs, Finset.centerMass, real_inner_smul_right, inner_sum,
    inv_mul_eq_one₀ hS.ne', eq_comm]
  simp only [real_inner_smul_right]
  rw [Finset.sum_eq_sum_iff_of_le fun x hx =>
    mul_le_of_le_one_right (toHyperboloid_zero_pos x).le ((hsA x hx).2 a ha)]
  exact forall₂_congr fun x _ => mul_eq_left₀ (toHyperboloid_zero_pos x).ne'

/-- The centre of two points lies strictly between them. -/
theorem exists_klein_centre_pair [DecidableEq UpperHalfSpace] {v w : UpperHalfSpace} (hvw : v ≠ w) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ klein (centre {v, w}) = μ • klein v + (1 - μ) • klein w := by
  have h1 := toHyperboloid_zero_pos v
  have h2 := toHyperboloid_zero_pos w
  refine ⟨toHyperboloid v 0 / (toHyperboloid v 0 + toHyperboloid w 0), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · rw [klein_centre (Finset.insert_nonempty _ _), Finset.centerMass_pair (hne := hvw),
      one_sub_div (by positivity), add_sub_cancel_left]

/-- Some nonzero vector is orthogonal to a given one. -/
theorem exists_inner_eq_zero (a : E3) : ∃ y : E3, ⟪a, y⟫ = 0 ∧ y ≠ 0 := by
  obtain ⟨y, hy, hy0⟩ : ∃ y : E3, y ∈ (ℝ ∙ a)ᗮ ∧ y ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hb => ?_
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
    have h2 : Module.finrank ℝ (ℝ ∙ a) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({a} : Set E3)
    rw [hb, finrank_bot, finrank_euclideanSpace_fin] at h1
    omega
  exact ⟨y, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy, hy0⟩

/-- A covector is determined by its plane in the ball. -/
theorem eq_of_forall_klein {a b : E3} (ha : 1 < ‖a‖)
    (h : ∀ p : UpperHalfSpace, ⟪a, klein p⟫ = 1 → ⟪b, klein p⟫ = 1) : a = b := by
  set x₀ := (‖a‖ ^ 2)⁻¹ • a with hx₀
  have hx : ⟪a, x₀⟫ = 1 := by
    rw [hx₀, real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by positivity)]
  have hx1 : ‖x₀‖ < 1 := by
    rw [hx₀, norm_smul, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
    field_simp
    exact ha
  have hb : ∀ z, ‖z‖ < 1 → ⟪a, z⟫ = 1 → ⟪b, z⟫ = 1 := fun z hz hza => by
    obtain ⟨p, rfl⟩ := exists_klein_eq hz
    exact h p hza
  -- the part of `b` orthogonal to `a`
  set z := b - (⟪a, b⟫ / ‖a‖ ^ 2) • a with hz
  have hza : ⟪a, z⟫ = 0 := by
    rw [hz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity), sub_self]
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖x₀ + ε • z‖ < 1 := by
    have hlim : Filter.Tendsto (fun ε : ℝ => ‖x₀ + ε • z‖) (𝓝 0) (𝓝 ‖x₀‖) :=
      Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    exact (hpos.and ((hlim.eventually (eventually_lt_nhds hx1)).filter_mono
      nhdsWithin_le_nhds)).exists
  have h1 := hb _ hε1 (by rw [inner_add_right, hx, real_inner_smul_right, hza]; simp)
  rw [inner_add_right, hb x₀ hx1 hx, real_inner_smul_right, add_eq_left, mul_eq_zero] at h1
  have hzz : z = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
    have e : ⟪z, z⟫ = ⟪b - (⟪a, b⟫ / ‖a‖ ^ 2) • a, z⟫ := by rw [← hz]
    rw [e]
    rw [inner_sub_left, real_inner_smul_left, hza, mul_zero, sub_zero]
    exact h1.resolve_left hε.ne'
  have hab : b = (⟪a, b⟫ / ‖a‖ ^ 2) • a := sub_eq_zero.1 hzz
  have := hb x₀ hx1 hx
  rw [hab, real_inner_smul_left, hx, mul_one] at this
  rw [hab, this, one_smul]

end LowDimensionalTopology.Polyhedron
