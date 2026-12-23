/-
Plane tangles that draw a cup.
-/
import Canon.Lemmas.PlaneTangle.Draws
import Canon.Lemmas.PlaneTangle.Tangents

/-!
# Plane tangles that draw a cup

## Main results

* `PlaneTangle.Draws.isCup`: they are cups.
-/

open Set Filter Topology ShadedPlanar HigherBord FurtherTheorems FurtherTheorems.FramedCurves
  Autonomous.WordCat FurtherNotions.PlanarIsotopy
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {M : FramedCurves 0 a b} {z : ℂ}

/-- The velocity of a plane curve. -/
theorem hasDerivAt_mk {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun t => (⟨f t, g t⟩ : ℂ)) ⟨f', g'⟩ t :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hf.prodMk hg)

/-- The velocity of a moved function. -/
theorem hasDerivAt_add {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (y : ℝ) :
    HasDerivAt (fun t => g (y + t)) (deriv g y) 0 :=
  HasDerivAt.comp_const_add y 0 (by
    rw [add_zero]
    exact (hg.differentiable (by simp) y).hasDerivAt)

/-- At a regular point the tangle is not horizontal. -/
theorem exists_tangent_of_isRegularAt (hz : z ∈ pic M) (h : IsRegularAt (pic M) z) :
    ∃ v : ℂ, v.im = 1 ∧ flat v ∈ tangentSpace M.carrier (point z) := by
  obtain ⟨g, hg, h⟩ := h
  have h1 := hasDerivAt_mk (hasDerivAt_add hg z.im) ((hasDerivAt_id (0 : ℝ)).const_add z.im)
  have h2 : (⟨g (z.im + 0), z.im + 0⟩ : ℂ) = z :=
    Complex.ext (by simp [h.self_of_nhds.1 hz]) (by simp)
  have h3 : Tendsto (fun t => (⟨g (z.im + t), z.im + t⟩ : ℂ)) (𝓝 0) (𝓝 z) := by
    have h4 := h1.continuousAt.tendsto
    simp only [id] at h4
    rwa [h2] at h4
  exact ⟨_, rfl, mem_tangentSpace_of_curve h1 h2 ((h3.eventually h).mono fun t ht => ht.2 rfl)⟩

/-- At a minimum the tangle is horizontal. -/
theorem im_eq_zero_of_isMinAt (hz : z ∈ pic M) (h : IsMinAt (pic M) z) {v : ℂ}
    (hv : flat v ∈ tangentSpace M.carrier (point z)) : v.im = 0 := by
  obtain ⟨g, hg, h0, -, h⟩ := h
  have h1 := hasDerivAt_mk ((hasDerivAt_id (0 : ℝ)).const_add z.re) (hasDerivAt_add hg z.re)
  have h2 : (⟨z.re + 0, g (z.re + 0)⟩ : ℂ) = z :=
    Complex.ext (by simp) (by simp [h.self_of_nhds.1 hz])
  have h3 : Tendsto (fun t => (⟨z.re + t, g (z.re + t)⟩ : ℂ)) (𝓝 0) (𝓝 z) := by
    have h4 := h1.continuousAt.tendsto
    simp only [id] at h4
    rwa [h2] at h4
  have h4 := inner_nor_of_mem_tangentSpace hz
    (mem_tangentSpace_of_curve h1 h2 ((h3.eventually h).mono fun t ht => ht.2 rfl))
  have h5 := inner_nor_of_mem_tangentSpace hz hv
  have h6 : ∀ v : ℂ, ⟪nor M z, v⟫ = (nor M z).re * v.re + (nor M z).im * v.im := fun v => by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h6, h0, mul_one, mul_zero, add_zero] at h4
  rw [h6, h4, zero_mul, zero_add] at h5
  exact (mul_eq_zero.1 h5).resolve_left fun h7 => nor_ne_zero hz (Complex.ext h4 h7)

/-- **A plane tangle that draws a cup is a cup.** -/
theorem Draws.isCup {x : Bool} {M : FramedCurves 0 [] b} (h : Draws M [⟨[], .cup x, []⟩]) :
    M.IsCup := by
  obtain ⟨X, v, A, B, hS⟩ := h.isDrawing
  obtain ⟨e, -, he, hr⟩ := hS.events
  obtain ⟨z, rfl, hz, -, hmin⟩ : ∃ z, e = [z] ∧ IsEvent X v (pic M) (.min 0) z := by
    rw [List.map_singleton, List.forall₂_cons_left_iff] at he
    obtain ⟨z, e', h1, h2, rfl⟩ := he
    rw [List.forall₂_nil_left_iff] at h2
    exact ⟨z, by rw [h2], h1⟩
  refine ⟨rfl, nofun, fun _ _ => nofun, point z, ⟨hz, fun v hv => ?_⟩, fun y hy => ?_⟩
  · rw [← flat_symm_im]
    exact im_eq_zero_of_isMinAt hz hmin (by rwa [flat.apply_symm_apply])
  · have hy' : spot y ∈ pic M := by simpa [pic] using hy.1
    rcases hr _ hy' with h1 | h1
    · rw [← List.mem_singleton.1 h1, point_spot]
    · obtain ⟨v, hv, h2⟩ := exists_tangent_of_isRegularAt hy' h1
      rw [point_spot] at h2
      have h3 := hy.2 _ h2
      rw [flat_height, hv] at h3
      exact absurd h3 one_ne_zero

end PlaneTangle
