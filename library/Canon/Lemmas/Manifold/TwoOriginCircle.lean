import Canon.Lemmas.Manifold.TwoOriginLine
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A circle with non-closed image in a non-Hausdorff manifold

The product of the line with two origins and the line is a smooth manifold, short of the Hausdorff
axiom.  The unit circle of the plane, drawn in it through one of the two origins on each of its
two passages over them, is a smooth injective immersion of the circle whose image is not closed:
the other origin over each of the two passages is a limit of points of the circle and is not on
it.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace TwoOriginLine

/-- The number under a point of the line with two origins is a smooth function. -/
theorem contMDiff_coord :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ coord := by
  intro p
  obtain ⟨k, x, rfl⟩ := exists_copy_eq p
  exact (contMDiffOn_coord k).contMDiffAt
    ((isOpenEmbedding_copy k).isOpen_range.mem_nhds (mem_range_self x))

/-- The unit circle of the plane, drawn in the product of the line with two origins and the line
through the second origin. -/
def circle (t : ℝ) : TwoOriginLine × ℝ :=
  (copy true (EuclideanSpace.single 0 (Real.cos t)), Real.sin t)

/-- The circle is a smooth curve. -/
theorem contMDiff_circle :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) ∞ circle := by
  refine ContMDiff.prodMk ((contMDiff_copy true).comp (ContDiff.contMDiff ?_))
    Real.contDiff_sin.contMDiff
  rw [contDiff_euclidean]
  intro i
  simpa [Fin.eq_zero i] using Real.contDiff_cos

/-- The circle has period `2π`. -/
theorem periodic_circle : Function.Periodic circle (2 * Real.pi) := fun t => by
  simp [circle]

/-- Two parameters have the same point of the circle exactly when they differ by a multiple of
`2π`. -/
theorem circle_eq_iff {s t : ℝ} : circle s = circle t ↔ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : Real.cos s = Real.cos t := by
      have := congrArg (fun q => (coord q.1).ofLp 0) h
      simpa [circle] using this
    have h2 : Real.sin s = Real.sin t := congrArg Prod.snd h
    have h3 : Real.cos (s - t) = 1 := by
      rw [Real.cos_sub, h1, h2]
      nlinarith [Real.sin_sq_add_cos_sq t]
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h3
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, hm⟩
    have e : s = t + m * (2 * Real.pi) := by linarith
    rw [e]
    exact (periodic_circle.int_mul m) t

/-- The differential of the circle vanishes nowhere. -/
theorem mfderiv_circle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) circle t ≠ 0 := by
  intro h0
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) circle t :=
    contMDiff_circle.mdifferentiable (by simp) t
  -- the height of a point of the circle is the sine of its parameter
  have hsnd : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : TwoOriginLine × ℝ → ℝ) (circle t) := mdifferentiableAt_snd
  have h2 := mfderiv_comp t hsnd hc
  rw [h0, ContinuousLinearMap.comp_zero] at h2
  have e2 : (Prod.snd : TwoOriginLine × ℝ → ℝ) ∘ circle = Real.sin := rfl
  rw [e2, mfderiv_eq_fderiv] at h2
  have hcos : Real.cos t = 0 := by
    have h3 : deriv Real.sin t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, h2]
      rfl
    rwa [Real.deriv_sin] at h3
  -- the number under it is the cosine
  have hfst : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : TwoOriginLine × ℝ => (coord q.1).ofLp 0) (circle t) :=
    (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contMDiff.comp
      (contMDiff_coord.comp contMDiff_fst)).mdifferentiable (by simp)) _
  have h1 := mfderiv_comp t hfst hc
  rw [h0, ContinuousLinearMap.comp_zero] at h1
  have e1 : (fun q : TwoOriginLine × ℝ => (coord q.1).ofLp 0) ∘ circle = Real.cos :=
    funext fun s => by simp [circle]
  rw [e1, mfderiv_eq_fderiv] at h1
  have hsin : Real.sin t = 0 := by
    have h3 : deriv Real.cos t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, h1]
      rfl
    rw [Real.deriv_cos] at h3
    linarith
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The image of the circle is not closed: the first origin, at height `1`, is a limit of points of
the circle and is not on it. -/
theorem not_isClosed_range_circle : ¬ IsClosed (range circle) := by
  intro hcl
  have hmem : ((copy false 0, 1) : TwoOriginLine × ℝ) ∈ closure (range circle) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨V, W, hV, h0V, hW, h1W, hVW⟩ := mem_nhds_prod_iff'.1 hU
    -- the parameters near `π / 2`, short of it, give points of the circle in `V ×ˢ W`
    have hV' : IsOpen (copy false ⁻¹' V) := hV.preimage (continuous_copy false)
    have hc1 : Filter.Tendsto (fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (Real.cos t))
        (𝓝[≠] (Real.pi / 2)) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ => EuclideanSpace.single (0 : Fin 1) (Real.cos t) :=
        ((contMDiff_coord.comp contMDiff_fst).comp contMDiff_circle).continuous
      have h := tendsto_nhdsWithin_of_tendsto_nhds (s := {Real.pi / 2}ᶜ)
        (hcont.tendsto (Real.pi / 2))
      have e0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by simp
      rwa [Real.cos_pi_div_two, e0] at h
    have hc2 : Filter.Tendsto Real.sin (𝓝[≠] (Real.pi / 2)) (𝓝 1) := by
      have h := tendsto_nhdsWithin_of_tendsto_nhds (s := {Real.pi / 2}ᶜ)
        (Real.continuous_sin.tendsto (Real.pi / 2))
      rwa [Real.sin_pi_div_two] at h
    have hne : ∀ᶠ t in 𝓝[≠] (Real.pi / 2), Real.cos t ≠ 0 := by
      have hlt : ∀ᶠ t in 𝓝 (Real.pi / 2), t ∈ Ioo (0 : ℝ) Real.pi :=
        Ioo_mem_nhds Real.pi_div_two_pos (by linarith [Real.pi_pos])
      filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with t ht htne hcos
      have hmem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
        ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
      exact htne (Real.injOn_cos ⟨ht.1.le, ht.2.le⟩ hmem (by rw [hcos, Real.cos_pi_div_two]))
    obtain ⟨t, ht1, ht2, ht3⟩ := ((hc1.eventually (hV'.mem_nhds h0V)).and
      ((hc2.eventually (hW.mem_nhds h1W)).and hne)).exists
    refine ⟨circle t, hVW ⟨?_, ht2⟩, mem_range_self t⟩
    have e : copy true (EuclideanSpace.single (0 : Fin 1) (Real.cos t)) =
        copy false (EuclideanSpace.single (0 : Fin 1) (Real.cos t)) :=
      copy_eq_copy_iff.mpr ⟨rfl, Or.inr (by simpa using ht3)⟩
    change copy true (EuclideanSpace.single (0 : Fin 1) (Real.cos t)) ∈ V
    rw [e]
    exact ht1
  rw [hcl.closure_eq] at hmem
  obtain ⟨t, ht⟩ := hmem
  have h1 := congrArg Prod.fst ht
  have h2 := (copy_eq_copy_iff.mp h1).2
  have h3 : (EuclideanSpace.single (0 : Fin 1) (Real.cos t)) = 0 := (copy_eq_copy_iff.mp h1).1
  rw [h3] at h2
  simp at h2

/-- The product of the line with two origins and the line is not Hausdorff. -/
theorem not_t2Space_prod : ¬ T2Space (TwoOriginLine × ℝ) := fun _ =>
  not_t2Space (isEmbedding_prodMkLeft (0 : ℝ)).t2Space

end TwoOriginLine
