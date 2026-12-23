import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# Injective self-maps and small connected subsets of the circle

Cut at a point it misses, a set of the circle is read in the line by the argument. So a connected
set with empty interior is a single point, and an injective continuous map of the circle to itself
is surjective.

## Main results

* `Port.subsingleton_circle_of_interior_eq_empty`
* `Port.surjective_of_injective_circle`
-/

noncomputable section

open Set Function Topology
open scoped Real

namespace Port

/-- The argument after turning `p` to `-1`. -/
private def cutArg (p z : Circle) : ℝ := Complex.arg ((z * p⁻¹ * -1 : Circle) : ℂ)

/-- The cut argument recovers the point. -/
private theorem exp_cutArg (p z : Circle) : Circle.exp (cutArg p z) * -1 * p = z := by
  rw [cutArg, Circle.exp_arg, mul_assoc _ (-1 : Circle) (-1)]
  simp

/-- The cut argument is continuous away from the cut. -/
private theorem continuousAt_cutArg {p z : Circle} (h : z ≠ p) : ContinuousAt (cutArg p) z := by
  have h1 : ((z * p⁻¹ * -1 : Circle) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h2 => h ?_, Circle.coe_ne_zero _⟩
    have h3 : Circle.exp (cutArg p z) = Circle.exp π := congrArg Circle.exp h2
    rw [show Circle.exp π = -1 from Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])]
      at h3
    conv_lhs => rw [← exp_cutArg p z, h3]
    simp
  exact (Complex.continuousAt_arg h1).comp
    (f := fun z : Circle => ((z * p⁻¹ * -1 : Circle) : ℂ)) (by fun_prop)

/-- A connected subset of the circle with empty interior has at most one point. -/
theorem subsingleton_circle_of_interior_eq_empty {s : Set Circle} (hs : IsPreconnected s)
    (h : interior s = ∅) : s.Subsingleton := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ s := by
    by_contra hall
    push Not at hall
    rw [eq_univ_of_forall hall, interior_univ] at h
    exact univ_nonempty.ne_empty h
  intro x hx y hy
  by_contra hxy
  have hne : ∀ a b, a ∈ s → b ∈ s → cutArg p a = cutArg p b → a = b := fun a b _ _ hab => by
    rw [← exp_cutArg p a, hab, exp_cutArg]
  wlog hlt : cutArg p x < cutArg p y generalizing x y
  · exact this hy hx (Ne.symm hxy)
      ((not_lt.1 hlt).lt_of_ne fun e => hxy (hne _ _ hx hy e.symm))
  have hI : Icc (cutArg p x) (cutArg p y) ⊆ cutArg p '' s :=
    (hs.image _ fun z hz =>
      (continuousAt_cutArg (p := p) fun hzp => hp (hzp ▸ hz)).continuousWithinAt).Icc_subset
        (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  let φ : ℝ → Circle := fun a => Circle.exp a * -1 * p
  have hφ : IsOpenMap φ := ((Homeomorph.mulRight p).isOpenMap.comp
    (Homeomorph.mulRight (-1 : Circle)).isOpenMap).comp isLocalHomeomorph_circleExp.isOpenMap
  have hsub : φ '' Ioo (cutArg p x) (cutArg p y) ⊆ s := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hI (Ioo_subset_Icc_self ha)
    show φ (cutArg p z) ∈ s
    simpa only [φ, exp_cutArg] using hz
  have := interior_maximal hsub (hφ _ isOpen_Ioo)
  rw [h, subset_empty_iff, image_eq_empty] at this
  exact (nonempty_Ioo.2 hlt).ne_empty this

/-- An injective continuous map of the circle to itself is surjective. -/
theorem surjective_of_injective_circle {h : Circle → Circle} (hc : Continuous h)
    (hi : Injective h) : Surjective h := by
  intro p
  by_contra hp
  push Not at hp
  let a : Circle → ℝ := fun z => cutArg p (h z)
  have ha : Continuous a := continuous_iff_continuousAt.2 fun z =>
    (continuousAt_cutArg (hp z)).comp hc.continuousAt
  let k : Circle → ℝ := fun z => a z - a (z * -1)
  have hk : Continuous k := ha.sub (ha.comp (continuous_mul_const _))
  have hk1 : k (1 * -1) = -k 1 := by
    show a (1 * -1) - a (1 * -1 * -1) = -(a 1 - a (1 * -1))
    simp
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ range k := by
    rcases le_total (k 1) 0 with hle | hle
    · exact intermediate_value_univ 1 (1 * -1) hk ⟨hle, by linarith⟩
    · exact intermediate_value_univ (1 * -1) 1 hk ⟨by linarith, hle⟩
  have h2 : h z = h (z * -1) := by
    rw [← exp_cutArg p (h z), ← exp_cutArg p (h (z * -1)), show cutArg p (h z) =
      cutArg p (h (z * -1)) from sub_eq_zero.1 hz]
  have h3 : (z : ℂ) = ((z * -1 : Circle) : ℂ) := congrArg _ (hi h2)
  simp [CharZero.eq_neg_self_iff] at h3

end Port

end
