/-
Involutions of the circle with fixed points, and proper arcs of the circle.
-/
import Canon.Lemmas.Topology.CircleMissesPoint
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Reflections and arcs of the circle

A continuous involution of the circle which fixes a point, but not all points, fixes exactly two
points, as a reflection does.  A compact connected space that is mapped into the circle by an
injective continuous map which misses a point is an arc: it is mapped injectively into the line, and
it is contractible.

## Main results

* `Circle.exists_fixed_pair`: involutions of the circle with a fixed point.
* `Circle.exists_injective_real`, `Circle.contractibleSpace_of_injective`: proper arcs of the
  circle.
-/

open Set Function
open scoped ComplexConjugate

namespace Circle

/-- A continuous involution of the circle which fixes a point, but not all points, fixes exactly
one other point. -/
theorem exists_fixed_pair {σ : Circle → Circle} (hσ : Continuous σ) (h2 : Involutive σ)
    {a b : Circle} (ha : σ a = a) (hb : σ b ≠ b) :
    ∃ c, c ≠ a ∧ ∀ z, σ z = z ↔ z = a ∨ z = c := by
  -- the circle without the point `a` is a line
  have hd : ∀ x : ℝ, (x : ℂ) - Complex.I ≠ 0 := fun x h => by
    simpa using congrArg Complex.im h
  let e : ℝ → Circle := fun x => a * ⟨(x + Complex.I) / (x - Complex.I), by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (hd x)), ← Complex.norm_conj]
    simp [sub_eq_add_neg]⟩
  have hec : Continuous e := by
    refine continuous_const.mul (Continuous.subtype_mk ?_ _)
    exact (Complex.continuous_ofReal.add continuous_const).div
      (Complex.continuous_ofReal.sub continuous_const) hd
  let d : Circle → ℝ := fun z => (Complex.I * ((z / a : Circle) + 1) / ((z / a : Circle) - 1)).re
  have hz1 : ∀ z : Circle, z ≠ a → ((z / a : Circle) : ℂ) - 1 ≠ 0 := fun z hz h => by
    refine hz (div_eq_one.1 (Circle.ext ?_))
    rw [sub_eq_zero.1 h, Circle.coe_one]
  have hde : ∀ x, d (e x) = x := fun x => by
    have h1 : ((e x / a : Circle) : ℂ) = (x + Complex.I) / (x - Complex.I) := by
      rw [show e x / a = _ from mul_div_cancel_left a _]
    have h3 : Complex.I * ((x + Complex.I) / (x - Complex.I) + 1) /
        ((x + Complex.I) / (x - Complex.I) - 1) = x := by
      have h4 := hd x
      have h5 : (x + Complex.I) / (x - Complex.I) - 1 = 2 * Complex.I / (x - Complex.I) := by
        field_simp
        ring
      rw [h5]
      field_simp
      ring
    simp only [d, h1, h3, Complex.ofReal_re]
  have hea : ∀ x, e x ≠ a := fun x h => by
    have h1 := mul_eq_left.1 h
    have h3 := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [Circle.coe_one, div_eq_one_iff_eq (hd x)] at h3
    have h4 := congrArg Complex.im h3
    norm_num at h4
  have hed : ∀ z, z ≠ a → e (d z) = z := fun z hz => by
    set w : ℂ := ((z / a : Circle) : ℂ) with hw
    have hw1 : w - 1 ≠ 0 := hz1 z hz
    have hww : w * conj w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, Circle.norm_coe]
      norm_num
    have h3 : ((d z : ℝ) : ℂ) = Complex.I * (w + 1) / (w - 1) := by
      refine (Complex.conj_eq_iff_re.1 ?_)
      have h4 : conj w - 1 ≠ 0 := by
        rw [← map_one conj, ← map_sub]
        exact (map_ne_zero conj).2 hw1
      rw [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_I, div_eq_div_iff h4 hw1]
      linear_combination (-2 * Complex.I) * hww
    have h5 : (((d z : ℝ) : ℂ) + Complex.I) / ((d z : ℝ) - Complex.I) = w := by
      rw [div_eq_iff (hd _), h3]
      field_simp
      ring
    have h6 : e (d z) = a * (z / a) := congrArg (a * ·) (Circle.ext h5)
    rw [h6, mul_div_cancel]
  -- the involution of the line
  have hσa : ∀ z, z ≠ a → σ z ≠ a := fun z hz h => hz (h2.injective (h.trans ha.symm))
  set s : ℝ → ℝ := fun x => d (σ (e x)) with hs
  have hes : ∀ x, e (s x) = σ (e x) := fun x => hed _ (hσa _ (hea x))
  have hss : ∀ x, s (s x) = x := fun x => by
    rw [hs]
    simp only
    rw [show e (d (σ (e x))) = σ (e x) from hes x, h2 (e x), hde]
  have hsc : Continuous s := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h1 : Continuous fun x => ((σ (e x) / a : Circle) : ℂ) :=
      continuous_subtype_val.comp ((hσ.comp hec).div_const a)
    exact Complex.continuous_re.continuousAt.comp
      ((continuous_const.mul (h1.add continuous_const)).continuousAt.div
        (h1.sub continuous_const).continuousAt (hz1 _ (hσa _ (hea x))))
  have hfix : ∀ x, s x = x ↔ σ (e x) = e x := fun x => by
    rw [← hes]
    exact ⟨fun h => by rw [h], fun h => by rw [← hde (s x), h, hde]⟩
  have hba : b ≠ a := fun h => hb (h ▸ ha)
  have hanti : StrictAnti s := by
    refine (hsc.strictMono_of_inj (LeftInverse.injective hss)).resolve_left fun h => hb ?_
    have h1 : ∀ x, s x = x := fun x => by
      rcases lt_trichotomy (s x) x with h3 | h3 | h3
      · exact absurd ((h h3).trans h3) (by rw [hss]; exact lt_irrefl x)
      · exact h3
      · exact absurd (h3.trans (h h3)) (by rw [hss]; exact lt_irrefl x)
    have h3 := (hfix _).1 (h1 (d b))
    rwa [hed b hba] at h3
  obtain ⟨x, hx⟩ : ∃ x, s x = x := by
    have h1 : Continuous fun x => s x - x := hsc.sub continuous_id
    obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range fun x => s x - x := by
      refine mem_range_of_exists_le_of_exists_ge h1 ?_ ?_
      · exact ⟨max 0 (s 0), by
          have := hanti.antitone (le_max_left 0 (s 0))
          linarith [le_max_right 0 (s 0)]⟩
      · exact ⟨min 0 (s 0), by
          have := hanti.antitone (min_le_left 0 (s 0))
          linarith [min_le_right 0 (s 0)]⟩
    exact ⟨x, sub_eq_zero.1 hx⟩
  refine ⟨e x, hea x, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun hza => ?_
    have h1 : s (d z) = d z := (hfix _).2 (by rwa [hed z hza])
    rw [← hed z hza]
    congr 1
    rcases lt_trichotomy (d z) x with h | h | h
    · have := hanti h
      rw [hx, h1] at this
      exact absurd h this.not_gt
    · exact h
    · have := hanti h
      rw [hx, h1] at this
      exact absurd h this.not_gt
  · rintro (rfl | rfl)
    · exact ha
    · exact (hfix x).1 hx

/-- A space with an injective map into the circle that misses a point has an injective map into the
line. -/
theorem exists_injective_real {X : Type*} [TopologicalSpace X] {γ : C(X, Circle)}
    (hγ : Injective γ) {a : Circle} (h : ∀ x, γ x ≠ a) : ∃ θ : C(X, ℝ), Injective θ := by
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_forall_ne γ a h
  exact ⟨θ, fun x y e => hγ (by rw [hθ, hθ, e])⟩

/-- A compact connected space with an injective map into the line is contractible. -/
theorem contractibleSpace_of_injective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] {θ : C(X, ℝ)} (hθ : Injective θ) : ContractibleSpace X := by
  have hc : Convex ℝ (range θ) := (isPreconnected_range θ.continuous).ordConnected.convex
  have := hc.contractibleSpace (range_nonempty θ)
  exact (θ.continuous.isClosedEmbedding hθ).toHomeomorph.contractibleSpace

end Circle
