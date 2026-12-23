/-
The degree of a map of the circle that extends to a square inside the disc.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleWinding

/-!
# Even degrees

## Main results

* `Circle.even_degree_of_sq`: a map of the circle that is the boundary value of a map of the disc
  with a continuous square root inside the disc has even degree.
-/

open Set Metric Topology unitInterval

namespace Circle

/-- A map of the disc whose boundary values have modulus one and which is a square inside the disc
has even degree on the boundary circle. -/
theorem even_degree_of_sq {f : closedBall (0 : ℂ) 1 → ℂ} (hf : Continuous f)
    {c : C(Circle, Circle)} (hc : ∀ u, f (toClosedBall u) = c u) {G : closedBall (0 : ℂ) 1 → ℂ}
    (hG : ContinuousOn G {z | ‖(z : ℂ)‖ < 1})
    (hGf : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → G z ^ 2 = f z) : Even (degree c) := by
  let P : I × Circle → closedBall (0 : ℂ) 1 := fun p => ⟨((p.1 : ℝ) : ℂ) * p.2, by
    rw [mem_closedBall_zero_iff, norm_mul, norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2⟩
  have hP : Continuous P := Continuous.subtype_mk (by fun_prop) _
  have hPn : ∀ p, ‖(P p : ℂ)‖ = p.1 := fun p => by
    show ‖((p.1 : ℝ) : ℂ) * p.2‖ = _
    rw [norm_mul, norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
  have hP1 : ∀ u, P (1, u) = toClosedBall u := fun u => Subtype.ext (by
    show (((1 : I) : ℝ) : ℂ) * u = u
    simp)
  have hev : ∀ᶠ s in 𝓝 (1 : I), ∀ u ∈ (univ : Set Circle), f (P (s, u)) ≠ 0 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    refine (hf.comp hP).continuousAt.eventually_ne ?_
    show f (P (1, u)) ≠ 0
    rw [hP1, hc]
    exact coe_ne_zero _
  obtain ⟨l, hl, hls⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, zero_lt_one⟩
  -- the loops between a smaller circle and the boundary circle avoid the origin
  have hl' : (l : ℝ) < 1 := hl
  let s : I → I := fun t => ⟨1 - t * ((1 - l) / 2), by
    constructor <;> nlinarith [t.2.1, t.2.2, l.2.1]⟩
  have hs : Continuous s := Continuous.subtype_mk (by fun_prop) _
  have hne : ∀ p : I × Circle, f (P (s p.1, p.2)) ≠ 0 := fun p =>
    hls ⟨show (l : ℝ) < 1 - p.1 * ((1 - l) / 2) by nlinarith [p.1.2.1, p.1.2.2], (s p.1).2.2⟩ p.2
      (mem_univ _)
  have hs1 : (s 1 : ℝ) < 1 := by
    show 1 - ((1 : I) : ℝ) * ((1 - l) / 2) < 1
    simp only [Icc.coe_one]
    linarith
  have hlt : ∀ u, ‖(P (s 1, u) : ℂ)‖ < 1 := fun u => by rw [hPn]; exact hs1
  have hG0 : ∀ u, G (P (s 1, u)) ≠ 0 := fun u h => hne (1, u) (by
    rw [← hGf _ (hlt u), h, zero_pow two_ne_zero])
  have hGc : Continuous fun u => G (P (s 1, u)) :=
    hG.comp_continuous (hP.comp (by fun_prop)) hlt
  let g : C(Circle, Circle) := ⟨fun u => direction _ (hG0 u), continuous_direction hGc hG0⟩
  have hh : c.Homotopic ⟨fun z => g z ^ (1 : ℤ) * g z ^ (1 : ℤ),
      ((continuous_zpow 1).comp g.continuous).mul ((continuous_zpow 1).comp g.continuous)⟩ := by
    refine ⟨{
      toFun := fun p => direction _ (hne p)
      continuous_toFun := continuous_direction (hf.comp (hP.comp (by fun_prop))) hne
      map_zero_left := fun u => Circle.ext ?_
      map_one_left := fun u => Circle.ext ?_ }⟩
    · have h0 : s 0 = 1 := Subtype.ext (by show 1 - ((0 : I) : ℝ) * _ = 1; simp)
      show f (P (s 0, u)) / ‖f (P (s 0, u))‖ = c u
      rw [h0, hP1, hc, norm_coe]
      simp
    · show f (P (s 1, u)) / ‖f (P (s 1, u))‖ = ((g u ^ (1 : ℤ) * g u ^ (1 : ℤ) : Circle) : ℂ)
      rw [← hGf _ (hlt u), zpow_one, coe_mul, norm_pow, Complex.ofReal_pow, sq, sq,
        mul_div_mul_comm]
      rfl
  rw [degree_eq_of_homotopic hh, degree_zpow_mul_zpow]
  exact ⟨degree g, by ring⟩

end Circle
