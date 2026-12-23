/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BallStandard
import Canon.Lemmas.Skein.Kauffman.StandardCrossing
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink

/-!
# Tilting a link which crosses in standard position

A link of `ℝ³` whose vertical projection is not regular is made regular by a small shear along a
horizontal vector (`Knot.RegularProjection.dense_regular_directions`).  Here the shear is cut off
near the origin: the *tilt* is the shear outside the ball of radius `2` and the identity on the
ball of radius `3/2`, so that it fixes the standard pictures of a crossing pointwise.  If the
link runs, inside the ball of radius `2`, along the cores of the two bands of the standard
crossing, and nothing else projects into the square of half-side `19/10`, then the projection of
the tilted link is regular: its multiple points are those of the regular shear and the crossing
at the origin.

## Main definitions and results

* `Skein.KauffmanSphere.tilt`: the tilt along a horizontal vector.
* `Skein.KauffmanSphere.exists_isSlide_tilt`: tilts along short vectors are slides.
* `Skein.KauffmanSphere.tilt_of_mem_crossingTangle`: the tilt fixes the standard crossing.
* `Skein.KauffmanSphere.exists_shear_regular`: arbitrarily small shears make the vertical
  projection of a link regular.
* `Skein.KauffmanSphere.exists_isProjectionOf_tilt`: the projection of the tilted link is a
  plane diagram.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology NNReal

open Diagram Knot.RegularProjection Skein.BallStandard

noncomputable section

namespace Skein

namespace KauffmanSphere

/-! ### The tilt -/

/-- The cut-off of the tilt: a bump function equal to `1` on the ball of radius `3/2` and to `0`
outside the ball of radius `2`. -/
def tiltBump : ContDiffBump (0 : E3) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

/-- The tilt of `ℝ³` along the horizontal vector `w`: the shear `p ↦ p - p₂ • w` outside the
ball of radius `2`, cut off to the identity on the ball of radius `3/2`. -/
def tilt (w x : E3) : E3 :=
  x - ((1 - tiltBump x) * x 2) • w

theorem tilt_apply (w x : E3) (k : Fin 3) :
    tilt w x k = x k - (1 - tiltBump x) * x 2 * w k := by
  simp [tilt]

/-- The tilt fixes the points of height zero. -/
theorem tilt_of_apply_two_eq_zero (w : E3) {x : E3} (h : x 2 = 0) : tilt w x = x := by
  simp [tilt, h]

/-- The tilt fixes the ball of radius `3/2`. -/
theorem tilt_of_norm_le (w : E3) {x : E3} (h : ‖x‖ ≤ 3 / 2) : tilt w x = x := by
  have h1 : tiltBump x = 1 :=
    tiltBump.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact h)
  simp [tilt, h1]

/-- Outside the ball of radius `2` the tilt is the shear. -/
theorem tilt_of_le_norm (w : E3) {x : E3} (h : 2 ≤ ‖x‖) : tilt w x = shear w 1 x := by
  have h1 : tiltBump x = 0 :=
    tiltBump.zero_of_le_dist (by rw [dist_zero_right]; exact h)
  simp [tilt, h1, shear_apply]

/-- The tilt along a horizontal vector preserves the height. -/
theorem tilt_apply_two {w : E3} (hw : w 2 = 0) (x : E3) : tilt w x 2 = x 2 := by
  rw [tilt_apply, hw, mul_zero, sub_zero]

/-- The tilt moves a coordinate by at most the height times the coordinate of the vector. -/
theorem abs_tilt_apply_sub_le (w x : E3) (k : Fin 3) : |tilt w x k - x k| ≤ |x 2| * |w k| := by
  rw [tilt_apply]
  have h0 : 0 ≤ 1 - tiltBump x := sub_nonneg.2 tiltBump.le_one
  have h1 : 1 - tiltBump x ≤ 1 := sub_le_self _ tiltBump.nonneg
  have e : x k - (1 - tiltBump x) * x 2 * w k - x k = -((1 - tiltBump x) * (x 2 * w k)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg h0, abs_mul]
  have := mul_nonneg (abs_nonneg (x 2)) (abs_nonneg (w k))
  nlinarith

/-- The tilts along short vectors are slides. -/
theorem exists_isSlide_tilt : ∃ C : ℝ, 0 < C ∧ ∀ w : E3, ‖w‖ ≤ C → IsSlide (tilt w) := by
  have hχ : ContDiff ℝ ∞ (tiltBump : E3 → ℝ) := tiltBump.contDiff (n := ⊤)
  have hc2 : ContDiff ℝ ∞ fun x : E3 => x 2 := (coord 2).contDiff
  set h : E3 → ℝ := fun x => tiltBump x * x 2 with hh
  have hh' : ContDiff ℝ ∞ h := hχ.mul hc2
  have hsupp : HasCompactSupport h := tiltBump.hasCompactSupport.mul_right
  obtain ⟨C', hC'⟩ := (hh'.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have hcoord : ‖coord 2‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul, coord_apply, Real.norm_eq_abs]
      exact abs_coord_le_norm x 2
  refine ⟨1 / (2 * (1 + C')), by positivity, fun w hw => ?_⟩
  set g : E3 → E3 := fun x => -(((1 - tiltBump x) * x 2) • w) with hg
  have hf : ∀ x, HasFDerivAt (fun x : E3 => (1 - tiltBump x) * x 2) (coord 2 - fderiv ℝ h x) x := by
    intro x
    have h1 : HasFDerivAt (fun x : E3 => x 2) (coord 2) x := (coord 2).hasFDerivAt
    have h2 : HasFDerivAt h (fderiv ℝ h x) x := (hh'.differentiable (by simp) x).hasFDerivAt
    have h3 := h1.sub h2
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    show (1 - tiltBump y) * y 2 = y 2 - tiltBump y * y 2
    ring
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun x : E3 => (1 - tiltBump x) * x 2 :=
      (contDiff_const.sub hχ).mul hc2
    exact (h1.smul contDiff_const).neg
  have hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2 := by
    intro x
    have h1 : HasFDerivAt g (-((coord 2 - fderiv ℝ h x).smulRight w)) x :=
      ((hf x).smul_const w).neg
    rw [h1.fderiv, norm_neg, ContinuousLinearMap.norm_smulRight_apply]
    have h2 : ‖coord 2 - fderiv ℝ h x‖ ≤ 1 + C' :=
      (norm_sub_le _ _).trans (add_le_add hcoord (hC' x))
    calc ‖coord 2 - fderiv ℝ h x‖ * ‖w‖ ≤ (1 + C') * (1 / (2 * (1 + C'))) :=
          mul_le_mul h2 hw (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp
  have hs := (isSlide_id_add hgs hg').1
  have e : (fun x => x + g x) = tilt w := by
    funext x
    simp [tilt, hg, sub_eq_add_neg]
  rw [e] at hs
  exact hs

/-! ### Regular shears -/

/-- **Small regular shears.**  For every link of `ℝ³` there are arbitrarily short horizontal
vectors `w` such that the vertical projection of the link sheared along `w` is regular: an
immersion, with only transversal double points and without triple points. -/
theorem exists_shear_regular {n : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : E3, w 2 = 0 ∧ |w 0| < δ ∧ |w 1| < δ ∧
      (∀ i t, vertProj (shear w 1 (deriv (L i) t)) ≠ 0) ∧
      (∀ i j s t, vertProj (shear w 1 (L i s)) = vertProj (shear w 1 (L j t)) →
        ¬ SameParam i j s t →
        LinearIndependent ℝ
          ![vertProj (shear w 1 (deriv (L i) s)), vertProj (shear w 1 (deriv (L j) t))]) ∧
      ∀ i j k s t u, vertProj (shear w 1 (L i s)) = vertProj (shear w 1 (L j t)) →
        vertProj (shear w 1 (L j t)) = vertProj (shear w 1 (L k u)) →
        SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  have hγ : ∀ i, ContDiff ℝ 2 (L i) := fun i => (L.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)
  have hopen : IsOpen ({v : E3 | 0 < v 2} ∩ ({v : E3 | |v 0| < δ * v 2} ∩
      {v : E3 | |v 1| < δ * v 2})) :=
    (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have hne : ({v : E3 | 0 < v 2} ∩ ({v : E3 | |v 0| < δ * v 2} ∩
      {v : E3 | |v 1| < δ * v 2})).Nonempty :=
    ⟨EuclideanSpace.single 2 1, by simp, by simpa using hδ, by simpa using hδ⟩
  obtain ⟨v, ⟨hv2, hv0, hv1'⟩, hv1, hvtr, hv3⟩ :=
    (dense_regular_directions hγ).inter_open_nonempty _ hopen hne
  have hv2 : 0 < v 2 := hv2
  have hv0 : |v 0| < δ * v 2 := hv0
  have hv1' : |v 1| < δ * v 2 := hv1'
  have hv : v 2 ≠ 0 := hv2.ne'
  set w : E3 := !₂[v 0 / v 2, v 1 / v 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  have hzero : ∀ p : E3, vertProj (shear w 1 p) = 0 → p = (p 2 / v 2) • v := by
    intro p hp
    have h := sub_eq_smul_of_vertProj_shear_eq hv (p := p) (q := 0) (by
      rw [← hw, hp, map_zero]
      ext k
      fin_cases k <;> simp [vertProj])
    simpa using h
  have hdist : ∀ i j s t, ¬ SameParam i j s t → L i s ≠ L j t := by
    intro i j s t hsp h
    exact hsp (L.injective h)
  have hpair : ∀ i j s t, vertProj (shear w 1 (L i s)) = vertProj (shear w 1 (L j t)) →
      ¬ SameParam i j s t → ∃ r : ℝ, r ≠ 0 ∧ L i s - L j t = r • v := by
    intro i j s t h hsp
    have h1 := sub_eq_smul_of_vertProj_shear_eq hv h
    refine ⟨_, ?_, h1⟩
    intro h0
    rw [h0, zero_smul, sub_eq_zero] at h1
    exact hdist i j s t hsp h1
  refine ⟨w, hw2, ?_, ?_, ?_, ?_, ?_⟩
  · have e : w 0 = v 0 / v 2 := by simp [hw]
    rw [e, abs_div, abs_of_pos hv2, div_lt_iff₀ hv2]
    exact hv0
  · have e : w 1 = v 1 / v 2 := by simp [hw]
    rw [e, abs_div, abs_of_pos hv2, div_lt_iff₀ hv2]
    exact hv1'
  · intro i t h0
    have h1 := hzero _ h0
    exact hv1 i t (L.deriv_ne_zero i t) (Submodule.mem_span_singleton.2 ⟨_, h1.symm⟩)
  · intro i j s t h hsp
    obtain ⟨r, hr, hrv⟩ := hpair i j s t h hsp
    have hli := hvtr i j s t r hr hrv
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : vertProj (shear w 1 (a • deriv (L i) s + b • deriv (L j) t)) = 0 := by
      rw [map_add, map_smul, map_smul]
      rw [← hab]
      ext k
      fin_cases k <;> simp [vertProj]
    have h2 := hzero _ h1
    rw [Fintype.linearIndependent_iff] at hli
    have h3 := hli ![a, b, -((a • deriv (L i) s + b • deriv (L j) t) 2 / v 2)] (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
      rw [← h2]
      abel)
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  · intro i j k s t u h h'
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨a, ha, hav⟩ := hpair i j s t h h1
    obtain ⟨b, hb, hbv⟩ := hpair j k t u h' h2
    have hab : a + b ≠ 0 := by
      intro h0
      have h4 : L i s - L k u = (a + b) • v := by
        rw [add_smul, ← hav, ← hbv]
        abel
      rw [h0, zero_smul, sub_eq_zero] at h4
      exact hdist i k s u h3 h4
    exact hv3 i j k s t u a b ha hb hab hav hbv

/-! ### The standard arcs under the tilt -/

/-- The tilt fixes the points at distance at most `3/2` from the origin, in coordinates. -/
theorem tilt_of_sq_le (w : E3) {x : E3} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 9 / 4) :
    tilt w x = x := by
  refine tilt_of_norm_le w ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

/-- The tilt fixes the standard crossing pointwise. -/
theorem tilt_of_mem_crossingTangle (w : E3) {x : E3} (hx : x ∈ crossingTangle) :
    tilt w x = x := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt 1 (x 0 * x 0) with h | h
    · exact tilt_of_apply_two_eq_zero w (by rw [h2, hill_eq_zero h])
    · refine tilt_of_sq_le w ?_
      have ha := abs_le.1 h1
      have hb := hill_nonneg (x 0)
      have hc := hill_le_one (x 0)
      rw [h2]
      nlinarith
  · rcases le_or_gt 1 (x 1 * x 1) with h | h
    · exact tilt_of_apply_two_eq_zero w (by rw [h2, hill_eq_zero h, neg_zero])
    · refine tilt_of_sq_le w ?_
      have ha := abs_le.1 h1
      have hb := hill_nonneg (x 1)
      have hc := hill_le_one (x 1)
      rw [h2]
      nlinarith

/-- The tilt fixes the crossing with the other strand on top pointwise. -/
theorem tilt_of_mem_oppositeCrossingTangle (w : E3) {x : E3}
    (hx : x ∈ oppositeCrossingTangle) : tilt w x = x := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_or_gt 1 (x 0 * x 0) with h | h
    · exact tilt_of_apply_two_eq_zero w (by rw [h2, hill_eq_zero h, neg_zero])
    · refine tilt_of_sq_le w ?_
      have ha := abs_le.1 h1
      have hb := hill_nonneg (x 0)
      have hc := hill_le_one (x 0)
      rw [h2]
      nlinarith
  · rcases le_or_gt 1 (x 1 * x 1) with h | h
    · exact tilt_of_apply_two_eq_zero w (by rw [h2, hill_eq_zero h])
    · refine tilt_of_sq_le w ?_
      have ha := abs_le.1 h1
      have hb := hill_nonneg (x 1)
      have hc := hill_le_one (x 1)
      rw [h2]
      nlinarith

theorem overStrip_mem_crossingTangle {t s : ℝ} (hs : |s| ≤ 1) :
    overStrip (t, s) ∈ crossingTangle := by
  refine Or.inl ⟨?_, ?_⟩
  · rw [overStrip_apply_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    show |s| / 4 ≤ 1 / 4
    linarith
  · rw [overStrip_apply_two, overStrip_apply_zero]

theorem underStrip_mem_crossingTangle {t s : ℝ} (hs : |s| ≤ 1) :
    underStrip (t, s) ∈ crossingTangle := by
  refine Or.inr ⟨?_, ?_⟩
  · rw [underStrip_apply_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    show |s| / 4 ≤ 1 / 4
    linarith
  · rw [underStrip_apply_two, underStrip_apply_one]

theorem norm_sq_overStrip (t : ℝ) : ‖overStrip (t, 0)‖ ^ 2 = t ^ 2 + hill t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [overStrip]

theorem norm_sq_underStrip (t : ℝ) : ‖underStrip (t, 0)‖ ^ 2 = t ^ 2 + hill t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [underStrip]

theorem vertProj_overStrip (t : ℝ) :
    vertProj (overStrip (t, 0)) = t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext k
  fin_cases k <;> simp [vertProj, overStrip]

theorem vertProj_underStrip (t : ℝ) :
    vertProj (underStrip (t, 0)) = t • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext k
  fin_cases k <;> simp [vertProj, underStrip]

theorem vertProj_eq_iff {p q : E3} : vertProj p = vertProj q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simpa [vertProj] using And.intro h0 h1
  · rintro ⟨h0, h1⟩
    simp [vertProj, h0, h1]

/-! ### The projection of a tilted link -/

/-- **The projection of a tilted link is regular.**  Let `K` be a link of `ℝ³` which, inside the
ball of radius `2`, runs along the cores of the two bands of the standard crossing, and whose
tilted image `K'` projects outside the open square of half-side `19/10` from the points at
distance at least `19/10` from the origin.  If the shear along `w` makes the vertical projection
of `K` regular, then the vertical projection of `K'` is a plane diagram. -/
theorem exists_isProjectionOf_tilt {n : ℕ} (K K' : Knot.Link 𝓘(ℝ, E3) E3 n) {w : E3}
    (hK' : ∀ i θ, K' i θ = tilt w (K i θ))
    (h1 : ∀ i t, vertProj (shear w 1 (deriv (K i) t)) ≠ 0)
    (h2 : ∀ i j s t, vertProj (shear w 1 (K i s)) = vertProj (shear w 1 (K j t)) →
      ¬ SameParam i j s t →
      LinearIndependent ℝ
        ![vertProj (shear w 1 (deriv (K i) s)), vertProj (shear w 1 (deriv (K j) t))])
    (h3 : ∀ i j k s t u, vertProj (shear w 1 (K i s)) = vertProj (shear w 1 (K j t)) →
      vertProj (shear w 1 (K j t)) = vertProj (shear w 1 (K k u)) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    (hin : ∀ i θ, ‖K i θ‖ < 2 → ∃ a β : ℝ, a ≠ 0 ∧
      ((∀ᶠ θ' in 𝓝 θ, K i θ' = overStrip (a * θ' + β, 0)) ∨
        ∀ᶠ θ' in 𝓝 θ, K i θ' = underStrip (a * θ' + β, 0)))
    (hout : ∀ i θ, 19 / 10 ≤ ‖K i θ‖ → 19 / 10 ≤ max |K' i θ 0| |K' i θ 1|) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf K' := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  have hderiv : ∀ (a β θ : ℝ) (e : EuclideanSpace ℝ (Fin 2)),
      deriv (fun s : ℝ => (a * s + β) • e) θ = a • e := by
    intro a β θ e
    have h1 : HasDerivAt (fun s : ℝ => a * s + β) a θ := by
      simpa using ((hasDerivAt_id θ).const_mul a).add_const β
    exact (h1.smul_const e).deriv
  have hsq : ∀ {t : ℝ} {x : E3}, ‖x‖ < 19 / 10 → ‖x‖ ^ 2 = t ^ 2 + hill t ^ 2 →
      |t| < 19 / 10 := by
    intro t x hx hn
    have h0 := norm_nonneg x
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (hill t)]
  -- the points inside the ball of radius `19/10`
  have hinner : ∀ i θ, ‖K i θ‖ < 19 / 10 → ∃ t a : ℝ, a ≠ 0 ∧ |t| < 19 / 10 ∧
      ((K' i θ = overStrip (t, 0) ∧ vertProj (deriv (K' i) θ) = a • e₀) ∨
        (K' i θ = underStrip (t, 0) ∧ vertProj (deriv (K' i) θ) = a • e₁)) := by
    intro i θ hθ
    obtain ⟨a, β, ha, hcase⟩ := hin i θ (by linarith)
    have hd : DifferentiableAt ℝ (K' i) θ := (K'.contDiff i).differentiable (by simp) θ
    rcases hcase with hev | hev
    · have hθ' : K i θ = overStrip (a * θ + β, 0) := hev.self_of_nhds
      have hev' : ∀ᶠ θ' in 𝓝 θ, K' i θ' = overStrip (a * θ' + β, 0) := hev.mono fun θ' h => by
        rw [hK', h, tilt_of_mem_crossingTangle w (overStrip_mem_crossingTangle (by simp))]
      have ht : |a * θ + β| < 19 / 10 := by
        refine hsq hθ ?_
        rw [hθ']
        exact norm_sq_overStrip _
      refine ⟨a * θ + β, a, ha, ht, Or.inl ⟨hev'.self_of_nhds, ?_⟩⟩
      rw [← deriv_vertProj_comp hd]
      have hev2 : (fun s => vertProj (K' i s)) =ᶠ[𝓝 θ] fun s => (a * s + β) • e₀ :=
        hev'.mono fun s h => by
          show vertProj (K' i s) = _
          rw [h, vertProj_overStrip]
      rw [hev2.deriv_eq, hderiv]
    · have hθ' : K i θ = underStrip (a * θ + β, 0) := hev.self_of_nhds
      have hev' : ∀ᶠ θ' in 𝓝 θ, K' i θ' = underStrip (a * θ' + β, 0) := hev.mono fun θ' h => by
        rw [hK', h, tilt_of_mem_crossingTangle w (underStrip_mem_crossingTangle (by simp))]
      have ht : |a * θ + β| < 19 / 10 := by
        refine hsq hθ ?_
        rw [hθ']
        exact norm_sq_underStrip _
      refine ⟨a * θ + β, a, ha, ht, Or.inr ⟨hev'.self_of_nhds, ?_⟩⟩
      rw [← deriv_vertProj_comp hd]
      have hev2 : (fun s => vertProj (K' i s)) =ᶠ[𝓝 θ] fun s => (a * s + β) • e₁ :=
        hev'.mono fun s h => by
          show vertProj (K' i s) = _
          rw [h, vertProj_underStrip]
      rw [hev2.deriv_eq, hderiv]
  -- the points outside it
  have hflat : ∀ {t : ℝ} {x : E3}, 8 / 5 < ‖x‖ → ‖x‖ ^ 2 = t ^ 2 + hill t ^ 2 →
      hill t = 0 := by
    intro t x hx hn
    by_contra hne
    have hlt : t * t < 1 := by
      by_contra hge
      exact hne (hill_eq_zero (not_lt.1 hge))
    have hb := hill_nonneg t
    have hc := hill_le_one t
    nlinarith
  have houter : ∀ i θ, 19 / 10 ≤ ‖K i θ‖ → K' i θ = shear w 1 (K i θ) ∧
      vertProj (deriv (K' i) θ) = vertProj (shear w 1 (deriv (K i) θ)) := by
    intro i θ hθ
    have hev : ∀ᶠ θ' in 𝓝 θ, K' i θ' = shear w 1 (K i θ') := by
      have hcont : Continuous fun θ' => ‖K i θ'‖ := (K.contDiff i).continuous.norm
      have hopen : ∀ᶠ θ' in 𝓝 θ, 8 / 5 < ‖K i θ'‖ :=
        hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
      refine hopen.mono fun θ' h => ?_
      rw [hK']
      rcases le_or_gt 2 ‖K i θ'‖ with h2' | h2'
      · exact tilt_of_le_norm w h2'
      · obtain ⟨a, β, -, hc⟩ := hin i θ' h2'
        have hz : K i θ' 2 = 0 := by
          rcases hc with hc | hc
          · have e := hc.self_of_nhds
            have hn := norm_sq_overStrip (a * θ' + β)
            rw [← e] at hn
            rw [e, overStrip_apply_two]
            exact hflat h hn
          · have e := hc.self_of_nhds
            have hn := norm_sq_underStrip (a * θ' + β)
            rw [← e] at hn
            rw [e, underStrip_apply_two]
            show -hill (a * θ' + β) = 0
            rw [hflat h hn, neg_zero]
        rw [tilt_of_apply_two_eq_zero w hz, shear_apply, hz]
        simp
    refine ⟨hev.self_of_nhds, ?_⟩
    have e : deriv (K' i) θ = deriv (fun x => shear w 1 (K i x)) θ :=
      Filter.EventuallyEq.deriv_eq hev
    rw [e, deriv_shear_comp w 1 ((K.contDiff i).differentiable (by simp) θ)]
  -- the shadows of the inner points lie in the open square
  have hsquare : ∀ i θ, ‖K i θ‖ < 19 / 10 → max |K' i θ 0| |K' i θ 1| < 19 / 10 := by
    intro i θ hθ
    obtain ⟨t, a, -, ht, hc⟩ := hinner i θ hθ
    rcases hc with ⟨hp, -⟩ | ⟨hp, -⟩
    · rw [hp, overStrip_apply_zero, overStrip_apply_one]
      simpa using ht
    · rw [hp, underStrip_apply_zero, underStrip_apply_one]
      simpa using ht
  have hmixed : ∀ i j s t, vertProj (K' i s) = vertProj (K' j t) → ‖K i s‖ < 19 / 10 →
      ‖K j t‖ < 19 / 10 := by
    intro i j s t hvp hs
    by_contra ht
    rw [not_lt] at ht
    have ha := hsquare i s hs
    have hb := hout j t ht
    obtain ⟨e0, e1⟩ := vertProj_eq_iff.1 hvp
    rw [e0, e1] at ha
    exact absurd hb (not_le.2 ha)
  have hne₀ : e₀ ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [he₀] at this
  have hne₁ : e₁ ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [he₁] at this
  have hli : ∀ {a a' : ℝ}, a ≠ 0 → a' ≠ 0 → LinearIndependent ℝ ![a • e₀, a' • e₁] := by
    intro a a' ha ha'
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have g0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
    have g1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    simp [he₀, he₁] at g0 g1
    exact ⟨g0.resolve_right ha, g1.resolve_right ha'⟩
  have hli' : ∀ {a a' : ℝ}, a ≠ 0 → a' ≠ 0 → LinearIndependent ℝ ![a • e₁, a' • e₀] := by
    intro a a' ha ha'
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    have g0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
    have g1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    simp [he₀, he₁] at g0 g1
    exact ⟨g1.resolve_right ha, g0.resolve_right ha'⟩
  -- two inner points on the same arc with the same shadow are the same point of the link
  have hsameO : ∀ i j s t, vertProj (K' i s) = vertProj (K' j t) →
      (∃ ts, K' i s = overStrip (ts, 0)) → (∃ tt, K' j t = overStrip (tt, 0)) →
      SameParam i j s t := by
    rintro i j s t hvp ⟨ts, hs⟩ ⟨tt, ht⟩
    apply K'.injective
    rw [hs, ht, vertProj_overStrip, vertProj_overStrip] at hvp
    have g0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hvp
    simp at g0
    rw [hs, ht, g0]
  have hsameU : ∀ i j s t, vertProj (K' i s) = vertProj (K' j t) →
      (∃ ts, K' i s = underStrip (ts, 0)) → (∃ tt, K' j t = underStrip (tt, 0)) →
      SameParam i j s t := by
    rintro i j s t hvp ⟨ts, hs⟩ ⟨tt, ht⟩
    apply K'.injective
    rw [hs, ht, vertProj_underStrip, vertProj_underStrip] at hvp
    have g1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hvp
    simp at g1
    rw [hs, ht, g1]
  refine ⟨PlaneDiagram.ofLink K' ?_ ?_ ?_, PlaneDiagram.isProjectionOf_ofLink K' _ _ _⟩
  · intro i t
    rcases lt_or_ge ‖K i t‖ (19 / 10) with h | h
    · obtain ⟨t', a, ha, -, hc⟩ := hinner i t h
      rcases hc with ⟨-, hd⟩ | ⟨-, hd⟩
      · rw [hd]
        exact smul_ne_zero ha hne₀
      · rw [hd]
        exact smul_ne_zero ha hne₁
    · rw [(houter i t h).2]
      exact h1 i t
  · intro i j s t hvp hsp
    rcases lt_or_ge ‖K i s‖ (19 / 10) with hs | hs
    · have ht := hmixed i j s t hvp hs
      obtain ⟨ts, as, has, -, hcs⟩ := hinner i s hs
      obtain ⟨tt, at', hat, -, hct⟩ := hinner j t ht
      rcases hcs with ⟨hps, hds⟩ | ⟨hps, hds⟩ <;> rcases hct with ⟨hpt, hdt⟩ | ⟨hpt, hdt⟩
      · exact absurd (hsameO i j s t hvp ⟨ts, hps⟩ ⟨tt, hpt⟩) hsp
      · rw [hds, hdt]
        exact hli has hat
      · rw [hds, hdt]
        exact hli' has hat
      · exact absurd (hsameU i j s t hvp ⟨ts, hps⟩ ⟨tt, hpt⟩) hsp
    · have ht : 19 / 10 ≤ ‖K j t‖ := by
        by_contra hlt
        rw [not_le] at hlt
        exact absurd (hmixed j i t s hvp.symm hlt) (not_lt.2 hs)
      rw [(houter i s hs).2, (houter j t ht).2]
      refine h2 i j s t ?_ hsp
      rw [← (houter i s hs).1, ← (houter j t ht).1]
      exact hvp
  · intro i j k s t u hij hjk
    rcases lt_or_ge ‖K i s‖ (19 / 10) with hs | hs
    · have ht := hmixed i j s t hij hs
      have hu := hmixed j k t u hjk ht
      obtain ⟨ts, as, -, -, hcs⟩ := hinner i s hs
      obtain ⟨tt, at', -, -, hct⟩ := hinner j t ht
      obtain ⟨tu, au, -, -, hcu⟩ := hinner k u hu
      rcases hcs with ⟨hps, -⟩ | ⟨hps, -⟩ <;> rcases hct with ⟨hpt, -⟩ | ⟨hpt, -⟩ <;>
        rcases hcu with ⟨hpu, -⟩ | ⟨hpu, -⟩
      · exact Or.inl (hsameO i j s t hij ⟨ts, hps⟩ ⟨tt, hpt⟩)
      · exact Or.inl (hsameO i j s t hij ⟨ts, hps⟩ ⟨tt, hpt⟩)
      · exact Or.inr (Or.inr (hsameO i k s u (hij.trans hjk) ⟨ts, hps⟩ ⟨tu, hpu⟩))
      · exact Or.inr (Or.inl (hsameU j k t u hjk ⟨tt, hpt⟩ ⟨tu, hpu⟩))
      · exact Or.inr (Or.inl (hsameO j k t u hjk ⟨tt, hpt⟩ ⟨tu, hpu⟩))
      · exact Or.inr (Or.inr (hsameU i k s u (hij.trans hjk) ⟨ts, hps⟩ ⟨tu, hpu⟩))
      · exact Or.inl (hsameU i j s t hij ⟨ts, hps⟩ ⟨tt, hpt⟩)
      · exact Or.inl (hsameU i j s t hij ⟨ts, hps⟩ ⟨tt, hpt⟩)
    · have ht : 19 / 10 ≤ ‖K j t‖ := by
        by_contra hlt
        rw [not_le] at hlt
        exact absurd (hmixed j i t s hij.symm hlt) (not_lt.2 hs)
      have hu : 19 / 10 ≤ ‖K k u‖ := by
        by_contra hlt
        rw [not_le] at hlt
        exact absurd (hmixed k j u t hjk.symm hlt) (not_lt.2 ht)
      refine h3 i j k s t u ?_ ?_
      · rw [← (houter i s hs).1, ← (houter j t ht).1]
        exact hij
      · rw [← (houter j t ht).1, ← (houter k u hu).1]
        exact hjk

end KauffmanSphere

end Skein
