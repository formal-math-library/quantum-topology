/-
The exterior of the torus knot `(z, z²)` of the Clifford torus, with charts along its boundary.
-/
import Canon.Lemmas.Published5.TorusKnotLevels.Coordinates
import Canon.Lemmas.Published5.TubeExterior

/-!
# The exterior of a torus knot on the Clifford torus

The map `Published5.TorusKnotLevels.tube` is a tube around the knot of the points `(z, z²) / √2`, and
the exterior of the knot is the sphere without the image of `|w| < 1`.

## Main definitions and results

* `Published5.TorusKnotLevels.isTube_tube`: the tube.
* `Published5.TorusKnotLevels.Exterior`: the exterior of the knot.
* `Published5.TorusKnotLevels.torus`: the parametrisation of its boundary.
* `Published5.TorusKnotLevels.exists_chart_interior`: the charts around other points off the circles
  where a complex coordinate vanishes.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.TorusKnotLevels

/-- The open tube around the knot. -/
abbrev openTube : Set Sphere := IsTube.openTube tube

/-- The closed tube around the knot. -/
abbrev closedTube : Set Sphere := IsTube.closedTube tube

/-- Points of the tube with one image differ by a multiple of `π` along the Clifford torus. -/
theorem exists_int_of_tube_eq_tube {p q : Circle × ℂ} (hp : |p.2.im| < π) (hq : |q.2.im| < π)
    (h : tube p = tube q) : ∃ k : ℤ, q.2 = p.2 - ((k * π : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := (tube_eq_tube_iff hp hq).1 h
  have h4 : Circle.exp (2 * p.2.re) = Circle.exp (2 * q.2.re) := by
    have h5 := congrArg (· ^ 2) h1
    simp only [mul_pow] at h5
    rw [h2] at h5
    have h6 := mul_left_cancel h5
    rwa [sq, sq, ← Circle.exp_add, ← Circle.exp_add, ← two_mul, ← two_mul] at h6
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
  refine ⟨m, Complex.ext ?_ ?_⟩
  · rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  · rw [Complex.sub_im, Complex.ofReal_im, sub_zero, h3]

/-- A translation by `k * π` along the Clifford torus leads to a point with the same image. -/
theorem tube_exp_int_mul (p : Circle × ℂ) (k : ℤ) :
    tube (p.1 * Circle.exp (k * π), p.2 - ((k * π : ℝ) : ℂ)) = tube p := by
  have h1 : Circle.exp (k * π) ^ 2 = 1 := by
    rw [sq, ← Circle.exp_add]
    exact Circle.exp_eq_one.2 ⟨k, by ring⟩
  have h2 : p.1 * Circle.exp (k * π) * Circle.exp (p.2.re - k * π) = p.1 * Circle.exp p.2.re := by
    rw [mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  simp only [tube, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    mul_pow, h1, mul_one, h2]

theorem tube_mem_openTube_iff {p : Circle × ℂ} (hp : |p.2.im| < π) :
    tube p ∈ openTube ↔ ∃ k : ℤ, ‖p.2 - ((k * π : ℝ) : ℂ)‖ < 1 := by
  constructor
  · rintro ⟨q, hq, h⟩
    have hq1 : ‖q.2‖ < 1 := hq
    have hq' : |q.2.im| < π := by
      linarith [Complex.abs_im_le_norm q.2, Real.pi_gt_three]
    obtain ⟨k, hk⟩ := exists_int_of_tube_eq_tube hp hq' h.symm
    exact ⟨k, hk ▸ hq⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, tube_exp_int_mul p k⟩

theorem tube_mem_closedTube_iff {p : Circle × ℂ} (hp : |p.2.im| < π) :
    tube p ∈ closedTube ↔ ∃ k : ℤ, ‖p.2 - ((k * π : ℝ) : ℂ)‖ ≤ 1 := by
  constructor
  · rintro ⟨q, hq, h⟩
    have hq1 : ‖q.2‖ ≤ 1 := hq
    have hq' : |q.2.im| < π := by
      linarith [Complex.abs_im_le_norm q.2, Real.pi_gt_three]
    obtain ⟨k, hk⟩ := exists_int_of_tube_eq_tube hp hq' h.symm
    exact ⟨k, hk ▸ hq⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, tube_exp_int_mul p k⟩

/-- The map `tube` is injective near the knot. -/
theorem injOn_tube : InjOn tube {p | ‖p.2‖ < 3 / 2} := by
  intro p hp q hq h
  have hp1 : ‖p.2‖ < 3 / 2 := hp
  have hq1 : ‖q.2‖ < 3 / 2 := hq
  have h3 := Real.pi_gt_three
  have hp' : |p.2.im| < π := by linarith [Complex.abs_im_le_norm p.2]
  have hq' : |q.2.im| < π := by linarith [Complex.abs_im_le_norm q.2]
  obtain ⟨k, hk⟩ := exists_int_of_tube_eq_tube hp' hq' h
  have h0 : k = 0 := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 : ‖((k * π : ℝ) : ℂ)‖ = |(k : ℝ)| * π := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
    have h4 : ((k * π : ℝ) : ℂ) = p.2 - q.2 := by rw [hk]; ring
    have h5 := norm_sub_le p.2 q.2
    rw [← h4, h2] at h5
    nlinarith
  rw [h0] at hk
  have hw : q.2 = p.2 := by simpa using hk
  obtain ⟨h1, -, -⟩ := (tube_eq_tube_iff hp' hq').1 h
  rw [hw] at h1
  exact Prod.ext (mul_right_cancel h1) hw.symm

/-- The map `tube` is a tube around the torus knot. -/
theorem isTube_tube : IsTube tube (3 / 2) where
  one_lt := by norm_num
  injOn := injOn_tube
  isLocalHomeomorphOn := IsLocalHomeomorphOn.mk _ _ fun p hp => by
    have hp1 : ‖p.2‖ < 3 / 2 := hp
    obtain ⟨s, hs⟩ := Circle.exp_surjective p.1
    obtain ⟨e, h, he⟩ := exists_chart_tube s (w := p.2)
      (by linarith [Complex.abs_im_le_norm p.2, Real.pi_gt_three])
    obtain ⟨e₁, h₁, he₁⟩ := isLocalHomeomorph_circleExp s
    let e₂ := e₁.prod (OpenPartialHomeomorph.refl ℂ)
    have h₂ : (s, p.2) ∈ e₂.source := ⟨h₁, mem_univ _⟩
    have hp' : e₂ (s, p.2) = p := Prod.ext ((congrFun he₁ s).symm.trans hs) rfl
    refine ⟨e₂.symm.trans e, ?_, fun q hq => ?_⟩
    · rw [← hp']
      refine ⟨e₂.map_source h₂, ?_⟩
      show e₂.symm (e₂ (s, p.2)) ∈ e.source
      rwa [e₂.left_inv h₂]
    · show tube q = e (e₁.symm q.1, q.2)
      rw [he, he₁, e₁.right_inv hq.1.1]

theorem boundary_sphere : boundary 3 Sphere = ∅ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact boundary_eq_empty_of_chartedSpace

/-- The exterior of the knot: the sphere without the open tube. -/
abbrev Exterior : Type := IsTube.Exterior tube

/-- The boundary torus of the exterior: `z` runs along the knot and `w` around it. -/
abbrev torus (p : Circle × Circle) : Exterior := isTube_tube.torus p

theorem boundary_exterior : boundary 3 Exterior = range torus :=
  isTube_tube.boundary_exterior boundary_sphere

/-- The coordinates `t`, `a`, `c` of a point off the boundary torus: `a` is a distance along the
knot, `t` one across it on the Clifford torus, and `c` one off that torus. -/
theorem exists_chart_interior (s : ℝ) {w : ℂ} (hw : |w.im| < π)
    (hw' : tube (Circle.exp s, w) ∉ closedTube) {x : Exterior}
    (hx : (x : Sphere) = tube (Circle.exp s, w)) :
    ∃ Φ : OpenPartialHomeomorph Exterior (EuclideanHalfSpace 3), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, ∃ t a c : ℝ, |a| < 1 ∧ |c| < 1 ∧ (y : Sphere) = tube (Circle.exp (s + a),
          w + (t - 1 : ℝ) + (c : ℝ) * Complex.I) ∧ (Φ y).1 = vector (t, a, c) := by
  obtain ⟨e, he, hcoe⟩ := exists_chart_tube s hw
  let B : ℝ × ℝ × ℝ ≃ₜ ℝ × ℂ :=
    { toFun := fun q => (s + q.2.1, w + ((q.1 - 1 : ℝ) : ℂ) + (q.2.2 : ℂ) * Complex.I)
      invFun := fun q => (q.2.re - w.re + 1, q.1 - s, q.2.im - w.im)
      left_inv := fun q => by simp
      right_inv := fun q => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let U : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1} ∩ {q | |q.2.1| < 1} ∩ {q | |q.2.2| < 1} ∩
    {q | tube (Circle.exp (B q).1, (B q).2) ∈ closedTubeᶜ}
  have hU : IsOpen U := (((isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter
      (isOpen_lt (by fun_prop) continuous_const)).inter
    (isTube_tube.isClosed_closedTube.isOpen_compl.preimage (continuous_tube.comp
      ((Circle.exp.continuous.comp (continuous_fst.comp B.continuous)).prodMk
        (continuous_snd.comp B.continuous))))
  let E := (B.toOpenPartialHomeomorph.trans e).restrOpen U hU
  have hE : ∀ q, E q = tube (Circle.exp (B q).1, (B q).2) := fun q => hcoe (B q)
  have hA : ∀ q ∈ E.source, E q ∈ openTubeᶜ ↔ 0 ≤ q.1 := fun q hq =>
    iff_of_true (by rw [hE]; exact fun h => hq.2.2 (IsTube.openTube_subset_closedTube h)) hq.2.1.1.1.le
  have hB : B (1, 0, 0) = (s, w) := Prod.ext (by simp [B]) (by simp [B])
  have h0 : (1, 0, 0) ∈ E.source := by
    refine ⟨⟨mem_univ _, ?_⟩, ⟨⟨⟨show (0 : ℝ) < 1 from one_pos, by simp⟩, by simp⟩, ?_⟩⟩
    · show B (1, 0, 0) ∈ e.source
      rwa [hB]
    · show tube (Circle.exp (B (1, 0, 0)).1, (B (1, 0, 0)).2) ∈ closedTubeᶜ
      rwa [hB]
  have hx0 : (x : Sphere) = E (1, 0, 0) := by rw [hE, hB, hx]
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_halfSpace_chart E hA (a := x) (by rw [hx0]; exact E.map_source h0)
  refine ⟨Φ, hΦ, fun y hy => ?_⟩
  obtain ⟨q, hq, hqy, hv⟩ := hΦ' y hy
  exact ⟨q.1, q.2.1, q.2.2, hq.2.1.1.2, hq.2.1.2, hqy.symm.trans (hE q), hv⟩

end Published5.TorusKnotLevels
