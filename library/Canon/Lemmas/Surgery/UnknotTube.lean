/-
The radial tube of the unknot of the 3-sphere, as a map of the solid torus.
-/
import Canon.Lemmas.Surgery.UnknotFilling
import Canon.Knot.Peripheral
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Knot.TubeNeighbourhood

/-!
# The radial tube of the unknot

The great circle `x₂ = x₃ = 0` of `S³` has the tube `(z, w) ↦ (z, w)/√(1 + |w|²)`, a map of the
solid torus `S¹ × D²` into `S³`. It is the standard smooth tube `Knot.SphereTube.tube 0` of the
great circle, read on the solid torus instead of on `ℝ × ℂ`.

* `Surgery.Unknot.radialTube`: the map.
* `Surgery.Unknot.isTube_radialTube`: it is a tube of `Knot.sphereUnknot`.
* `Surgery.Unknot.radialTube_image_open`, `Surgery.Unknot.radialTube_image_boundary`,
  `Surgery.Unknot.compl_radialTube_image_open`: the image of the open solid torus is the set
  `x₂² + x₃² < 1/2`, the image of the boundary torus is the Clifford torus `x₂² + x₃² = 1/2`, and
  the complement of the open tube is the solid torus `x₂² + x₃² ≥ 1/2`.
-/

open Set Metric Topology

noncomputable section

namespace Surgery.Unknot

/-- The radial tube of the great circle `x₂ = x₃ = 0` of `S³`, as a map of the solid torus
`S¹ × D²`: `(z, w) ↦ (z, w)/√(1 + |w|²)`. -/
def radialTube (x : Circle × closedBall (0 : ℂ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  tubeFun x.1 (x.2 : ℂ)

/-- The radial tube is continuous. -/
lemma continuous_radialTube : Continuous radialTube := by
  have hz : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hh : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => hyp (x.2 : ℂ)) :=
    continuous_hyp.comp hw
  have hne : ∀ x : Circle × closedBall (0 : ℂ) 1, hyp (x.2 : ℂ) ≠ 0 := fun x => (hyp_pos _).ne'
  have h0 : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ).re / hyp (x.2 : ℂ)) :=
    (Complex.continuous_re.comp hz).div hh hne
  have h1 : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ).im / hyp (x.2 : ℂ)) :=
    (Complex.continuous_im.comp hz).div hh hne
  have h2 : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ).re / hyp (x.2 : ℂ)) :=
    (Complex.continuous_re.comp hw).div hh hne
  have h3 : Continuous (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ).im / hyp (x.2 : ℂ)) :=
    (Complex.continuous_im.comp hw).div hh hne
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The last two coordinates of a point of the radial tube are those of `w/√(1 + |w|²)`. -/
lemma radialTube_apply_two_three (x : Circle × closedBall (0 : ℂ) 1) :
    (radialTube x).1 2 = (x.2 : ℂ).re / hyp (x.2 : ℂ) ∧
      (radialTube x).1 3 = (x.2 : ℂ).im / hyp (x.2 : ℂ) :=
  ⟨rfl, rfl⟩

/-- The first two coordinates of a point of the radial tube are those of `z/√(1 + |w|²)`. -/
lemma radialTube_apply_zero_one (x : Circle × closedBall (0 : ℂ) 1) :
    (radialTube x).1 0 = (x.1 : ℂ).re / hyp (x.2 : ℂ) ∧
      (radialTube x).1 1 = (x.1 : ℂ).im / hyp (x.2 : ℂ) :=
  ⟨rfl, rfl⟩

/-- The radial tube is injective. -/
lemma injective_radialTube : Function.Injective radialTube := by
  intro x y h
  obtain ⟨a2, a3⟩ := radialTube_apply_two_three x
  obtain ⟨b2, b3⟩ := radialTube_apply_two_three y
  obtain ⟨a0, a1⟩ := radialTube_apply_zero_one x
  obtain ⟨b0, b1⟩ := radialTube_apply_zero_one y
  rw [h] at a0 a1 a2 a3
  have hx := hyp_pos (x.2 : ℂ)
  have hy := hyp_pos (y.2 : ℂ)
  have hxz := circle_sq x.1
  have hyz := circle_sq y.1
  have e0 : (x.1 : ℂ).re * hyp (y.2 : ℂ) = (y.1 : ℂ).re * hyp (x.2 : ℂ) := by
    have := a0.symm.trans b0
    field_simp at this
    linarith
  have e1 : (x.1 : ℂ).im * hyp (y.2 : ℂ) = (y.1 : ℂ).im * hyp (x.2 : ℂ) := by
    have := a1.symm.trans b1
    field_simp at this
    linarith
  have hh : hyp (x.2 : ℂ) = hyp (y.2 : ℂ) := by
    have hsq : hyp (y.2 : ℂ) ^ 2 = hyp (x.2 : ℂ) ^ 2 := by
      have t1 : hyp (y.2 : ℂ) ^ 2 = ((x.1 : ℂ).re * hyp (y.2 : ℂ)) ^ 2 +
          ((x.1 : ℂ).im * hyp (y.2 : ℂ)) ^ 2 := by
        rw [mul_pow, mul_pow, ← add_mul, hxz, one_mul]
      have t2 : hyp (x.2 : ℂ) ^ 2 = ((y.1 : ℂ).re * hyp (x.2 : ℂ)) ^ 2 +
          ((y.1 : ℂ).im * hyp (x.2 : ℂ)) ^ 2 := by
        rw [mul_pow, mul_pow, ← add_mul, hyz, one_mul]
      rw [t1, t2, e0, e1]
    nlinarith
  rw [hh] at e0 e1 a2 a3
  have f0 : (x.1 : ℂ).re = (y.1 : ℂ).re := mul_right_cancel₀ hy.ne' e0
  have f1 : (x.1 : ℂ).im = (y.1 : ℂ).im := mul_right_cancel₀ hy.ne' e1
  have f2 : (x.2 : ℂ).re = (y.2 : ℂ).re := by
    have := a2.symm.trans b2
    field_simp at this
    linarith
  have f3 : (x.2 : ℂ).im = (y.2 : ℂ).im := by
    have := a3.symm.trans b3
    field_simp at this
    linarith
  exact Prod.ext (Circle.ext (Complex.ext f0 f1)) (Subtype.ext (Complex.ext f2 f3))

/-- The radial tube is a topological embedding of the solid torus into `S³`. -/
lemma isEmbedding_radialTube : IsEmbedding radialTube := by
  have hc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (continuous_radialTube.isClosedEmbedding injective_radialTube).isEmbedding

/-- The radial tube maps the core circle `S¹ × {0}` of the solid torus onto the great circle
`x₂ = x₃ = 0`. -/
lemma radialTube_image_core : radialTube '' {x | (x.2 : ℂ) = 0} = Knot.sphereUnknot := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x.2 : ℂ) = 0 := hx
    obtain ⟨a2, a3⟩ := radialTube_apply_two_three x
    constructor
    · show (radialTube x).1 2 = 0
      rw [a2, hx']; simp
    · show (radialTube x).1 3 = 0
      rw [a3, hx']; simp
  · rintro ⟨h2, h3⟩
    have h2' : y.1 2 = 0 := h2
    have h3' : y.1 3 = 0 := h3
    have hy : y.1 2 ^ 2 + y.1 3 ^ 2 < 1 := by rw [h2', h3']; norm_num
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq hy
    have hp := hyp_pos w
    have hre : w.re = 0 := by
      have : w.re / hyp w = 0 := h2'
      rw [div_eq_zero_iff] at this
      exact this.resolve_right hp.ne'
    have him : w.im = 0 := by
      have : w.im / hyp w = 0 := h3'
      rw [div_eq_zero_iff] at this
      exact this.resolve_right hp.ne'
    have hw : w = 0 := Complex.ext hre him
    exact ⟨(z, ⟨0, by simp⟩), rfl, by rw [hw]; rfl⟩

/-- The radial tube is a tube of the unknot of the 3-sphere: it is an embedding of the solid
torus whose core circle goes onto the great circle `x₂ = x₃ = 0`. -/
theorem isTube_radialTube : Knot.IsTube Knot.sphereUnknot radialTube :=
  Knot.IsTube.of_isEmbedding isEmbedding_radialTube radialTube_image_core

/-- The radial tube maps the open solid torus `|w| < 1` onto the set `x₂² + x₃² < 1/2`. -/
lemma radialTube_image_open :
    radialTube '' {x | ‖(x.2 : ℂ)‖ < 1} = {y | y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (tubeFun_radSq_lt_iff x.1 (x.2 : ℂ)).2 hx
  · intro hy
    have hy' : y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2 := hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_trans hy' (by norm_num))
    have hw : ‖w‖ < 1 := (tubeFun_radSq_lt_iff z w).1 hy'
    exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩), hw, rfl⟩

/-- The radial tube maps the boundary torus `|w| = 1` of the solid torus onto the Clifford torus
`x₂² + x₃² = 1/2`. -/
lemma radialTube_image_boundary :
    radialTube '' {x | ‖(x.2 : ℂ)‖ = 1} = {y | y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (tubeFun_radSq_eq_iff x.1 (x.2 : ℂ)).2 hx
  · intro hy
    have hy' : y.1 2 ^ 2 + y.1 3 ^ 2 = 1 / 2 := hy
    obtain ⟨z, w, rfl⟩ := exists_tubeFun_eq (lt_of_eq_of_lt hy' (by norm_num))
    have hw : ‖w‖ = 1 := (tubeFun_radSq_eq_iff z w).1 hy'
    exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩), hw, rfl⟩

/-- The complement of the open radial tube is the solid torus `x₂² + x₃² ≥ 1/2`. -/
lemma compl_radialTube_image_open :
    (radialTube '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ = {y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  rw [radialTube_image_open]
  ext y
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt]

end Surgery.Unknot
