/-
Flat charts for the Möbius band in the open solid torus.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold3.Moebius
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The Möbius band is locally flat

For each point `s` of the circle, `Manifold3.moebiusChart s` is a chart of the open solid torus
`ℂ × Circle` with values in `ℝ³`, defined where the circle coordinate is not antipodal to `s²`.
It carries the Möbius band `Manifold3.moebiusBand` onto the plane where the last coordinate
vanishes (`moebiusChart_image_band`). These charts cover the solid torus
(`exists_flat_chart_moebiusBand`), so the band is a locally flat surface. In particular the open
solid torus is a `3`-manifold without boundary points
(`not_exists_halfSpace_chart_complex_circle`).
-/

open Topology Set

namespace Manifold3

/-- The angle of `w / s²`, in `(-π, π]`. -/
noncomputable def moebiusAngle (s : Circle) (w : Circle) : ℝ :=
  Complex.arg ((w / s ^ 2 : Circle) : ℂ)

/-- The branch of the square root of `w` near `s²` that equals `s` at `s²`. -/
noncomputable def moebiusRoot (s : Circle) (w : Circle) : Circle :=
  s * Circle.exp (moebiusAngle s w / 2)

theorem moebiusRoot_sq (s w : Circle) : moebiusRoot s w ^ 2 = w := by
  rw [moebiusRoot, mul_pow, pow_two (Circle.exp _), ← Circle.exp_add, add_halves, moebiusAngle,
    Circle.exp_arg]
  simp

theorem moebiusAngle_mem_Ioo {s w : Circle} (h : w / s ^ 2 ≠ -1) :
    moebiusAngle s w ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi => h ?_⟩
  rw [moebiusAngle, Complex.arg_eq_pi_iff] at hpi
  obtain ⟨hre, him⟩ := hpi
  have hn : Complex.normSq ((w / s ^ 2 : Circle) : ℂ) = 1 := Circle.normSq_coe _
  rw [Complex.normSq_apply, him] at hn
  have hre2 : ((w / s ^ 2 : Circle) : ℂ).re = -1 := by nlinarith
  apply Circle.ext
  apply Complex.ext
  · rw [hre2]; simp
  · rw [him]; simp

theorem moebiusAngle_mul_exp {s : Circle} {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) :
    moebiusAngle s (s ^ 2 * Circle.exp t) = t := by
  rw [moebiusAngle, mul_div_cancel_left]
  exact Circle.arg_exp ht.1 ht.2.le

theorem continuousOn_moebiusAngle (s : Circle) :
    ContinuousOn (moebiusAngle s) {w | w / s ^ 2 ≠ -1} := by
  intro w hw
  have hslit : ((w / s ^ 2 : Circle) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨hre, him⟩ := hcon
    have hn : Complex.normSq ((w / s ^ 2 : Circle) : ℂ) = 1 := Circle.normSq_coe _
    rw [Complex.normSq_apply, him] at hn
    have hre2 : ((w / s ^ 2 : Circle) : ℂ).re = -1 := by nlinarith
    apply hw
    apply Circle.ext
    apply Complex.ext
    · rw [hre2]; simp
    · rw [him]; simp
  have hdiv : Continuous fun y : Circle => y / s ^ 2 := continuous_id.div_const _
  have hval : Continuous fun c : Circle => (c : ℂ) := continuous_subtype_val
  have hc : ContinuousAt (fun y : Circle => ((y / s ^ 2 : Circle) : ℂ)) w :=
    (hval.comp hdiv).continuousAt
  have hcomp : ContinuousAt (fun y : Circle => Complex.arg ((y / s ^ 2 : Circle) : ℂ)) w :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit) hc
  exact hcomp.continuousWithinAt

/-- A chart of the open solid torus, defined where the circle coordinate is not antipodal to
`s²`, that flattens the Möbius band: the coordinates of `(z, w)` are the real part of `z / σ`,
the angle of `w / s²`, and the imaginary part of `z / σ`, where `σ` is the square root of `w`
near `s`. The band is the locus where the last coordinate vanishes. -/
noncomputable def moebiusChart (s : Circle) :
    OpenPartialHomeomorph (ℂ × Circle) (EuclideanSpace ℝ (Fin 3)) where
  toFun p := !₂[(p.1 / (moebiusRoot s p.2 : ℂ)).re, moebiusAngle s p.2,
    (p.1 / (moebiusRoot s p.2 : ℂ)).im]
  invFun y := (((y 0 : ℂ) + (y 2 : ℂ) * Complex.I) * ((s * Circle.exp (y 1 / 2) : Circle) : ℂ),
    s ^ 2 * Circle.exp (y 1))
  source := {p | p.2 / s ^ 2 ≠ -1}
  target := {y | y 1 ∈ Ioo (-Real.pi) Real.pi}
  map_source' := by
    intro p hp
    have := moebiusAngle_mem_Ioo hp
    simpa using this
  map_target' := by
    intro y hy
    change s ^ 2 * Circle.exp (y 1) / s ^ 2 ≠ -1
    rw [mul_div_cancel_left]
    intro h
    have h1 : Complex.arg (Circle.exp (y 1) : ℂ) = y 1 := Circle.arg_exp hy.1 hy.2.le
    rw [h] at h1
    have h2 : Complex.arg (((-1 : Circle)) : ℂ) = Real.pi := by simp
    rw [h2] at h1
    exact hy.2.ne h1.symm
  left_inv' := by
    intro p hp
    have hne : (moebiusRoot s p.2 : ℂ) ≠ 0 := Circle.coe_ne_zero _
    refine Prod.ext ?_ ?_
    · change (((p.1 / (moebiusRoot s p.2 : ℂ)).re : ℂ) +
        ((p.1 / (moebiusRoot s p.2 : ℂ)).im : ℂ) * Complex.I) * (moebiusRoot s p.2 : ℂ) = p.1
      rw [Complex.re_add_im]
      exact div_mul_cancel₀ _ hne
    · change s ^ 2 * Circle.exp (moebiusAngle s p.2) = p.2
      rw [moebiusAngle, Circle.exp_arg]
      simp
  right_inv' := by
    intro y hy
    have hroot : moebiusRoot s (s ^ 2 * Circle.exp (y 1)) = s * Circle.exp (y 1 / 2) := by
      rw [moebiusRoot, moebiusAngle_mul_exp hy]
    have hne : ((s * Circle.exp (y 1 / 2) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    ext i
    fin_cases i
    · simp only [hroot, mul_div_cancel_right₀ _ hne]
      simp
    · simp only [moebiusAngle_mul_exp hy]
      simp
    · simp only [hroot, mul_div_cancel_right₀ _ hne]
      simp
  open_source := by
    have hc : Continuous fun p : ℂ × Circle => p.2 / s ^ 2 := continuous_snd.div_const _
    exact isClosed_singleton.isOpen_compl.preimage hc
  open_target := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)
  continuousOn_toFun := by
    have hang : ContinuousOn (fun p : ℂ × Circle => moebiusAngle s p.2) {p | p.2 / s ^ 2 ≠ -1} :=
      (continuousOn_moebiusAngle s).comp continuous_snd.continuousOn fun p hp => hp
    have hroot : ContinuousOn (fun p : ℂ × Circle => (moebiusRoot s p.2 : ℂ))
        {p | p.2 / s ^ 2 ≠ -1} := by
      refine continuous_subtype_val.comp_continuousOn ?_
      exact continuousOn_const.mul (Circle.exp.continuous.comp_continuousOn (hang.div_const 2))
    have hζ : ContinuousOn (fun p : ℂ × Circle => p.1 / (moebiusRoot s p.2 : ℂ))
        {p | p.2 / s ^ 2 ≠ -1} :=
      continuous_fst.continuousOn.div hroot fun p _ => Circle.coe_ne_zero _
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp_continuousOn hζ
    · exact hang
    · exact Complex.continuous_im.comp_continuousOn hζ
  continuousOn_invFun := by
    have h0 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 1 := PiLp.continuous_apply 2 _ 1
    have h2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2 := PiLp.continuous_apply 2 _ 2
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · refine Continuous.mul ?_ ?_
      · exact (Complex.continuous_ofReal.comp h0).add
          ((Complex.continuous_ofReal.comp h2).mul continuous_const)
      · exact continuous_subtype_val.comp
          (continuous_const.mul (Circle.exp.continuous.comp (h1.div_const 2)))
    · exact continuous_const.mul (Circle.exp.continuous.comp h1)

theorem moebiusChart_source (s : Circle) :
    (moebiusChart s).source = {p | p.2 / s ^ 2 ≠ -1} := rfl

theorem moebiusChart_target (s : Circle) :
    (moebiusChart s).target = {y | y 1 ∈ Ioo (-Real.pi) Real.pi} := rfl

theorem moebiusChart_apply_two (s : Circle) (p : ℂ × Circle) :
    moebiusChart s p 2 = (p.1 / (moebiusRoot s p.2 : ℂ)).im := rfl

/-- A point of the open solid torus lies on the Möbius band exactly when the last coordinate of
a flattening chart vanishes there. -/
theorem mem_moebiusBand_iff_moebiusChart (s : Circle) (p : ℂ × Circle) :
    p ∈ moebiusBand ↔ moebiusChart s p 2 = 0 := by
  obtain ⟨z, w⟩ := p
  rw [moebiusChart_apply_two, mem_moebiusBand_iff]
  have hσ : moebiusRoot s w ^ 2 = w := moebiusRoot_sq s w
  have hne : (moebiusRoot s w : ℂ) ≠ 0 := Circle.coe_ne_zero _
  constructor
  · rintro ⟨r, u, rfl, rfl⟩
    have h2 : (u : ℂ) ^ 2 = (moebiusRoot s (u ^ 2) : ℂ) ^ 2 := by
      have := congrArg (fun c : Circle => (c : ℂ)) hσ
      simpa using this.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · change ((r : ℂ) * (u : ℂ) / (moebiusRoot s (u ^ 2) : ℂ)).im = 0
      rw [h, mul_div_assoc, div_self hne]
      simp
    · change ((r : ℂ) * (u : ℂ) / (moebiusRoot s (u ^ 2) : ℂ)).im = 0
      rw [h, mul_div_assoc, neg_div, div_self hne]
      simp
  · intro him
    change (z / (moebiusRoot s w : ℂ)).im = 0 at him
    refine ⟨(z / (moebiusRoot s w : ℂ)).re, moebiusRoot s w, ?_, hσ.symm⟩
    have hz : z / (moebiusRoot s w : ℂ) = ((z / (moebiusRoot s w : ℂ)).re : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    rw [← hz, div_mul_cancel₀ _ hne]

/-- A flattening chart carries the part of the Möbius band in its domain onto the slice of its
image by the plane where the last coordinate vanishes. -/
theorem moebiusChart_image_band (s : Circle) :
    moebiusChart s '' ((moebiusChart s).source ∩ moebiusBand) =
      (moebiusChart s).target ∩ {y | y 2 = 0} := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp, hS⟩, rfl⟩
    exact ⟨(moebiusChart s).map_source hp, (mem_moebiusBand_iff_moebiusChart s p).mp hS⟩
  · rintro ⟨hy, hy2⟩
    refine ⟨(moebiusChart s).symm y, ⟨(moebiusChart s).map_target hy, ?_⟩,
      (moebiusChart s).right_inv hy⟩
    rw [mem_moebiusBand_iff_moebiusChart s, (moebiusChart s).right_inv hy]
    exact hy2

/-- The Möbius band is locally flat in the open solid torus: every point of the solid torus
lies in the domain of a chart to `ℝ³` that carries the band onto a coordinate plane. -/
theorem exists_flat_chart_moebiusBand (x : ℂ × Circle) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × Circle) (EuclideanSpace ℝ (Fin 3)),
      x ∈ Φ.source ∧ Φ '' (Φ.source ∩ moebiusBand) = Φ.target ∩ {y | y 2 = 0} := by
  obtain ⟨s, hs⟩ := exists_circle_sq_eq x.2
  refine ⟨moebiusChart s, ?_, moebiusChart_image_band s⟩
  rw [moebiusChart_source]
  change x.2 / s ^ 2 ≠ -1
  rw [hs, div_self']
  intro h1
  have : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at this

/-- The open solid torus has no boundary point: no coordinate system with values in the closed
half-space of dimension three sends a point of it to the bounding plane. -/
theorem not_exists_halfSpace_chart_complex_circle (x : ℂ × Circle) :
    ¬ ∃ Φ : OpenPartialHomeomorph (ℂ × Circle) (EuclideanHalfSpace 3),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 := by
  rintro ⟨Φ, hx, h0⟩
  obtain ⟨Ψ, hΨ, -⟩ := exists_flat_chart_moebiusBand x
  exact Brouwer.halfSpace_coord_ne_zero_of_mem_source Ψ Φ hΨ hx h0

end Manifold3
