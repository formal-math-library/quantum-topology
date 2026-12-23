/-
The thickened surface as a band in the product of the surface with the circle.
-/
import Canon.Virtual.SurfaceLink
import Canon.Lemmas.Virtual.ExampleIsotopies
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The thickened surface inside the product of the surface with the circle

The thickened surface `S × [0, 1]` of a link has a boundary, and the product `S × S¹` of the
surface with the circle has none.  The map `(x, h) ↦ (x, exp (i (π / 4 + π h / 2)))` places the
thickened surface in `S × S¹` as the band over a quarter of the circle.  It is smooth and
injective, and its differential is injective at every point, also at the points of the two
boundary surfaces.  So it carries links and smooth families of links of the thickened surface to
links and smooth families of links of a closed manifold.

* `Virtual.SurfaceLink.circleThickening`: the map;
* `Virtual.SurfaceLink.contMDiff_circleThickening`: it is smooth;
* `Virtual.SurfaceLink.injective_circleThickening`: it is injective;
* `Virtual.SurfaceLink.injective_mfderiv_circleThickening`: its differential is injective.
-/

open scoped Manifold ContDiff

namespace Virtual.SurfaceLink

/-- The thickened surface inside the product of the surface with the circle: the point `(x, h)`
goes to `(x, exp (i (π / 4 + π h / 2)))`, so the interval is wrapped onto the quarter of the
circle between the angles `π / 4` and `3 π / 4`. -/
noncomputable def circleThickening (P : SurfaceLink) (p : P.S × unitInterval) : P.S × Circle :=
  (p.1, Circle.exp (Real.pi / 4 + Real.pi * p.2 / 2))

/-- The angle `π / 4 + π h / 2` is a smooth function of the point `h` of the interval. -/
theorem contMDiff_circleThickeningAngle :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun h : unitInterval => Real.pi / 4 + Real.pi * (h : ℝ) / 2 := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => Real.pi / 4 + Real.pi * s / 2 :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).div_const _)
  exact h1.contMDiff.comp (contMDiff_subtypeVal_Icc (n := ∞))

/-- The map of the thickened surface into the product of the surface with the circle is
smooth. -/
theorem contMDiff_circleThickening (P : SurfaceLink) :
    ContMDiff (P.model.prod (𝓡∂ 1)) (P.model.prod (𝓡 1)) ∞ P.circleThickening :=
  contMDiff_fst.prodMk
    (contMDiff_circleExp.comp (contMDiff_circleThickeningAngle.comp contMDiff_snd))

/-- The map of the thickened surface into the product of the surface with the circle is
injective: the angles `π / 4 + π h / 2` stay in an interval shorter than a full turn. -/
theorem injective_circleThickening (P : SurfaceLink) : Function.Injective P.circleThickening := by
  intro p q h
  have h1 : (P.circleThickening p).1 = (P.circleThickening q).1 := congrArg Prod.fst h
  have h2 : (P.circleThickening p).2 = (P.circleThickening q).2 := congrArg Prod.snd h
  have hmem : ∀ z : unitInterval, Real.pi / 4 + Real.pi * (z : ℝ) / 2 ∈
      Set.Icc (Real.pi / 4) (3 * Real.pi / 4) := fun z => by
    have hz0 := z.2.1
    have hz1 := z.2.2
    have hpi := Real.pi_pos
    constructor <;> nlinarith
  have h3 := Circle.exp_injOn_Icc (a := Real.pi / 4) (b := 3 * Real.pi / 4)
    (by linarith [Real.pi_pos]) (hmem p.2) (hmem q.2) h2
  have h4 : (p.2 : ℝ) = q.2 := by
    have hpi := Real.pi_pos
    nlinarith
  exact Prod.ext h1 (Subtype.ext h4)

/-- The differential of the map `h ↦ exp (i (π / 4 + π h / 2))` of the interval into the circle
is injective at every point, also at the two end points. -/
theorem injective_mfderiv_circleThickeningAngle (z : unitInterval) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡 1)
      (fun h : unitInterval => Circle.exp (Real.pi / 4 + Real.pi * (h : ℝ) / 2)) z) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) z :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable hn _
  have haff : DifferentiableAt ℝ (fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) (z : ℝ) := by
    fun_prop
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi / 4 + Real.pi * (z : ℝ) / 2) :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt hn
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      ((fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) ∘ (Subtype.val : unitInterval → ℝ)) z =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) (z : ℝ)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) z) :=
    mfderiv_comp z haff.mdifferentiableAt hval
  have h2 : mfderiv (𝓡∂ 1) (𝓡 1)
      (Circle.exp ∘ ((fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) ∘
        (Subtype.val : unitInterval → ℝ))) z =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi / 4 + Real.pi * (z : ℝ) / 2)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
          ((fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) ∘ (Subtype.val : unitInterval → ℝ)) z) :=
    mfderiv_comp z hexp (haff.mdifferentiableAt.comp z hval)
  have h3 : (fun h : unitInterval => Circle.exp (Real.pi / 4 + Real.pi * (h : ℝ) / 2)) =
      Circle.exp ∘ ((fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) ∘
        (Subtype.val : unitInterval → ℝ)) := rfl
  rw [h3, h2, h1]
  have h4 : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi / 4 + Real.pi * (z : ℝ) / 2)) := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1),
        B = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (Real.pi / 4 + Real.pi * (z : ℝ) / 2) := ⟨_, rfl⟩
    rw [← hB]
    refine Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (A := B) (by simp) ?_
    rw [hB]
    exact Manifold.mfderiv_circleExp_ne_zero _
  have h5 : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) (z : ℝ)) := by
    rw [mfderiv_eq_fderiv]
    have h6 : HasDerivAt (fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) (Real.pi / 2) (z : ℝ) := by
      have h7 := ((hasDerivAt_id (z : ℝ)).const_mul Real.pi).div_const 2
      simpa using h7.const_add (Real.pi / 4)
    have h7 : ∀ a : ℝ, fderiv ℝ (fun s : ℝ => Real.pi / 4 + Real.pi * s / 2) (z : ℝ) a =
        a * (Real.pi / 2) := fun a => by
      rw [fderiv_eq_smul_deriv, h6.deriv, smul_eq_mul]
    intro (a : ℝ) (b : ℝ) hab
    have h8 : a * (Real.pi / 2) = b * (Real.pi / 2) := by
      rw [← h7 a, ← h7 b]
      exact hab
    have hpi : Real.pi / 2 ≠ 0 := by positivity
    have h9 : a = b := mul_right_cancel₀ hpi h8
    exact h9
  exact h4.comp (h5.comp (Virtual.Witnesses.mfderiv_val_injective z))

/-- The differential of the map of the thickened surface into the product of the surface with the
circle is injective at every point, also at the points of the two boundary surfaces. -/
theorem injective_mfderiv_circleThickening (P : SurfaceLink) (x : P.S × unitInterval) :
    Function.Injective
      (mfderiv (P.model.prod (𝓡∂ 1)) (P.model.prod (𝓡 1)) P.circleThickening x) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : MDifferentiableAt P.model P.model (id : P.S → P.S) x.1 := mdifferentiableAt_id
  have h2 : MDifferentiableAt (𝓡∂ 1) (𝓡 1)
      (fun h : unitInterval => Circle.exp (Real.pi / 4 + Real.pi * (h : ℝ) / 2)) x.2 :=
    ((contMDiff_circleExp (m := ∞)).comp contMDiff_circleThickeningAngle).mdifferentiableAt hn
  have h3 : P.circleThickening = Prod.map (id : P.S → P.S)
      (fun h : unitInterval => Circle.exp (Real.pi / 4 + Real.pi * (h : ℝ) / 2)) := rfl
  rw [h3, mfderiv_prodMap h1 h2]
  intro v w hvw
  have h4 : mfderiv P.model P.model (id : P.S → P.S) x.1 v.1 =
      mfderiv P.model P.model (id : P.S → P.S) x.1 w.1 := congrArg Prod.fst hvw
  have h5 := injective_mfderiv_circleThickeningAngle x.2 (congrArg Prod.snd hvw)
  rw [mfderiv_id] at h4
  exact Prod.ext h4 h5

end Virtual.SurfaceLink
