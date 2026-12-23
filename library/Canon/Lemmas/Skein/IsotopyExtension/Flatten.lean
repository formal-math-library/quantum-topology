/-
Moving a nearly flat surface of `ℝ³` by perturbations of the identity.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Carry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flattening and pushing a surface in `ℝ³`

Let `g (w, a)` be a smooth family of maps of the plane into `ℝ³`, indexed by a time `w`, which at
time `0` is the inclusion of the plane `z = 0` on a ball.  Given two smooth functions `τ₁`, `τ₂`
of the plane which agree outside a smaller ball, the surfaces `a ↦ g (v * τ₁ a, a)` and
`a ↦ g (v * τ₂ a, a)` are related, for all small `v`, by a compactly supported isotopy of `ℝ³`
read through a diffeomorphism of `ℝ³` which flattens the first surface.

Both maps are perturbations of the identity by a displacement with small Lipschitz constant: the
flattening map is `y ↦ y + η y • (g (v * τ₁ (π y), π y) - ι (π y))`, where `π` is the projection
onto the plane, `ι` its inclusion and `η` a bump function, and the isotopy adds, in the flattened
coordinates, the displacement from the first surface towards the second, cut off by a second bump
function.

## Main definitions and results

* `Skein.planeIncl`, `Skein.planeProj`: the inclusion of the plane `z = 0` and the projection
  onto it.
* `Skein.exists_flatten_push`: the flattening diffeomorphism and the isotopy.
-/

open scoped Manifold ContDiff Topology NNReal

open Set Metric

noncomputable section

namespace Skein

open BallStandard Fibred

/-- The inclusion of the plane as the plane `z = 0` of `ℝ³`. -/
def planeIncl : ℝ × ℝ →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The projection of `ℝ³` onto the plane of the first two coordinates. -/
def planeProj : E3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 3))

@[simp]
theorem planeIncl_apply_zero (a : ℝ × ℝ) : planeIncl a 0 = a.1 := by
  simp [planeIncl]

@[simp]
theorem planeIncl_apply_one (a : ℝ × ℝ) : planeIncl a 1 = a.2 := by
  simp [planeIncl]

@[simp]
theorem planeIncl_apply_two (a : ℝ × ℝ) : planeIncl a 2 = 0 := by
  simp [planeIncl]

@[simp]
theorem planeProj_apply (y : E3) : planeProj y = (y 0, y 1) :=
  rfl

/-- The projection undoes the inclusion. -/
@[simp]
theorem planeProj_planeIncl (a : ℝ × ℝ) : planeProj (planeIncl a) = a := by
  simp

/-- A point of the plane `z = 0` is the inclusion of its projection. -/
theorem planeIncl_planeProj {y : E3} (hy : y 2 = 0) : planeIncl (planeProj y) = y := by
  ext k
  fin_cases k
  · simp
  · simp
  · simp [hy]

/-- The projection of a point onto the plane `z = 0` is not longer than the point. -/
theorem norm_planeIncl_planeProj_le (y : E3) : ‖planeIncl (planeProj y)‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  apply Real.sqrt_le_sqrt
  simp only [planeIncl_apply_zero, planeIncl_apply_one, planeIncl_apply_two, planeProj_apply,
    norm_zero]
  nlinarith [sq_nonneg ‖y 2‖]

/-- The flattening displacement: at the point `y` and the time `v`, the bump function `η` times
the difference between the point `g (v * τ (π y), π y)` of the surface and the point `ι (π y)`
of the plane below `y`. -/
def flattenDisp (g : ℝ × ℝ × ℝ → E3) (τ : ℝ × ℝ → ℝ) (η : E3 → ℝ) (z : ℝ × E3) : E3 :=
  η z.2 • (g (z.1 * τ (planeProj z.2), planeProj z.2) - planeIncl (planeProj z.2))

/-- The flattening displacement is smooth. -/
theorem contDiff_flattenDisp {g : ℝ × ℝ × ℝ → E3} (hg : ContDiff ℝ ∞ g) {τ : ℝ × ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) {η : E3 → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (flattenDisp g τ η) := by
  have hπs : ContDiff ℝ ∞ fun z : ℝ × E3 => planeProj z.2 := planeProj.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : ℝ × E3 => η z.2 := hη.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × E3 => (z.1 * τ (planeProj z.2), planeProj z.2) :=
    (contDiff_fst.mul (hτ.comp hπs)).prodMk hπs
  have h3 : ContDiff ℝ ∞ fun z : ℝ × E3 => g (z.1 * τ (planeProj z.2), planeProj z.2) :=
    hg.comp h2
  exact h1.smul (h3.sub (planeIncl.contDiff.comp hπs))

/-- The pushing displacement: at the point `y` and the pair of times `(v, w)`, the bump function
`θ` times the difference between the point of the surface at the time
`v * τ₁ + w * (τ₂ - τ₁)`, read through the map `Q (v, ·)`, and the point `ι (π y)` of the plane
below `y`. -/
def surfacePushDisp (g : ℝ × ℝ × ℝ → E3) (τ₁ τ₂ : ℝ × ℝ → ℝ) (θ : E3 → ℝ) (Q : ℝ × E3 → E3)
    (z : (ℝ × ℝ) × E3) : E3 :=
  θ z.2 • (Q (z.1.1, g (z.1.1 * τ₁ (planeProj z.2) +
    z.1.2 * (τ₂ (planeProj z.2) - τ₁ (planeProj z.2)), planeProj z.2)) -
      planeIncl (planeProj z.2))

/-- The pushing displacement is smooth. -/
theorem contDiff_surfacePushDisp {g : ℝ × ℝ × ℝ → E3} (hg : ContDiff ℝ ∞ g)
    {τ₁ τ₂ : ℝ × ℝ → ℝ} (hτ₁ : ContDiff ℝ ∞ τ₁) (hτ₂ : ContDiff ℝ ∞ τ₂) {θ : E3 → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {Q : ℝ × E3 → E3} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (surfacePushDisp g τ₁ τ₂ θ Q) := by
  have hπ' : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => planeProj z.2 :=
    planeProj.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => θ z.2 := hθ.comp contDiff_snd
  have hv : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => z.1.1 := contDiff_fst.comp contDiff_fst
  have hw : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => z.1.2 := contDiff_snd.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => (z.1.1 * τ₁ (planeProj z.2) +
      z.1.2 * (τ₂ (planeProj z.2) - τ₁ (planeProj z.2)), planeProj z.2) :=
    ((hv.mul (hτ₁.comp hπ')).add (hw.mul ((hτ₂.comp hπ').sub (hτ₁.comp hπ')))).prodMk hπ'
  have h3 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => g (z.1.1 * τ₁ (planeProj z.2) +
      z.1.2 * (τ₂ (planeProj z.2) - τ₁ (planeProj z.2)), planeProj z.2) := hg.comp h2
  have h4 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => (z.1.1, g (z.1.1 * τ₁ (planeProj z.2) +
      z.1.2 * (τ₂ (planeProj z.2) - τ₁ (planeProj z.2)), planeProj z.2)) := hv.prodMk h3
  have h5 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × E3 => Q (z.1.1, g (z.1.1 * τ₁ (planeProj z.2) +
      z.1.2 * (τ₂ (planeProj z.2) - τ₁ (planeProj z.2)), planeProj z.2)) := hQ.comp h4
  exact h1.smul (h5.sub (planeIncl.contDiff.comp hπ'))

/-- **The flattening family.**  Let `g` be a smooth map of `ℝ × ℝ²` into `ℝ³` with
`g (0, a) = ι a` for the points `a` of the plane with `‖ι a‖ ≤ 5`, and `τ` a smooth function of
the plane.  There is a compactly supported isotopy `P` of `ℝ³` such that for all small `v` the
map `P v` sends the point `ι a` of the plane, `‖ι a‖ ≤ 4`, to the point `g (v * τ a, a)`, and
maps the ball of radius `3` into the ball of radius `7 / 2`. -/
theorem exists_flatten_family {g : ℝ × ℝ × ℝ → E3} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 5 → g (0, a) = planeIncl a)
    {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ∃ P : ℝ → E3 → E3, IsCompactIsotopy P (closedBall 0 5) ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ v, |v| < ε → ∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 4 → P v (planeIncl a) = g (v * τ a, a)) ∧
      ∀ v, |v| < ε → ∀ y, ‖y‖ ≤ 3 → ‖P v y‖ ≤ 7 / 2 := by
  let η : ContDiffBump (0 : E3) := ⟨4, 5, by norm_num, by norm_num⟩
  have hη1 : ∀ y : E3, ‖y‖ ≤ 4 → η y = 1 := fun y hy =>
    η.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
  have hη0 : ∀ y : E3, 5 ≤ ‖y‖ → η y = 0 := fun y hy =>
    η.zero_of_le_dist (by rw [dist_zero_right]; exact hy)
  have hds : ContDiff ℝ ∞ (flattenDisp g τ η) := contDiff_flattenDisp hg hτ η.contDiff
  have hd0 : ∀ y, flattenDisp g τ η (0, y) = 0 := by
    intro y
    by_cases hy : ‖y‖ ≤ 5
    · have h1 : g (0, planeProj y) = planeIncl (planeProj y) :=
        hg0 _ ((norm_planeIncl_planeProj_le y).trans hy)
      simp only [flattenDisp, zero_mul, h1, sub_self, smul_zero]
    · simp only [flattenDisp, hη0 y (le_of_not_ge hy), zero_smul]
  have hdK : ∀ v y, y ∉ closedBall (0 : E3) 5 → flattenDisp g τ η (v, y) = 0 := by
    intro v y hy
    have hy' : 5 ≤ ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact hy.le
    simp only [flattenDisp, hη0 y hy', zero_smul]
  obtain ⟨ε₁, hε₁, hlip₁⟩ := exists_pos_forall_lipschitzWith hds (isCompact_closedBall 0 5)
    hdK hd0 (c := 1 / 2) (by norm_num)
  obtain ⟨ε₂, hε₂, hsmall⟩ := exists_pos_forall_norm_lt hds.continuous
    (isCompact_closedBall (0 : E3) 5) hd0 (δ := 1 / 2) (by norm_num)
  -- the clamp of the parameter
  let β : ContDiffBump (0 : ℝ) := ⟨ε₁ / 2, ε₁, by positivity, by linarith⟩
  have hcls : ContDiff ℝ ∞ fun v : ℝ => v * β v := contDiff_id.mul β.contDiff
  have hcl_lt : ∀ v : ℝ, ‖v * β v‖ < ε₁ := by
    intro v
    by_cases hv : |v| < ε₁
    · have h1 : |v * β v| ≤ |v| := by
        rw [abs_mul, abs_of_nonneg β.nonneg]
        exact mul_le_of_le_one_right (abs_nonneg v) β.le_one
      rw [Real.norm_eq_abs]
      exact h1.trans_lt hv
    · have h1 : β v = 0 := β.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact le_of_not_gt hv)
      rw [h1, mul_zero, norm_zero]
      exact hε₁
  have hcl_eq : ∀ v : ℝ, |v| ≤ ε₁ / 2 → v * β v = v := by
    intro v hv
    have h1 : β v = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hv)
    rw [h1, mul_one]
  have hiso : IsCompactIsotopy (fun s y => y + flattenDisp g τ η (s * β s, y))
      (closedBall 0 5) := by
    refine isCompactIsotopy_id_add (d := fun s y => flattenDisp g τ η (s * β s, y)) ?_
      (fun y => ?_) (isCompact_closedBall _ _) (fun s y hy => hdK _ y hy) (c := 1 / 2)
      (by norm_num) (fun s => hlip₁ (s * β s) (hcl_lt s))
    · exact hds.comp ((hcls.comp contDiff_fst).prodMk contDiff_snd)
    · rw [zero_mul, hd0]
  refine ⟨_, hiso, min (ε₁ / 2) ε₂, lt_min (by positivity) hε₂, fun v hv a ha => ?_,
    fun v hv y hy => ?_⟩
  · have hv1 : |v| ≤ ε₁ / 2 := (hv.trans_le (min_le_left _ _)).le
    simp only [flattenDisp, hcl_eq v hv1, planeProj_planeIncl, hη1 _ ha, one_smul]
    abel
  · have hv1 : |v| ≤ ε₁ / 2 := (hv.trans_le (min_le_left _ _)).le
    have hv2 : ‖v‖ < ε₂ := by
      rw [Real.norm_eq_abs]
      exact hv.trans_le (min_le_right _ _)
    have h1 : ‖flattenDisp g τ η (v * β v, y)‖ < 1 / 2 := by
      rw [hcl_eq v hv1]
      exact hsmall v hv2 y (mem_closedBall_zero_iff.2 (hy.trans (by norm_num)))
    calc ‖y + flattenDisp g τ η (v * β v, y)‖ ≤ ‖y‖ + ‖flattenDisp g τ η (v * β v, y)‖ :=
          norm_add_le _ _
      _ ≤ 3 + 1 / 2 := add_le_add hy h1.le
      _ = 7 / 2 := by norm_num

/-- **Flattening and pushing.**  Let `g` be a smooth map of `ℝ × ℝ²` into `ℝ³` with
`g (0, a) = ι a` for the points `a` of the plane with `‖ι a‖ ≤ 5`, and `τ₁`, `τ₂` smooth
functions of the plane which agree at the points with `2 < ‖ι a‖`.  For all small `v` there are
a diffeomorphism `P` of `ℝ³` and an isotopy `D` of `ℝ³` with support in the ball of radius `3`
such that, for the points `a` of the plane with `‖ι a‖ ≤ 4`, `P (ι a) = g (v * τ₁ a, a)` and
`P (D 1 (ι a)) = g (v * τ₂ a, a)`; moreover `P` maps the ball of radius `3` into the ball of
radius `7 / 2`. -/
theorem exists_flatten_push {g : ℝ × ℝ × ℝ → E3} (hg : ContDiff ℝ ∞ g)
    (hg0 : ∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 5 → g (0, a) = planeIncl a)
    {τ₁ τ₂ : ℝ × ℝ → ℝ} (hτ₁ : ContDiff ℝ ∞ τ₁) (hτ₂ : ContDiff ℝ ∞ τ₂)
    (hτ : ∀ a : ℝ × ℝ, 2 < ‖planeIncl a‖ → τ₂ a = τ₁ a) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∃ (P : E3 → E3) (D : ℝ → E3 → E3),
      ContDiff ℝ ∞ P ∧ Function.Bijective P ∧
      (∀ y, ∃ P' : E3 ≃L[ℝ] E3, HasFDerivAt P (P' : E3 →L[ℝ] E3) y) ∧
      IsCompactIsotopy D (closedBall 0 3) ∧
      (∀ y, ‖y‖ ≤ 3 → ‖P y‖ ≤ 7 / 2) ∧
      (∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 4 → P (planeIncl a) = g (v * τ₁ a, a)) ∧
      ∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 4 → P (D 1 (planeIncl a)) = g (v * τ₂ a, a) := by
  obtain ⟨Pf, hPfiso, ε₁, hε₁, hflat, hbound⟩ := exists_flatten_family hg hg0 hτ₁
  let θ : ContDiffBump (0 : E3) := ⟨2, 3, by norm_num, by norm_num⟩
  have hθ1 : ∀ y : E3, ‖y‖ ≤ 2 → θ y = 1 := fun y hy =>
    θ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
  have hθ0 : ∀ y : E3, 3 ≤ ‖y‖ → θ y = 0 := fun y hy =>
    θ.zero_of_le_dist (by rw [dist_zero_right]; exact hy)
  -- the inverses of the flattening maps
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ × E3 → E3, Q = fun z => Function.invFun (Pf z.1) z.2 := ⟨_, rfl⟩
  have hQs : ContDiff ℝ ∞ Q := by
    rw [hQdef]
    exact hPfiso.symm.1
  have hQl : ∀ s y, Q (s, Pf s y) = y := fun s y => by
    rw [hQdef]
    exact Function.leftInverse_invFun (hPfiso.2.2.1 s).1 y
  have hQr : ∀ s y, Pf s (Q (s, y)) = y := fun s y => by
    rw [hQdef]
    exact Function.rightInverse_invFun (hPfiso.2.2.1 s).2 y
  have hPf0 : ∀ y, Pf 0 y = y := hPfiso.2.1
  have hds : ContDiff ℝ ∞ (surfacePushDisp g τ₁ τ₂ θ Q) :=
    contDiff_surfacePushDisp hg hτ₁ hτ₂ θ.contDiff hQs
  have hd0 : ∀ y, surfacePushDisp g τ₁ τ₂ θ Q (0, y) = 0 := by
    intro y
    by_cases hy : ‖y‖ ≤ 3
    · have h1 : g (0, planeProj y) = planeIncl (planeProj y) :=
        hg0 _ ((norm_planeIncl_planeProj_le y).trans (hy.trans (by norm_num)))
      have h2 : Q (0, planeIncl (planeProj y)) = planeIncl (planeProj y) := by
        conv_lhs => rw [← hPf0 (planeIncl (planeProj y))]
        exact hQl 0 _
      simp only [surfacePushDisp, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, h1, h2,
        sub_self, smul_zero]
    · simp only [surfacePushDisp, hθ0 y (le_of_not_ge hy), zero_smul]
  have hdK : ∀ p y, y ∉ closedBall (0 : E3) 3 → surfacePushDisp g τ₁ τ₂ θ Q (p, y) = 0 := by
    intro p y hy
    have hy' : 3 ≤ ‖y‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hy
      exact hy.le
    simp only [surfacePushDisp, hθ0 y hy', zero_smul]
  obtain ⟨ε₂, hε₂, hlip₂⟩ := exists_pos_forall_lipschitzWith hds (isCompact_closedBall 0 3)
    hdK hd0 (c := 1 / 2) (by norm_num)
  -- the small parameters
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), |v| < min ε₁ ε₂ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε₁ hε₂)] with v hv
    rwa [mem_ball_zero_iff, Real.norm_eq_abs] at hv
  filter_upwards [hev] with v hv
  have hv1 : |v| < ε₁ := hv.trans_le (min_le_left _ _)
  have hv2 : |v| < ε₂ := hv.trans_le (min_le_right _ _)
  have hflatv := hflat v hv1
  -- the isotopy
  have hiso : IsCompactIsotopy
      (fun s y => y + surfacePushDisp g τ₁ τ₂ θ Q ((v, Real.smoothTransition s * v), y))
      (closedBall 0 3) := by
    refine isCompactIsotopy_id_add
      (d := fun s y => surfacePushDisp g τ₁ τ₂ θ Q ((v, Real.smoothTransition s * v), y))
      ?_ (fun y => ?_) (isCompact_closedBall _ _) (fun s y hy => hdK _ y hy) (c := 1 / 2)
      (by norm_num) (fun s => hlip₂ _ ?_)
    · have h1 : ContDiff ℝ ∞ fun z : ℝ × E3 => Real.smoothTransition z.1 * v :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const
      have h2 : ContDiff ℝ ∞ fun z : ℝ × E3 => ((v, Real.smoothTransition z.1 * v), z.2) :=
        (contDiff_const.prodMk h1).prodMk contDiff_snd
      exact hds.comp h2
    · by_cases hy : ‖y‖ ≤ 3
      · have h1 := hflatv (planeProj y)
          ((norm_planeIncl_planeProj_le y).trans (hy.trans (by norm_num)))
        have h2 : Q (v, g (v * τ₁ (planeProj y), planeProj y)) = planeIncl (planeProj y) := by
          rw [← h1]
          exact hQl v _
        simp only [surfacePushDisp, Real.smoothTransition.zero, zero_mul, add_zero, h2, sub_self,
          smul_zero]
      · simp only [surfacePushDisp, hθ0 y (le_of_not_ge hy), zero_smul]
    · rw [Prod.norm_def, max_lt_iff]
      refine ⟨by rwa [Real.norm_eq_abs], ?_⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact (mul_le_of_le_one_left (abs_nonneg v) (Real.smoothTransition.le_one s)).trans_lt hv2
  refine ⟨Pf v, _, contDiff_of_contDiff_uncurry hPfiso.1 v, hPfiso.2.2.1 v, hPfiso.2.2.2.1 v,
    hiso, hbound v hv1, hflatv, fun a ha => ?_⟩
  simp only [surfacePushDisp, Real.smoothTransition.one, one_mul, planeProj_planeIncl]
  by_cases ha2 : ‖planeIncl a‖ ≤ 2
  · rw [hθ1 _ ha2, one_smul, add_sub_cancel, hQr]
    congr 2
    ring
  · have h1 : τ₂ a = τ₁ a := hτ a (not_le.1 ha2)
    have h2 : Q (v, g (v * τ₁ a + v * (τ₂ a - τ₁ a), a)) = planeIncl a := by
      rw [h1, sub_self, mul_zero, add_zero, ← hflatv a ha]
      exact hQl v _
    rw [h2, sub_self, smul_zero, add_zero, hflatv a ha, h1]

end Skein
