import Canon.Lemmas.Skein.CylinderBands

/-!
# A round cylinder that stops being immersed at its edges

The round cylinder with width coordinate `3 t - t ^ 3` is a smooth periodic band, injective on
the closed strip `ℝ × [-1, 1]` up to the period, whose differential is injective exactly at the
points with `|t| ≠ 1`: it is an immersion inside the strip but not along its two edges.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- The round cylinder with width coordinate `3 t - t ^ 3`. -/
def edgeFlatCylinder (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (unitCircleCurve p.1, 3 * p.2 - p.2 ^ 3)

theorem contMDiff_edgeFlatCylinder :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ edgeFlatCylinder :=
  ContMDiff.prodMk
    ((contMDiff_iff_contDiff.2 contDiff_unitCircleCurve).comp
      (contMDiff_iff_contDiff.2 contDiff_fst))
    (contMDiff_iff_contDiff.2 (by fun_prop))

theorem edgeFlatCylinder_add_one (s t : ℝ) :
    edgeFlatCylinder (s + 1, t) = edgeFlatCylinder (s, t) := by
  simp only [edgeFlatCylinder, unitCircleCurve_add_one s]

/-- On the closed strip two points have the same image only if their second coordinates agree and
their first coordinates differ by an integer. -/
theorem edgeFlatCylinder_eq_iff {s t s' t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (h : edgeFlatCylinder (s, t) = edgeFlatCylinder (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine ⟨?_, unitCircleCurve_eq_iff.1 h1⟩
  obtain ⟨ha, hb⟩ := abs_le.1 ht
  obtain ⟨ha', hb'⟩ := abs_le.1 ht'
  by_contra hne
  have h3 : t ^ 2 + t * t' + t' ^ 2 = 3 :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination (-1 : ℝ) * h2)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne), mul_self_nonneg (t + t')]

/-- The differential is that of the round cylinder after `(v, w) ↦ (v, (3 - 3 t ^ 2) w)`. -/
theorem mfderiv_edgeFlatCylinder (p v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) edgeFlatCylinder p v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (verticalBand unitCircleCurve (fun _ => 0) 1) (p.1, 3 * p.2 - p.2 ^ 3)
        ((v.1, (3 - 3 * p.2 ^ 2) * v.2) : ℝ × ℝ) := by
  have hg : HasDerivAt (fun t : ℝ => 3 * t - t ^ 3) (3 - 3 * p.2 ^ 2) p.2 := by
    have h := ((hasDerivAt_id' p.2).const_mul 3).fun_sub (hasDerivAt_pow 3 p.2)
    simpa using h
  have hκ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, 3 * q.2 - q.2 ^ 3))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((3 - 3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk
      (hg.comp_hasFDerivAt (h₂ := fun x : ℝ => 3 * x - x ^ 3) p
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
  have hfun : edgeFlatCylinder =
      verticalBand unitCircleCurve (fun _ => 0) 1 ∘ fun q : ℝ × ℝ => (q.1, 3 * q.2 - q.2 ^ 3) := by
    funext q
    simp [edgeFlatCylinder, verticalBand]
  have hvB : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (verticalBand unitCircleCurve (fun _ => 0) 1) (p.1, 3 * p.2 - p.2 ^ 3) :=
    (contMDiff_verticalBand (contMDiff_iff_contDiff.2 contDiff_unitCircleCurve)
      contDiff_const 1).mdifferentiableAt (by simp)
  rw [hfun, mfderiv_comp p hvB hκ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hκ.fderiv]
  rfl

/-- Off the edges the differential is injective. -/
theorem injective_mfderiv_edgeFlatCylinder {p : ℝ × ℝ} (hp : |p.2| < 1) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) edgeFlatCylinder p) := by
  intro v w hvw
  have hinj := mfderiv_verticalBand_injective (I := 𝓘(ℝ, ℝ × ℝ)) (γ := unitCircleCurve)
    (h := fun _ => 0) (r := 1) one_ne_zero (p := (p.1, 3 * p.2 - p.2 ^ 3))
    ((contMDiff_iff_contDiff.2 contDiff_unitCircleCurve).mdifferentiableAt (by simp))
    (differentiableAt_const _) (mfderiv_unitCircleCurve_ne_zero _)
  have h1 := hinj ((mfderiv_edgeFlatCylinder p v).symm.trans
    (hvw.trans (mfderiv_edgeFlatCylinder p w)))
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only at h2 h3
  have h4 : (3 - 3 * p.2 ^ 2) ≠ 0 := by
    have h5 := sq_lt_one_iff_abs_lt_one p.2 |>.2 hp
    intro h0
    linarith
  exact Prod.ext h2 (mul_left_cancel₀ h4 h3)

/-- At the edge `t = 1` the differential is not injective. -/
theorem not_injective_mfderiv_edgeFlatCylinder (s : ℝ) :
    ¬Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) edgeFlatCylinder (s, 1)) := by
  intro h
  have h1 := mfderiv_edgeFlatCylinder (s, 1) (0, 1)
  have h2 : ((((0 : ℝ), (1 : ℝ)) : ℝ × ℝ).1, (3 - 3 * ((s, (1 : ℝ)) : ℝ × ℝ).2 ^ 2) *
      (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ).2) = (0 : ℝ × ℝ) := by
    simp
  have h3 := h ((h1.trans ((congrArg _ h2).trans (map_zero _))).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h3)

end Skein
