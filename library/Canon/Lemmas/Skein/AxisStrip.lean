/-
Smooth maps of the plane that run along the first axis of three-space are germs of strips.
-/
import Canon.Lemmas.Skein.TwistCount

/-!
# Strips along the axis

A smooth map of the plane into `ℝ³` that is the flat strip for `2 ≤ |t|`, runs along the first
coordinate axis for `s = 0`, and whose derivative across the axis never points along the axis, is
a germ of a strip of the standard ball (`Skein.StripSurgery.IsStripOn 0`).

## Main statements

* `Skein.StripSurgery.fderiv_apply_of_axis`: the derivative along the axis of a map that runs
  along the axis.
* `Skein.StripSurgery.injective_fderiv_of_axis`: the differential on the axis is injective when
  the derivative across the axis does not point along the axis.
* `Skein.StripSurgery.isStripOn_zero_of_axis`: such a map is a germ of a strip.

That a germ of a strip along the axis is joined to an angle strip is
`Skein.StripSurgery.exists_stripIsotopic_angleStrip` of `Canon.Lemmas.Skein.StripAngle`.
-/

open Set
open scoped ContDiff

namespace Skein.StripSurgery

/-- A differentiable map of the plane into `ℝ³` that runs along the first axis for `s = 0` has
the derivative `(1, 0, 0)` along the axis. -/
theorem fderiv_apply_of_axis {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hT : DifferentiableAt ℝ T (t, 0))
    (haxis : ∀ τ, T (τ, 0) = τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
    fderiv ℝ T (t, 0) (1, 0) = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have d1 : HasDerivAt (fun τ : ℝ => T (τ, 0)) (fderiv ℝ T (t, 0) (1, 0)) t :=
    hT.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ)))
  have d2 : HasDerivAt (fun τ : ℝ => T (τ, 0)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
    have e : (fun τ : ℝ => T (τ, 0)) =
        fun τ => τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := funext haxis
    rw [e]
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  exact d1.unique d2

/-- A differentiable map of the plane into `ℝ³` that runs along the first axis for `s = 0` and
whose derivative `v` across the axis at the point `t` does not point along the axis has an
injective differential at `(t, 0)`. -/
theorem injective_fderiv_of_axis {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hT : DifferentiableAt ℝ T (t, 0))
    (haxis : ∀ τ, T (τ, 0) = τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : HasDerivAt (fun σ : ℝ => T (t, σ)) v 0)
    (hne : ¬(v 1 = 0 ∧ v 2 = 0)) : Function.Injective (fderiv ℝ T (t, 0)) := by
  have h1 := fderiv_apply_of_axis hT haxis
  have h2 : fderiv ℝ T (t, 0) (0, 1) = v :=
    (hT.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))).unique hv
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  have hdecomp : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hdecomp, map_add, map_smul, map_smul, h1, h2] at hab
  have c0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hab
  have c1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hab
  have c2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hab
  simp at c0 c1 c2
  have hb : b = 0 := by
    by_contra hb
    exact hne ⟨c1.resolve_left hb, c2.resolve_left hb⟩
  rw [hb] at c0
  simp at c0
  rw [c0, hb]
  rfl

/-- **Germs of strips along the axis.**  A smooth map of the plane into `ℝ³` that is the flat
strip for `2 ≤ |t|`, runs along the first axis for `s = 0`, and whose derivative across the axis
does not point along the axis at the points `|t| ≤ 3`, is a germ of a strip of the standard
ball. -/
theorem isStripOn_zero_of_axis {T : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hT : ContDiff ℝ ∞ T)
    (hflat : ∀ t s, 2 ≤ |t| → T (t, s) = !₂[t, s / 4, 0])
    (haxis : ∀ τ, T (τ, 0) = τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (hv : ∀ t ∈ Icc (-3 : ℝ) 3, ∃ v : EuclideanSpace ℝ (Fin 3),
      HasDerivAt (fun σ : ℝ => T (t, σ)) v 0 ∧ ¬(v 1 = 0 ∧ v 2 = 0)) : IsStripOn 0 T ℓ where
  contDiff := hT
  flat := hflat
  contDiff_loop j := j.elim0
  loop_add_one j := j.elim0
  mem t ht s hs k := by
    obtain rfl : s = 0 := abs_nonpos_iff.1 hs
    rw [haxis]
    fin_cases k
    · simpa using abs_le.2 ht
    · simp
    · simp
  inj t _ t' _ s s' hs hs' heq := by
    obtain rfl : s = 0 := abs_nonpos_iff.1 hs
    obtain rfl : s' = 0 := abs_nonpos_iff.1 hs'
    rw [haxis, haxis] at heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) heq
    simp at h0
    exact ⟨h0, rfl⟩
  injective_fderiv t ht s hs := by
    obtain rfl : s = 0 := abs_nonpos_iff.1 hs
    obtain ⟨v, hv1, hv2⟩ := hv t ht
    exact injective_fderiv_of_axis ((hT.differentiable (by simp)) _) haxis hv1 hv2
  loop_mem j := j.elim0
  loop_inj j := j.elim0
  loop_injective_fderiv j := j.elim0
  loop_ne j := j.elim0

end Skein.StripSurgery
