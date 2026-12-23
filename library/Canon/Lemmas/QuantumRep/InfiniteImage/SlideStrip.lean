/-
A straight strip, twisted about the first axis, slides back to a strip turning about its own
centre line.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.AxisTwist
import Canon.Lemmas.Skein.StripTurn

/-!
# Sliding a twisted strip back

Let a strip of `ℝ³` have its cross-section at the parameter `t` in the plane of first coordinate
`Y t`: the segment with centre `P t` and half-width vector `(w, 0)`.  A twist about the first
axis (`Surface.axisTwist`) turns this cross-section about the axis by an angle `θ t`; the result
is the segment with centre `P t` turned by `θ t` and half-width vector `(w, 0)` turned by `θ t`.
Moving the centre back along a straight line while the direction of the half-width vector goes
from the angle `θ t` to any other angle `θ' t` gives a one-parameter family of strips,
`Skein.StripTurn.slideStrip`, from the twisted strip to the strip over the original centre line
whose half-width vectors are turned by `θ' t` (`Skein.StripTurn.graphStrip`).  Every strip of the
family is embedded and immersed where `Y` is, and the family does not move where both angles are
the same multiple of a full turn.

## Main definitions and results

* `Skein.StripTurn.slideStrip`, with its two ends `Skein.StripTurn.slideStrip_zero` and
  `Skein.StripTurn.slideStrip_one`.
* `Skein.StripTurn.slideStrip_mem_twistBall`: the family stays in a slab of a round ball which
  contains the squares about the centre line.
* `Skein.StripTurn.injOn_slideStrip`, `Skein.StripTurn.injective_fderiv_slideStrip`: the strips
  are embedded and immersed.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Skein

namespace StripTurn

/-- The strips between a straight strip twisted about the first axis and the strip turning about
the original centre line: at the time `u` and the parameter `t`, the cross-section lies in the
plane of first coordinate `Y t`; its centre is the point dividing, in the ratio `u : 1 - u`, the
segment from the centre `P t` turned by the angle `θ t` about the first axis to `P t`, and its
half-width vector is `(w, 0)` turned by the angle `(1 - u) θ t + u θ' t`. -/
def slideStrip (Y : ℝ → ℝ) (P : ℝ → ℝ × ℝ) (θ θ' : ℝ → ℝ) (w : ℝ) (q : ℝ × ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[Y q.2.1,
    (1 - q.1) * (Real.cos (θ q.2.1) * (P q.2.1).1 - Real.sin (θ q.2.1) * (P q.2.1).2) +
      q.1 * (P q.2.1).1 + q.2.2 * (w * Real.cos ((1 - q.1) * θ q.2.1 + q.1 * θ' q.2.1)),
    (1 - q.1) * (Real.sin (θ q.2.1) * (P q.2.1).1 + Real.cos (θ q.2.1) * (P q.2.1).2) +
      q.1 * (P q.2.1).2 + q.2.2 * (w * Real.sin ((1 - q.1) * θ q.2.1 + q.1 * θ' q.2.1))]

variable {Y : ℝ → ℝ} {P : ℝ → ℝ × ℝ} {θ θ' : ℝ → ℝ} {w : ℝ}

/-- At the time `0` the strip is the straight strip twisted about the first axis. -/
theorem slideStrip_zero (Y : ℝ → ℝ) (P : ℝ → ℝ × ℝ) (ϑ θ' : ℝ → ℝ) (w t s : ℝ) :
    slideStrip Y P (fun t => ϑ (Y t)) θ' w (0, t, s) =
      Surface.axisTwist ϑ !₂[Y t, (P t).1 + s * w, (P t).2] := by
  ext i
  fin_cases i
  · simp [slideStrip, Surface.axisTwist_apply]
  · simp [slideStrip, Surface.axisTwist_apply]
    ring
  · simp [slideStrip, Surface.axisTwist_apply]
    ring

/-- At the time `1` the strip runs over the original centre line, with the half-width vectors
turned by the angles `θ'`. -/
theorem slideStrip_one (Y : ℝ → ℝ) (P : ℝ → ℝ × ℝ) (θ θ' : ℝ → ℝ) (w t s : ℝ) :
    slideStrip Y P θ θ' w (1, t, s) = graphStrip Y P (fun t => planeRot (θ' t) (w, 0)) (t, s) := by
  ext i
  fin_cases i
  · simp [slideStrip, graphStrip, planeRot]
  · simp [slideStrip, graphStrip, planeRot, -mul_eq_mul_left_iff]
    ring
  · simp [slideStrip, graphStrip, planeRot, -mul_eq_mul_left_iff]
    ring

/-- Where the first angle is `0` or a full turn, the centre of the cross-section does not
move. -/
theorem slideStrip_of_eq_zero_or {t : ℝ} (h' : θ t = 0 ∨ θ t = 2 * Real.pi) (u s : ℝ) :
    slideStrip Y P θ θ' w (u, t, s) =
      !₂[Y t, (P t).1 + s * (w * Real.cos ((1 - u) * θ t + u * θ' t)),
        (P t).2 + s * (w * Real.sin ((1 - u) * θ t + u * θ' t))] := by
  have hc : Real.cos (θ t) = 1 := by
    rcases h' with h' | h' <;> simp [h']
  have hs : Real.sin (θ t) = 0 := by
    rcases h' with h' | h' <;> simp [h']
  ext i
  fin_cases i
  · simp [slideStrip]
  · simp [slideStrip, hc, hs]
    ring
  · simp [slideStrip, hc, hs]
    ring

/-- Where both angles are `0`, or both a full turn, the strip does not move: it is the straight
strip. -/
theorem slideStrip_of_eq {t : ℝ} (h : θ t = θ' t) (h' : θ t = 0 ∨ θ t = 2 * Real.pi) (u s : ℝ) :
    slideStrip Y P θ θ' w (u, t, s) = !₂[Y t, (P t).1 + s * w, (P t).2] := by
  have e : (1 - u) * θ t + u * θ' t = θ t := by
    rw [← h]
    ring
  have hc : Real.cos (θ t) = 1 := by
    rcases h' with h' | h' <;> simp [h']
  have hs : Real.sin (θ t) = 0 := by
    rcases h' with h' | h' <;> simp [h']
  rw [slideStrip_of_eq_zero_or h', e, hc, hs, mul_one, mul_zero, mul_zero, add_zero]

/-- The strips stay in a slab of a round ball about the first axis which contains the squares
about the centre line through their cross-sections. -/
theorem slideStrip_mem_twistBall {δ r u t s : ℝ}
    (hsq : ∀ z₁ z₂ : ℝ, |z₁| ≤ |s * w| → |z₂| ≤ |s * w| →
      !₂[Y t, (P t).1 + z₁, (P t).2 + z₂] ∈ Surface.twistBall δ r)
    (hu : u ∈ Icc (0 : ℝ) 1) : slideStrip Y P θ θ' w (u, t, s) ∈ Surface.twistBall δ r := by
  set ψ : ℝ := (1 - u) * θ t + u * θ' t - θ t with hψ
  have hφ : (1 - u) * θ t + u * θ' t = θ t + ψ := by
    rw [hψ]
    ring
  have hle : ∀ x : ℝ, |x| ≤ 1 → |s * w * x| ≤ |s * w| := fun x hx => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h0 : Surface.axisTwist (fun _ => θ t)
      !₂[Y t, (P t).1 + s * w * Real.cos ψ, (P t).2 + s * w * Real.sin ψ] ∈
        Surface.twistBall δ r :=
    Surface.axisTwist_mem_twistBall _
      (hsq _ _ (hle _ (Real.abs_cos_le_one ψ)) (hle _ (Real.abs_sin_le_one ψ)))
  have h1 : !₂[Y t, (P t).1 + s * w * Real.cos (θ t + ψ), (P t).2 + s * w * Real.sin (θ t + ψ)] ∈
      Surface.twistBall δ r :=
    hsq _ _ (hle _ (Real.abs_cos_le_one _)) (hle _ (Real.abs_sin_le_one _))
  have hconv := (Surface.convex_twistBall δ r) h0 h1 (sub_nonneg.2 hu.2) hu.1 (by ring)
  convert hconv using 1
  ext i
  fin_cases i
  · simp [slideStrip, Surface.axisTwist_apply]
    ring
  · simp [slideStrip, Surface.axisTwist_apply, hφ, Real.cos_add]
    ring
  · simp [slideStrip, Surface.axisTwist_apply, hφ, Real.sin_add, Real.cos_add]
    ring

/-- Every strip of the family is embedded where the first coordinate `Y` is injective. -/
theorem injOn_slideStrip {J : Set ℝ} (hY : InjOn Y J) (hw : w ≠ 0) (u : ℝ) :
    InjOn (fun q : ℝ × ℝ => slideStrip Y P θ θ' w (u, q)) {q | q.1 ∈ J} := by
  rintro ⟨t, s⟩ ht ⟨t', s'⟩ ht' h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [slideStrip, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have e0 : t = t' := hY ht ht' h0
  subst e0
  set φ : ℝ := (1 - u) * θ t + u * θ' t with hφ
  have h3 : (s - s') * w * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = 0 := by
    linear_combination Real.cos φ * h1 + Real.sin φ * h2
  rw [Real.cos_sq_add_sin_sq, mul_one] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rw [sub_eq_zero.1 h4]
  · exact absurd h4 hw

/-- The family of strips is smooth where `Y`, `P` and the two angle functions are. -/
theorem contDiffOn_slideStrip {J : Set ℝ} (hY : ContDiffOn ℝ ∞ Y J) (hP : ContDiffOn ℝ ∞ P J)
    (hθ : ContDiffOn ℝ ∞ θ J) (hθ' : ContDiffOn ℝ ∞ θ' J) :
    ContDiffOn ℝ ∞ (slideStrip Y P θ θ' w) {q | q.2.1 ∈ J} := by
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => q.2.1) {q | q.2.1 ∈ J} J := fun q hq => hq
  have hu : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) {q | q.2.1 ∈ J} := contDiff_fst.contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) {q | q.2.1 ∈ J} :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) {q | q.2.1 ∈ J} :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hY0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Y q.2.1) {q | q.2.1 ∈ J} := hY.comp ht hmaps
  have hP0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => P q.2.1) {q | q.2.1 ∈ J} := hP.comp ht hmaps
  have hθ0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => θ q.2.1) {q | q.2.1 ∈ J} := hθ.comp ht hmaps
  have hθ1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => θ' q.2.1) {q | q.2.1 ∈ J} :=
    hθ'.comp ht hmaps
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (1 - q.1) * θ q.2.1 + q.1 * θ' q.2.1)
      {q | q.2.1 ∈ J} := ((contDiffOn_const.sub hu).mul hθ0).add (hu.mul hθ1)
  have hcθ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.cos (θ q.2.1)) {q | q.2.1 ∈ J} :=
    Real.contDiff_cos.comp_contDiffOn hθ0
  have hsθ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.sin (θ q.2.1)) {q | q.2.1 ∈ J} :=
    Real.contDiff_sin.comp_contDiffOn hθ0
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa [slideStrip] using hY0
  · simpa [slideStrip] using
      ((((contDiffOn_const.sub hu).mul ((hcθ.mul hP0.fst).sub (hsθ.mul hP0.snd))).add
        (hu.mul hP0.fst)).add
          (hs.mul (contDiffOn_const.mul (Real.contDiff_cos.comp_contDiffOn hφ))))
  · simpa [slideStrip] using
      ((((contDiffOn_const.sub hu).mul ((hsθ.mul hP0.fst).add (hcθ.mul hP0.snd))).add
        (hu.mul hP0.snd)).add
          (hs.mul (contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hφ))))

/-- Every strip of the family is immersed where the first coordinate `Y` has nonzero
derivative. -/
theorem injective_fderiv_slideStrip {u t s y' : ℝ} (hY : HasDerivAt Y y' t) (hy' : y' ≠ 0)
    (hw : w ≠ 0)
    (hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => slideStrip Y P θ θ' w (u, q)) (t, s)) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => slideStrip Y P θ θ' w (u, q)) (t, s)) := by
  set f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => slideStrip Y P θ θ' w (u, q) with hf
  set φ : ℝ := (1 - u) * θ t + u * θ' t with hφ
  -- the derivative along the strip, in the first coordinate
  have hline1 : HasDerivAt (fun τ : ℝ => ((τ, s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have hline2 : HasDerivAt (fun σ : ℝ => ((t, σ) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have hk : ∀ k : Fin 3, ∀ v : ℝ × ℝ, ∀ g : ℝ → ℝ × ℝ, ∀ x : ℝ, g x = (t, s) →
      HasDerivAt g v x → HasDerivAt (fun τ => f (g τ) k) (fderiv ℝ f (t, s) v k) x := by
    intro k v g x hgx hg
    have h1 : HasFDerivAt f (fderiv ℝ f (t, s)) (g x) := by
      rw [hgx]
      exact hd.hasFDerivAt
    have h2 := h1.comp_hasDerivAt x hg
    exact (EuclideanSpace.proj k :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x h2
  have e10 : fderiv ℝ f (t, s) (1, 0) 0 = y' := by
    have h := hk 0 (1, 0) _ t rfl hline1
    have e : (fun τ => f (τ, s) 0) = Y := by
      funext τ
      simp [hf, slideStrip]
    rw [e] at h
    exact h.unique hY
  have e01 : ∀ k : Fin 3, HasDerivAt (fun σ => f (t, σ) k) (fderiv ℝ f (t, s) (0, 1) k) s :=
    fun k => hk k (0, 1) _ s rfl hline2
  have e010 : fderiv ℝ f (t, s) (0, 1) 0 = 0 := by
    have h := e01 0
    have e : (fun σ => f (t, σ) 0) = fun _ => Y t := by
      funext σ
      simp [hf, slideStrip]
    rw [e] at h
    exact h.unique (hasDerivAt_const s (Y t))
  have e011 : fderiv ℝ f (t, s) (0, 1) 1 = w * Real.cos φ := by
    have h := e01 1
    have e : (fun σ => f (t, σ) 1) = fun σ =>
        (1 - u) * (Real.cos (θ t) * (P t).1 - Real.sin (θ t) * (P t).2) + u * (P t).1 +
          σ * (w * Real.cos φ) := by
      funext σ
      simp [hf, slideStrip, hφ]
    rw [e] at h
    have h' := ((hasDerivAt_id s).mul_const (w * Real.cos φ)).const_add
      ((1 - u) * (Real.cos (θ t) * (P t).1 - Real.sin (θ t) * (P t).2) + u * (P t).1)
    rw [one_mul] at h'
    exact h.unique h'
  have e012 : fderiv ℝ f (t, s) (0, 1) 2 = w * Real.sin φ := by
    have h := e01 2
    have e : (fun σ => f (t, σ) 2) = fun σ =>
        (1 - u) * (Real.sin (θ t) * (P t).1 + Real.cos (θ t) * (P t).2) + u * (P t).2 +
          σ * (w * Real.sin φ) := by
      funext σ
      simp [hf, slideStrip, hφ]
    rw [e] at h
    have h' := ((hasDerivAt_id s).mul_const (w * Real.sin φ)).const_add
      ((1 - u) * (Real.sin (θ t) * (P t).1 + Real.cos (θ t) * (P t).2) + u * (P t).2)
    rw [one_mul] at h'
    exact h.unique h'
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hdec : fderiv ℝ f (t, s) v =
      v.1 • fderiv ℝ f (t, s) (1, 0) + v.2 • fderiv ℝ f (t, s) (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hdec] at hv
  have hv0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hv
  have hv1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hv
  have hv2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e10, e010, e011, e012, mul_zero,
    add_zero, PiLp.zero_apply] at hv0 hv1 hv2
  have hv1' : v.1 = 0 := (mul_eq_zero.1 hv0).resolve_right hy'
  rw [hv1', zero_mul, zero_add] at hv1 hv2
  have h3 : v.2 * w * (Real.cos φ ^ 2 + Real.sin φ ^ 2) = 0 := by
    linear_combination Real.cos φ * hv1 + Real.sin φ * hv2
  rw [Real.cos_sq_add_sin_sq, mul_one] at h3
  have hv2' : v.2 = 0 := (mul_eq_zero.1 h3).resolve_right hw
  exact Prod.ext hv1' hv2'

end StripTurn

end Skein
