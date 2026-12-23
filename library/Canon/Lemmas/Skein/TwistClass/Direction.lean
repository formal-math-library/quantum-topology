/-
The direction in which a strip turning about its axis leaves the axis.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.RelTwist.Basic
import Canon.Lemmas.Skein.RelTwist.Lift
import Canon.Lemmas.Skein.TwistCount

/-!
# Turning strips and the relative twist

In an oriented coordinate ball one band is the flat strip and another one a strip turning about the
same axis.  The angle of the second strip is the angle of the relative twist
(`Skein.HasRelTwist`).

## Main results

* `Skein.StripSurgery.exists_isThickeningAt_of_angleStrip`: the direction at a point of the axis.
* `Skein.StripSurgery.mfderiv_eq_of_angleStrip`: where the strip does not turn, the two bands have
  the same differential.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

open BallStandard

/-- The differential of a strip turning about its axis, at a point of the axis or where the strip
does not turn. -/
theorem fderiv_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {q : ℝ × ℝ}
    (h : q.2 * deriv θ q.1 = 0) (v : ℝ × ℝ) : fderiv ℝ (angleStrip θ) q v =
      !₂[v.1, v.2 / 4 * Real.cos (θ q.1), v.2 / 4 * Real.sin (θ q.1)] := by
  have hl : HasDerivAt (fun u : ℝ => q + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h1 : HasDerivAt (angleStrip θ ∘ fun u : ℝ => q + u • v) (fderiv ℝ (angleStrip θ) q v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l' := fderiv ℝ (angleStrip θ) q) (0 : ℝ)
      (by simpa using ((contDiff_angleStrip hθ).differentiable (by simp) q).hasFDerivAt) hl
  have h2 : HasDerivAt (fun u : ℝ => q.1 + u * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
  have h3 : HasDerivAt (fun u : ℝ => θ (q.1 + u * v.1)) (deriv θ q.1 * v.1) 0 :=
    HasDerivAt.comp (0 : ℝ) (by simpa using (hθ.differentiable (by simp) q.1).hasDerivAt) h2
  have h4 : HasDerivAt (fun u : ℝ => (q.2 + u * v.2) / 4) (v.2 / 4) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).div_const 4
  ext i
  have h5 := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h1
  fin_cases i
  · exact h5.unique h2
  · refine (h5.unique (h4.mul h3.cos)).trans (b := _) (c := v.2 / 4 * Real.cos (θ q.1)) ?_
    simp only [zero_mul, zero_smul, add_zero]
    linear_combination (-Real.sin (θ q.1) * v.1 / 4) * h
  · refine (h5.unique (h4.mul h3.sin)).trans (b := _) (c := v.2 / 4 * Real.sin (θ q.1)) ?_
    simp only [zero_mul, zero_smul, add_zero]
    linear_combination (Real.cos (θ q.1) * v.1 / 4) * h

/-- The twisted strip does not turn outside the interval from `-1` to `1`. -/
theorem deriv_twistAngle {t : ℝ} (ht : 1 ≤ |t|) : deriv twistAngle t = 0 := by
  rcases le_abs'.1 ht with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u => ?_)
    rw [twistAngle_of_le h]
    exact mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u => ?_)
    rw [twistAngle_of_ge h]
    exact mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {g g' : ℝ × ℝ → M} {R : ℝ × ℝ → ℝ × ℝ} {α : ℝ → ℝ}

/-- **The direction of a turning strip.**  In a coordinate ball the band `g` is the flat strip and
`g'` is a strip turning about its axis. -/
theorem exists_isThickeningAt_of_angleStrip {s : ℝ} (hφ : IsOrientedBall o φ) (hα : ContDiff ℝ ∞ α)
    (hR : ContDiff ℝ ∞ R) (h0 : (R (s, 0)).2 = 0) (h1 : (fderiv ℝ R (s, 0) (1, 0)).2 = 0)
    {κ : ℝ} (hκ : 0 < κ * (fderiv ℝ R (s, 0) (1, 0)).1) (h2 : (fderiv ℝ R (s, 0) (0, 1)).2 ≠ 0)
    (hg : ∀ᶠ q in 𝓝 (s, 0), g q = φ (flatStrip (R q)))
    (hg' : ∀ᶠ q in 𝓝 (s, 0), g' q = φ (angleStrip α (R q))) {θ : ℝ}
    (hc : Real.cos θ = Real.cos (α (R (s, 0)).1))
    (hs : κ * Real.sin θ = Real.sin (α (R (s, 0)).1)) :
    ∃ N, IsThickeningAt o g N s ∧ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I g' (s, 0) ((0, 1) : ℝ × ℝ) : E) = mfderiv (𝓡 3) I N !₂[s, 0, 0]
        (!₂[a, r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 3)) := by
  set x := (fderiv ℝ R (s, 0) (1, 0)).1 with hx
  set u := (fderiv ℝ R (s, 0) (0, 1)).1 with hu
  set y := (fderiv ℝ R (s, 0) (0, 1)).2 with hy
  have hRv : ∀ v : ℝ × ℝ, fderiv ℝ R (s, 0) v = (v.1 * x + v.2 * u, v.2 * y) := fun v => by
    have e : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [hx, hu, hy, h1]
  have hfl : ∀ q v, fderiv ℝ flatStrip q v = !₂[v.1, v.2 / 4, 0] := fun q v => by
    rw [← angleStrip_zero, fderiv_angleStrip contDiff_const (by simp)]
    simp
  set P : E3 →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1) with hP
  set w : E3 := !₂[0, 0, κ * y / 4] with hw
  set F : E3 → E3 := fun p => flatStrip (R (P p)) + p 2 • w with hF
  set D : E3 →L[ℝ] E3 := (fderiv ℝ flatStrip (R (s, 0))).comp ((fderiv ℝ R (s, 0)).comp P) +
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight w with hD
  have hDv : ∀ v, D v = !₂[v 0 * x + v 1 * u, v 1 * y / 4, v 2 * (κ * y / 4)] := fun v => by
    have e : P v = (v 0, v 1) := rfl
    simp only [hD, add_apply, ContinuousLinearMap.comp_apply, e, hRv, hfl,
      ContinuousLinearMap.smulRight_apply]
    ext i
    fin_cases i <;> simp [hw]
  have hPs : P !₂[s, 0, 0] = (s, 0) := rfl
  have hfs : ContDiff ℝ ∞ flatStrip := angleStrip_zero ▸ contDiff_angleStrip contDiff_const
  have hF : ContDiff ℝ ∞ F := (hfs.comp (hR.comp P.contDiff)).add
    ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.smul contDiff_const)
  have e1 : HasFDerivAt R (fderiv ℝ R (s, 0)) (P !₂[s, 0, 0]) := by
    rw [hPs]
    exact (hR.differentiable (by simp) _).hasFDerivAt
  have e2 : HasFDerivAt flatStrip (fderiv ℝ flatStrip (R (s, 0))) (R (P !₂[s, 0, 0])) := by
    rw [hPs]
    exact (hfs.differentiable (by simp) _).hasFDerivAt
  have e3 : HasFDerivAt (fun p : E3 => p 2 • w)
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).smulRight w) !₂[s, 0, 0] :=
    (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt.smul_const w
  have hFD : HasFDerivAt F D !₂[s, 0, 0] :=
    (HasFDerivAt.comp (f := R ∘ P) _ e2 (e1.comp _ P.hasFDerivAt)).add e3
  refine ⟨φ ∘ F, ⟨(hφ.1.comp hF.contMDiff).contMDiffAt, hg.mono fun q hq => ?_,
    Manifold.Orientation.PreservesAt.comp (hφ.2.1 _) ?_ (hφ.1.mdifferentiableAt (by simp))
      hFD.differentiableAt.mdifferentiableAt⟩, (u - u * Real.cos θ) / x, 1, one_pos, ?_⟩
  · rw [hq, comp_apply]
    congr 1
    exact (add_eq_left.2 (zero_smul ℝ w)).trans rfl
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
        fun j => fderiv ℝ F !₂[s, 0, 0] (EuclideanSpace.single j (1 : ℝ))) =
        !![x, u, 0; 0, y / 4, 0; 0, 0, κ * y / 4] := by
      ext i j
      rw [Module.Basis.toMatrix_apply]
      simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rw [hFD.fderiv, hDv]
      fin_cases i <;> fin_cases j <;> simp
    rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one]
    nlinarith [mul_pos hκ (pow_pos (abs_pos.2 h2) 2), sq_abs y]
  · have e4 : angleStrip α (R (s, 0)) = F !₂[s, 0, 0] := by
      change _ = flatStrip (R (s, 0)) + (0 : ℝ) • w
      simp [angleStrip, flatStrip, h0]
    have hA : HasFDerivAt (angleStrip α ∘ R)
        ((fderiv ℝ (angleStrip α) (R (s, 0))).comp (fderiv ℝ R (s, 0))) (s, 0) :=
      ((contDiff_angleStrip hα).differentiable (by simp) _).hasFDerivAt.comp _
        (hR.differentiable (by simp) _).hasFDerivAt
    have e5 : g' =ᶠ[𝓝 (s, 0)] φ ∘ (angleStrip α ∘ R) := hg'
    rw [e5.mfderiv_eq, mfderiv_comp (I' := 𝓡 3) _ (hφ.1.mdifferentiableAt (by simp))
        hA.differentiableAt.mdifferentiableAt,
      mfderiv_comp (I' := 𝓡 3) _ (hφ.1.mdifferentiableAt (by simp))
        hFD.differentiableAt.mdifferentiableAt, comp_apply, e4, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv, hA.fderiv, hFD.fderiv]
    refine congrArg (mfderiv (𝓡 3) I φ (F !₂[s, 0, 0])) ?_
    refine (fderiv_angleStrip hα (by rw [h0, zero_mul]) _).trans ((hDv _).trans ?_).symm
    have hx0 : x ≠ 0 := fun hx0 => by simp [hx0] at hκ
    rw [← hs, ← hc]
    ext i
    fin_cases i
    · simp [div_mul_cancel₀ _ hx0, hu]
      ring
    · simp [hy]
      ring
    · simp [hy]
      ring

/-- Where a strip has turned by full turns and turns no more, it has the differential of the flat
strip. -/
theorem mfderiv_eq_of_angleStrip {p : ℝ × ℝ} (hφ : IsOrientedBall o φ) (hα : ContDiff ℝ ∞ α)
    (hR : DifferentiableAt ℝ R p) (hd : deriv α (R p).1 = 0) (hc : Real.cos (α (R p).1) = 1)
    (hs : Real.sin (α (R p).1) = 0) (hg : ∀ᶠ q in 𝓝 p, g q = φ (flatStrip (R q)))
    (hg' : ∀ᶠ q in 𝓝 p, g' q = φ (angleStrip α (R q))) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I g' p : ℝ × ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I g p := by
  have key : ∀ {β : ℝ → ℝ} {f : ℝ × ℝ → M}, ContDiff ℝ ∞ β → deriv β (R p).1 = 0 →
      Real.cos (β (R p).1) = 1 → Real.sin (β (R p).1) = 0 →
      (∀ᶠ q in 𝓝 p, f q = φ (angleStrip β (R q))) → ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p v : E) =
        mfderiv (𝓡 3) I φ (flatStrip (R p))
          (!₂[(fderiv ℝ R p v).1, (fderiv ℝ R p v).2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) :=
    fun {β f} hβ hd hc hs hf v => by
    have hA : HasFDerivAt (angleStrip β ∘ R) ((fderiv ℝ (angleStrip β) (R p)).comp (fderiv ℝ R p))
        p := ((contDiff_angleStrip hβ).differentiable (by simp) _).hasFDerivAt.comp _ hR.hasFDerivAt
    have e : f =ᶠ[𝓝 p] φ ∘ (angleStrip β ∘ R) := hf
    have e' : angleStrip β (R p) = flatStrip (R p) := by simp [angleStrip, flatStrip, hc, hs]
    rw [e.mfderiv_eq, mfderiv_comp (I' := 𝓡 3) _ (hφ.1.mdifferentiableAt (by simp))
      hA.differentiableAt.mdifferentiableAt, comp_apply, e', mfderiv_eq_fderiv, hA.fderiv]
    refine congrArg (mfderiv (𝓡 3) I φ (flatStrip (R p))) ?_
    refine (fderiv_angleStrip hβ (by rw [hd, mul_zero]) _).trans ?_
    rw [hc, hs, mul_one, mul_zero]
    rfl
  ext v
  exact (key hα hd hc hs hg' v).trans (key (β := fun _ => 0) contDiff_const (by simp) (by simp)
    (by simp) (by simpa only [angleStrip_zero]) v).symm

end Skein.StripSurgery
