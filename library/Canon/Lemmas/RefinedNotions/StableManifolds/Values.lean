/-
The values of paths of variations at the points of the manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.MonopoleFloer.Trajectory

/-!
# Values of variations

A path of variations on the blow-up is a family of functions of time, one for each point of the
manifold.  So the rules for derivatives of functions of time hold for such paths.

## Main definition

* `RefinedNotions.tangentAt v y`: the values of a variation at a point.

## Main results

* `RefinedNotions.hasDerivAt_tangentAt`: their derivative in the time.
* `RefinedNotions.isTangentAlong_proj`: paths of variations are made tangent to the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

/-- Mixed derivatives commute. -/
theorem hasDerivAt_deriv_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} (hf : ContDiff ℝ ∞ f) (t s : ℝ) :
    HasDerivAt (fun s => deriv (fun t => f (t, s)) t)
      (deriv (fun t => deriv (fun s => f (t, s)) s) t) s := by
  have h1 (t s : ℝ) : HasDerivAt (fun s => f (t, s)) (fderiv ℝ f (t, s) (0, 1)) s :=
    (hf.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  have h2 (t s : ℝ) : HasDerivAt (fun t => f (t, s)) (fderiv ℝ f (t, s) (1, 0)) t :=
    (hf.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
  have hf' : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (t, s)) (t, s) :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t, s)).hasFDerivAt
  have h3 : HasDerivAt (fun t => fderiv ℝ f (t, s)) (fderiv ℝ (fderiv ℝ f) (t, s) (1, 0)) t :=
    hf'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
  have h4 : HasDerivAt (fun s => fderiv ℝ f (t, s)) (fderiv ℝ (fderiv ℝ f) (t, s) (0, 1)) s :=
    hf'.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  have h5 (v : ℝ × ℝ) := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt t h3
  have h6 (v : ℝ × ℝ) := (ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp_hasDerivAt s h4
  rw [funext fun t => (h1 t s).deriv, funext fun s => (h2 t s).deriv]
  exact (h6 (1, 0)).congr_deriv (((hf.of_le (m := 2) (by norm_cast)).contDiffAt.isSymmSndFDerivAt
    (by simp) |>.eq _ _).trans (h5 (0, 1)).deriv.symm)

/-- The values of a variation at a point. -/
def tangentAt {Y : Type*} (v : Tangent Y) (y : Y) : (Fin 3 → ℝ) × ℝ × ℍ[ℝ] :=
  (v.1 y, v.2.1, v.2.2 y)

/-- Variations with the same values are equal. -/
theorem eq_of_tangentAt_eq {Y : Type*} [Nonempty Y] {v w : Tangent Y}
    (h : ∀ y, tangentAt v y = tangentAt w y) : v = w :=
  Prod.ext (funext fun y => congrArg Prod.fst (h y)) (Prod.ext
    (congrArg (fun v => v.2.1) (h (Classical.arbitrary Y)))
      (funext fun y => congrArg (fun v => v.2.2) (h y)))

section Values

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Smooth paths of variations by their values. -/
theorem isSmoothTangentPath_iff [Nonempty Y] {v : ℝ → Tangent Y} : IsSmoothTangentPath v ↔
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Fin 3 → ℝ) × ℝ × ℍ[ℝ]) ∞
      fun p : ℝ × Y => tangentAt (v p.1) p.2 := by
  refine ⟨fun h => h.1.1.prodMk_space ((h.2.contMDiff.comp contMDiff_fst).prodMk_space h.1.2),
    fun h => ?_⟩
  have key {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {f : (Fin 3 → ℝ) × ℝ × ℍ[ℝ] → W} (hf : ContDiff ℝ ∞ f) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f (tangentAt (v p.1) p.2) :=
    hf.contMDiff.comp h
  exact ⟨⟨key contDiff_fst, key contDiff_snd.snd⟩, contMDiff_iff_contDiff.1
    ((key contDiff_snd.fst).comp (contMDiff_id.prodMk
      (contMDiff_const (c := Classical.arbitrary Y))))⟩

/-- The velocity of the values of a path of variations. -/
theorem hasDerivAt_tangentAt {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) (y : Y)
    (t : ℝ) : HasDerivAt (fun t => tangentAt (v t) y) (tangentAt (tangentTimeDeriv v t) y) t := by
  have h := contDiff_of_isSmoothFamily hv.1 y
  exact (hasDerivAt_pi.2 fun k =>
    ((contDiff_pi.1 h.1 k).differentiable (by simp) t).hasDerivAt).prodMk
      ((hv.2.differentiable (by simp) t).hasDerivAt.prodMk
        (h.2.differentiable (by simp) t).hasDerivAt)

/-- Paths that agree on a set of times have the same velocity there. -/
theorem tangentTimeDeriv_congr [Nonempty Y] {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {v w : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) (hw : IsSmoothTangentPath w)
    (h : EqOn v w I) {t : ℝ} (ht : t ∈ I) : tangentTimeDeriv v t = tangentTimeDeriv w t :=
  eq_of_tangentAt_eq fun y => (hI t ht).eq_deriv _ (hasDerivAt_tangentAt hv y t).hasDerivWithinAt
    ((hasDerivAt_tangentAt hw y t).hasDerivWithinAt.congr (fun t ht => by rw [h ht]) (by rw [h ht]))

/-- The limit of a path depends only on the path near the end. -/
theorem tendsToPoint_congr [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {l : Filter ℝ} {γ γ' : ℝ → BlownUp Y} {c : BlownUp Y} (h : γ =ᶠ[l] γ')
    (hγ : TendsToPoint e l γ c) : TendsToPoint e l γ' c :=
  ⟨fun w ε hε => by filter_upwards [hγ.1 w ε hε, h] with t h1 h2 using h2 ▸ h1,
    hγ.2.1.congr' (h.mono fun t ht => by rw [ht]),
    fun w ε hε => by filter_upwards [hγ.2.2 w ε hε, h] with t h1 h2 using h2 ▸ h1⟩

/-- The limit of a path of variations depends only on the path near the end. -/
theorem tendsToTangent_congr [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {l : Filter ℝ} {v w : ℝ → Tangent Y} {v₀ : Tangent Y} (h : v =ᶠ[l] w)
    (hv : TendsToTangent e l v v₀) : TendsToTangent e l w v₀ :=
  ⟨fun W ε hε => by filter_upwards [hv.1 W ε hε, h] with t h1 h2 using h2 ▸ h1,
    hv.2.1.congr' (h.mono fun t ht => by rw [ht]),
    fun W ε hε => by filter_upwards [hv.2.2 W ε hε, h] with t h1 h2 using h2 ▸ h1⟩

/-- A manifold with a configuration has a point. -/
theorem nonempty_of_isConfiguration [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {c : BlownUp Y} (hc : IsConfiguration e c) :
    Nonempty Y := by
  by_contra hY
  have := not_nonempty_iff.1 hY
  have h := hc.2.2
  rw [Measure.eq_zero_of_isEmpty (frameVolume e), integral_zero_measure] at h
  exact zero_ne_one h

/-- **The projection of a path of variations** to the tangent spaces of the blow-up. -/
theorem isTangentAlong_proj [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
    {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) :
    IsTangentAlong e γ fun t => ((v t).1, (v t).2.1, (v t).2.2 -
      (∫ y, ⟪(γ t).spinor y, (v t).2.2 y⟫ ∂frameVolume e) • (γ t).spinor) := by
  have h1 : ContDiff ℝ ∞ fun t => ∫ y, ⟪(γ t).spinor y, (v t).2.2 y⟫ ∂frameVolume e := by
    have h := contDiff_fieldInner he (z := fun t => ((0, (γ t).spinor) : MonopoleFloer.Field Y))
      (w := fun t => (0, (v t).2.2)) ⟨contMDiff_const, hγ.1.2⟩ ⟨contMDiff_const, hv.1.2⟩
    simpa [fieldInner] using h
  have h2 : IsSmoothTangentPath fun t => ((v t).1, (v t).2.1, (v t).2.2 -
      (∫ y, ⟪(γ t).spinor y, (v t).2.2 y⟫ ∂frameVolume e) • (γ t).spinor) :=
    ⟨⟨hv.1.1, hv.1.2.sub ((h1.contMDiff.comp contMDiff_fst).smul hγ.1.2)⟩, hv.2⟩
  refine ⟨h2, fun t => ⟨isSmoothField_slice h2.1 t, ?_⟩⟩
  have hφ := (hc t).1.2.continuous
  have i1 : Integrable (fun y => ⟪(γ t).spinor y, (v t).2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner (isSmoothField_slice hv.1 t).2.continuous)
  have i2 : Integrable (fun y => ⟪(γ t).spinor y, (γ t).spinor y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner hφ)
  simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, real_inner_smul_right]
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul]
  simp only [real_inner_self_eq_norm_sq, (hc t).2.2, mul_one, sub_self]

end Values

end RefinedNotions
