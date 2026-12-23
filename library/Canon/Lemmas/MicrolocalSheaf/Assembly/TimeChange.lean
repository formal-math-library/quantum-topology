import Canon.Lemmas.MicrolocalSheaf.Assembly.CoordinateBoxes
import Canon.Lemmas.MicrolocalSheaf.Assembly.ProfileChange
import Canon.Lemmas.MicrolocalSheaf.Geometry.ChartFragment

/-!
# Change of time in a composition of fragments

A smooth change of time turns a fragment into a fragment; the time covariable of a family is
multiplied by the derivative of the change. An open interval of times is the image of the line by
a diffeomorphism with a prescribed value at zero.

## Main statements

* `MicrolocalSheaf.composeFragments_changeTime`, `MicrolocalSheaf.timeCovariable_comp_time`.
* `MicrolocalSheaf.exists_timeDiffeomorph`.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)

/-- A fragment after a change of time. -/
def ChartFragment.changeTime (a : ChartFragment ℝ E M) : ChartFragment ℝ E M where
  chart := a.chart
  profile := changeProfile φ (LinearIsometryEquiv.refl ℝ E) a.profile
  support := a.support
  isChartOntoModel := a.isChartOntoModel
  isSmallProfile := a.isSmallProfile.change hφ _
  isCompact_support := a.isCompact_support
  profile_eq_zero p _ hx _ := a.profile_eq_zero (φ p) _ hx _

/-- The transformation of a fragment after a change of time. -/
theorem ChartFragment.toMap_changeTime (a : ChartFragment ℝ E M) {s : ℝ}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    (a.changeTime hφ).toMap (s, q) = a.toMap (φ s, q) := by
  change chartMap a.chart _ (s, q) = chartMap a.chart _ (φ s, q)
  by_cases h : q.proj ∈ a.chart.source
  · rw [chartMap_of_mem (z := (s, q)) h, chartMap_of_mem (z := (φ s, q)) h]
    refine congrArg _ ((IsSmallProfile.fragment_change hφ (LinearIsometryEquiv.refl ℝ E)
      a.isSmallProfile (a.isChartOntoModel.cotangentCoord_snd_ne_zero h hq)).trans ?_)
    simp
    rfl
  · rw [chartMap_of_notMem (z := (s, q)) h, chartMap_of_notMem (z := (φ s, q)) h]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A composition of fragments after a change of time. -/
theorem composeFragments_changeTime (l : List (ChartFragment ℝ E M)) {s : ℝ}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) :
    composeFragments (l.map (ChartFragment.changeTime hφ)) (s, q) =
      composeFragments l (φ s, q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, composeFragments_cons, ih]
    exact a.toMap_changeTime hφ ((isCotangentFamily_composeFragments l).mapsTo _ (mem_univ _) q hq)

omit [T2Space M] in
include hφ in
/-- A change of time multiplies the time covariable by its derivative. -/
theorem timeCovariable_comp_time
    {A A' : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hA : IsCotangentFamily A univ) {q : Manifold.CotangentBundle 𝓘(ℝ, E) M}
    (hq : q ∈ puncturedCotangent 𝓘(ℝ, E)) (h : ∀ s, A' (s, q) = A (φ s, q)) (s : ℝ) :
    timeCovariable A' (s, q) = deriv φ s * timeCovariable A (φ s, q) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ (A (t, q)).proj) (φ s) :=
    (hA.mdifferentiableAt_proj (mem_univ _) hq).comp (f := fun t : ℝ ↦ (t, q)) (φ s)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r ↦ (A' (r, q)).proj) s : ℝ →L[ℝ] E) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ (A (t, q)).proj) (φ s) : ℝ →L[ℝ] E) (deriv φ s) := by
    rw [show (fun r ↦ (A' (r, q)).proj) = (fun t ↦ (A (t, q)).proj) ∘ φ from
      funext fun r ↦ by rw [h r]; rfl, mfderiv_comp s hd
      ((hφ.differentiable (by simp) s).mdifferentiableAt)]
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ (A (t, q)).proj) (φ s) : ℝ →L[ℝ] E)
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s : ℝ →L[ℝ] ℝ) (1 : ℝ)) = _
    rw [mfderiv_eq_fderiv]
    rfl
  have key : ∀ (f : ℝ →L[ℝ] E) (g : E →L[ℝ] ℝ) (x : ℝ), -g (f x) = x * -g (f 1) := fun f g x ↦ by
    rw [show f x = x • f 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    ring
  simp only [timeCovariable, h]
  change -(covector (A (φ s, q))) _ = deriv φ s * -(covector (A (φ s, q))) _
  rw [hv]
  exact key _ _ _

omit [FiniteDimensional ℝ E] in
/-- An open interval around a point is the image of the line by a diffeomorphism sending zero to
the point. -/
theorem exists_timeDiffeomorph {T : Opens ℝ} {a b : ℝ} (hT : (T : Set ℝ) = Ioo a b) (c : T) :
    ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ T, φ 0 = c := by
  have hc : (c : ℝ) ∈ Ioo a b := by
    rw [← hT]
    exact c.2
  have hab : a < b := hc.1.trans hc.2
  have hm : ∀ s, intervalChart a b (s + (intervalChart a b).symm c) ∈ T := fun s ↦ by
    show _ ∈ (T : Set ℝ)
    rw [hT]
    exact intervalChart_mem hab _
  have hmem : ∀ t : T, (t : ℝ) ∈ Ioo a b := fun t ↦ by
    rw [← hT]
    exact t.2
  refine ⟨{ toFun := fun s ↦ ⟨_, hm s⟩
            invFun := fun t ↦ (intervalChart a b).symm t - (intervalChart a b).symm c
            left_inv := fun s ↦ ?_, right_inv := fun t ↦ Subtype.ext ?_
            contMDiff_toFun := fun s ↦ ?_, contMDiff_invFun := fun t ↦ ?_ }, Subtype.ext ?_⟩
  · simp [intervalChart_left_inv]
  · simp [intervalChart_right_inv hab (hmem t)]
  · exact (ContMDiffAt.subtypeVal_comp_iff T _ s).1
      (((contDiff_intervalChart a b).comp (contDiff_id.add contDiff_const)).contMDiff s)
  · exact ((contDiffOn_intervalChart_symm.contDiffAt (isOpen_Ioo.mem_nhds (hmem t))).sub
      contDiffAt_const).contMDiffAt.comp (f := fun x : T ↦ (x : ℝ)) t
        contMDiff_subtype_val.contMDiffAt
  · show intervalChart a b (0 + (intervalChart a b).symm c) = c
    rw [zero_add, intervalChart_right_inv hab hc]

end MicrolocalSheaf
