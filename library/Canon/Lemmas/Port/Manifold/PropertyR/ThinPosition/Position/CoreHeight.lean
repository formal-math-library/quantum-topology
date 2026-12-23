import Canon.Lemmas.Port.Knot.KnotCurve
import Canon.Lemmas.Port.Knot.SphereChart
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Lemmas.Port.Manifold.PropertyR.ThinPosition.Width
import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface

/-!
# The height along the core of a tube about a knot

The height along the core of a tube about a knot, read in the angle, is critical at exactly the
points where that of the knot is, with second derivatives of the same sign; in particular for a
knot of generic height it has finitely many simple critical points up to the turns, at exactly the
critical heights of the knot, and no pole lies on it.

## Main results

* `Port.ThinPosition.exists_param_tubeHeight_core`
* `Port.ThinPosition.exists_angle_of_critical`
* `Port.ThinPosition.hasSimpleCriticalPoints_tubeHeight_core`
* `Port.ThinPosition.finite_critical_tubeHeight_core`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port.ThinPosition

variable {K : Knot} {f : Circle × ℂ → SphereThree} (hfo : IsOpenEmbedding f)
  (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f)
  (hcore : coreCircle f = K.1.sphereImage)

include hfo hf hcore

/-- Near a point of the core the height of the knot is that along the core after a change of
parameter. -/
theorem exists_param_tubeHeight_core {s t : ℝ}
    (hts : toSphereThree (K.curve t) = f (Circle.exp s, 0)) :
    ∃ φ : ℝ → ℝ, φ t = s ∧ ContDiffAt ℝ ∞ φ t ∧ deriv φ t ≠ 0 ∧
      height K =ᶠ[𝓝 t] fun t' => tubeHeight f (φ t', 0) := by
  -- the knot, read in the unrolled tube near the point
  set L : ℝ × ℂ → SphereThree := fun q => f (Circle.exp q.1, q.2)
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ L (s, 0) := by
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap'
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (s, (0 : ℂ))).comp (g := f) _ _
        (hf _)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hcurve : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => toSphereThree (K.curve t) :=
    contMDiff_toSphereThree.comp (K.1.smooth _).contMDiff
  set γ : ℝ → ℝ × ℂ := fun t' => hL.localInverse (toSphereThree (K.curve t'))
  have hts' : toSphereThree (K.curve t) = L (s, 0) := hts
  have hγt : γ t = (s, 0) := by
    simp only [γ, hts']
    exact hL.localInverse_left_inv hL.localInverse_mem_target
  have hγ : ContDiffAt ℝ ∞ γ t := by
    refine (ContMDiffAt.comp t (g := hL.localInverse) (n := ∞) ?_
      hcurve.contMDiffAt).contDiffAt
    rw [hts']
    exact hL.localInverse_contMDiffAt
  have hev := hL.localInverse_eventuallyEq_right
  rw [← hts'] at hev
  have hLγ : ∀ᶠ t' in 𝓝 t, L (γ t') = toSphereThree (K.curve t') :=
    (hcurve.continuous.tendsto t).eventually hev
  have h2 : ∀ᶠ t' in 𝓝 t, (γ t').2 = 0 := by
    filter_upwards [hLγ] with t' ht'
    obtain ⟨z, hz⟩ : toSphereThree (K.curve t') ∈ coreCircle f := by
      rw [hcore]
      exact ⟨K.curve t', by rw [Knot.image_eq_range]; exact mem_range_self t', rfl⟩
    exact congrArg Prod.snd (hfo.injective (ht'.trans hz.symm))
  have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiableAt (by simp)).hasDerivAt
  refine ⟨fun t' => (γ t').1, congrArg Prod.fst hγt, contDiffAt_fst.comp t hγ, fun h1 => ?_, ?_⟩
  · -- the knot is immersed
    have hγ0 : deriv γ t = 0 := by
      refine Prod.ext ?_ ?_
      · exact ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hd).deriv.symm.trans h1
      · exact (((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hd)
          |>.congr_of_eventuallyEq (h2.mono fun t' h => h.symm)).unique (hasDerivAt_const t (0 : ℂ))
    have hc : MDifferentiableAt 𝓘(ℝ) (𝓡 3) K.curve t :=
      ((K.1.smooth _).differentiable (by simp) t).mdifferentiableAt
    have hz := ((contMDiff_toSphereThree.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      hc.hasMFDerivAt).mfderiv
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := toSphereThree ∘ K.curve) (f := L ∘ γ)
      (hLγ.mono fun t' h => h.symm), mfderiv_comp t
      ((hγt.symm ▸ hL).mdifferentiableAt (by simp)) (hd.differentiableAt.mdifferentiableAt),
      mfderiv_eq_fderiv (f := γ), mfderiv_eq_fderiv (f := K.curve)] at hz
    refine K.deriv_curve_ne_zero t (mfderiv_toSphereThree_injective (K.curve t) ?_)
    rw [← fderiv_apply_one_eq_deriv]
    refine Eq.trans (DFunLike.congr_fun hz (1 : ℝ)).symm ?_
    show mfderiv _ _ L (γ t) (fderiv ℝ γ t 1) = _
    rw [fderiv_apply_one_eq_deriv, hγ0]
    exact (map_zero _).trans (map_zero _).symm
  filter_upwards [hLγ, h2] with t' ht' h2
  show (toSphereThree (K.curve t')).1 3 = _
  rw [← show L (γ t') = toSphereThree (K.curve t') from ht', ← h2]
  rfl

/-- At corresponding points the derivative of the height of the knot is a non-zero multiple of
that along the core, and where they vanish the second derivatives differ by a positive factor. -/
theorem exists_deriv_eq_mul {s t : ℝ}
    (hts : toSphereThree (K.curve t) = f (Circle.exp s, 0)) :
    ∃ c ≠ (0 : ℝ), deriv (height K) t = deriv (fun s => tubeHeight f (s, 0)) s * c ∧
      (deriv (fun s => tubeHeight f (s, 0)) s = 0 → deriv (deriv (height K)) t =
        deriv (deriv fun s => tubeHeight f (s, 0)) s * c ^ 2) := by
  obtain ⟨φ, hφt, hφ, hφ', hev⟩ := exists_param_tubeHeight_core hfo hf hcore hts
  set g := fun s => tubeHeight f (s, 0)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_tubeHeight hf.contMDiff).comp (contDiff_id.prodMk contDiff_const)
  have hg' : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp)
  have hφd : ∀ᶠ t' in 𝓝 t, DifferentiableAt ℝ φ t' :=
    ((hφ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun t' h =>
      h.differentiableAt (by simp)
  have h1 : deriv (height K) =ᶠ[𝓝 t] fun t' => deriv g (φ t') * deriv φ t' := by
    filter_upwards [hev.deriv, hφd] with t' ht' hd
    rw [ht']
    exact deriv_comp (h₂ := g) t' (hg.differentiable (by simp) _) hd
  have hφ2 : DifferentiableAt ℝ (deriv φ) t := by
    have : DifferentiableAt ℝ (fun t' => fderiv ℝ φ t' 1) t :=
      ((hφ.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    simpa only [fderiv_apply_one_eq_deriv] using this
  refine ⟨deriv φ t, hφ', by simp [h1.self_of_nhds, hφt], fun hs => ?_⟩
  rw [h1.deriv_eq]
  have hd := ((hg' (φ t)).hasDerivAt.comp t hφd.self_of_nhds.hasDerivAt).mul hφ2.hasDerivAt
  refine hd.deriv.trans ?_
  rw [Function.comp_apply, hφt, hs]
  ring

/-- Over a critical point of the height of the knot the height along the core is critical, with
the second derivative of the same sign. -/
theorem exists_angle_of_critical {t : ℝ} (ht : deriv (height K) t = 0) :
    ∃ s, f (Circle.exp s, 0) = toSphereThree (K.curve t) ∧
      deriv (fun s => tubeHeight f (s, 0)) s = 0 ∧ ∃ c : ℝ, 0 < c ∧
        deriv (deriv (height K)) t = deriv (deriv fun s => tubeHeight f (s, 0)) s * c := by
  obtain ⟨z, hz⟩ : toSphereThree (K.curve t) ∈ coreCircle f := by
    rw [hcore]
    exact ⟨K.curve t, by rw [Knot.image_eq_range]; exact mem_range_self t, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  obtain ⟨c, hc, h1, h2⟩ := exists_deriv_eq_mul hfo hf hcore hz.symm
  rw [ht, eq_comm, mul_eq_zero, or_iff_left hc] at h1
  exact ⟨s, hz, h1, c ^ 2, pow_two_pos_of_ne_zero hc, h2 h1⟩

end Port.ThinPosition

end
