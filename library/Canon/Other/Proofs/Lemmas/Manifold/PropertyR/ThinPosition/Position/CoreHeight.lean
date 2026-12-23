import Canon.Other.Proofs.Lemmas.Knot.KnotCurve
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Standard
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Setting

/-!
# The height along the core of a tube about a knot

The height along the core of a tube about a knot, read in the angle, is critical at exactly the
points where that of the knot is, with second derivatives of the same sign; in particular for a
knot of generic height it has finitely many simple critical points up to the turns, at exactly the
critical heights of the knot, and no pole lies on it.

## Main results

* `Canon.ThinPosition.exists_param_tubeHeight_core`
* `Canon.ThinPosition.exists_angle_of_critical`
* `Canon.ThinPosition.hasSimpleCriticalPoints_tubeHeight_core`
* `Canon.ThinPosition.finite_critical_tubeHeight_core`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ThinPosition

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
    have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap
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

/-- A critical point of the height along the core is one of the knot. -/
theorem exists_deriv_param {s : ℝ} (hs : deriv (fun s => tubeHeight f (s, 0)) s = 0) :
    ∃ t c : ℝ, deriv (height K) t = 0 ∧ toSphereThree (K.curve t) = f (Circle.exp s, 0) ∧
      deriv (deriv (height K)) t = deriv (deriv fun s => tubeHeight f (s, 0)) s * c := by
  obtain ⟨p, hp, hts⟩ : f (Circle.exp s, 0) ∈ toSphereThree '' range K.curve := by
    rw [← Knot.image_eq_range]
    exact hcore.subset (⟨_, rfl⟩ : _ ∈ coreCircle f)
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨c, -, h1, h2⟩ := exists_deriv_eq_mul hfo hf hcore hts
  exact ⟨t, c ^ 2, by rw [h1, hs, zero_mul], hts, h2 hs⟩

/-- A critical point of the height along the core lies over one of the knot on its first turn. -/
theorem exists_mem_critical_core {s : ℝ} (hs : deriv (fun s => tubeHeight f (s, 0)) s = 0) :
    ∃ t ∈ critical K, toSphereThree (K.curve t) = f (Circle.exp s, 0) := by
  obtain ⟨t, -, h1, h0, -⟩ := exists_deriv_param hfo hf hcore hs
  have hd : Periodic (deriv (height K)) 1 := fun x => by
    rw [← deriv_comp_add_const _ (1 : ℝ) x, funext (periodic_height K)]
  obtain ⟨t', ht', e⟩ := Periodic.exists_mem_Ico₀
    (f := fun x => (K.curve x, deriv (height K) x))
    (fun x => Prod.ext (K.periodic_curve x) (hd x)) one_pos t
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact ⟨t', ⟨ht', e₂.symm.trans h1⟩, by rw [← h0, ← show K.curve t = K.curve t' from e₁]⟩

/-- A critical point of the height along the core lies at a critical height of the knot. -/
theorem tubeHeight_core_mem_critical {s : ℝ}
    (hs : deriv (fun s => tubeHeight f (s, 0)) s = 0) :
    tubeHeight f (s, 0) ∈ height K '' critical K := by
  obtain ⟨t, ht, h0⟩ := exists_mem_critical_core hfo hf hcore hs
  exact ⟨t, ht, congrArg (fun x : SphereThree => x.1 3) h0⟩

/-- For a knot of generic height the height along the core has simple critical points. -/
theorem hasSimpleCriticalPoints_tubeHeight_core (hK : HasGenericHeight K) :
    HasSimpleCriticalPoints fun s => tubeHeight f (s, 0) := fun s hs h2 => by
  obtain ⟨t, c, h1, -, h⟩ := exists_deriv_param hfo hf hcore hs
  exact hK.simple t h1 (by rw [h, h2, zero_mul])

/-- On the core of a knot of generic height there is no pole, and the height has finitely many
critical points up to the turns. -/
theorem finite_critical_tubeHeight_core (hK : HasGenericHeight K) :
    (∀ z : Circle, (f (z, 0)).1 3 ^ 2 ≠ 1) ∧
      (Circle.exp '' {s | deriv (fun s => tubeHeight f (s, 0)) s = 0}).Finite := by
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨p, hp, hpe⟩ : f (z, 0) ∈ toSphereThree '' range K.curve := by
      rw [← Knot.image_eq_range]
      exact hcore.subset (⟨z, rfl⟩ : f (z, 0) ∈ coreCircle f)
    obtain ⟨t, rfl⟩ := hp
    rw [← hpe]
    show height K t ^ 2 ≠ 1
    rw [height_eq]
    have hu : 0 < ‖K.curve t‖ ^ 2 := pow_pos (norm_pos_iff.2 (hK.curve_ne_zero t)) 2
    intro h
    have h1 : 2 / (‖K.curve t‖ ^ 2 + 1) < 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have h2 : 0 < 2 / (‖K.curve t‖ ^ 2 + 1) := by positivity
    nlinarith
  · refine (hK.finite_critical.biUnion fun t _ => Set.Subsingleton.finite
      (s := {z : Circle | f (z, 0) = toSphereThree (K.curve t)}) fun a ha b hb =>
        congrArg Prod.fst (hfo.injective (ha.trans hb.symm))).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hts⟩ := exists_mem_critical_core hfo hf hcore hs
    exact mem_iUnion₂.2 ⟨t, ht, hts.symm⟩

omit hfo hcore in
theorem contDiff_tubeHeight_core : ContDiff ℝ ∞ fun s => tubeHeight f (s, 0) :=
  (contDiff_tubeHeight hf.contMDiff).comp (contDiff_id.prodMk contDiff_const)

omit hfo hf hcore in
theorem periodic_tubeHeight_core : Periodic (fun s => tubeHeight f (s, 0)) (2 * Real.pi) :=
  fun s => by simpa using tubeHeight_add_two_pi (f := f) (s, (0 : ℂ))

end Canon.ThinPosition

end
