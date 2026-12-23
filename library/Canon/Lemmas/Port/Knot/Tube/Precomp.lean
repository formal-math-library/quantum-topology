import Canon.Lemmas.Port.Knot.Tube.Lift
import Canon.Lemmas.Port.Notions.Manifold.SmoothTube

/-!
# Tubes composed with maps of the cylinder

A map `g` of `S¹ × ℂ` with a lift `G` to space, in the coordinates `(exp (i t), x + i y)`, of
positive Jacobian turns a smooth tube into a smooth tube, and an orientation-preserving one into
an orientation-preserving one.

## Main results

* `Port.IsSmoothTube.comp_lift`
* `Port.IsOrientationPreservingTube.comp_lift`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Port

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- Every point of space has a smooth local section of the coordinates through it. -/
theorem exists_contMDiffAt_circlePlane_section (v : E) :
    ∃ σ : Circle × ℂ → E, σ (circlePlane v) = v ∧ (∀ x, circlePlane (σ x) = x) ∧
      ContMDiffAt cylinder (𝓡 3) ∞ σ (circlePlane v) := by
  obtain ⟨s, hs, hse⟩ := exists_contMDiffAt_angle (Circle.exp (v 0))
  let c := v 0 - 2 * π * s (Circle.exp (v 0))
  refine ⟨fun x => !₂[2 * π * s x.1 + c, x.2.re, x.2.im], ?_, fun x => ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [c, circlePlane_apply]
  · have hc : Circle.exp c = 1 := by rw [Circle.exp_sub, hse, div_self']
    refine Prod.ext ?_ (Complex.ext (by simp [circlePlane_apply]) (by simp [circlePlane_apply]))
    simp [circlePlane_apply, Circle.exp_add, hse, hc]
  · have h1 : ContMDiffAt cylinder 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : Circle × ℂ => (s q.1, q.2))
        (circlePlane v) :=
      (ContMDiffAt.comp (circlePlane v) hs contMDiff_fst.contMDiffAt).prodMk_space contMDiff_snd.contMDiffAt
    have h2 : ContDiff ℝ ∞ fun a : ℝ × ℂ => (!₂[2 * π * a.1 + c, a.2.re, a.2.im] : E) :=
      contDiff_euclidean.2 fun j => by
        fin_cases j <;> simp <;>
        first
        | fun_prop
        | exact Complex.reCLM.contDiff.comp contDiff_snd
        | exact Complex.imCLM.contDiff.comp contDiff_snd
    exact h2.contMDiff.contMDiffAt.comp (circlePlane v) h1

/-- The differential of the coordinates is bijective. -/
theorem bijective_mfderiv_circlePlane (v : E) :
    Function.Bijective (mfderiv (𝓡 3) cylinder circlePlane v) := by
  obtain ⟨σ, hσv, hσ, hσs⟩ := exists_contMDiffAt_circlePlane_section v
  have h := mfderiv_comp (circlePlane v)
    (contMDiff_circlePlane.mdifferentiableAt (by simp) (x := σ (circlePlane v)))
    (hσs.mdifferentiableAt (by simp))
  rw [show circlePlane ∘ σ = id from funext hσ, mfderiv_id, hσv] at h
  let B : E →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ := mfderiv (𝓡 3) cylinder circlePlane v
  have hB : Function.Surjective B.toLinearMap := fun y =>
    ⟨mfderiv cylinder (𝓡 3) σ (circlePlane v) y, (congrArg (fun T => T y) h).symm⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).2 hB, hB⟩

variable {g : Circle × ℂ → Circle × ℂ} {G : E → E}

variable {τ τ' : SolidTorus → SphereThree}

/-- An orientation-preserving tube composed with a map of the cylinder into the open solid torus
that has a lift of positive Jacobian is orientation preserving. -/
theorem IsOrientationPreservingTube.comp_lift (hτ : IsOrientationPreservingTube τ)
    (hg : IsOpenEmbedding g) (hG : ContDiff ℝ ∞ G)
    (hgG : ∀ u, g (circlePlane u) = circlePlane (G u)) (hdet : ∀ u, 0 < (fderiv ℝ G u).det)
    (hτ' : ∀ f : Circle × ℂ → SphereThree, (∀ x, τ x = f (x.1, x.2)) →
      ∀ x, τ' x = f (g (x.1, x.2))) :
    IsOrientationPreservingTube τ' := by
  obtain ⟨f, hf, hfτ, hfo⟩ := hτ
  refine ⟨f ∘ g, hf.comp hg, hτ' f hfτ, fun v hv => ?_⟩
  have hpole : f (circlePlane (G v)) ≠ northPole := fun e => hv
    ((congrArg f (hgG v)).trans e)
  let φ : E → E := fun u => ofSphereThree (f (circlePlane u))
  have e : (fun u : E => ofSphereThree ((f ∘ g) (Circle.exp (u 0), ⟨u 1, u 2⟩))) = φ ∘ G :=
    funext fun u => congrArg (fun x => ofSphereThree (f x)) (hgG u)
  rw [e]
  let D : Set E := {u | f (circlePlane u) ≠ northPole}
  have hDo : IsOpen D := isOpen_ne_fun (hf.continuous.comp circlePlane.continuous) continuous_const
  have hφ : ContinuousOn φ D :=
    continuousOn_ofSphereThree.comp (hf.continuous.comp circlePlane.continuous).continuousOn
      fun _ hu => hu
  have hd : LinearMap.det (fderiv ℝ G v : E →ₗ[ℝ] E) ≠ 0 := (hdet v).ne'
  have hL : HasFDerivAt G ((LinearMap.equivOfDetNeZero _ hd).toContinuousLinearEquiv : E →L[ℝ] E)
      v := ((hG.differentiable (by simp)) v).hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun _ => rfl)
  refine IsOrientationPreservingAt.comp (hfo (G v) hpole)
    ((isOrientationPreservingAt_iff_det_pos hL
      (Eventually.of_forall fun _ => hG.continuous.continuousAt)).2 ?_)
    hG.continuous.continuousAt ?_ ?_
  · exact hdet v
  · filter_upwards [hDo.mem_nhds hpole] with y hy using hφ.continuousAt (hDo.mem_nhds hy)
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hDo.mem_nhds hpole, Metric.ball_mem_nhds (G v) Real.pi_pos] with y hy hyb hne e
    refine hne (injOn_circlePlane (G v) hyb (Metric.mem_ball_self Real.pi_pos) (hf.injective ?_))
    have := congrArg toSphereThree e
    rwa [toSphereThree_ofSphereThree hy, toSphereThree_ofSphereThree hpole] at this

end Port

end
