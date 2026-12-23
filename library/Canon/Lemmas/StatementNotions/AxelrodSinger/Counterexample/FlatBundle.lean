/-
Flat bundles with given holonomy over quotients of the unit quaternions.
-/
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.Gauge.MaurerCartanFlat
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.ConnectionDescent
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Development
import Canon.Manifold.ModelChange

/-!
# Flat bundles over quotients of the unit quaternions

Let `π : S³ → M` be a surjective local diffeomorphism whose fibres are the orbits of left
multiplication by a group `Γ`, and `u` a smooth self-map of `S³` with `u (γ x) = u γ u x`.  The
trivial bundle `M × S³` has a flat connection with holonomy `u` on `Γ`: the map
`(x, b) ↦ (π x, (u x)⁻¹ b)` pulls it back to the product connection.

## Main results

* `StatementNotions.Berger.exists_isDevelopment`: such a connection with its parallel lift.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Function
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Two copies of three-space, as six-space. -/
def sixSpace : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 6) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The change of model. -/
def sixModel : OpenPartialHomeomorph
    (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 6)) :=
  sixSpace.toHomeomorph.toOpenPartialHomeomorph

theorem contMDiffOn_sixModel :
    ContMDiffOn ((𝓡 3).prod (𝓡 3)) (𝓡 6) ∞ sixModel sixModel.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := sixSpace) (U := univ)
    sixSpace.continuous.continuousOn sixSpace.contDiff.contDiffOn (subset_univ _) fun _ _ => rfl

theorem contMDiffOn_sixModel_symm :
    ContMDiffOn (𝓡 6) ((𝓡 3).prod (𝓡 3)) ∞ sixModel.symm sixModel.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := sixSpace.symm) (U := univ)
    sixSpace.symm.continuous.continuousOn sixSpace.symm.contDiff.contDiffOn (subset_univ _)
    fun _ _ => rfl

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The total space of the trivial bundle with charts in six-space. -/
@[reducible] def totalCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 6)) (PrincipalBundle.trivial M S3).E :=
  Manifold.ModelChange.instChartedSpace sixModel (M × S3) fun _ => mem_univ _

attribute [local instance] totalCharts

variable [IsManifold (𝓡 3) ∞ M]

theorem isManifold_total : IsManifold (𝓡 6) ∞ (PrincipalBundle.trivial M S3).E :=
  Manifold.ModelChange.isManifold ((𝓡 3).prod (𝓡 3)) (𝓡 6) contMDiffOn_sixModel
    contMDiffOn_sixModel_symm (M × S3) fun _ => mem_univ _

attribute [local instance] isManifold_total

/-- The identity of the total space, between its two models. -/
def toTotal : (M × S3) ≃ₘ⟮(𝓡 3).prod (𝓡 3), 𝓡 6⟯ (PrincipalBundle.trivial M S3).E :=
  Manifold.ModelChange.diffeomorph ((𝓡 3).prod (𝓡 3)) (𝓡 6) contMDiffOn_sixModel
    contMDiffOn_sixModel_symm (M × S3) fun _ => mem_univ _

theorem isSmooth_total : (PrincipalBundle.trivial M S3).IsSmooth (𝓡 3) (𝓡 3) (𝓡 6) := by
  have hc : ContMDiff (𝓡 6) ((𝓡 3).prod (𝓡 3)) ∞ (toTotal M).symm := (toTotal M).symm.contMDiff
  refine ⟨contMDiff_fst.comp hc, fun b => ?_, ?_⟩
  · exact ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (M × S3)).toOpenPartialHomeomorph
             baseSet := univ
             open_baseSet := isOpen_univ
             source_eq := rfl
             target_eq := by simp
             proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl,
      (toTotal M).symm.contMDiff.contMDiffOn, (toTotal M).contMDiff.contMDiffOn⟩
  · exact (toTotal M).contMDiff.comp ((contMDiff_fst.comp (hc.comp contMDiff_fst)).prodMk
      ((contMDiff_snd.comp (hc.comp contMDiff_fst)).mul contMDiff_snd))

section Development

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable {M} {π : S3 → M} {Γ : Subgroup S3} {u : S3 → S3}

/-- The change of the second coordinate. -/
def untwist (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) :
    (S3 × S3) ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯ (S3 × S3) where
  toFun q := (q.1, (u q.1)⁻¹ * q.2)
  invFun q := (q.1, u q.1 * q.2)
  left_inv _ := Prod.ext rfl (mul_inv_cancel_left _ _)
  right_inv _ := Prod.ext rfl (inv_mul_cancel_left _ _)
  contMDiff_toFun := contMDiff_fst.prodMk ((hu.comp contMDiff_fst).inv.mul contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk ((hu.comp contMDiff_fst).mul contMDiff_snd)

/-- The covering of the total space by the product of two spheres. -/
def totalCover (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) (π : S3 → M)
    (q : (PrincipalBundle.trivial S3 S3).E) : (PrincipalBundle.trivial M S3).E :=
  toTotal M (Prod.map π id (untwist hu q))

theorem isLocalDiffeomorph_totalCover (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u)
    (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π) :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 3)) (𝓡 6) ∞ (totalCover hu π) := fun q =>
  ((untwist hu).isLocalDiffeomorph q).comp (𝓡 6) _
    ((hπ.prodMap (Diffeomorph.refl (𝓡 3) S3 ∞).isLocalDiffeomorph (untwist hu q)).comp (𝓡 6) _
      ((toTotal M).isLocalDiffeomorph _))

theorem totalCover_smul (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) (a : S3)
    (q : (PrincipalBundle.trivial S3 S3).E) :
    totalCover hu π (op a • q) = op a • totalCover hu π q :=
  congrArg (toTotal M) (Prod.ext rfl (mul_assoc _ _ _).symm)

theorem surjective_totalCover (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u) (hπ : Surjective π) :
    Surjective (totalCover hu π) :=
  (toTotal M).surjective.comp ((hπ.prodMap surjective_id).comp (untwist hu).surjective)

/-- **The flat bundle** with holonomy `u` and its parallel lift. -/
theorem exists_isDevelopment (hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π) (hπs : Surjective π)
    (hΓ : ∀ x y, π x = π y ↔ ∃ γ ∈ Γ, y = γ * x) (hu : ContMDiff (𝓡 3) (𝓡 3) ∞ u)
    (hum : ∀ γ ∈ Γ, ∀ x, u (γ * x) = u γ * u x) :
    ∃ Θ : (PrincipalBundle.trivial M S3).flatConnections (𝓡 3) (𝓡 6) (isSmooth_total M),
      IsDevelopment Θ Γ u π fun x => totalCover hu π ((x, 1) : S3 × S3) := by
  have hφ := isLocalDiffeomorph_totalCover hu hπ
  have hφs := surjective_totalCover hu hπs
  set φ := totalCover hu π
  have hτ : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ (Prod.snd : S3 × S3 → S3) := contMDiff_snd
  have hΘ' := PrincipalBundle.isConnection_trivializationForm
    (PrincipalBundle.isSmooth_trivial (𝓡 3) (𝓡 3) S3 S3) hτ fun _ _ => rfl
  set Θ' := PrincipalBundle.trivializationForm (𝓡 3) ((𝓡 3).prod (𝓡 3))
    (Q := PrincipalBundle.trivial S3 S3) (Prod.snd : S3 × S3 → S3)
  obtain ⟨Θ, hΘ, hpull⟩ := exists_isConnection_of_cover (isSmooth_total M) hφ hφs
    (totalCover_smul hu) hΘ' (by
      intro x y v w hxy hvw
      have hxy' := (toTotal M).injective hxy
      have h1 : π (x : S3 × S3).1 = π (y : S3 × S3).1 := congrArg Prod.fst hxy'
      have h2 : (u (x : S3 × S3).1)⁻¹ * (x : S3 × S3).2 = (u (y : S3 × S3).1)⁻¹ * (y : S3 × S3).2 :=
        congrArg Prod.snd hxy'
      obtain ⟨γ, hγ, h3⟩ := (hΓ _ _).1 h1
      let D : (PrincipalBundle.trivial S3 S3).E → (PrincipalBundle.trivial S3 S3).E := fun q =>
        ((γ * (q : S3 × S3).1, u γ * (q : S3 × S3).2) : S3 × S3)
      have hD : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞ D :=
        ((contMDiff_const.mul contMDiff_fst).prodMk (contMDiff_const.mul contMDiff_snd) :
          ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
            fun q : S3 × S3 => (γ * q.1, u γ * q.2))
      have hDφ : φ ∘ D = φ := funext fun q => congrArg (toTotal M)
        (Prod.ext ((hΓ _ _).2 ⟨γ, hγ, rfl⟩).symm (by
          show (u (γ * (q : S3 × S3).1))⁻¹ * (u γ * (q : S3 × S3).2) = _
          rw [hum γ hγ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          rfl))
      have hDx : D x = y := Prod.ext h3.symm (by
        show u γ * (x : S3 × S3).2 = (y : S3 × S3).2
        rw [h3, hum γ hγ, mul_inv_rev, mul_assoc] at h2
        rw [mul_left_cancel h2, mul_inv_cancel_left])
      subst hDx
      have e1 := mfderiv_comp_apply (g := φ) (f := D) x (hφ.mdifferentiable (by simp) _)
        (hD.mdifferentiableAt (by simp)) v
      rw [hDφ] at e1
      have e2 : (mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) D x v : E₃ × E₃) = w :=
        ((hφ (D x)).mfderivToContinuousLinearEquiv (by simp)).injective (e1.symm.trans hvw)
      rw [← e2]
      let m : (PrincipalBundle.trivial S3 S3).E → S3 := fun z =>
        (u γ * (x : S3 × S3).2)⁻¹ * (z : S3 × S3).2
      have hm : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ m :=
        (contMDiff_const.mul hτ : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
          fun z : S3 × S3 => (u γ * (x : S3 × S3).2)⁻¹ * z.2)
      have e3 := mfderiv_comp_apply (g := m) (f := D) x (hm.mdifferentiable (by simp) (D x))
        (hD.mdifferentiableAt (by simp)) v
      refine Eq.trans ?_ e3
      refine congrArg (fun f : (PrincipalBundle.trivial S3 S3).E → S3 =>
        (mfderiv ((𝓡 3).prod (𝓡 3)) (𝓡 3) f x v : E₃)) (funext fun z => ?_)
      show (x : S3 × S3).2⁻¹ * (z : S3 × S3).2 =
        (u γ * (x : S3 × S3).2)⁻¹ * (u γ * (z : S3 × S3).2)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
  have hflat := curvatureForm_eq_zero_of_cover hφ hφs hΘ fun x v w => by
    rw [funext hpull]
    exact LieGroup.curvatureForm_logDeriv (Filter.Eventually.of_forall hτ) v w
  let ι : S3 → (PrincipalBundle.trivial S3 S3).E := fun x => ((x, 1) : S3 × S3)
  have hi : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ ι :=
    (contMDiff_id.prodMk contMDiff_const :
      ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ fun x : S3 => (x, (1 : S3)))
  refine ⟨⟨Θ, hΘ, hflat⟩, hπ, hπs, hΓ, hφ.contMDiff.comp hi, fun _ => rfl, fun x v => ?_,
    fun γ hγ x => ?_⟩
  · have h1 := mfderiv_comp_apply (g := φ) (f := ι) x (hφ.mdifferentiable (by simp) _)
      (hi.mdifferentiableAt (by simp)) v
    refine (congrArg (fun c : EuclideanSpace ℝ (Fin 6) => Θ (φ (ι x)) c) h1).trans ?_
    refine (congrArg (fun T : E₃ × E₃ →L[ℝ] E₃ => T (mfderiv (𝓡 3) ((𝓡 3).prod (𝓡 3)) ι x v))
      (hpull (ι x))).trans ?_
    exact PrincipalBundle.trivializationForm_mfderiv_eq_zero hτ (s := ι) (c := 1) (fun _ => rfl)
      (hi.mdifferentiableAt (by simp)) v
  · have h1 : φ (ι (γ * x)) = φ ((x, (u γ)⁻¹) : S3 × S3) :=
      congrArg (toTotal M) (Prod.ext ((hΓ x (γ * x)).2 ⟨γ, hγ, rfl⟩).symm (by
        show (u (γ * x))⁻¹ * 1 = (u x)⁻¹ * (u γ)⁻¹
        rw [hum γ hγ, mul_inv_rev, mul_one]))
    refine h1.trans ?_
    refine Eq.trans ?_ (totalCover_smul hu (u γ)⁻¹ (ι x))
    exact congrArg φ (Prod.ext rfl (one_mul _).symm)

end Development

end StatementNotions.Berger

end
