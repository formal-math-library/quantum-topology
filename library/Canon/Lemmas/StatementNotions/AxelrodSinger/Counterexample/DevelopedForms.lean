/-
Forms with values in the adjoint bundle of a developed flat bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Existence
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Development

/-!
# Forms with values in the adjoint bundle of a developed flat bundle

A flat bundle is developed over the sphere by a parallel lift.  Along the lift the forms with values
in the adjoint bundle are the forms on the sphere whose values are turned by the holonomy, and the
twisted derivative is the exterior derivative.

* `StatementNotions.Berger.IsDevelopment.exists_section`: the lift gives parallel sections.
* `StatementNotions.Berger.liftForm`: the form on the sphere.
* `StatementNotions.Berger.IsDevelopment.isAdjointForm_descend`: the form with a given lift.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-! ### The action on a principal bundle -/

theorem op_one_smul {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle G B) (p : P.E) : op (1 : G) • p = p :=
  one_smul Gᵐᵒᵖ p

theorem op_smul_op_smul {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle G B) (a b : G) (p : P.E) : op b • op a • p = op (a * b) • p := by
  rw [smul_smul, op_mul]

theorem eq_mul_of_smul_eq {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle G B) {p : P.E} {a b c : G} (h : op b • op c⁻¹ • p = op a • p) :
    b = c * a := by
  have h2 : op (c⁻¹ * b * a⁻¹) • p = p := by
    rw [op_mul, op_mul, mul_smul, mul_smul, h, smul_smul, ← op_mul]
    simp
  have h4 := P.eq_one_of_smul_eq h2
  rw [mul_assoc, inv_mul_eq_one] at h4
  rw [h4, inv_mul_cancel_right]

/-! ### Lifted forms -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP} {Γ : Subgroup S3}
  {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E} {k : ℕ}

/-- The form on the sphere that is read along the lift. -/
def liftForm (π : S3 → M) (σ : S3 → P.E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fun x => (η (σ x)).compContinuousLinearMap (mfderiv (𝓡 3) (𝓡 3) π x)

/-- The lift gives a parallel section near each of its points. -/
theorem IsDevelopment.exists_section (hd : IsDevelopment Θ Γ ρ π σ) (x : S3) :
    ∃ (U : Set M) (ψ : M → S3), IsParallelSection Θ U (σ ∘ ψ) ∧ π x ∈ U ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U ∧ (∀ y ∈ U, π (ψ y) = y) ∧ ∀ᶠ x' in 𝓝 x, ψ (π x') = x' := by
  obtain ⟨Φ, hx, hΦ⟩ := hd.isLocalDiffeomorph x
  have hmem : ∀ y ∈ Φ.target, Φ.invFun y ∈ Φ.source := fun y hy => Φ.toPartialEquiv.map_target hy
  have hright : ∀ y ∈ Φ.target, π (Φ.invFun y) = y := fun y hy =>
    (hΦ (hmem y hy)).trans (Φ.toPartialEquiv.right_inv hy)
  have hsrc : ∀ x' ∈ Φ.source, π x' ∈ Φ.target ∧ Φ.invFun (π x') = x' := fun x' hx' => by
    rw [hΦ hx']
    exact ⟨Φ.toPartialEquiv.map_source hx', Φ.toPartialEquiv.left_inv hx'⟩
  refine ⟨Φ.target, Φ.invFun, ⟨Φ.open_target, hd.contMDiff.comp_contMDiffOn Φ.contMDiffOn_invFun,
    fun y hy => ⟨(hd.proj _).trans (hright y hy), fun v => ?_⟩⟩, (hsrc x hx).1,
    Φ.contMDiffOn_invFun, hright,
    mem_of_superset (Φ.open_source.mem_nhds hx) fun x' hx' => (hsrc x' hx').2⟩
  have h1 : MDifferentiableAt (𝓡 3) I' σ (Φ.invFun y) :=
    (hd.contMDiff _).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) Φ.invFun y :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [mfderiv_comp y h1 h2]
  exact hd.parallel (Φ.invFun y) (mfderiv (𝓡 3) (𝓡 3) Φ.invFun y v)

/-- Near each point the lifted form is the pull-back of the reading in a parallel section. -/
theorem IsDevelopment.exists_pullback (hd : IsDevelopment Θ Γ ρ π σ) (x : S3) :
    ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ π x ∈ U ∧ s (π x) = σ x ∧
      ∀ {k : ℕ} (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)),
        ∀ᶠ x' in 𝓝 x, liftForm π σ η x' =
          Manifold.pullback (𝓡 3) (𝓡 3) π (sectionForm η s) x' := by
  obtain ⟨U, ψ, hs, hx, -, -, hψ⟩ := hd.exists_section x
  refine ⟨U, σ ∘ ψ, hs, hx, congrArg σ hψ.self_of_nhds, fun η => hψ.mono fun x' hx' => ?_⟩
  show _ = (η (σ (ψ (π x')))).compContinuousLinearMap _
  rw [hx']
  rfl

variable {η ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The lift of a smooth form is smooth. -/
theorem IsDevelopment.isSmoothForm_liftForm (hd : IsDevelopment Θ Γ ρ π σ)
    (hη : IsAdjointForm Θ η) : Manifold.IsSmoothForm (𝓡 3) (liftForm π σ η) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨U, s, hs, hx, -, hev⟩ := hd.exists_pullback x
  have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 3) (I' := 𝓡 3) (f := π) (x := x)
    (Eventually.of_forall fun x' => hd.isLocalDiffeomorph.contMDiff x')
    (isSmoothFormOn_sectionForm hη hs (π x) hx)
  have hc := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) x
    (mem_extChartAt_target x) (by rw [extChartAt_to_inv]; exact hev η)
  exact h.congr_of_eventuallyEq hc (hc.self_of_nhdsWithin (mem_range_self _))

/-- The lift of the twisted derivative is the derivative of the lift. -/
theorem IsDevelopment.liftForm_twistedDeriv (hd : IsDevelopment Θ Γ ρ π σ)
    (hη : IsAdjointForm Θ η) :
    liftForm π σ (twistedDeriv Θ η) = Manifold.extDeriv (𝓡 3) (liftForm π σ η) := by
  funext x
  obtain ⟨U, s, hs, hx, hsx, hev⟩ := hd.exists_pullback x
  rw [Manifold.extDeriv_congr_of_eventuallyEq (hev η), Manifold.extDeriv_pullback_apply
    (Eventually.of_forall fun x' => hd.isLocalDiffeomorph.contMDiff x')
    ((isSmoothFormOn_sectionForm hη hs (π x) hx).differentiableWithinAt (by simp))]
  show (twistedDeriv Θ η (σ x)).compContinuousLinearMap _ = _
  rw [← hsx, twistedDeriv_apply hη hs hx]
  rfl

/-- A point of the bundle is a translate of a point of the lift. -/
theorem IsDevelopment.exists_smul_eq (hd : IsDevelopment Θ Γ ρ π σ) (p : P.E) :
    ∃ (x : S3) (a : S3), op a • σ x = p := by
  obtain ⟨x, hx⟩ := hd.surjective (P.proj p)
  obtain ⟨a, ha⟩ := P.exists_smul_eq (p := σ x) (q := p) (by rw [hd.proj, hx])
  exact ⟨x, a, ha⟩

/-- The derivative of the covering, as an equivalence. -/
def IsDevelopment.derivEquiv (hd : IsDevelopment Θ Γ ρ π σ) (x : S3) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  hd.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x

/-- A family of forms is determined by its lift. -/
theorem IsDevelopment.apply_smul (hd : IsDevelopment Θ Γ ρ π σ)
    (hη : IsEquivariantFamily (𝓡 3) η) (x a : S3) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    η (op a • σ x) v = LieGroup.adjoint (𝓡 3) S3 a⁻¹
      (liftForm π σ η x fun i => (hd.derivEquiv x).symm (v i)) := by
  rw [hη]
  refine congrArg (fun w => LieGroup.adjoint (𝓡 3) S3 a⁻¹ (η (σ x) w)) (funext fun i => ?_)
  exact ((hd.derivEquiv x).apply_symm_apply (v i)).symm

theorem IsDevelopment.eq_of_liftForm_eq (hd : IsDevelopment Θ Γ ρ π σ)
    (hη : IsEquivariantFamily (𝓡 3) η) (hζ : IsEquivariantFamily (𝓡 3) ζ)
    (h : liftForm π σ η = liftForm π σ ζ) : η = ζ := by
  funext p
  obtain ⟨x, a, rfl⟩ := hd.exists_smul_eq p
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [hd.apply_smul hη, hd.apply_smul hζ, h]

/-- Left multiplication by `Γ` does not move the image in the base. -/
theorem IsDevelopment.mfderiv_mul (hd : IsDevelopment Θ Γ ρ π σ) {γ : S3} (hγ : γ ∈ Γ) (x : S3)
    (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) π (γ * x) (mfderiv (𝓡 3) (𝓡 3) (fun y => γ * y) x v) =
      mfderiv (𝓡 3) (𝓡 3) π x v := by
  have h := mfderiv_comp x (hd.isLocalDiffeomorph.mdifferentiable (by simp) (γ * x))
    ((contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := γ) x).mdifferentiableAt (by simp))
  have he : π ∘ (fun y => γ * y) = π := funext fun y => ((hd.eq_iff y (γ * y)).2 ⟨γ, hγ, rfl⟩).symm
  rw [he] at h
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v) h).symm

/-- The family of forms with a given lift. -/
def IsDevelopment.descend (hd : IsDevelopment Θ Γ ρ π σ)
    (α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (adjointMap (𝓡 3) (hd.exists_smul_eq p).choose_spec.choose⁻¹).compContinuousAlternatingMap
    ((α (hd.exists_smul_eq p).choose).compContinuousLinearMap
      ((hd.derivEquiv (hd.exists_smul_eq p).choose).symm :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))

/-- A form on the sphere is **equivariant** if left multiplication by `Γ` turns its values by the
holonomy. -/
def IsEquivariantForm (Γ : Subgroup S3) (ρ : S3 → S3)
    (α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ γ ∈ Γ, ∀ (x : S3) (v : Fin k → TangentSpace (𝓡 3) x),
    α (γ * x) (fun i => mfderiv (𝓡 3) (𝓡 3) (fun y => γ * y) x (v i)) =
      LieGroup.adjoint (𝓡 3) S3 (ρ γ) (α x v)

theorem IsDevelopment.descend_smul (hd : IsDevelopment Θ Γ ρ π σ)
    {α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hα : IsEquivariantForm Γ ρ α) (x a : S3) (v : Fin k → EuclideanSpace ℝ (Fin 3)) :
    hd.descend α (op a • σ x) v = LieGroup.adjoint (𝓡 3) S3 a⁻¹
      (α x fun i => (hd.derivEquiv x).symm (v i)) := by
  set p := op a • σ x with hp
  set x' := (hd.exists_smul_eq p).choose with hx'
  set a' := (hd.exists_smul_eq p).choose_spec.choose with ha'
  have h' : op a' • σ x' = p := (hd.exists_smul_eq p).choose_spec.choose_spec
  have h1 : π x = π x' := by
    rw [← hd.proj x, ← hd.proj x', ← P.proj_smul (op a) (σ x), ← hp, ← h', P.proj_smul]
  obtain ⟨γ, hγ, hγx⟩ := (hd.eq_iff x x').1 h1
  have hρ : a' = ρ γ * a :=
    eq_mul_of_smul_eq P (by rw [← hd.smul γ hγ, ← hγx, h'])
  have key : ∀ x' a' : S3, x' = γ * x → a' = ρ γ * a →
      LieGroup.adjoint (𝓡 3) S3 a'⁻¹ (α x' fun i => (hd.derivEquiv x').symm (v i)) =
        LieGroup.adjoint (𝓡 3) S3 a⁻¹ (α x fun i => (hd.derivEquiv x).symm (v i)) := by
    rintro _ _ rfl rfl
    have h5 : (fun i => (hd.derivEquiv (γ * x)).symm (v i)) = fun i =>
        mfderiv (𝓡 3) (𝓡 3) (fun y => γ * y) x ((hd.derivEquiv x).symm (v i)) := funext fun i =>
      (ContinuousLinearEquiv.symm_apply_eq _).2
        (((hd.derivEquiv x).apply_symm_apply (v i)).symm.trans (hd.mfderiv_mul hγ x _).symm)
    have h6 : (ρ γ * a)⁻¹ * ρ γ = a⁻¹ := by rw [mul_inv_rev, inv_mul_cancel_right]
    rw [h5]
    exact (congrArg (LieGroup.adjoint (𝓡 3) S3 (ρ γ * a)⁻¹) (hα γ hγ x _)).trans
      ((LieGroup.adjoint_mul_apply (𝓡 3) (ρ γ * a)⁻¹ (ρ γ) _).symm.trans
        (congrArg (fun b => LieGroup.adjoint (𝓡 3) S3 b _) h6))
  exact key x' a' hγx hρ

theorem IsDevelopment.liftForm_descend (hd : IsDevelopment Θ Γ ρ π σ)
    {α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hα : IsEquivariantForm Γ ρ α) : liftForm π σ (hd.descend α) = α := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := hd.descend_smul hα x 1 fun i => hd.derivEquiv x (v i)
  rw [op_one_smul] at h1
  refine h1.trans ?_
  rw [inv_one]
  refine (adjointMap_one_apply (𝓡 3) _).trans (congrArg (α x) (funext fun i => ?_))
  exact (hd.derivEquiv x).symm_apply_apply (v i)

theorem IsDevelopment.isEquivariantFamily_descend (hd : IsDevelopment Θ Γ ρ π σ)
    {α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hα : IsEquivariantForm Γ ρ α) : IsEquivariantFamily (𝓡 3) (hd.descend α) := by
  intro b p v
  obtain ⟨x, a, rfl⟩ := hd.exists_smul_eq p
  rw [op_smul_op_smul, hd.descend_smul hα, hd.descend_smul hα, mul_inv_rev]
  exact LieGroup.adjoint_mul_apply (𝓡 3) b⁻¹ a⁻¹ _

/-- **A smooth equivariant form on the sphere is the lift of a smooth form with values in the
adjoint bundle.** -/
theorem IsDevelopment.isAdjointForm_descend (hd : IsDevelopment Θ Γ ρ π σ)
    {α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hα : IsEquivariantForm Γ ρ α) (hs : Manifold.IsSmoothForm (𝓡 3) α) :
    IsAdjointForm Θ (hd.descend α) := by
  refine isAdjointForm_of_cover (hd.isEquivariantFamily_descend hα) fun W t ht y _ => ?_
  obtain ⟨x, rfl⟩ := hd.surjective y
  obtain ⟨U, ψ, hsec, hx, hψ, hr, -⟩ := hd.exists_section x
  refine ⟨U, σ ∘ ψ, hsec, hx, ?_⟩
  have hat : ∀ y ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ y := fun y hy =>
    hψ.contMDiffAt (hsec.1.mem_nhds hy)
  have hpull : ∀ y ∈ U, sectionForm (hd.descend α) (σ ∘ ψ) y =
      Manifold.pullback (𝓡 3) (𝓡 3) ψ α y := by
    intro y hy
    refine ContinuousAlternatingMap.ext fun v => ?_
    have h1 : mfderiv (𝓡 3) (𝓡 3) (π ∘ ψ) y = ContinuousLinearMap.id ℝ _ := by
      rw [(show π ∘ ψ =ᶠ[𝓝 y] id from mem_of_superset (hsec.1.mem_nhds hy) hr).mfderiv_eq]
      exact mfderiv_id
    rw [mfderiv_comp y (hd.isLocalDiffeomorph.mdifferentiable (by simp) (ψ y))
      ((hat y hy).mdifferentiableAt (by simp))] at h1
    have h2 : ∀ w, mfderiv (𝓡 3) (𝓡 3) π (ψ y) (mfderiv (𝓡 3) (𝓡 3) ψ y w) = w := fun w =>
      congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T w) h1
    refine Eq.trans ?_ (congrArg (fun β => β (ψ y) fun i => mfderiv (𝓡 3) (𝓡 3) ψ y (v i))
      (hd.liftForm_descend hα))
    exact congrArg (hd.descend α (σ (ψ y))) (funext fun i => (h2 (v i)).symm)
  have h := Manifold.contDiffWithinAt_formInChart_pullback (I := 𝓡 3) (I' := 𝓡 3) (f := ψ)
    (x := π x) (mem_of_superset (hsec.1.mem_nhds hx) hat) (hs.contDiffWithinAt (ψ (π x)))
  have hc := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) (π x)
    (mem_extChartAt_target (π x)) (by
      rw [extChartAt_to_inv]
      exact mem_of_superset (hsec.1.mem_nhds hx) hpull)
  exact h.congr_of_eventuallyEq hc (hc.self_of_nhdsWithin (mem_range_self _))

end StatementNotions.Berger

end
