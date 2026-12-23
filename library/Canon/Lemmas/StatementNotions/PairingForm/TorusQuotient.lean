/-
The positive representations of the fundamental group of the torus have the plane as quotient.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Goldman.Representation.TorusLogarithms
import Canon.Lemmas.Goldman.Symplectic.Parametrization
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The quotient of the positive representations of the torus

By the logarithms of their values at the generators the positive representations of `ℤ × ℤ` in the
multiplicative group of the reals have the plane as smooth quotient.  The logarithms of a curve have
as derivative the values of its velocity at the generators.

## Main results

* `StatementNotions.TorusQuotient.isSmoothQuotient_positiveLogs`: the quotient.
* `StatementNotions.TorusQuotient.mfderiv_positiveLogs`: velocities.
* `StatementNotions.TorusQuotient.areaForm`: the area form of the plane.
-/

noncomputable section

namespace StatementNotions.TorusQuotient

open Goldman Goldman.TorusLog TopologicalSpace
open scoped Manifold ContDiff Topology

/-- The group `ℤ × ℤ` is the surface group of genus one. -/
theorem nonempty_mulEquiv_surfaceGroup : Nonempty (Z2 ≃* SurfaceGroup 1) := by
  let a : SurfaceGroup 1 := PresentedGroup.of (.inl 0)
  let b : SurfaceGroup 1 := PresentedGroup.of (.inr 0)
  have hab : Commute a b := by
    have h : PresentedGroup.mk {SurfaceGroup.relator 1} (SurfaceGroup.relator 1) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    rw [← commutatorElement_eq_one_iff_commute, ← h]
    simp only [a, b, PresentedGroup.of, ← map_commutatorElement]
    simp [SurfaceGroup.relator]
    rfl
  let f : SurfaceGroup 1 →* Z2 := PresentedGroup.toGroup
    (f := Sum.elim (fun _ => genA) fun _ => genB)
    fun r hr => by
      rw [Set.mem_singleton_iff.1 hr]
      simp [SurfaceGroup.relator, commutatorElement_def]
  let k : Z2 →* SurfaceGroup 1 := MonoidHom.mk' (fun γ => a ^ γ.toAdd.1 * b ^ γ.toAdd.2)
    fun γ δ => by
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
      rw [mul_assoc, mul_assoc, ← mul_assoc (a ^ δ.toAdd.1), (hab.zpow_zpow _ _).eq, mul_assoc]
  refine ⟨k.toMulEquiv f (MonoidHom.ext fun γ => ?_) (PresentedGroup.ext fun i => ?_)⟩
  · have ha : f a = genA := PresentedGroup.toGroup.of _
    have hb : f b = genB := PresentedGroup.toGroup.of _
    show f (a ^ γ.toAdd.1 * b ^ γ.toAdd.2) = γ
    rw [map_mul, map_zpow, map_zpow, ha, hb, ← eq_zpow_mul_zpow]
  · show k (f (PresentedGroup.of i)) = PresentedGroup.of i
    rw [show f (PresentedGroup.of i) = _ from PresentedGroup.toGroup.of _]
    rcases i with i | i <;> obtain rfl := Fin.eq_zero i <;> simp [k, a, b]

/-- The values of the exponentials are smooth. -/
theorem contMDiff_rep (γ : Z2) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x => rep x γ :=
  fun _ => contMDiffAt_rep contDiffAt_id γ

/-- The exponentials on the whole plane. -/
def planeParam (x : (⊤ : Opens Plane)) : Z2 →* ℝˣ := rep x.1

/-- The derivative of a value of the exponentials, divided by the value at the centre. -/
theorem mfderiv_planeParam (x : (⊤ : Opens Plane)) (v : Plane) (γ : Z2) :
    @id ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => planeParam y γ * (planeParam x γ)⁻¹) x v) =
      lin v γ := by
  have hs : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => rep y γ * (rep x.1 γ)⁻¹) x.1 :=
    (contMDiff_rep γ x.1).mul contMDiffAt_const
  have h := mfderiv_comp_apply (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) x
    (g := fun y : Plane => rep y γ * (rep x.1 γ)⁻¹) (f := (Subtype.val : (⊤ : Opens Plane) → _))
    (hs.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [Manifold.mfderiv_opens_subtype_val] at h
  refine h.trans ?_
  have hl : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
  have h0 : x.1 + (0 : ℝ) • v = x.1 := by simp
  have h1 := mfderiv_comp_apply (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ)
    (g := fun y : Plane => rep y γ * (rep x.1 γ)⁻¹) (f := fun t : ℝ => x.1 + t • v)
    (by rw [h0]; exact hs.mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [h0, mfderiv_eq_fderiv] at h1
  refine (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    (fun y : Plane => rep y γ * (rep x.1 γ)⁻¹) x.1) hl.deriv.symm).trans (h1.symm.trans ?_)
  have h2 := velocity_rep (f := fun y : Plane => x.1 + y) (differentiableAt_id.const_add x.1) v γ
  rw [fderiv_const_add, fderiv_fun_id] at h2
  refine Eq.trans ?_ h2
  exact congrArg (fun z : Plane => @id ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun t : ℝ => rep (x.1 + t • v) γ * (rep z γ)⁻¹) 0 (1 : ℝ))) h0.symm

/-- The exponentials are a local parametrisation of the representations. -/
theorem isLocalParametrization_planeParam : IsLocalParametrization 𝓘(ℝ, ℝ) planeParam := by
  let _ := homTopology Z2 ℝˣ
  have hc : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : (⊤ : Opens Plane) → Plane) :=
    contMDiff_subtype_val
  refine ⟨Function.LeftInverse.isEmbedding (f := fun φ => (⟨logs φ, trivial⟩ : (⊤ : Opens Plane)))
    (fun x => Subtype.ext (logs_rep x.1)) (continuous_logs.subtype_mk _)
    (continuous_induced_rng.2 (continuous_pi fun γ => ((contMDiff_rep γ).comp hc).continuous)), ?_,
    fun γ => (contMDiff_rep γ).comp hc, fun x v hv => ?_⟩
  · convert isOpen_positive
    ext φ
    exact ⟨fun ⟨x, hx⟩ => hx ▸ rep_mem_positive x.1, fun h => ⟨⟨logs φ, trivial⟩, rep_logs h⟩⟩
  · have key (γ : Z2) : lin (@id Plane v) γ = 0 := by
      refine (mfderiv_planeParam x v γ).symm.trans ?_
      have h := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) x
        (g := fun a : ℝˣ => a * (planeParam x γ)⁻¹) (f := fun y => planeParam y γ)
        ((contMDiff_mul_right (I := 𝓘(ℝ, ℝ)) (n := ∞)).mdifferentiable (by simp) _)
        (((contMDiff_rep γ).comp hc).mdifferentiable (by simp) x) v
      exact h.trans ((congrArg _ (hv γ)).trans (map_zero _))
    refine PiLp.ext fun i => ?_
    fin_cases i
    · exact (lin_genA _).symm.trans (key genA)
    · exact (lin_genB _).symm.trans (key genB)

/-- The logarithms of a positive representation. -/
def positiveLogs (φ : positive) : Plane := logs φ.1

/-- The logarithms of a smooth family over a manifold are smooth. -/
theorem contMDiffAt_logs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Type*}
    [TopologicalSpace K] {J : ModelWithCorners ℝ P K} {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] {ρ : N → (Z2 →* ℝˣ)} {x : N}
    (hρ : ∀ γ, ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (fun y => ρ y γ) x) :
    ContMDiffAt J (𝓡 2) ∞ (fun y => logs (ρ y)) x := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.contDiff.contMDiff
    |>.contMDiffAt.comp x (contMDiffAt_pi_space.2 fun i => ?_)
  fin_cases i
  · exact RealLine.contMDiff_logUnit.contMDiffAt.comp x (hρ genA)
  · exact RealLine.contMDiff_logUnit.contMDiffAt.comp x (hρ genB)

/-- The logarithms are a submersion in every parametrisation. -/
theorem submersion_positiveLogs {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))} {ψ : V → positive}
    (hψ : IsLocalParametrization 𝓘(ℝ, ℝ) fun x => (ψ x).1) (x : V) :
    Function.Surjective (mfderiv (𝓡 n) (𝓡 2) (positiveLogs ∘ ψ) x) := by
  intro w
  obtain ⟨e⟩ := nonempty_mulEquiv_surfaceGroup
  obtain ⟨τ, hτ, hτx, hev⟩ := hψ.exists_contDiffAt_factor e (ρ := rep) (p := logs (ψ x).1)
    (fun γ => contMDiff_rep γ _) x (rep_logs (ψ x).2)
  let F : EuclideanSpace ℝ (Fin n) → Plane := fun y => logs (extendParam (fun x => (ψ x).1) y)
  have hF : ContMDiffAt (𝓡 n) (𝓡 2) ∞ F x.1 :=
    contMDiffAt_logs fun γ => hψ.contMDiffAt_extendParam γ x
  have hFψ : positiveLogs ∘ ψ = F ∘ Subtype.val := funext fun y => by
    simp [F, positiveLogs]
  have h1 := fun v => mfderiv_comp_apply (I' := 𝓡 n) (I'' := 𝓡 2) x (g := F)
    (f := (Subtype.val : V → _)) (hF.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [← hFψ, Manifold.mfderiv_opens_subtype_val] at h1
  refine ⟨fderiv ℝ τ (logs (ψ x).1) w, (h1 _).trans ?_⟩
  have h2 : HasFDerivAt (F ∘ τ) ((fderiv ℝ F x.1).comp (fderiv ℝ τ (logs (ψ x).1)))
      (logs (ψ x).1) := by
    rw [← hτx]
    refine HasFDerivAt.comp _ (DifferentiableAt.hasFDerivAt ?_)
      (hτ.differentiableAt (by simp)).hasFDerivAt
    rw [hτx]
    exact hF.contDiffAt.differentiableAt (by simp)
  have h3 : F ∘ τ =ᶠ[𝓝 (logs (ψ x).1)] id := hev.mono fun q hq => by
    show logs _ = q
    rw [hq.2, logs_rep]
  have h4 := h2.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h3)
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun h4 w

/-- **The quotient.**  By their logarithms the positive representations of `ℤ × ℤ` have the plane as
smooth quotient. -/
theorem isSmoothQuotient_positiveLogs :
    IsSmoothQuotient 𝓘(ℝ, ℝ) (𝓡 2) positive positiveLogs where
  isOpen := isOpen_positive
  conj_mem g φ h := by rwa [conj_comp]
  isSmoothPoint φ hφ := ⟨2, ⊤, planeParam, isLocalParametrization_planeParam, ⟨logs φ, trivial⟩,
    rep_logs hφ, fun u hu => ⟨WithLp.toLp 2 ![@id ℝ (u genA), @id ℝ (u genB)], fun γ => by
      refine (cocycle_eq_lin φ ⟨u, (groupCohomology.mem_cocycles₁_iff _).2 fun a b =>
        (hu a b).trans (add_comm _ _)⟩ γ).trans ?_
      have h := mfderiv_planeParam ⟨logs φ, trivial⟩
        (WithLp.toLp 2 ![@id ℝ (u genA), @id ℝ (u genB)]) γ
      rw [show planeParam ⟨logs φ, trivial⟩ = φ from rep_logs hφ] at h
      exact h.symm⟩⟩
  surjective x := ⟨⟨rep x, rep_mem_positive x⟩, logs_rep x⟩
  eq_iff φ φ' := by
    simp only [conj_comp, exists_const]
    exact ⟨fun h => by rw [← rep_logs φ.2, ← rep_logs φ'.2]; exact congrArg rep h,
      fun h => congrArg logs h⟩
  submersion _ _ _ hψ := ⟨fun x => contMDiffAt_logs fun γ => hψ.contMDiff γ x,
    submersion_positiveLogs hψ⟩

/-- The derivative of the logarithms of a curve consists of the values of its velocity at the
generators. -/
theorem mfderiv_positiveLogs {a : ℝ → positive} (hs : IsSmoothCurve 𝓘(ℝ, ℝ) fun t => (a t).1) :
    @id Plane (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (positiveLogs ∘ a) 0 (1 : ℝ)) =
      WithLp.toLp 2 ![@id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (a t).1) genA),
        @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (a t).1) genB)] := by
  have hlog (γ : Z2) : HasDerivAt (fun t => Real.log (((a t).1 γ : ℝˣ) : ℝ))
      (@id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (a t).1) γ)) 0 := by
    have hd : HasDerivAt (fun t => (((a t).1 γ : ℝˣ) : ℝ))
        (deriv (fun t => (((a t).1 γ : ℝˣ) : ℝ)) 0) 0 :=
      (((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).contMDiffAt.comp 0
        (hs.contMDiffAt γ)).contDiffAt.differentiableAt (by simp)).hasDerivAt
    refine (hd.log ((a 0).1 γ).ne_zero).congr_deriv (Eq.symm ?_)
    refine (Units.mfderiv_curve_apply_one (f := fun t => (a t).1 γ * ((a 0).1 γ)⁻¹)
      (hd.mul_const _)).trans ?_
    rw [Units.val_inv_eq_inv_val, div_eq_mul_inv]
  have hc : HasDerivAt (positiveLogs ∘ a) (deriv (positiveLogs ∘ a) 0) 0 :=
    ((contMDiffAt_logs hs.contMDiffAt).contDiffAt.differentiableAt (by simp)).hasDerivAt
  rw [mfderiv_eq_fderiv]
  refine PiLp.ext fun i => ?_
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hc
  fin_cases i
  · exact hi.unique (hlog genA)
  · exact hi.unique (hlog genB)

/-- The area form `dx ∧ dy` of the plane. -/
def areaForm : Plane [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ Plane ℝ (0 : Fin 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))

/-- The value of the area form. -/
theorem areaForm_apply (X Y : Plane) : areaForm ![X, Y] = X 0 * Y 1 - X 1 * Y 0 := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

end StatementNotions.TorusQuotient

end
